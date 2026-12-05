module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Papers.arxiv_2111_00951.FlatnessConeAndReduced
public import Papers.arxiv_2111_00951.BSplineVCP
public import Papers.arxiv_2111_00951.BSplineCalculusBridge
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FinCases

/-!
# Safe Quadcopter Trajectory Planning as a Second-Order Cone Program (`FLAT-SOCP`)

This module formalizes Section IV of Freire and Xu (`arXiv:2111.00951v1`):

1. **Second-order cone (SOC) sets & continuous-time safety specifications**: canonical preimages of
   `ProperCone.secondOrderCone` (`socSet`), state/input safety sets `posSet` (`X_p`), `velSet`
   (`X_v`), `angSet` (`X_ξ`), `thrustSet` (`U_T`), `angVelSet` (`U_ω`), and their intersections
   `\eqref{state_input_const}`.
2. **Control-point SOC relaxations**: position (`\eqref{cp_pos}`), velocity (`\eqref{cp_vel}`),
   angular (`Lemma 4`, `\eqref{cp_ang}`), thrust (`Lemma 5` / `lemthrust`, `\eqref{cp_thrust}`),
   angular velocity (`Lemma 6` / `lemangular`, `\eqref{cp_omega}`), and waypoints (`\eqref{cp_wp}`).
3. **Boundary conditions, minimum-snap objective, `FLAT-SOCP`, and `Theorem 1`**:
   `FlatSocpFeasible` (`FLAT-SOCP`), `flatSnapObj`, `flatSocpObj`, and `thm1` establishing both
   `ContDiffOn ℝ (d - 1)` smoothness (with `iteratedDerivWithin` matching `bsplineDerivCurve`) and
   continuous-time safety `(x(t), u(t)) ∈ X × U` for all `t ∈ [τ_0, τ_v)`.
4. **QP polytopic relaxation & obstacle avoidance**: polytopic inner-approximation theorem and
   `Proposition 2` (`convex_sets_prop`) for safe corridors of overlapping convex sets.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. Second-Order Cone Sets and State/Input Safety Constraints -/

/-- General second-order cone constraint set `{p ∈ ℝ³ | ‖A p + b‖ ≤ c p + d}`
(Eq. `(14)`, `\eqref{SOC}`), realized as the affine preimage of `ProperCone.secondOrderCone F`. -/
def socSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Vec3 →L[ℝ] F) (b : F) (c : Vec3 →L[ℝ] ℝ) (d : ℝ) : Set Vec3 :=
  (fun p ↦ WithLp.toLp 2 (c p + d, A p + b)) ⁻¹' (ProperCone.secondOrderCone F : Set _)

theorem mem_socSet_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Vec3 →L[ℝ] F) (b : F) (c : Vec3 →L[ℝ] ℝ) (d : ℝ) (p : Vec3) :
    p ∈ socSet A b c d ↔ ‖A p + b‖ ≤ c p + d := by
  simp [socSet, ProperCone.mem_secondOrderCone_iff]

theorem convex_socSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Vec3 →L[ℝ] F) (b : F) (c : Vec3 →L[ℝ] ℝ) (d : ℝ) :
    Convex ℝ (socSet A b c d) := by
  intro x hx y hy u v hu hv huv
  rw [mem_socSet_iff] at hx hy ⊢
  have hA : A (u • x + v • y) + b = u • (A x + b) + v • (A y + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hsm : u • b + v • b = b := by rw [← add_smul, huv, one_smul]
    calc
      u • A x + v • A y + b = u • A x + v • A y + (u • b + v • b) := by rw [hsm]
      _ = (u • A x + u • b) + (v • A y + v • b) := by abel
  have hc : c (u • x + v • y) + d = u * (c x + d) + v * (c y + d) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -d * huv
  rw [hA, hc]
  calc
    ‖u • (A x + b) + v • (A y + b)‖
        ≤ ‖u • (A x + b)‖ + ‖v • (A y + b)‖ := norm_add_le _ _
    _ = u * ‖A x + b‖ + v * ‖A y + b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ u * (c x + d) + v * (c y + d) := by gcongr

theorem isClosed_socSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Vec3 →L[ℝ] F) (b : F) (c : Vec3 →L[ℝ] ℝ) (d : ℝ) :
    IsClosed (socSet A b c d) := by
  rw [show socSet A b c d = {p : Vec3 | ‖A p + b‖ ≤ c p + d} by
    ext p; exact mem_socSet_iff A b c d p]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Position constraint set `X_p = {x ∈ ℝ⁹ | r ∈ K_p}` (`\eqref{const_pos}`). -/
def posSet (Kp : Set Vec3) : Set (Fin 9 → ℝ) := {x | statePos x ∈ Kp}

/-- Velocity constraint set `X_v = {x ∈ ℝ⁹ | ‖ṙ‖₂ ≤ v_max}` (`\eqref{const_vel}`). -/
def velSet (vMax : ℝ) : Set (Fin 9 → ℝ) := {x | ‖stateVel x‖ ≤ vMax}

/-- Roll/pitch angle constraint set `X_ξ = {x ∈ ℝ⁹ | |φ|, |θ| ≤ ε}` (`\eqref{const_ang}`). -/
def angSet (ε : ℝ) : Set (Fin 9 → ℝ) := {x | |stateEuler x 0| ≤ ε ∧ |stateEuler x 1| ≤ ε}

/-- Total thrust constraint set `U_T = {u ∈ ℝ⁴ | T_min ≤ T ≤ T_max}` (`\eqref{const_T}`). -/
def thrustSet (TMin TMax : ℝ) : Set (Fin 4 → ℝ) := {u | TMin ≤ u 0 ∧ u 0 ≤ TMax}

/-- Body angular velocity constraint set `U_ω = {u ∈ ℝ⁴ | |p|, |q| ≤ ω_max}`
(`\eqref{const_dang}`). -/
def angVelSet (ωMax : ℝ) : Set (Fin 4 → ℝ) := {u | |u 1| ≤ ωMax ∧ |u 2| ≤ ωMax}

/-- Full state safety set `X = X_p ∩ X_v ∩ X_ξ` (`\eqref{state_input_const}`). -/
def safeStateSet (Kp : Set Vec3) (vMax ε : ℝ) : Set (Fin 9 → ℝ) :=
  posSet Kp ∩ velSet vMax ∩ angSet ε

/-- Full input safety set `U = U_T ∩ U_ω` (`\eqref{state_input_const}`). -/
def safeInputSet (TMin TMax ωMax : ℝ) : Set (Fin 4 → ℝ) :=
  thrustSet TMin TMax ∩ angVelSet ωMax

/-- Induced state/input trajectory `(x(t), u(t))` along B-spline position `r(t)` with `ψ ≡ 0`
via `flatMap`. -/
noncomputable def bsplineStateInput (g : ℝ) (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → Vec3) (t : ℝ) :
    (Fin 9 → ℝ) × (Fin 4 → ℝ) :=
  flatMap g (bsplineDerivCurve τ d N P 0 t) (bsplineDerivCurve τ d N P 1 t)
    (bsplineDerivCurve τ d N P 2 t) (bsplineDerivCurve τ d N P 3 t) 0 0

/-! ### 2. Control-Point Safety Conditions (Lemmas 4, 5, 6 and Waypoints) -/

/-- Position constraint satisfaction (`\eqref{cp_pos}`): if `Kp` is convex and `P_j ∈ Kp` for
`j = 0..N`, then `x(t) ∈ X_p` on `[τ_0, τ_v)`. -/
theorem posSet_of_cp {g : ℝ} {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N)
    {P : ℕ → Vec3} {Kp : Set Vec3} (hKp : Convex ℝ Kp) (hP : ∀ j ≤ N, P j ∈ Kp) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), (bsplineStateInput g τ d N P t).1 ∈ posSet Kp := by
  intro t ht
  simp only [posSet, Set.mem_ofPred_eq, bsplineStateInput, flatMap_def, statePos_mkQuadState,
    bsplineDerivCurve_zero]
  exact (inclusion_prop_zero hτ P hKp).1 hP t ht

/-- Velocity constraint satisfaction (`\eqref{cp_vel}`): if `1 ≤ d` and every 1st-order VCP
`∑ i, B_1(i, j) • P_i` has norm `≤ vMax` (`1 ≤ j ≤ N`), then `x(t) ∈ X_v` on `[τ_0, τ_v)`. -/
theorem velSet_of_cp {g vMax : ℝ} {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N)
    (hd : 1 ≤ d) {P : ℕ → Vec3}
    (hP : ∀ j (hj : j ∈ Finset.Icc 1 N),
      ‖∑ i : Fin (N + 1), BMat τ d N 1 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1‖ ≤ vMax) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), (bsplineStateInput g τ d N P t).1 ∈ velSet vMax := by
  have hvcp : ∀ j ∈ Finset.Icc 1 N, vcp τ d N P 1 j ∈ Metric.closedBall (0 : Vec3) vMax := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hsum := vcp_eq_sum_BMat τ d N P hd (by have := hτ.2.1; omega)
      ⟨j, Nat.lt_of_le_of_lt hj'.2 (by omega)⟩
    rw [Metric.mem_closedBall, dist_zero_right, hsum]
    exact hP j hj
  intro t ht
  simp only [velSet, Set.mem_ofPred_eq, bsplineStateInput, flatMap_def, stateVel_mkQuadState]
  have hinc := (inclusion_prop hτ hd P (convex_closedBall (0 : Vec3) vMax)).1 hvcp t ht
  simpa only [Metric.mem_closedBall, dist_zero_right] using hinc

/-- **Lemma 4**: If `2 ≤ d`, `0 < ε < π / 2`, and every 2nd-order VCP
(`j = 2..N`) lies in `epsilonCone g ε`, then `x(t) ∈ X_ξ` for all `t ∈ [τ_0, τ_v)`. -/
theorem angSet_of_cp {g ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N) (hd : 2 ≤ d) {P : ℕ → Vec3}
    (hP : ∀ j (hj : j ∈ Finset.Icc 2 N),
      ‖coneMatrixAMul ε (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)‖ ≤
        g + inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
          ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), (bsplineStateInput g τ d N P t).1 ∈ angSet ε := by
  have hvcp : ∀ j ∈ Finset.Icc 2 N, vcp τ d N P 2 j ∈ epsilonCone g ε := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hsum := vcp_eq_sum_BMat τ d N P hd (by have := hτ.2.1; omega)
      ⟨j, Nat.lt_of_le_of_lt hj'.2 (by omega)⟩
    have hzW : inner ℝ zW (vcp τ d N P 2 j) = vcp τ d N P 2 j 2 := by
      rw [inner_vec3]; simp
    rw [mem_epsilonCone_iff, ← hzW, hsum]
    simpa only [add_comm g] using hP j hj
  intro t ht
  have haccel : bsplineDerivCurve τ d N P 2 t ∈ epsilonCone g ε :=
    (inclusion_prop hτ hd P (convex_epsilonCone g ε)).1 hvcp t ht
  obtain ⟨hφ, hθ⟩ := abs_flatPhi_theta_le_of_mem_epsilonCone hε0 hεpi haccel 0
  simp only [angSet, Set.mem_ofPred_eq, bsplineStateInput, flatMap_def, stateEuler_mkQuadState,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hφ, hθ⟩

/-- **Lemma 5**: If `2 ≤ d` and every 2nd-order VCP
(`j = 2..N`) satisfies both the thrust ball `\eqref{cp_Tmax}` and vertical half-space
`\eqref{cp_Tmin}`, then `u(t) ∈ U_T` for all `t ∈ [τ_0, τ_v)`. -/
theorem thrustSet_of_cp {g TMin TMax : ℝ}
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N) (hd : 2 ≤ d) {P : ℕ → Vec3}
    (hmax : ∀ j (hj : j ∈ Finset.Icc 2 N),
      ‖(∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1) + g • zW‖ ≤ TMax)
    (hmin : ∀ j (hj : j ∈ Finset.Icc 2 N),
      TMin - g ≤ inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      (bsplineStateInput g τ d N P t).2 ∈ thrustSet TMin TMax := by
  let Smax : Set Vec3 := {p | ‖p + g • zW‖ ≤ TMax}
  let Smin : Set Vec3 := {p | TMin - g ≤ inner ℝ zW p}
  have hSmax_conv : Convex ℝ Smax := by
    intro x hx y hy a b ha hb hab
    simp only [Smax, Set.mem_ofPred_eq] at hx hy ⊢
    have hcomb : a • x + b • y + g • zW = a • (x + g • zW) + b • (y + g • zW) := by
      have hsm : a • (g • zW) + b • (g • zW) = g • zW := by rw [← add_smul, hab, one_smul]
      calc
        a • x + b • y + g • zW = a • x + b • y + (a • (g • zW) + b • (g • zW)) := by rw [hsm]
        _ = a • (x + g • zW) + b • (y + g • zW) := by rw [smul_add, smul_add]; abel
    rw [hcomb]
    calc
      ‖a • (x + g • zW) + b • (y + g • zW)‖
          ≤ ‖a • (x + g • zW)‖ + ‖b • (y + g • zW)‖ := norm_add_le _ _
      _ = a * ‖x + g • zW‖ + b * ‖y + g • zW‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * TMax + b * TMax := by gcongr
      _ = TMax := by linear_combination TMax * hab
  have hSmin_conv : Convex ℝ Smin := by
    intro x hx y hy a b ha hb hab
    simp only [Smin, Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hx hy ⊢
    have hsm : a * (TMin - g) + b * (TMin - g) = TMin - g := by
      linear_combination (TMin - g) * hab
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hvcp_max : ∀ j ∈ Finset.Icc 2 N, vcp τ d N P 2 j ∈ Smax := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    have hsum := vcp_eq_sum_BMat τ d N P hd (by have := hτ.2.1; omega)
      ⟨j, Nat.lt_of_le_of_lt hj'.2 (by omega)⟩
    dsimp only [Smax]
    rw [Set.mem_ofPred_eq, hsum]
    exact hmax j hj
  have hvcp_min : ∀ j ∈ Finset.Icc 2 N, vcp τ d N P 2 j ∈ Smin := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    have hsum := vcp_eq_sum_BMat τ d N P hd (by have := hτ.2.1; omega)
      ⟨j, Nat.lt_of_le_of_lt hj'.2 (by omega)⟩
    dsimp only [Smin]
    rw [Set.mem_ofPred_eq, hsum]
    exact hmin j hj
  intro t ht
  have ht_max : bsplineDerivCurve τ d N P 2 t ∈ Smax :=
    (inclusion_prop hτ hd P hSmax_conv).1 hvcp_max t ht
  have ht_min : bsplineDerivCurve τ d N P 2 t ∈ Smin :=
    (inclusion_prop hτ hd P hSmin_conv).1 hvcp_min t ht
  simp only [thrustSet, Set.mem_ofPred_eq, bsplineStateInput, flatMap_def, mkQuadInput_zero,
    flatThrust_apply, flatThrustVec_def]
  refine ⟨?_, ht_max⟩
  set accel := bsplineDerivCurve τ d N P 2 t
  have hz_ge : TMin ≤ accel 2 + g := by
    have : TMin - g ≤ inner ℝ zW accel := ht_min
    rw [inner_vec3] at this
    simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul] at this
    linarith
  rw [PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zW_zero, zW_one,
    zW_two, mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs]
  by_cases h0 : 0 ≤ TMin
  · exact Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg (accel 0), sq_nonneg (accel 1), sq_nonneg (accel 2 + g - TMin)])
  · exact (le_of_not_ge h0).trans (Real.sqrt_nonneg _)

/-- **Lemma 6**: If `3 ≤ d`, `ζ : Fin (N - d + 1) → ℝ` has
strictly positive entries, and `\eqref{cp_omega}` holds for every segment `l ∈ d..N`
(which automatically forces `0 ≤ ωMax`), then `u(t) ∈ U_ω` for all `t ∈ [τ_0, τ_v)`. -/
theorem angVelSet_of_cp {g ωMax : ℝ}
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N) (hd : 3 ≤ d) {P : ℕ → Vec3}
    (ζ : Fin (N - d + 1) → ℝ) (hζ : ∀ k, 0 < ζ k)
    (hTmin : ∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 2) l),
      ζ ⟨l - d, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩ - g ≤
        inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
          ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
            (by omega)⟩ • P i.1))
    (hjerk : ∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 3) l),
      ‖∑ i : Fin (N + 1), BMat τ d N 3 i
        ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
          (by omega)⟩ • P i.1‖ ≤
        ωMax * ζ ⟨l - d,
          Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), (bsplineStateInput g τ d N P t).2 ∈ angVelSet ωMax := by
  intro t ht
  have ⟨_, hdN, hk_mono, hlo, hhi⟩ := hτ
  have ht_ext : t ∈ Set.Ico (extKnot τ (d : ℤ)) (extKnot τ ((N + 1 : ℕ) : ℤ)) := by
    simpa [extKnot_apply, hlo d le_rfl, hhi (N + 1) le_rfl (by omega)] using ht
  obtain ⟨k, hk_Icc, htk⟩ := BSpline.exists_mem_Ico_knot_span (monotone_extKnot hk_mono) ht_ext
  rw [Finset.mem_Icc] at hk_Icc
  let l := (k - 1).toNat
  have hdl : d ≤ l := by omega
  have hlN : l ≤ N := by omega
  have hk_pos : 1 ≤ k.toNat := by omega
  have htl : t ∈ Set.Ico (τ l) (τ (l + 1)) := by
    simpa [l, extKnot_apply, show (k - 1).toNat = k.toNat - 1 by omega,
      Nat.sub_add_cancel hk_pos] using htk
  have hl_mem : l ∈ Finset.Icc d N := Finset.mem_Icc.mpr ⟨hdl, hlN⟩
  set ζl := ζ ⟨l - d, Nat.lt_succ_of_le (Nat.sub_le_sub_right hlN d)⟩
  have hζl_pos : 0 < ζl := hζ ⟨l - d, Nat.lt_succ_of_le (Nat.sub_le_sub_right hlN d)⟩
  let S2 : Set Vec3 := {p | ζl - g ≤ inner ℝ zW p}
  have hS2_conv : Convex ℝ S2 := fun x hx y hy a b ha hb hab ↦ by
    simp only [S2, Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hx hy ⊢
    have hsm : a * (ζl - g) + b * (ζl - g) = ζl - g := by
      linear_combination (ζl - g) * hab
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have h2_loc : bsplineDerivCurve τ d N P 2 t ∈ S2 := by
    refine (inclusion_prop hτ (by omega : 2 ≤ d) P hS2_conv).2 l hdl hlN (fun j hj ↦ ?_) t htl
    have hj' := Finset.mem_Icc.mp hj
    have hsum := vcp_eq_sum_BMat τ d N P (by omega : 2 ≤ d) (by omega : 2 ≤ N)
      ⟨j, Nat.lt_of_le_of_lt (hj'.2.trans hlN) (by omega)⟩
    dsimp only [S2]
    rw [Set.mem_ofPred_eq, hsum]
    exact hTmin l hl_mem j hj
  have h3_loc : ‖bsplineDerivCurve τ d N P 3 t‖ ≤ ωMax * ζl := by
    have hinc := (inclusion_prop hτ hd P (convex_closedBall (0 : Vec3) (ωMax * ζl))).2
      l hdl hlN (fun j hj ↦ ?_) t htl
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hinc
    · have hj' := Finset.mem_Icc.mp hj
      have hsum := vcp_eq_sum_BMat τ d N P hd (by omega : 3 ≤ N)
        ⟨j, Nat.lt_of_le_of_lt (hj'.2.trans hlN) (by omega)⟩
      rw [Metric.mem_closedBall, dist_zero_right, hsum]
      exact hjerk l hl_mem j hj
  set accel := bsplineDerivCurve τ d N P 2 t
  set jerk := bsplineDerivCurve τ d N P 3 t
  have hz_ge : ζl ≤ accel 2 + g := by
    have : ζl - g ≤ inner ℝ zW accel := h2_loc
    rw [inner_vec3] at this
    simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul] at this
    linarith
  have hz_pos : 0 < accel 2 + g := lt_of_lt_of_le hζl_pos hz_ge
  have hT_ge : ζl ≤ flatThrust g accel := by
    rw [flatThrust_def]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (accel 0), sq_nonneg (accel 1)]
  have hT_pos : 0 < flatThrust g accel := lt_of_lt_of_le hζl_pos hT_ge
  have hzB_norm : ‖flatBodyZ g accel‖ = 1 := flatBodyZ_norm hT_pos.ne'
  have hproj_sq : ‖jerk - inner ℝ (flatBodyZ g accel) jerk • flatBodyZ g accel‖ ^ 2 ≤
      ‖jerk‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hzB_norm, one_pow,
      mul_one, inner_smul_right, real_inner_comm (flatBodyZ g accel) jerk]
    nlinarith [sq_nonneg (inner ℝ (flatBodyZ g accel) jerk)]
  have hproj_le : ‖jerk - inner ℝ (flatBodyZ g accel) jerk • flatBodyZ g accel‖ ≤ ‖jerk‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hproj_sq
  have hh_norm : ‖flatHOmega g accel jerk‖ ≤ ωMax := by
    rw [flatHOmega_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc
      (flatThrust g accel)⁻¹ * ‖jerk - inner ℝ (flatBodyZ g accel) jerk • flatBodyZ g accel‖
          ≤ (flatThrust g accel)⁻¹ * ‖jerk‖ := by gcongr
      _ ≤ ζl⁻¹ * (ωMax * ζl) := by gcongr
      _ = ωMax := by field_simp [hζl_pos.ne']
  have hp_le : |flatP g accel jerk 0| ≤ ωMax := by
    rw [flatP_def, abs_neg]
    calc
      |inner ℝ (flatBodyY g accel 0) (flatHOmega g accel jerk)|
          ≤ ‖flatBodyY g accel 0‖ * ‖flatHOmega g accel jerk‖ := abs_real_inner_le_norm _ _
      _ = ‖flatHOmega g accel jerk‖ := by rw [flatBodyY_norm_of_z_pos hz_pos 0, one_mul]
      _ ≤ ωMax := hh_norm
  have hq_le : |flatQ g accel jerk 0| ≤ ωMax := by
    rw [flatQ_def]
    calc
      |inner ℝ (flatBodyX g accel 0) (flatHOmega g accel jerk)|
          ≤ ‖flatBodyX g accel 0‖ * ‖flatHOmega g accel jerk‖ := abs_real_inner_le_norm _ _
      _ = ‖flatHOmega g accel jerk‖ := by rw [flatBodyX_norm_of_z_pos hz_pos 0, one_mul]
      _ ≤ ωMax := hh_norm
  simp only [angVelSet, Set.mem_ofPred_eq, bsplineStateInput, flatMap_def, mkQuadInput_one,
    mkQuadInput_two]
  exact ⟨hp_le, hq_le⟩

/-! ### 3. Minimum-Snap Objective, `FLAT-SOCP`, and `Theorem 1` -/

/-- Continuous-time minimum-snap objective `J_s(P) = ∫_{τ_0}^{τ_v} ‖r^{(4)}(t)‖₂² dt`. -/
noncomputable def flatSnapObj (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → Vec3) : ℝ :=
  ∫ t in τ 0..τ (N + d + 1), ‖bsplineDerivCurve τ d N P 4 t‖ ^ 2

/-- Modified `FLAT-SOCP` objective `J(P, ζ) = J_s(P) - ∑_{k=1}^{N-d+1} ζ_k`
(`\eqref{obj_dang_bounds}`). -/
noncomputable def flatSocpObj (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → Vec3)
    (ζ : Fin (N - d + 1) → ℝ) : ℝ :=
  flatSnapObj τ d N P - ∑ k : Fin (N - d + 1), ζ k

/-- Feasibility predicate for `\eqref{FLAT-SOCP}` collecting `\eqref{cp_pos}`, `\eqref{cp_vel}`,
`\eqref{cp_ang}`, `\eqref{cp_thrust}`, `\eqref{cp_omega}`, `\eqref{cp_wp}`, and
`\eqref{extremes}`. -/
def FlatSocpFeasible (g : ℝ) (τ : ℕ → ℝ) (d N : ℕ) (Kp : Set Vec3)
    (vMax ε TMin TMax ωMax dWp : ℝ) (nWp : ℕ) (tWp : Fin nWp → ℝ) (pWp : Fin nWp → Vec3)
    (n0 nf : ℕ) (p0 : Fin (n0 + 1) → Vec3) (pf : Fin (nf + 1) → Vec3)
    (P : ℕ → Vec3) (ζ : Fin (N - d + 1) → ℝ) : Prop :=
  (∀ j ≤ N, P j ∈ Kp) ∧
  (∀ j (hj : j ∈ Finset.Icc 1 N),
    ‖∑ i : Fin (N + 1), BMat τ d N 1 i
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1‖ ≤ vMax) ∧
  (∀ j (hj : j ∈ Finset.Icc 2 N),
    ‖coneMatrixAMul ε (∑ i : Fin (N + 1), BMat τ d N 2 i
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)‖ ≤
      g + inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)) ∧
  (∀ j (hj : j ∈ Finset.Icc 2 N),
    ‖(∑ i : Fin (N + 1), BMat τ d N 2 i
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1) + g • zW‖ ≤ TMax) ∧
  (∀ j (hj : j ∈ Finset.Icc 2 N),
    TMin - g ≤ inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • P i.1)) ∧
  (∀ k, 0 < ζ k) ∧
  (∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 2) l),
    ζ ⟨l - d, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩ - g ≤
      inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
          (by omega)⟩ • P i.1)) ∧
  (∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 3) l),
    ‖∑ i : Fin (N + 1), BMat τ d N 3 i
      ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
        (by omega)⟩ • P i.1‖ ≤
      ωMax * ζ ⟨l - d,
        Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩) ∧
  (∀ i : Fin nWp, ‖bsplineCurve τ d N P (tWp i) - pWp i‖ ≤ dWp) ∧
  (∀ r : Fin (n0 + 1),
    ∑ j : Fin (N + r.1 + 1), BSpline.basis τ (d - r.1) j.1 (τ 0) •
      (∑ i : Fin (N + 1), BMat τ d N r.1 i j • P i.1) = p0 r) ∧
  (∀ r : Fin (nf + 1),
    ∑ j : Fin (N + r.1 + 1), BSpline.clampedBasis τ (d - r.1) N j.1 (τ (N + d + 1)) •
      (∑ i : Fin (N + 1), BMat τ d N r.1 i j • P i.1) = pf r)

/-- **Theorem 1**: Every feasible solution `(P, ζ)` of `FLAT-SOCP` (on a clamped
uniform knot sequence of degree `d ≥ 4` with convex `Kp`) defines a `C^{d-1}` trajectory `r(t)`
whose `0..3` derivatives (`iteratedDerivWithin`) coincide with `bsplineDerivCurve` and whose
flatness-recovered `(x(t), u(t))` satisfies `\eqref{state_input_const}` (`safeStateSet` and
`safeInputSet`) as well as all waypoint constraints for all `t ∈ [τ_0, τ_v)`. -/
theorem thm1 {g vMax ε TMin TMax ωMax dWp : ℝ}
    (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsClampedUniform τ d N) (hd : 4 ≤ d)
    {Kp : Set Vec3} (hKp : Convex ℝ Kp)
    {nWp : ℕ} {tWp : Fin nWp → ℝ} {pWp : Fin nWp → Vec3}
    {n0 nf : ℕ} {p0 : Fin (n0 + 1) → Vec3} {pf : Fin (nf + 1) → Vec3}
    {P : ℕ → Vec3} {ζ : Fin (N - d + 1) → ℝ}
    (hfeas : FlatSocpFeasible g τ d N Kp vMax ε TMin TMax ωMax dWp nWp tWp pWp n0 nf p0 pf P ζ) :
    ContDiffOn ℝ (d - 1) (bsplineCurve τ d N P) (Set.Ico (τ 0) (τ (N + d + 1))) ∧
    (∀ r ≤ d - 1, ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      iteratedDerivWithin r (bsplineCurve τ d N P) (Set.Ico (τ 0) (τ (N + d + 1))) t =
        bsplineDerivCurve τ d N P r t) ∧
    (∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      (bsplineStateInput g τ d N P t).1 ∈ safeStateSet Kp vMax ε ∧
      (bsplineStateInput g τ d N P t).2 ∈ safeInputSet TMin TMax ωMax) ∧
    (∀ i : Fin nWp, ‖bsplineCurve τ d N P (tWp i) - pWp i‖ ≤ dWp) := by
  rcases hfeas with ⟨hpos, hvel, hang, hTmax, hTmin, hζpos, hωT, hωJ, hwp, -, -⟩
  obtain ⟨hsmooth, hderiv⟩ := contDiffOn_and_iteratedDerivWithin_bsplineCurve hτ P
  refine ⟨hsmooth, hderiv, fun t ht ↦ ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, hwp⟩
  · exact posSet_of_cp hτ.1 hKp hpos t ht
  · exact velSet_of_cp hτ.1 (by omega) hvel t ht
  · exact angSet_of_cp hε0 hεpi hτ.1 (by omega) hang t ht
  · exact thrustSet_of_cp hτ.1 (by omega) hTmax hTmin t ht
  · exact angVelSet_of_cp hτ.1 (by omega) ζ hζpos hωT hωJ t ht

/-- **Boundary condition satisfaction (`\eqref{extremes}`)**: for any feasible solution `(P, ζ)`
of `FLAT-SOCP` on a clamped uniform knot sequence, the trajectory derivatives `r ≤ d` match
`p0 r` at `τ 0` and converge to `pf r` as `t → τ_v⁻`. -/
theorem thm1_extremes {g vMax ε TMin TMax ωMax dWp : ℝ}
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsClampedUniform τ d N)
    {Kp : Set Vec3} {nWp : ℕ} {tWp : Fin nWp → ℝ} {pWp : Fin nWp → Vec3}
    {n0 nf : ℕ} {p0 : Fin (n0 + 1) → Vec3} {pf : Fin (nf + 1) → Vec3}
    {P : ℕ → Vec3} {ζ : Fin (N - d + 1) → ℝ}
    (hfeas : FlatSocpFeasible g τ d N Kp vMax ε TMin TMax ωMax dWp nWp tWp pWp n0 nf p0 pf P ζ) :
    (∀ r : Fin (n0 + 1), r.1 ≤ d → bsplineDerivCurve τ d N P r.1 (τ 0) = p0 r) ∧
    (∀ r : Fin (nf + 1), r.1 ≤ d →
      Filter.Tendsto (bsplineDerivCurve τ d N P r.1)
        (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds (pf r))) := by
  rcases hfeas with ⟨-, -, -, -, -, -, -, -, -, hp0, hpf⟩
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [bsplineDerivCurve_left_endpoint hτ hr P, ← left_endpoint_BMat_sum_eq_vcp hτ hr P]
    exact hp0 r
  · rw [← hpf r, clamped_right_endpoint_eq_vcp hτ hr P]
    exact tendsto_bsplineDerivCurve_right_endpoint hτ hr P

/-! ### 4. Polytopic QP Inner Approximation and Obstacle Avoidance (Proposition 2) -/

/-- Polytopic inner approximation for QP relaxation (Section IV.B): if a convex polyhedron
`{p ∈ ℝ³ | ∀ k, inner ℝ (A k) p ≤ b k}` is contained in `S`, then constraining all `r`-th order
VCPs (`r ≤ j ≤ N`) inside that polyhedron guarantees `bsplineDerivCurve τ d N P r t ∈ S` on
`[τ_0, τ_v)`. -/
theorem polytopic_inner_approx_inclusion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r ≤ d) (P : ℕ → E)
    {m : ℕ} (A : Fin m → E) (b : Fin m → ℝ) {S : Set E}
    (hsub : {p : E | ∀ k, inner ℝ (A k) p ≤ b k} ⊆ S)
    (hP : ∀ j ∈ Finset.Icc r N, ∀ k, inner ℝ (A k) (vcp τ d N P r j) ≤ b k) :
    ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), bsplineDerivCurve τ d N P r t ∈ S := by
  let poly : Set E := {p : E | ∀ k, inner ℝ (A k) p ≤ b k}
  have hconv : Convex ℝ poly := fun x hx y hy u v hu hv hab k ↦ by
    simp only [poly, Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' := mul_le_mul_of_nonneg_left (hx k) hu
    have hy' := mul_le_mul_of_nonneg_left (hy k) hv
    linarith [show u * b k + v * b k = b k by linear_combination b k * hab]
  intro t ht
  exact hsub ((inclusion_prop hτ hr P hconv).1 hP t ht)

/-- Under `1 ≤ d`, the segment-wise control-point containment of Proposition 2 automatically
implies consecutive sets overlap (`S_i ∩ S_{i+1} ≠ ∅`, witnessed by `P (i + 1)`). -/
theorem convex_sets_overlap_of_cp {d n_s : ℕ} (hd : 1 ≤ d) (S : Fin n_s → Set Vec3)
    (P : ℕ → Vec3) (hP : ∀ l : Fin n_s, ∀ j ∈ Finset.Icc l.1 (l.1 + d), P j ∈ S l) :
    ∀ (i : ℕ) (hi : i + 1 < n_s), (S ⟨i, by omega⟩ ∩ S ⟨i + 1, hi⟩).Nonempty := by
  intro i hi
  exact ⟨P (i + 1),
    hP ⟨i, by omega⟩ (i + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ i, Nat.add_le_add_left hd i⟩),
    hP ⟨i + 1, hi⟩ (i + 1) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right (i + 1) d⟩)⟩

/-- **Proposition 2**: Given `n_s` convex sets
`S_1, ..., S_{n_s} ⊆ F` with `N = n_s + d - 1` and a clamped uniform knot sequence of degree `d`,
if `P_{j-1} ∈ S_l` (`j = l..l+d`, or `P_m ∈ S_l` for `m ∈ [l, l + d]` in 0-based `l : Fin n_s`),
then `1 ≤ n_s` and overlap `S_i ∩ S_{i+1} ≠ ∅` follow automatically, `r(t) ∈ F`, and `r` is
`C^{d-1}` on `[τ_0, τ_v)`. -/
theorem convex_sets_prop {τ : ℕ → ℝ} {d n_s : ℕ}
    (hτ : IsClampedUniform τ d (n_s + d - 1)) {F : Set Vec3} (S : Fin n_s → Set Vec3)
    (hconv : ∀ l, Convex ℝ (S l)) (hsub : ∀ l, S l ⊆ F)
    (P : ℕ → Vec3)
    (hP : ∀ l : Fin n_s, ∀ j ∈ Finset.Icc l.1 (l.1 + d), P j ∈ S l) :
    (∀ t ∈ Set.Ico (τ 0) (τ ((n_s + d - 1) + d + 1)), bsplineCurve τ d (n_s + d - 1) P t ∈ F) ∧
      ContDiffOn ℝ (d - 1) (bsplineCurve τ d (n_s + d - 1) P)
        (Set.Ico (τ 0) (τ ((n_s + d - 1) + d + 1))) := by
  set N := n_s + d - 1
  have ⟨⟨hd, hdN, hk_mono, hlo, hhi⟩, _, _⟩ := hτ
  refine ⟨fun t ht ↦ ?_, (contDiffOn_and_iteratedDerivWithin_bsplineCurve hτ P).1⟩
  have ht_ext : t ∈ Set.Ico (extKnot τ (d : ℤ)) (extKnot τ ((N + 1 : ℕ) : ℤ)) := by
    simpa [extKnot_apply, hlo d le_rfl, hhi (N + 1) le_rfl (by omega)] using ht
  obtain ⟨k, hk_Icc, htk⟩ := BSpline.exists_mem_Ico_knot_span (monotone_extKnot hk_mono) ht_ext
  rw [Finset.mem_Icc] at hk_Icc
  let i := (k - 1).toNat
  have hdi : d ≤ i := by omega
  have hiN : i ≤ N := by omega
  have hk_pos : 1 ≤ k.toNat := by omega
  have hti : t ∈ Set.Ico (τ i) (τ (i + 1)) := by
    simpa [i, extKnot_apply, show (k - 1).toNat = k.toNat - 1 by omega,
      Nat.sub_add_cancel hk_pos] using htk
  let l : Fin n_s := ⟨i - d, by omega⟩
  have hl_eq : l.1 + d = i := by simp [l]; omega
  have hPl : ∀ j ∈ Finset.Icc (i - d) i, P j ∈ S l := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact hP l j (Finset.mem_Icc.mpr ⟨by simp [l]; omega, by rw [hl_eq]; exact hj.2⟩)
  exact hsub l ((inclusion_prop_zero hτ.1 P (hconv l)).2 i hdi hiN hPl t hti)

end Papers.arxiv_2111_00951
