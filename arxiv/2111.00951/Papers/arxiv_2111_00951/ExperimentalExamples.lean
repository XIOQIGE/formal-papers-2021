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
public import Papers.arxiv_2111_00951.BSplineVCP
public import Papers.arxiv_2111_00951.BSplineCalculusBridge
public import Papers.arxiv_2111_00951.TrajectoryPlanning

import Mathlib.Tactic.FinCases

/-!
# Examples 2 and 3 Verification (`Section VI` and `Appendix B`)

This module formalizes Examples 2 and 3 in Section VI and Appendix B of Freire and Xu
(`arXiv:2111.00951v1`) on genuine paper carriers (see `ExperimentalExample1` for Example 1):

1. **Example 2**:
   `example2_slowzone_local`: `N = 45, d = 5, τ_v = 9`, local interval inclusion
   `[3, 6) ⊆ [τ_{18}, τ_{33})` (`τ_{18} = 117/41 ∈ (2.85, 3)`, `τ_{33} = 252/41 ∈ (6, 6.15)`),
   convexity of the hoop ellipsoid `S_v`, and a non-constant B-spline witness verifying `[3, 6)`
   position/speed safety via `Proposition 1`.
2. **Example 3 (`\label{example:forest}` and `Appendix B`)**:
   `example3_forest_corridor`: exact start/goal zones `C₁..C₄`, cuboid obstacles `O₁, O₂`
   (`O₂ = ∅`), flight box `B`, convex corridor sets `S₁..S₆ ⊆ B \ (O₁ ∪ O₂)`, overlap witnesses,
   and an explicit non-constant `d = 4` B-spline trajectory from `C₂` to `C₁` inside
   `B \ (O₁ ∪ O₂)` via `Proposition 2` (`convex_sets_prop`).
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-- Diagonal scaling map `(x, y, z) ↦ (a x, b y, c z)` as a continuous linear map on `Vec3`. -/
noncomputable def diag3CLM (a b c : ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ vec3 (a * p 0) (b * p 1) (c * p 2)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k x ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp] theorem diag3CLM_apply (a b c : ℝ) (p : Vec3) :
    diag3CLM a b c p = vec3 (a * p 0) (b * p 1) (c * p 2) := rfl

/-- Exact Appendix B axis-aligned polytope `{r ∈ ℝ³ | [I₃, -I₃]^T r ≤ b}`. -/
def appPoly (b : Fin 6 → ℝ) : Set Vec3 :=
  {r | (r 0 ≤ b 0 ∧ r 1 ≤ b 1 ∧ r 2 ≤ b 2) ∧ (-r 0 ≤ b 3 ∧ -r 1 ≤ b 4 ∧ -r 2 ≤ b 5)}

theorem convex_appPoly (b : Fin 6 → ℝ) : Convex ℝ (appPoly b) := by
  intro x hx y hy u v hu hv huv
  simp only [appPoly, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hle : ∀ {p q rhs : ℝ}, p ≤ rhs → q ≤ rhs → u * p + v * q ≤ rhs := by
    intro p q rhs hp hq
    have hb : u * rhs + v * rhs = rhs := by linear_combination rhs * huv
    nlinarith [mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_left hq hv]
  have hneg : ∀ {p q rhs : ℝ}, -p ≤ rhs → -q ≤ rhs → -(u * p + v * q) ≤ rhs := by
    intro p q rhs hp hq
    have h1 := hle hp hq
    linarith
  exact ⟨⟨hle hx.1.1 hy.1.1, hle hx.1.2.1 hy.1.2.1, hle hx.1.2.2 hy.1.2.2⟩,
    ⟨hneg hx.2.1 hy.2.1, hneg hx.2.2.1 hy.2.2.1, hneg hx.2.2.2 hy.2.2.2⟩⟩

/-- Box membership helper for axis-aligned Appendix B polytopes. -/
def appBox (xLo xHi yLo yHi zLo zHi : ℝ) : Set Vec3 :=
  {r | xLo ≤ r 0 ∧ r 0 ≤ xHi ∧ yLo ≤ r 1 ∧ r 1 ≤ yHi ∧ zLo ≤ r 2 ∧ r 2 ≤ zHi}

private lemma mem_appBox_iff (xLo xHi yLo yHi zLo zHi : ℝ) (r : Vec3) :
    r ∈ appBox xLo xHi yLo yHi zLo zHi ↔
      xLo ≤ r 0 ∧ r 0 ≤ xHi ∧ yLo ≤ r 1 ∧ r 1 ≤ yHi ∧ zLo ≤ r 2 ∧ r 2 ≤ zHi := Iff.rfl

private lemma appPoly_eq_appBox (b0 b1 b2 b3 b4 b5 : ℝ) :
    appPoly ![b0, b1, b2, b3, b4, b5] = appBox (-b3) b0 (-b4) b1 (-b5) b2 := by
  ext r
  rw [appPoly, appBox]
  change ((r 0 ≤ b0 ∧ r 1 ≤ b1 ∧ r 2 ≤ b2) ∧ (-r 0 ≤ b3 ∧ -r 1 ≤ b4 ∧ -r 2 ≤ b5)) ↔
    (-b3 ≤ r 0 ∧ r 0 ≤ b0 ∧ -b4 ≤ r 1 ∧ r 1 ≤ b1 ∧ -b5 ≤ r 2 ∧ r 2 ≤ b2)
  constructor
  · intro ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩
    exact ⟨by linarith, h0, by linarith, h1, by linarith, h2⟩
  · intro ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
    exact ⟨⟨hx1, hy1, hz1⟩, ⟨by linarith, by linarith, by linarith⟩⟩

private lemma vcp_zero_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} {P : ℕ → E} {j : ℕ} (h : j ≤ N) :
    vcp τ d N P 0 j = P j := by
  rw [vcp_zero]
  split_ifs
  rfl

private lemma vcp_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} {P : ℕ → E} {r j : ℕ} (h1 : r + 1 ≤ j) (h2 : j ≤ N) :
    vcp τ d N P (r + 1) j =
      (((d - r : ℕ) : ℝ) / (τ (j + d - r) - τ j)) •
        (vcp τ d N P r j - vcp τ d N P r (j - 1)) := by
  rw [vcp_succ]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2⟩ h

private lemma example2_local_inclusion_helper
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsClampedUniform τ d N) (hd : 1 ≤ d)
    (P : ℕ → Vec3) {Sv : Set Vec3} (hSv : Convex ℝ Sv)
    (hP : ∀ j ∈ Finset.Icc 13 32, P j ∈ Sv)
    (hv : ∀ j ∈ Finset.Icc 14 32, vcp τ d N P 1 j ∈ Metric.closedBall (0 : Vec3) 0.5)
    (hsub : Set.Ico (3 : ℝ) 6 ⊆ Set.Ico (τ 18) (τ 33))
    (hd18 : d ≤ 18) (h32N : 32 ≤ N) (hsub_d : 18 - d = 13) :
    ∀ t ∈ Set.Ico (3 : ℝ) 6,
      bsplineCurve τ d N P t ∈ Sv ∧ ‖bsplineDerivCurve τ d N P 1 t‖ ≤ 0.5 := by
  intro t ht
  have ht_span : t ∈ Set.Ico (extKnot τ (d : ℤ)) (extKnot τ ((N + 1 : ℕ) : ℤ)) := by
    have ht' := hsub ht
    have h18_ge : τ d ≤ τ 18 := hτ.1.2.2.1 hd18
    have h33_le : τ 33 ≤ τ (N + 1) := hτ.1.2.2.1 (by omega)
    simpa [extKnot_apply] using ⟨h18_ge.trans ht'.1, ht'.2.trans_le h33_le⟩
  obtain ⟨k, hk_Icc, htk⟩ := BSpline.exists_mem_Ico_knot_span (monotone_extKnot hτ.1.2.2.1) ht_span
  rw [Finset.mem_Icc] at hk_Icc
  let i := (k - 1).toNat
  have hk_pos : 1 ≤ k.toNat := by omega
  have hti : t ∈ Set.Ico (τ i) (τ (i + 1)) := by
    simpa [i, extKnot_apply, show (k - 1).toNat = k.toNat - 1 by omega,
      Nat.sub_add_cancel hk_pos] using htk
  have hi_ge : 18 ≤ i := by
    by_contra hlt
    have hle : τ (i + 1) ≤ τ 18 := hτ.1.2.2.1 (by omega : i + 1 ≤ 18)
    linarith [(hsub ht).1, hti.2]
  have hi_le : i ≤ 32 := by
    by_contra hgt
    have hle : τ 33 ≤ τ i := hτ.1.2.2.1 (by omega : 33 ≤ i)
    linarith [(hsub ht).2, hti.1]
  refine ⟨?_, ?_⟩
  · exact (inclusion_prop_zero hτ.1 P hSv).2 i (by omega) (by omega)
      (fun j hj ↦ hP j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        (Finset.mem_Icc.mp hj).2.trans hi_le⟩)) t hti
  · have hinc := (inclusion_prop hτ.1 hd P (convex_closedBall (0 : Vec3) 0.5)).2 i
      (by omega) (by omega) (fun j hj ↦
        hv j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          (Finset.mem_Icc.mp hj).2.trans hi_le⟩)) t hti
    rw [Metric.mem_closedBall, dist_zero_right] at hinc
    exact hinc

/-! ### 1. Example 2 (`example:slowzone`): Constrained-Velocity Ellipsoid & Non-Constant Curve -/

/-- Control points for the non-constant Example 2 slow-zone witness (`N = 45, d = 5, τ_v = 9`). -/
noncomputable def ex2P (j : ℕ) : Vec3 :=
  if 13 ≤ j ∧ j ≤ 32 then vec3 (((j : ℝ) - 22) * 0.02) 0.75 1.1 else vec3 0 0.75 1.1

/-- **Example 2**: For `N = 45, d = 5, τ₀ = 0, τ_v = 9`, the clamped
uniform knot sequence satisfies `[3, 6) ⊆ [τ_{18}, τ_{33})` (`τ_{18} = 117/41 ∈ (2.85, 3)` and
`τ_{33} = 252/41 ∈ (6, 6.15)`), the hoop ellipsoid `S_v` is convex, and a non-constant B-spline
whose control points `j ∈ 13..32` lie in `S_v` and 1st-order VCPs `j ∈ 14..32` have norm `≤ 0.5`
satisfies `r(t) ∈ S_v` and `‖r'(t)‖ ≤ 0.5` for all `t ∈ [3, 6)`. -/
theorem example2_slowzone_local :
    let d : ℕ := 5
    let N : ℕ := 45
    let τ : ℕ → ℝ := BSpline.clampedUniformKnot N d 0 9
    let As : Vec3 →L[ℝ] Vec3 := diag3CLM 1.33 13.3 13.3
    let bs : Vec3 := vec3 0 (-10) (-14.7)
    let Sv : Set Vec3 := socSet As bs 0 1
    IsClampedUniform τ d N ∧
      Convex ℝ Sv ∧
      (2.85 < τ 18 ∧ τ 18 < 3 ∧ 6 < τ 33 ∧ τ 33 < 6.15) ∧
      Set.Ico (3 : ℝ) 6 ⊆ Set.Ico (τ 18) (τ 33) ∧
      vcp τ d N ex2P 1 20 ≠ 0 ∧
      (∀ t ∈ Set.Ico (3 : ℝ) 6,
        bsplineCurve τ d N ex2P t ∈ Sv ∧ ‖bsplineDerivCurve τ d N ex2P 1 t‖ ≤ 0.5) := by
  intro d N τ As bs Sv
  have hτ := isClampedUniform_clampedUniformKnot (by decide : 0 < d) (by decide : d ≤ N)
    (by norm_num : (0 : ℝ) < 9)
  have hτ18 : τ 18 = 117 / 41 := by
    dsimp [τ, d, N]; rw [BSpline.clampedUniformKnot_def]
    split_ifs <;> first | omega | norm_num
  have hτ33 : τ 33 = 252 / 41 := by
    dsimp [τ, d, N]; rw [BSpline.clampedUniformKnot_def]
    split_ifs <;> first | omega | norm_num
  have hsub : Set.Ico (3 : ℝ) 6 ⊆ Set.Ico (τ 18) (τ 33) := fun t ht ↦
    ⟨by linarith [ht.1, hτ18], by linarith [ht.2, hτ33]⟩
  have hvcp_eq : ∀ j ∈ Finset.Icc 14 32, vcp τ d N ex2P 1 j = vec3 (41 / 450) 0 0 := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    have hτj : τ j = ((j - 5 : ℕ) : ℝ) / 41 * 9 := by
      dsimp [τ, d, N]; rw [BSpline.clampedUniformKnot_def]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
    have hτj5 : τ (j + 5) = (j : ℝ) / 41 * 9 := by
      dsimp [τ, d, N]; rw [BSpline.clampedUniformKnot_def]
      split_ifs with h1 h2
      · omega
      · omega
      · rw [show j + 5 - 5 = j by omega]; simp
    have hdiff : τ (j + 5) - τ j = 45 / 41 := by
      rw [hτj5, hτj]
      have hcast : (j : ℝ) - ((j - 5 : ℕ) : ℝ) = 5 := by
        have : j = (j - 5) + 5 := by omega
        conv_lhs => lhs; rw [this]
        push_cast; ring
      linear_combination (9 / 41 : ℝ) * hcast
    have hPdiff : ex2P j - ex2P (j - 1) = vec3 0.02 0 0 := by
      have hc1 : 13 ≤ j ∧ j ≤ 32 := ⟨by omega, hj'.2⟩
      have hc2 : 13 ≤ j - 1 ∧ j - 1 ≤ 32 := ⟨by omega, by omega⟩
      simp only [ex2P, hc1, hc2, and_self, ↓reduceIte]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, vec3_apply_zero]
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          have : 1 ≤ j := by omega
          simp [Nat.cast_sub this]
        rw [hj1]; ring
      · simp [vec3_def]
      · simp [vec3_def]
    dsimp only [d, N]
    rw [vcp_succ_eq (by omega) (by omega), vcp_zero_eq (by omega), vcp_zero_eq (by omega)]
    simp only [Nat.sub_zero]
    rw [hdiff, hPdiff]
    ext i; (fin_cases i <;> simp [vec3_def]); norm_num
  have hv20_ne : vcp τ d N ex2P 1 20 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    rw [hvcp_eq 20 (by decide)] at h0
    simp at h0
  have hP_mem : ∀ j ∈ Finset.Icc 13 32, ex2P j ∈ Sv := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    rw [mem_socSet_iff]
    simp only [As, diag3CLM_apply, ex2P, hj', and_self, ↓reduceIte, zero_apply, zero_add, bs]
    have h0_abs : |(1.33 : ℝ) * (((j : ℝ) - 22) * 0.02)| ≤ 0.266 := by
      have hj_lo : (13 : ℝ) ≤ j := Nat.cast_le.mpr hj'.1
      have hj_hi : (j : ℝ) ≤ 32 := Nat.cast_le.mpr hj'.2
      rw [abs_le]; constructor <;> linarith
    have h0_sq : (1.33 * (((j : ℝ) - 22) * 0.02) + 0) ^ 2 ≤ 0.266 ^ 2 := by
      rw [add_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h0_abs 2
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Fin.sum_univ_three, PiLp.add_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have hv_mem : ∀ j ∈ Finset.Icc 14 32, vcp τ d N ex2P 1 j ∈ Metric.closedBall (0 : Vec3) 0.5 :=
    fun j hj ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hvcp_eq j hj, PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
        Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨hτ, convex_socSet As bs 0 1, ⟨by linarith, by linarith, by linarith, by linarith⟩,
    hsub, hv20_ne,
    example2_local_inclusion_helper (τ := τ) (d := d) (N := N) (Sv := Sv) hτ (by decide) ex2P
      (convex_socSet As bs 0 1) hP_mem hv_mem hsub (by decide) (by decide) (by decide)⟩

/-! ### 2. Example 3 (`example:forest`, `Appendix B`): Cluttered Environment & Safe Corridor -/

/-- Exact Appendix B flight volume box `B`. -/
def ex3FlightBox : Set Vec3 := appPoly ![1, 0.6, 1.5, 1, 1, 0]

/-- Exact Appendix B obstacle `O₁`. -/
def ex3Obstacle1 : Set Vec3 := appPoly ![0.5, 0.6, 0.7, 0.1, -0.15, 0]

/-- Exact Appendix B obstacle `O₂` (infeasible `y`-bounds, hence `O₂ = ∅`). -/
def ex3Obstacle2 : Set Vec3 := appPoly ![0.1, -0.225, 1.1, 0.1, 0.15, 0]

/-- Exact Appendix B obstacle-free flight space `F = B \ (O₁ ∪ O₂)`. -/
def ex3SafeSpace : Set Vec3 := ex3FlightBox \ (ex3Obstacle1 ∪ ex3Obstacle2)

/-- Exact Appendix B start/end zones `C₁..C₄` (`0`-indexed `Fin 4`). -/
def ex3Zone : Fin 4 → Set Vec3
  | 0 => appPoly ![1, 0.3, 1.5, -0.6, 0.1, 0]
  | 1 => appPoly ![-0.6, 0.6, 1.5, 1, -0.35, 0]
  | 2 => appPoly ![-0.6, -0.4, 1.5, 1, 1, 0]
  | 3 => appPoly ![1, -0.4, 1.5, -0.6, 1, 0]

/-- Exact Appendix B convex corridor sets `S₁..S₆` (`0`-indexed `Fin 6`). -/
noncomputable def ex3CorridorSet : Fin 6 → Set Vec3
  | 0 => appPoly ![-0.55, 0.4, 0.5, 0.9, 0.6, -0.2]
  | 1 => appPoly ![-0.55, 0.4, 1.3, 0.9, 0.6, -0.85]
  | 2 => appPoly ![0.8, -0.45, 1.3, 0.8, 0.65, -1.2]
  | 3 => appPoly ![0.8, -0.45, 0.47, 0.8, 0.65, -0.37]
  | 4 => appPoly ![0.9, 0, 1.3, -0.7, 0.5, -1.15]
  | 5 => socSet (diag3CLM 1.33 13.3 13.3) (vec3 (-0.067) 0 (-14.67)) 0 1

/-- Corridor sequence `[S₂, S₃, S₃, S₃, S₃, S₅]` (`0`-indexed `[1, 2, 2, 2, 2, 4]`) routing from
`C₂` (`ex3Zone 1`) to `C₁` (`ex3Zone 0`). -/
noncomputable def ex3CorridorSeq : Fin 6 → Set Vec3 :=
  ![ex3CorridorSet 1, ex3CorridorSet 2, ex3CorridorSet 2,
    ex3CorridorSet 2, ex3CorridorSet 2, ex3CorridorSet 4]

/-- Concrete control points for the Example 3 trajectory (`N = 9, d = 4`). -/
noncomputable def ex3P : ℕ → Vec3
  | 0 => vec3 (-0.7) 0.38 1.0
  | 1 => vec3 (-0.7) (-0.5) 1.25
  | 2 => vec3 (-0.65) (-0.5) 1.25
  | 3 => vec3 (-0.6) (-0.5) 1.25
  | 4 => vec3 (-0.58) (-0.5) 1.25
  | 5 => vec3 0.72 (-0.48) 1.25
  | 6 => vec3 0.74 (-0.48) 1.25
  | 7 => vec3 0.76 (-0.48) 1.25
  | 8 => vec3 0.78 (-0.48) 1.25
  | 9 => vec3 0.8 (-0.05) 1.2
  | _ => 0

private lemma ex3Obstacle2_eq_empty : ex3Obstacle2 = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hr
  rw [ex3Obstacle2, appPoly_eq_appBox, mem_appBox_iff] at hr
  linarith

private lemma mem_ex3SafeSpace_of_box {xLo xHi yLo yHi zLo zHi : ℝ}
    (hx0 : -1 ≤ xLo) (hx1 : xHi ≤ 1) (hy0 : -1 ≤ yLo) (hy1 : yHi ≤ 0.6)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ 1.5)
    (hdisj : xHi < -0.1 ∨ 0.5 < xLo ∨ yHi < 0.15 ∨ 0.6 < yLo ∨ zHi < 0 ∨ 0.7 < zLo)
    {r : Vec3} (hr : r ∈ appBox xLo xHi yLo yHi zLo zHi) :
    r ∈ ex3SafeSpace := by
  rw [mem_appBox_iff] at hr
  refine ⟨?_, ?_⟩
  · rw [ex3FlightBox, appPoly_eq_appBox, mem_appBox_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [ex3Obstacle2_eq_empty, Set.union_empty, ex3Obstacle1, appPoly_eq_appBox, mem_appBox_iff]
    intro ho
    rcases hdisj with h | h | h | h | h | h <;> linarith

private lemma ex3CorridorSet5_box {r : Vec3} (hr : r ∈ ex3CorridorSet 5) :
    |1.33 * r 0 - 0.067| ≤ 1 ∧ |13.3 * r 1| ≤ 1 ∧ |13.3 * r 2 - 14.67| ≤ 1 := by
  simp only [ex3CorridorSet, mem_socSet_iff, diag3CLM_apply, zero_apply, zero_add] at hr
  have hr' : ‖vec3 (1.33 * r 0 - 0.067) (13.3 * r 1) (13.3 * r 2 - 14.67)‖ ≤ 1 := by
    convert hr using 2
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [PiLp.norm_eq_of_L2] at hr'
  have hsq := Real.sqrt_le_one.mp hr'
  simp only [Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    Real.norm_eq_abs, sq_abs] at hsq
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; nlinarith)

private lemma mem_ex3CorridorSet5_of_sq {x y z : ℝ}
    (hsq : (1.33 * x - 0.067) ^ 2 + (13.3 * y) ^ 2 + (13.3 * z - 14.67) ^ 2 ≤ 1) :
    vec3 x y z ∈ ex3CorridorSet 5 := by
  simp only [ex3CorridorSet, mem_socSet_iff, diag3CLM_apply, zero_apply, zero_add]
  have hnorm : ‖vec3 (1.33 * x - 0.067) (13.3 * y) (13.3 * z - 14.67)‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_one.mpr ?_
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
  convert hnorm using 2
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma ex3P_mem_corridorSeq (l : Fin 6) (j : ℕ) (hj1 : l.1 ≤ j) (hj2 : j ≤ l.1 + 4) :
    ex3P j ∈ ex3CorridorSeq l := by
  fin_cases l <;> dsimp [ex3CorridorSeq, ex3CorridorSet] at hj1 hj2 ⊢
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num
  · rw [appPoly_eq_appBox, mem_appBox_iff]
    rcases (by omega : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ex3P] <;> norm_num

/-- **Example 3 (`\label{example:forest}` and `Appendix B`)**: Exact Appendix B start/end zones
`C₁..C₄`, cuboid obstacles `O₁, O₂` (`O₂ = ∅`), flight box `B`, convex corridor sets `S₁..S₆`,
verification that `C₁..C₄, S₁..S₆ ⊆ B \ (O₁ ∪ O₂)`, consecutive overlap witnesses, and a concrete
non-constant `d = 4` B-spline trajectory from `C₂` to `C₁` inside `B \ (O₁ ∪ O₂)` via
`Proposition 2` (`convex_sets_prop`). -/
theorem example3_forest_corridor :
    let τ : ℕ → ℝ := BSpline.clampedUniformKnot 9 4 0 10
    ex3Obstacle2 = ∅ ∧
      (∀ i : Fin 4, ex3Zone i ⊆ ex3SafeSpace) ∧
      (∀ l : Fin 6, Convex ℝ (ex3CorridorSet l) ∧ ex3CorridorSet l ⊆ ex3SafeSpace) ∧
      (ex3CorridorSet 1 ∩ ex3CorridorSet 2).Nonempty ∧
      (ex3CorridorSet 2 ∩ ex3CorridorSet 4).Nonempty ∧
      (ex3CorridorSet 1 ∩ ex3CorridorSet 5).Nonempty ∧
      (ex3CorridorSet 5 ∩ ex3Zone 0).Nonempty ∧
      (ex3CorridorSet 0 ∩ ex3CorridorSet 3).Nonempty ∧
      (ex3CorridorSet 1 ∩ ex3Zone 1).Nonempty ∧
      (ex3CorridorSet 4 ∩ ex3Zone 0).Nonempty ∧
      (bsplineCurve τ 4 9 ex3P 0 ∈ ex3Zone 1) ∧
      (ex3P 9 ∈ ex3Zone 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 10, bsplineCurve τ 4 9 ex3P t ∈ ex3SafeSpace) ∧
      ContDiffOn ℝ 3 (bsplineCurve τ 4 9 ex3P) (Set.Ico (0 : ℝ) 10) := by
  intro τ
  have hC_sub : ∀ i : Fin 4, ex3Zone i ⊆ ex3SafeSpace := fun i r hr ↦ by
    fin_cases i <;> dsimp [ex3Zone] at hr <;> rw [appPoly_eq_appBox] at hr
    · exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) hr
    · exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by norm_num)) hr
    · exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by norm_num)) hr
    · exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) hr
  have hS_conv : ∀ l : Fin 6, Convex ℝ (ex3CorridorSet l) := fun l ↦ by
    fin_cases l <;> first | exact convex_appPoly _ | exact convex_socSet _ _ 0 1
  have hS_sub : ∀ l : Fin 6, ex3CorridorSet l ⊆ ex3SafeSpace := fun l r hr ↦ by
    fin_cases l
    · dsimp [ex3CorridorSet] at hr; rw [appPoly_eq_appBox] at hr
      exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by norm_num)) hr
    · dsimp [ex3CorridorSet] at hr; rw [appPoly_eq_appBox] at hr
      exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by norm_num)) hr
    · dsimp [ex3CorridorSet] at hr; rw [appPoly_eq_appBox] at hr
      exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num)))) hr
    · dsimp [ex3CorridorSet] at hr; rw [appPoly_eq_appBox] at hr
      exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num)))) hr
    · dsimp [ex3CorridorSet] at hr; rw [appPoly_eq_appBox] at hr
      exact mem_ex3SafeSpace_of_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) hr
    · obtain ⟨hbx, hby, hbz⟩ := ex3CorridorSet5_box hr
      rw [abs_le] at hbx hby hbz
      refine mem_ex3SafeSpace_of_box (xLo := -0.8) (xHi := 0.85) (yLo := -0.1) (yHi := 0.1)
        (zLo := 1.0) (zHi := 1.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num)))) ?_
      rw [mem_appBox_iff]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hτ := isClampedUniform_clampedUniformKnot (by decide : 0 < 4) (by decide : 4 ≤ 9)
    (by norm_num : (0 : ℝ) < 10)
  have hτ0 : τ 0 = 0 := BSpline.clampedUniformKnot_of_le 9 4 0 10 (by decide)
  have hτv : τ (9 + 4 + 1) = 10 :=
    BSpline.clampedUniformKnot_of_ge (by decide : 4 ≤ 9) 0 10 (by decide)
  have hcorr_conv : ∀ l : Fin 6, Convex ℝ (ex3CorridorSeq l) := fun l ↦ by
    fin_cases l <;> dsimp [ex3CorridorSeq] <;> exact hS_conv _
  have hcorr_sub : ∀ l : Fin 6, ex3CorridorSeq l ⊆ ex3SafeSpace := fun l ↦ by
    fin_cases l <;> dsimp [ex3CorridorSeq] <;> exact hS_sub _
  have hP_corr : ∀ l : Fin 6, ∀ j ∈ Finset.Icc l.1 (l.1 + 4), ex3P j ∈ ex3CorridorSeq l :=
    fun l j hj ↦ ex3P_mem_corridorSeq l j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hτ' : IsClampedUniform τ 4 (6 + 4 - 1) := hτ
  obtain ⟨hF_all, hsmooth⟩ := convex_sets_prop hτ' ex3CorridorSeq hcorr_conv hcorr_sub ex3P hP_corr
  have hstart : bsplineCurve τ 4 9 ex3P 0 ∈ ex3Zone 1 := by
    rw [← hτ0, bsplineCurve_left_endpoint hτ ex3P]
    simp only [ex3Zone, appPoly_eq_appBox, mem_appBox_iff, ex3P]; norm_num
  have hend : ex3P 9 ∈ ex3Zone 0 := by
    simp only [ex3Zone, appPoly_eq_appBox, mem_appBox_iff, ex3P]; norm_num
  refine ⟨ex3Obstacle2_eq_empty, hC_sub, fun l ↦ ⟨hS_conv l, hS_sub l⟩,
    ⟨vec3 (-0.6) (-0.5) 1.25,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    ⟨vec3 0.75 (-0.45) 1.25,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    ⟨vec3 (-0.6) 0 1.1,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      mem_ex3CorridorSet5_of_sq (by norm_num)⟩,
    ⟨vec3 0.65 0 1.1,
      mem_ex3CorridorSet5_of_sq (by norm_num),
      by simp only [ex3Zone, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    ⟨vec3 (-0.6) (-0.5) 0.42,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    ⟨vec3 (-0.7) 0.38 1.0,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      by simp only [ex3Zone, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    ⟨vec3 0.8 (-0.05) 1.2,
      by simp only [ex3CorridorSet, appPoly_eq_appBox, mem_appBox_iff]; norm_num,
      by simp only [ex3Zone, appPoly_eq_appBox, mem_appBox_iff]; norm_num⟩,
    hstart, hend,
    fun t ht ↦ hF_all t (by rw [show 6 + 4 - 1 + 4 + 1 = 9 + 4 + 1 by rfl, hτ0, hτv]; exact ht),
    by
      rw [show 6 + 4 - 1 + 4 + 1 = 9 + 4 + 1 by rfl, hτ0, hτv] at hsmooth
      exact hsmooth⟩

end Papers.arxiv_2111_00951
