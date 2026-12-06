module

public import Papers.arxiv_2111_05821.QuadcopterDynamics
public import Papers.arxiv_2111_05821.WaypointPlanning

import Papers.arxiv_2111_05821.QuadcopterFlatness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Closed-Loop Rotor-Speed Safety and Flatness Realization

Formalization of the hover-margin and closed-loop coupled rotor-speed safety condition
(Eq. `safety omega`, `mainECC.tex:191–198, 400`) for quintic waypoint tracking in Hamid Emadi,
Harshvardhan Uppaluru, Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum
Deformation Coordination of a Multi-Quadcopter System Using Cooperative Localization*
(`arXiv:2111.05821v1`, 2021-11-10):

1. **Duhamel cutoff trajectories**: `duhamelCutoffSol`, solving linear forced error ODEs with
   cutoff forcing on `[0, T]`.
2. **Hover-margin rotor safety**: `exists_rotorSpeedSafety_near_hover`, showing that thrust/torque
   inputs near `(m * g, 0, 0, 0)` yield strictly positive rotor speeds bounded by `ωMax`.
3. **Coupled closed-loop rotor-speed safety (`IsQuinticRotorSafeAt`)**: `IsQuadcopterRealization`,
   `IsQuinticRotorSafeAt`, `exists_safeTime_rotorSafety` (existence of `T₁ > 0` via differential
   flatness inversion of the Duhamel closed-loop trajectory), and `exists_unsafeTime_rotorSafety`
   (small-`T` rotor saturation violation whenever any leader has distinct endpoints).

## Main declarations

- `Papers.arxiv_2111_05821.duhamelCutoffSol`
- `Papers.arxiv_2111_05821.exists_rotorSpeedSafety_near_hover`
- `Papers.arxiv_2111_05821.IsQuadcopterRealization`
- `Papers.arxiv_2111_05821.IsQuinticRotorSafeAt`
- `Papers.arxiv_2111_05821.exists_safeTime_rotorSafety`
- `Papers.arxiv_2111_05821.exists_unsafeTime_rotorSafety`
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped Matrix

namespace Papers.arxiv_2111_05821

section RotorSafety

/-- Duhamel cutoff trajectory solving `x'(t) = A (x t) + Set.indicator (Icc 0 T) g₀ t` from
zero initial state `x 0 = 0`, for any continuous forcing `g₀ : ℝ → E` and `T > 0`. -/
theorem duhamelCutoffSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {g₀ : ℝ → E} (hg₀ : Continuous g₀)
    {T : ℝ} (hT : 0 < T) :
    let g := Set.indicator (Icc 0 T) g₀
    let y₀ : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (g₀ s)
    let x : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (if t ≤ T then y₀ t else y₀ T)
    x 0 = 0 ∧ ODE.IsLinearCaratheodorySolFrom A g 0 x := by
  intro g y₀ x
  have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
  have hintg_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp (hexp_cont.prodMk hg₀)
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (NormedSpace.exp ((-t) • A) (g₀ t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hintg_cont.intervalIntegrable 0 t)
      (hintg_cont.stronglyMeasurableAtFilter volume (nhds t)) hintg_cont.continuousAt
  have hy₀_cont : Continuous y₀ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy₀_deriv t).continuousAt
  let x₀ : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (y₀ t)
  have hx₀_deriv : ∀ t : ℝ, HasDerivAt x₀ (A (x₀ t) + g₀ t) t := fun t ↦ by
    have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (A * NormedSpace.exp (t • A)) t :=
      hasDerivAt_exp_smul_const' A t
    refine (HasDerivAt.clm_apply hAexp (hy₀_deriv t)).congr_deriv ?_
    change A (x₀ t) + NormedSpace.exp (t • A) (NormedSpace.exp ((-t) • A) (g₀ t)) =
      A (x₀ t) + g₀ t
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  have hy_cont : Continuous (fun t : ℝ ↦ if t ≤ T then y₀ t else y₀ T) :=
    continuous_if_le continuous_id continuous_const hy₀_cont.continuousOn continuousOn_const
      fun t ht ↦ by rw [ht]
  have hx_cont : Continuous x :=
    isBoundedBilinearMap_apply.continuous.comp
      ((differentiable_exp_smul_const ℝ A).continuous.prodMk hy_cont)
  have hx0 : x 0 = 0 := by simp [x, y₀, hT.le]
  have hg_int : ∀ S > (0 : ℝ), IntervalIntegrable g volume 0 S := fun S hS ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr
      ((hg₀.integrableOn_Icc).indicator measurableSet_Icc)
  have hx_leT : ∀ t ∈ Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, (A (x s) + g s) := by
    intro t ht
    have hrhs0 : IntervalIntegrable (fun s ↦ A (x₀ s) + g₀ s) volume 0 t :=
      ((A.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
        (hx₀_deriv s).continuousAt)).add hg₀).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₀_deriv s) hrhs0
    have hcon : EqOn (fun s ↦ A (x₀ s) + g₀ s) (fun s ↦ A (x s) + g s) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ≤ T := hs.2.trans ht.2
      simp [x, x₀, g, hs.1, hsT]
    have hx0_zero : x₀ 0 = 0 := by simp [x₀, y₀]
    rw [intervalIntegral.integral_congr hcon] at hftc
    have hxt : x t = x₀ t := by simp [x, x₀, ht.2]
    rw [hxt, hx0, zero_add, hftc, hx0_zero, sub_zero]
  refine ⟨hx0, ODE.isLinearCaratheodorySolFrom_iff.mpr
    ⟨hx_cont.continuousOn, fun S hS ↦ ⟨hg_int S hS, fun t ht ↦ ?_⟩⟩⟩
  by_cases htT : t ≤ T
  · exact hx_leT t ⟨ht.1, htT⟩
  · have hTlt : T < t := not_le.mp htT
    let x₁ : ℝ → E := fun s ↦ NormedSpace.exp (s • A) (y₀ T)
    have hx₁_deriv : ∀ s : ℝ, HasDerivAt x₁ (A (x₁ s)) s := fun s ↦ by
      have hAexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (A * NormedSpace.exp (s • A)) s :=
        hasDerivAt_exp_smul_const' A s
      simpa [x₁] using HasDerivAt.clm_apply hAexp (hasDerivAt_const s (y₀ T))
    have hx₁_int : IntervalIntegrable (fun s ↦ A (x₁ s)) volume T t :=
      (A.continuous.comp ((differentiable_exp_smul_const ℝ A).continuous.clm_apply
        continuous_const)).intervalIntegrable T t
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx₁_deriv s) hx₁_int
    have hcon1 : ∀ᵐ s, s ∈ uIoc T t → A (x₁ s) = A (x s) + g s := by
      filter_upwards with s hs
      rw [uIoc_of_le hTlt.le] at hs
      have hnot : ¬ s ≤ T := not_le.mpr hs.1
      simp [x, x₁, g, hnot]
    rw [intervalIntegral.integral_congr_ae hcon1] at hftc1
    have h_rhs : IntervalIntegrable (fun s ↦ A (x s) + g s) volume 0 t :=
      ((A.continuous.comp hx_cont).intervalIntegrable 0 t).add
        ((hg_int S hS).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)))
    have hsplit : (∫ s in (0 : ℝ)..t, (A (x s) + g s)) =
        (∫ s in (0 : ℝ)..T, (A (x s) + g s)) + ∫ s in T..t, (A (x s) + g s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_rhs.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT.le hTlt.le)))
        (h_rhs.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT.le hTlt.le) right_mem_uIcc))).symm
    have hxT := hx_leT T ⟨hT.le, le_rfl⟩
    rw [hx0, zero_add] at hxT
    have hxT_eq : x₁ T = x T := by simp [x, x₁]
    have hxt_eq : x₁ t = x t := by simp [x, x₁, htT]
    rw [hx0, zero_add, hsplit, ← hxT, add_comm (x T), ← hxT_eq, ← hxt_eq, hftc1, sub_add_cancel]

/-- **Hover-margin rotor-speed safety (`safety omega`)**: under `p.IsPhysical` and
`hoverRotorSpeed p < ωMax`, there exists `ε > 0` such that any thrust/torque input within `ε`
of the hover equilibrium `(p.m * p.g, 0, 0, 0)` yields four strictly positive rotor angular speeds
at most `ωMax`. -/
theorem exists_rotorSpeedSafety_near_hover {p : RigidQuadcopter} (hp : p.IsPhysical)
    {ωMax : ℝ} (hω : hoverRotorSpeed p < ωMax) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p_t τφ τθ τψ : ℝ),
      |p_t - p.m * p.g| < ε → |τφ| < ε → |τθ| < ε → |τψ| < ε →
      let ωSq := rotorMixingMatrixInv p.b p.l p.k *ᵥ ![p_t, τφ, τθ, τψ]
      (∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ ωMax) ∧
        rotorMixingMatrix p.b p.l p.k *ᵥ (fun j ↦ Real.sqrt (ωSq j) ^ 2) =
          ![p_t, τφ, τθ, τψ] := by
  let M_inv := rotorMixingMatrixInv p.b p.l p.k
  let M := rotorMixingMatrix p.b p.l p.k
  have hM_inv : M * M_inv = 1 := rotorMixingMatrix_mul_inv hp.b_ne_zero hp.l_ne_zero hp.k_ne_zero
  have hinv_M : M_inv * M = 1 := rotorMixingMatrix_inv_mul hp.b_ne_zero hp.l_ne_zero hp.k_ne_zero
  have hhover_sq : M_inv *ᵥ ![p.m * p.g, 0, 0, 0] = fun _ ↦ hoverRotorSpeedSq p := by
    calc M_inv *ᵥ ![p.m * p.g, 0, 0, 0]
        = M_inv *ᵥ (M *ᵥ (fun _ ↦ hoverRotorSpeed p ^ 2)) := by
          rw [rotorMixingMatrix_hover hp]
      _ = (M_inv * M) *ᵥ (fun _ ↦ hoverRotorSpeed p ^ 2) := Matrix.mulVec_mulVec _ _ _
      _ = fun _ ↦ hoverRotorSpeed p ^ 2 := by rw [hinv_M, Matrix.one_mulVec]
      _ = fun _ ↦ hoverRotorSpeedSq p := by simp [hoverRotorSpeed_sq hp]
  have hpos_hov := hoverRotorSpeed_pos hp
  have hlt_sq : hoverRotorSpeedSq p < ωMax ^ 2 := by
    rw [← hoverRotorSpeed_sq hp]
    exact sq_lt_sq' (by linarith [hpos_hov.2]) hω
  let margin : ℝ := min (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)
  have hmargin : 0 < margin := lt_min hpos_hov.1 (sub_pos.mpr hlt_sq)
  let C_inv : ℝ := (∑ j : Fin 4, ∑ r : Fin 4, |M_inv j r|) + 1
  have hCinv : 0 < C_inv := by positivity
  let ε : ℝ := margin / (2 * C_inv)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun p_t τφ τθ τψ hp_t hφ hθ hψ ↦ ?_⟩
  dsimp only
  let ωSq := M_inv *ᵥ ![p_t, τφ, τθ, τψ]
  let δu : Fin 4 → ℝ := ![p_t - p.m * p.g, τφ, τθ, τψ]
  have hδu : ∀ r : Fin 4, |δu r| < ε := fun r ↦ by
    fin_cases r <;> simpa [δu] using ‹_›
  have hsplit : ![p_t, τφ, τθ, τψ] = ![p.m * p.g, 0, 0, 0] + δu := by
    ext r; fin_cases r <;> simp [δu]
  have hbound : ∀ j : Fin 4, |ωSq j - hoverRotorSpeedSq p| ≤ margin / 2 := fun j ↦ by
    have hdiff : ωSq j - hoverRotorSpeedSq p = (M_inv *ᵥ δu) j := by
      dsimp [ωSq]; rw [hsplit, Matrix.mulVec_add, Pi.add_apply, hhover_sq]; ring
    rw [hdiff, Matrix.mulVec, dotProduct]
    calc |∑ r : Fin 4, M_inv j r * δu r|
        ≤ ∑ r : Fin 4, |M_inv j r * δu r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin 4, |M_inv j r| * |δu r| := by simp only [abs_mul]
      _ ≤ ∑ r : Fin 4, |M_inv j r| * ε :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hδu r).le (abs_nonneg _)
      _ = (∑ r : Fin 4, |M_inv j r|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ C_inv * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          have hj : ∑ r : Fin 4, |M_inv j r| ≤ ∑ i : Fin 4, ∑ r : Fin 4, |M_inv i r| :=
            Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ r : Fin 4, |M_inv i r|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          linarith
      _ = margin / 2 := by dsimp [ε]; field_simp [hCinv.ne']
  have hj_bounds : ∀ j : Fin 4, 0 < ωSq j ∧ 0 < Real.sqrt (ωSq j) ∧ Real.sqrt (ωSq j) ≤ ωMax :=
    fun j ↦ by
    have hb := abs_le.mp (hbound j)
    have hlo : 0 < ωSq j := by
      linarith [min_le_left (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)]
    have hhi : ωSq j ≤ ωMax ^ 2 := by
      linarith [min_le_right (hoverRotorSpeedSq p) (ωMax ^ 2 - hoverRotorSpeedSq p)]
    refine ⟨hlo, Real.sqrt_pos.mpr hlo, ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hpos_hov.2], hhi⟩
  refine ⟨hj_bounds, ?_⟩
  have hsq : (fun j : Fin 4 ↦ Real.sqrt (ωSq j) ^ 2) = ωSq := funext fun j ↦
    Real.sq_sqrt (hj_bounds j).1.le
  rw [hsq]
  dsimp [ωSq]
  rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]

/-- Single-segment desired 3D trajectory clamped at `Γ₀` for `t ≤ 0` and `Γ₁` for `t ≥ T_j`,
with followers positioned by `followerDesiredPos` from weights `W₀`. -/
noncomputable def clampedQuinticDesiredPos {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
  let rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j t ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j))
  Sum.elim rLd (followerDesiredPos (fun i j ↦ W₀ i j) rLd)

/-- Unfolding identity for `clampedQuinticDesiredPos`. -/
theorem clampedQuinticDesiredPos_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j =
      let rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun j t ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j))
      Sum.elim rLd (followerDesiredPos (fun i j ↦ W₀ i j) rLd) := by
  unfold clampedQuinticDesiredPos; rfl

@[simp, grind =]
theorem clampedQuinticDesiredPos_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (j : Fin 3) (t : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inl j) t =
      quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min t T_j)) := by
  unfold clampedQuinticDesiredPos; rfl

@[simp, grind =]
theorem clampedQuinticDesiredPos_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (i : Fin m) (t : ℝ) :
    clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j (Sum.inr i) t =
      followerDesiredPos (fun a b ↦ W₀ a b)
        (fun j s ↦ quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j (max 0 (min s T_j))) i t := by
  unfold clampedQuinticDesiredPos; rfl

/-- Closed-loop 14D quadcopter dynamics & rotor-mixing realization of an agent position trajectory
`r : AgentIdx m → ℝ → ℝ³` over `[0, T_j]` and `(T_j, ∞)`:
1. For `t ≥ 0`, positions of `x i t` match `r i t`.
2. `(x i, u i)` satisfies the 14D extended dynamics (`extQuadDrift`, `extQuadControlCol`) within
   `Icc 0 T_j` and classically on `(T_j, ∞)` (matching the piecewise-smooth desired jerk switch).
3. Rotor speeds `ω i · t` realize the thrust and body torques
   `(x i t 12, u i t 1, u i t 2, u i t 3)` via `rotorMixingMatrix`. -/
def IsQuadcopterRealization {m : ℕ} (p : RigidQuadcopter) (T_j : ℝ)
    (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : AgentIdx m → ℝ → Fin 14 → ℝ) (u : AgentIdx m → ℝ → Fin 4 → ℝ)
    (ω : AgentIdx m → Fin 4 → ℝ → ℝ) : Prop :=
  ∀ i : AgentIdx m,
    (∀ t ≥ 0, ∀ q : Fin 3, x i t ⟨q.1, by omega⟩ = r i t q) ∧
    (∀ t ∈ Icc 0 T_j, HasDerivWithinAt (x i)
      (extQuadDrift p (x i t) + ∑ k : Fin 4, u i t k • extQuadControlCol p k (x i t))
      (Icc 0 T_j) t) ∧
    (∀ t > T_j, HasDerivAt (x i)
      (extQuadDrift p (x i t) + ∑ k : Fin 4, u i t k • extQuadControlCol p k (x i t)) t) ∧
    (∀ t ≥ 0, rotorMixingMatrix p.b p.l p.k *ᵥ (fun j ↦ ω i j t ^ 2) =
      ![x i t 12, u i t 1, u i t 2, u i t 3])

/-- Coupled closed-loop rotor-speed safety specification (Eq. `safety omega`) at duration `T_j`:
`0 < T_j` and every closed-loop tracking trajectory `(r, E_jet)` driven by
`clampedQuinticDesiredPos` admits a 14D extended quadcopter realization `(x, u, ω)` satisfying
`SatisfiesRotorSpeedSafety ω ωMax 0`. -/
def IsQuinticRotorSafeAt {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (p : RigidQuadcopter) (ωMax T_j : ℝ) : Prop :=
  0 < T_j ∧
    ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
      (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
      (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
        r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
      E_jet 0 = 0 →
      ODE.IsLinearCaratheodorySolFrom
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
        (Set.indicator (Icc 0 T_j) fun s ↦
          -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
        0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
      ∃ (x : AgentIdx m → ℝ → Fin 14 → ℝ) (u : AgentIdx m → ℝ → Fin 4 → ℝ)
        (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
        IsQuadcopterRealization p T_j r x u ω ∧ SatisfiesRotorSpeedSafety ω ωMax 0

/-- Unfolding identity for `IsQuinticRotorSafeAt`. -/
theorem isQuinticRotorSafeAt_def {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p : RigidQuadcopter) (ωMax T_j : ℝ) :
    IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax T_j =
      (0 < T_j ∧
        ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
          (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
          (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
            r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
          E_jet 0 = 0 →
          ODE.IsLinearCaratheodorySolFrom
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
            (Set.indicator (Icc 0 T_j) fun s ↦
              -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
            0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
          ∃ (x : AgentIdx m → ℝ → Fin 14 → ℝ) (u : AgentIdx m → ℝ → Fin 4 → ℝ)
            (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
            IsQuadcopterRealization p T_j r x u ω ∧ SatisfiesRotorSpeedSafety ω ωMax 0) := by
  unfold IsQuinticRotorSafeAt; rfl

@[simp, grind =]
theorem isQuinticRotorSafeAt_iff {m : ℕ} {K₁ K₂ K₃ K₄ : ℝ}
    {W₀ : Matrix (Fin m) (Fin 3) ℝ} {Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {p : RigidQuadcopter} {ωMax T_j : ℝ} :
    IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax T_j ↔
      0 < T_j ∧
        ∀ (r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
          (E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ),
          (∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
            r a t c - clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j a t c = E_jet t (0, (c, a))) →
          E_jet 0 = 0 →
          ODE.IsLinearCaratheodorySolFrom
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀))
            (Set.indicator (Icc 0 T_j) fun s ↦
              -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))))
            0 (fun s ↦ WithLp.toLp 2 (E_jet s)) →
          ∃ (x : AgentIdx m → ℝ → Fin 14 → ℝ) (u : AgentIdx m → ℝ → Fin 4 → ℝ)
            (ω : AgentIdx m → Fin 4 → ℝ → ℝ),
            IsQuadcopterRealization p T_j r x u ω ∧ SatisfiesRotorSpeedSafety ω ωMax 0 := by
  unfold IsQuinticRotorSafeAt; rfl

private lemma abs_quinticBlendAccel_le {T_j t : ℝ} (hT : 0 < T_j) (ht : t ∈ Icc 0 T_j) :
    |quinticBlendAccel T_j t| ≤ 60 / T_j ^ 2 := by
  rw [quinticBlendAccel_def]
  have h1 : |t| ≤ T_j := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have h2 : |t - T_j| ≤ T_j := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 : |2 * t - T_j| ≤ T_j := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : 0 < (60 : ℝ) / T_j ^ 5 := div_pos (by norm_num) (pow_pos hT 5)
  calc |(60 / T_j ^ 5) * t * (t - T_j) * (2 * t - T_j)|
      = (60 / T_j ^ 5) * |t| * |t - T_j| * |2 * t - T_j| := by
        simp only [abs_mul, abs_of_pos hpos]
    _ ≤ (60 / T_j ^ 5) * T_j * T_j * T_j := by gcongr
    _ = 60 / T_j ^ 2 := by field_simp [hT.ne']

private lemma hasDerivAt_euc_coord {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin n) : HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp t
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap.hasFDerivAt.comp t
      hf.hasFDerivAt)).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_jet_coord {m : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))}
    {f' : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 4 × (Fin 3 × AgentIdx m)) :
    HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t :=
  ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 × (Fin 3 × AgentIdx m) ↦ ℝ) i).hasFDerivAt.comp t
    ((WithLp.linearEquiv 2 ℝ
        (Fin 4 × (Fin 3 × AgentIdx m) → ℝ)).toContinuousLinearMap.hasFDerivAt.comp t
      hf.hasFDerivAt)).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_pi_of {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  refine (hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt).congr_fderiv ?_
  ext1; simp

private lemma duhamelCutoff_branches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {g₀ : ℝ → E} (hg₀ : Continuous g₀)
    {T : ℝ} (hT : 0 < T) :
    let y₀ : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) (g₀ s)
    let x₁ : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (y₀ t)
    let x₂ : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (y₀ T)
    let x : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (if t ≤ T then y₀ t else y₀ T)
    (∀ t, HasDerivAt x₁ (A (x₁ t) + g₀ t) t) ∧
    (∀ t, HasDerivAt x₂ (A (x₂ t)) t) ∧
    (∀ t ≤ T, x t = x₁ t) ∧
    (∀ t, T ≤ t → x t = x₂ t) ∧
    x 0 = 0 ∧ ODE.IsLinearCaratheodorySolFrom A (Set.indicator (Icc 0 T) g₀) 0 x := by
  intro y₀ x₁ x₂ x
  have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
  have hintg : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp (hexp.prodMk hg₀)
  have hy₀_deriv : ∀ t : ℝ, HasDerivAt y₀ (NormedSpace.exp ((-t) • A) (g₀ t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hintg.intervalIntegrable 0 t)
      (hintg.stronglyMeasurableAtFilter volume (nhds t)) hintg.continuousAt
  have hx₁ : ∀ t, HasDerivAt x₁ (A (x₁ t) + g₀ t) t := fun t ↦ by
    have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
    refine (HasDerivAt.clm_apply hAexp (hy₀_deriv t)).congr_deriv ?_
    change A (x₁ t) + NormedSpace.exp (t • A) (NormedSpace.exp ((-t) • A) (g₀ t)) =
      A (x₁ t) + g₀ t
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  have hx₂ : ∀ t, HasDerivAt x₂ (A (x₂ t)) t := fun t ↦ by
    have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
    simpa [x₂] using HasDerivAt.clm_apply hAexp (hasDerivAt_const t (y₀ T))
  have hd := duhamelCutoffSol A hg₀ hT
  refine ⟨hx₁, hx₂, fun t ht ↦ by simp [x, x₁, ht], fun t ht ↦ ?_, hd.1, hd.2⟩
  by_cases htT : t ≤ T
  · have : t = T := le_antisymm htT ht; simp [x, x₂, this]
  · simp [x, x₂, htT]

private noncomputable def seg1Deriv {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) (T_j : ℝ) (k : Fin 5)
    (a : AgentIdx m) (t : ℝ) : Fin 3 → ℝ :=
  let ld : Fin 3 → Fin 3 → ℝ := fun j c ↦ match k with
    | 0 => quinticSegmentTraj (Γ₀ j) (Γ₁ j) T_j t c
    | 1 => quinticSegmentVel (Γ₀ j) (Γ₁ j) T_j t c
    | 2 => quinticSegmentAccel (Γ₀ j) (Γ₁ j) T_j t c
    | 3 => quinticSegmentJerk (Γ₀ j) (Γ₁ j) T_j t c
    | 4 => quinticSegmentSnap (Γ₀ j) (Γ₁ j) T_j t c
  match a with
  | Sum.inl j => ld j
  | Sum.inr i => fun c ↦ ∑ j : Fin 3, W₀ i j * ld j c

private lemma hasDerivAt_seg1Deriv {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) {T_j : ℝ} (hT : T_j ≠ 0)
    (k : Fin 4) (a : AgentIdx m) (t : ℝ) :
    HasDerivAt (seg1Deriv W₀ Γ₀ Γ₁ T_j k.castSucc a)
      (seg1Deriv W₀ Γ₀ Γ₁ T_j k.succ a t) t := by
  have hld : ∀ j : Fin 3, HasDerivAt (seg1Deriv W₀ Γ₀ Γ₁ T_j k.castSucc (Sum.inl j))
      (seg1Deriv W₀ Γ₀ Γ₁ T_j k.succ (Sum.inl j) t) t := fun j ↦
    hasDerivAt_pi_of fun c ↦ by
      fin_cases k
      · exact hasDerivAt_euc_coord (hasDerivAt_quinticSegmentTraj (Γ₀ j) (Γ₁ j) hT t) c
      · exact hasDerivAt_euc_coord (hasDerivAt_quinticSegmentVel (Γ₀ j) (Γ₁ j) hT t) c
      · exact hasDerivAt_euc_coord (hasDerivAt_quinticSegmentAccel (Γ₀ j) (Γ₁ j) hT t) c
      · exact hasDerivAt_euc_coord (hasDerivAt_quinticSegmentJerk (Γ₀ j) (Γ₁ j) T_j t) c
  rcases a with j | i
  · exact hld j
  · exact hasDerivAt_pi_of fun c ↦ by
      have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3,
          W₀ i j * seg1Deriv W₀ Γ₀ Γ₁ T_j k.castSucc (Sum.inl j) s c)
          (∑ j : Fin 3, W₀ i j * seg1Deriv W₀ Γ₀ Γ₁ T_j k.succ (Sum.inl j) t c) t :=
        HasDerivAt.fun_sum fun j _ ↦
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).hasFDerivAt.comp t
            (hld j).hasFDerivAt).hasDerivAt.congr_deriv (by simp)).const_mul (W₀ i j)
      exact hsum

private lemma norm_seg1Deriv_le {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)) {T_j t : ℝ} (hT1 : 1 ≤ T_j)
    (ht : t ∈ Icc 0 T_j) (k : Fin 3) (a : AgentIdx m) :
    let dMax := ∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j)
    let wMax := 1 + ∑ i : Fin m, ∑ j : Fin 3, |W₀ i j|
    ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ a t)‖ ≤
      wMax * dMax * (360 / T_j ^ 2) := by
  intro dMax wMax
  have hT : 0 < T_j := lt_of_lt_of_le one_pos hT1
  have hpow3 : T_j ^ 2 ≤ T_j ^ 3 := by
    calc T_j ^ 2 = T_j ^ 2 * 1 := (mul_one _).symm
      _ ≤ T_j ^ 2 * T_j := mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = T_j ^ 3 := by ring
  have hpow4 : T_j ^ 2 ≤ T_j ^ 4 := by
    calc T_j ^ 2 = T_j ^ 2 * 1 := (mul_one _).symm
      _ ≤ T_j ^ 2 * T_j ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT1) (by positivity)
      _ = T_j ^ 4 := by ring
  let blendC : Fin 3 → ℝ :=
    ![quinticBlendAccel T_j t, quinticBlendJerk T_j t, quinticBlendSnap T_j t]
  have hld : ∀ j : Fin 3,
      ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t)‖ ≤
        dMax * (360 / T_j ^ 2) := fun j ↦ by
    have hd_le : dist (Γ₀ j) (Γ₁ j) ≤ dMax :=
      Finset.single_le_sum (fun r _ ↦ dist_nonneg) (Finset.mem_univ j)
    have hcoeff : |blendC k| ≤ 360 / T_j ^ 2 := by
      fin_cases k
      · exact (abs_quinticBlendAccel_le hT ht).trans
          (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · exact (abs_quinticBlendJerk_le hT ht).trans
          ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow3))
      · exact (abs_quinticBlendSnap_le hT ht).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4)
    have hvec : WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t) =
        blendC k • (Γ₁ j - Γ₀ j) := by
      ext c; fin_cases k <;>
        simp [seg1Deriv, blendC, quinticSegmentAccel_def, quinticSegmentJerk_def,
          quinticSegmentSnap_def]
    rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm']
    exact (mul_le_mul hcoeff hd_le dist_nonneg (by positivity)).trans_eq (mul_comm _ _)
  rcases a with j | i
  · calc ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t)‖
        ≤ dMax * (360 / T_j ^ 2) := hld j
      _ = 1 * (dMax * (360 / T_j ^ 2)) := (one_mul _).symm
      _ ≤ wMax * (dMax * (360 / T_j ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ∑ r : Fin m, ∑ j : Fin 3, |W₀ r j| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
      _ = wMax * dMax * (360 / T_j ^ 2) := by ring
  · have hsum_eq : WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inr i) t) =
        ∑ j : Fin 3, W₀ i j •
          WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t) := by
      ext c; simp [seg1Deriv]
    rw [hsum_eq]
    calc ‖∑ j : Fin 3, W₀ i j •
            WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t)‖
        ≤ ∑ j : Fin 3, ‖W₀ i j •
            WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j ⟨k.1 + 2, by omega⟩ (Sum.inl j) t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, |W₀ i j| * (dMax * (360 / T_j ^ 2)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hld j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |W₀ i j|) * (dMax * (360 / T_j ^ 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ wMax * (dMax * (360 / T_j ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 := Finset.single_le_sum (f := fun r : Fin m ↦ ∑ j : Fin 3, |W₀ r j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          linarith
      _ = wMax * dMax * (360 / T_j ^ 2) := by ring

/-- **Closed-loop rotor-speed safety threshold (`safety omega`, `mainECC.tex:191–198, 400`)**:
under minimal Routh–Hurwitz gains, `p.IsPhysical`, and `hoverRotorSpeed p < ωMax`, there exists
`T₁ > 0` such that `IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax T_j` holds for all
`T_j ≥ T₁`. -/
theorem exists_safeTime_rotorSafety {m : ℕ} {K₁ K₂ K₃ K₄ ωMax : ℝ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p : RigidQuadcopter)
    (hRH : 0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃)
    (hp : p.IsPhysical) (hω : hoverRotorSpeed p < ωMax) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T_j ≥ T₁, IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax T_j := by
  obtain ⟨ε, hε, hrot⟩ := exists_rotorSpeedSafety_near_hover hp hω
  obtain ⟨η, hη, _, hflat⟩ := exists_flat_near_hover hp hε
  obtain ⟨C_iss, α, hC, hα, hiss⟩ := exists_iss_bound_collectiveSysA W₀ hRH
  obtain ⟨C_H, hCH, hFH⟩ := exists_bound_errorForcingVec W₀
  let M_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀)
  let dMax : ℝ := ∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j)
  let wMax : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin 3, |W₀ i j|
  let DΓ : ℝ := Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2)
  let K_tot : ℝ := wMax * dMax * 360 +
    (‖M_clm‖ * (C_iss / α) + C_iss / α + 1) * (C_H * 360 * DΓ) + 1
  have hKtot : 0 < K_tot := by positivity
  let T₁ : ℝ := max 1 (K_tot / η + 1)
  have hT₁ : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨T₁, hT₁, fun T_j hTj ↦ ?_⟩
  have hT_ge1 : 1 ≤ T_j := (le_max_left _ _).trans hTj
  have hT_pos : 0 < T_j := lt_of_lt_of_le one_pos hT_ge1
  refine ⟨hT_pos, fun r E_jet hdiff hE0 hsol ↦ ?_⟩
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun s ↦ -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s)))
  have hg₀_cont : Continuous g₀ := (continuous_toLp_errorForcing_quintic W₀ Γ₀ Γ₁ T_j).neg
  obtain ⟨hx1_deriv, hx2_deriv, hduh1, hduh2, hduh0, hduh_sol⟩ :=
    duhamelCutoff_branches M_clm hg₀_cont hT_pos
  let y₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • M_clm) (g₀ s)
  let x₁_duh : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M_clm) (y₀ t)
  let x₂_duh : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M_clm) (y₀ T_j)
  let x_duh : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M_clm) (if t ≤ T_j then y₀ t else y₀ T_j)
  have hx_duh0 : x_duh 0 = 0 := hduh0
  have hE_eq_duh : ∀ t ≥ 0, WithLp.toLp 2 (E_jet t) = x_duh t := fun t ht ↦ by
    have hv1 := hsol.eq_variationOfConstants ht
    have hv2 := hduh_sol.eq_variationOfConstants ht
    have hE0' : WithLp.toLp 2 (E_jet 0) = 0 := by rw [hE0]; rfl
    rw [hE0', map_zero, zero_add] at hv1
    change x_duh t = (NormedSpace.exp ((t - 0) • M_clm)) (x_duh 0) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • M_clm)) (Set.indicator (Icc 0 T_j) g₀ s)
      at hv2
    rw [hx_duh0, map_zero, zero_add] at hv2
    exact hv1.trans hv2.symm
  let M_g : ℝ := C_H * 360 * DΓ / T_j ^ 4
  have hduh_iss : ∀ t ≥ 0, ‖x_duh t‖ ≤ (C_iss / α) * M_g := fun t ht ↦ by
    let g_ind : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
      Set.indicator (Icc 0 T_j) fun s ↦ -(errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))
    have hg_eq : (fun s ↦ WithLp.toLp 2 (g_ind s)) = Set.indicator (Icc 0 T_j) g₀ := by
      ext s i; by_cases hs : s ∈ Icc 0 T_j <;> simp [g_ind, g₀, hs]
    have hsol' : ODE.IsLinearCaratheodorySolFrom M_clm (fun s ↦ WithLp.toLp 2 (g_ind s)) 0
        (fun s ↦ WithLp.toLp 2 fun i ↦ (x_duh s).ofLp i) :=
      hg_eq ▸ hduh_sol
    have hgM : ∀ s ∈ Icc 0 t, ‖WithLp.toLp 2 (g_ind s)‖ ≤ M_g := fun s _ ↦ by
      by_cases hs : s ∈ Icc 0 T_j
      · calc ‖WithLp.toLp 2 (g_ind s)‖
            = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j s))‖ := by
              simp [g_ind, hs, WithLp.toLp_neg, norm_neg]
          _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ T_j s)‖ := hFH _
          _ ≤ C_H * ((360 / T_j ^ 4) * DΓ) :=
              mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hT_pos hs) hCH.le
          _ = M_g := by dsimp [M_g]; ring
      · rw [show g_ind s = 0 from Set.indicator_of_notMem hs _,
          show (WithLp.toLp 2 (0 : Fin 4 × (Fin 3 × AgentIdx m) → ℝ)) = 0 from rfl, norm_zero]
        positivity
    have hi := hiss (fun s i ↦ (x_duh s).ofLp i) g_ind 0 t M_g hsol' ht (by positivity) hgM
    have h0n : ‖WithLp.toLp 2 fun i ↦ (x_duh 0).ofLp i‖ = 0 := by
      rw [show (WithLp.toLp 2 fun i ↦ (x_duh 0).ofLp i) = x_duh 0 from rfl, hx_duh0, norm_zero]
    rw [h0n, mul_zero, zero_add] at hi
    exact hi
  have hcomp_le : ∀ (v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))) (k : Fin 4)
      (a : AgentIdx m), ‖WithLp.toLp 2 (fun c : Fin 3 ↦ v.ofLp (k, (c, a)))‖ ≤ ‖v‖ := by
    intro v k a
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    let f : Fin 3 ↪ Fin 4 × (Fin 3 × AgentIdx m) :=
      ⟨fun c ↦ (k, (c, a)), fun c₁ c₂ h ↦ by cases h; rfl⟩
    calc ∑ c : Fin 3, ‖v.ofLp (k, (c, a))‖ ^ 2
        = ∑ i ∈ Finset.univ.map f, ‖v.ofLp i‖ ^ 2 :=
          (Finset.sum_map Finset.univ f fun i ↦ ‖v.ofLp i‖ ^ 2).symm
      _ ≤ ∑ i : Fin 4 × (Fin 3 × AgentIdx m), ‖v.ofLp i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hrow_M : ∀ (v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)))
      (k : Fin 3) (a : AgentIdx m) (c : Fin 3),
      (M_clm v).ofLp (k.castSucc, (c, a)) = v.ofLp (k.succ, (c, a)) := fun v k a c ↦ by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (collectiveSysA K₁ K₂ K₃ K₄ W₀)
      (WithLp.toLp 2 v.ofLp)).ofLp (k.castSucc, (c, a)) = _
    rw [Matrix.toEuclideanCLM_toLp, collectiveSysA_mulVec]
    fin_cases k <;> rfl
  have hg₀_row : ∀ (t : ℝ) (k : Fin 3) (a : AgentIdx m) (c : Fin 3),
      (g₀ t).ofLp (k.castSucc, (c, a)) = 0 := fun t k a c ↦ by
    fin_cases k <;> simp [g₀, errorForcingVec_apply_zero, errorForcingVec_apply_one,
      errorForcingVec_apply_two]
  have hT_pow2_4 : T_j ^ 2 ≤ T_j ^ 4 := by
    calc T_j ^ 2 = T_j ^ 2 * 1 := (mul_one _).symm
      _ ≤ T_j ^ 2 * T_j ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT_ge1) (by positivity)
      _ = T_j ^ 4 := by ring
  have hT_pow1_2 : T_j ≤ T_j ^ 2 := by
    calc T_j = T_j * 1 := (mul_one _).symm
      _ ≤ T_j * T_j := mul_le_mul_of_nonneg_left hT_ge1 hT_pos.le
      _ = T_j ^ 2 := by ring
  have hKtot_lt : K_tot / T_j ^ 2 < η := by
    have h1 : K_tot / T_j ^ 2 ≤ K_tot / T_j := div_le_div_of_nonneg_left hKtot.le hT_pos hT_pow1_2
    have hbig : K_tot / η < T_j := by
      have : K_tot / η + 1 ≤ T₁ := le_max_right _ _
      linarith
    have h2 : K_tot / T_j < η := by
      rw [div_lt_iff₀ hT_pos]
      have : K_tot < T_j * η := (div_lt_iff₀ hη).mp hbig
      linarith
    exact lt_of_le_of_lt h1 h2
  let seg2Traj : AgentIdx m → Fin 3 → ℝ := fun a c ↦ match a with
    | Sum.inl j => Γ₁ j c
    | Sum.inr i => ∑ j : Fin 3, W₀ i j * Γ₁ j c
  let r₁ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg1Deriv W₀ Γ₀ Γ₁ T_j 0 a t c + (x₁_duh t).ofLp (0, (c, a))
  let v₁ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg1Deriv W₀ Γ₀ Γ₁ T_j 1 a t c + (x₁_duh t).ofLp (1, (c, a))
  let a₁ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg1Deriv W₀ Γ₀ Γ₁ T_j 2 a t c + (x₁_duh t).ofLp (2, (c, a))
  let j₁ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg1Deriv W₀ Γ₀ Γ₁ T_j 3 a t c + (x₁_duh t).ofLp (3, (c, a))
  let s₁ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg1Deriv W₀ Γ₀ Γ₁ T_j 4 a t c + (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a))
  let r₂ : AgentIdx m → ℝ → Fin 3 → ℝ :=
    fun a t c ↦ seg2Traj a c + (x₂_duh t).ofLp (0, (c, a))
  let v₂ : AgentIdx m → ℝ → Fin 3 → ℝ := fun a t c ↦ (x₂_duh t).ofLp (1, (c, a))
  let a₂ : AgentIdx m → ℝ → Fin 3 → ℝ := fun a t c ↦ (x₂_duh t).ofLp (2, (c, a))
  let j₂ : AgentIdx m → ℝ → Fin 3 → ℝ := fun a t c ↦ (x₂_duh t).ofLp (3, (c, a))
  let s₂ : AgentIdx m → ℝ → Fin 3 → ℝ := fun a t c ↦ (M_clm (x₂_duh t)).ofLp (3, (c, a))
  have hr₁_d : ∀ a t, HasDerivAt (r₁ a) (v₁ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have hs := hasDerivAt_coord_pi (hasDerivAt_seg1Deriv W₀ Γ₀ Γ₁ hT_pos.ne' 0 a t) c
      have he := hasDerivAt_jet_coord (hx1_deriv t) (0, (c, a))
      refine (hs.add he).congr_deriv ?_
      have hm := hrow_M (x₁_duh t) 0 a c
      have hg := hg₀_row t 0 a c
      change seg1Deriv W₀ Γ₀ Γ₁ T_j 1 a t c +
          ((M_clm (x₁_duh t)).ofLp ((0 : Fin 3).castSucc, (c, a)) +
            (g₀ t).ofLp ((0 : Fin 3).castSucc, (c, a))) = v₁ a t c
      rw [hm, hg, add_zero]; rfl
  have hv₁_d : ∀ a t, HasDerivAt (v₁ a) (a₁ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have hs := hasDerivAt_coord_pi (hasDerivAt_seg1Deriv W₀ Γ₀ Γ₁ hT_pos.ne' 1 a t) c
      have he := hasDerivAt_jet_coord (hx1_deriv t) (1, (c, a))
      refine (hs.add he).congr_deriv ?_
      have hm := hrow_M (x₁_duh t) 1 a c
      have hg := hg₀_row t 1 a c
      change seg1Deriv W₀ Γ₀ Γ₁ T_j 2 a t c +
          ((M_clm (x₁_duh t)).ofLp ((1 : Fin 3).castSucc, (c, a)) +
            (g₀ t).ofLp ((1 : Fin 3).castSucc, (c, a))) = a₁ a t c
      rw [hm, hg, add_zero]; rfl
  have ha₁_d : ∀ a t, HasDerivAt (a₁ a) (j₁ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have hs := hasDerivAt_coord_pi (hasDerivAt_seg1Deriv W₀ Γ₀ Γ₁ hT_pos.ne' 2 a t) c
      have he := hasDerivAt_jet_coord (hx1_deriv t) (2, (c, a))
      refine (hs.add he).congr_deriv ?_
      have hm := hrow_M (x₁_duh t) 2 a c
      have hg := hg₀_row t 2 a c
      change seg1Deriv W₀ Γ₀ Γ₁ T_j 3 a t c +
          ((M_clm (x₁_duh t)).ofLp ((2 : Fin 3).castSucc, (c, a)) +
            (g₀ t).ofLp ((2 : Fin 3).castSucc, (c, a))) = j₁ a t c
      rw [hm, hg, add_zero]; rfl
  have hj₁_d : ∀ a t, HasDerivAt (j₁ a) (s₁ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have hs := hasDerivAt_coord_pi (hasDerivAt_seg1Deriv W₀ Γ₀ Γ₁ hT_pos.ne' 3 a t) c
      have he := hasDerivAt_jet_coord (hx1_deriv t) (3, (c, a))
      exact hs.add he
  have hr₂_d : ∀ a t, HasDerivAt (r₂ a) (v₂ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have he := hasDerivAt_jet_coord (hx2_deriv t) (0, (c, a))
      refine ((hasDerivAt_const t (seg2Traj a c)).add he).congr_deriv ?_
      have hm := hrow_M (x₂_duh t) 0 a c
      change 0 + (M_clm (x₂_duh t)).ofLp ((0 : Fin 3).castSucc, (c, a)) = v₂ a t c
      rw [zero_add, hm]; rfl
  have hv₂_d : ∀ a t, HasDerivAt (v₂ a) (a₂ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have he := hasDerivAt_jet_coord (hx2_deriv t) (1, (c, a))
      refine he.congr_deriv ?_
      have hm := hrow_M (x₂_duh t) 1 a c
      change (M_clm (x₂_duh t)).ofLp ((1 : Fin 3).castSucc, (c, a)) = a₂ a t c
      rw [hm]; rfl
  have ha₂_d : ∀ a t, HasDerivAt (a₂ a) (j₂ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ by
      have he := hasDerivAt_jet_coord (hx2_deriv t) (2, (c, a))
      refine he.congr_deriv ?_
      have hm := hrow_M (x₂_duh t) 2 a c
      change (M_clm (x₂_duh t)).ofLp ((2 : Fin 3).castSucc, (c, a)) = j₂ a t c
      rw [hm]; rfl
  have hj₂_d : ∀ a t, HasDerivAt (j₂ a) (s₂ a t) t := fun a t ↦
    hasDerivAt_pi_of fun c ↦ hasDerivAt_jet_coord (hx2_deriv t) (3, (c, a))
  have hbound1 : ∀ a, ∀ t ∈ Icc 0 T_j,
      ‖WithLp.toLp 2 (a₁ a t)‖ < η ∧ ‖WithLp.toLp 2 (j₁ a t)‖ < η ∧
        ‖WithLp.toLp 2 (s₁ a t)‖ < η := fun a t ht ↦ by
    have heq : x₁_duh t = x_duh t := (hduh1 t ht.2).symm
    have hiss_t : ‖x₁_duh t‖ ≤ (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 := by
      rw [heq]
      calc ‖x_duh t‖ ≤ (C_iss / α) * M_g := hduh_iss t ht.1
        _ = (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 4 := by dsimp [M_g]; ring
        _ ≤ (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_pow2_4
    have hg0_t : ‖g₀ t‖ ≤ (C_H * 360 * DΓ) / T_j ^ 2 := by
      calc ‖g₀ t‖
          = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ T_j t))‖ := by
            simp [g₀, norm_neg]
        _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ T_j t)‖ := hFH _
        _ ≤ C_H * ((360 / T_j ^ 4) * DΓ) :=
            mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hT_pos ht) hCH.le
        _ = (C_H * 360 * DΓ) / T_j ^ 4 := by ring
        _ ≤ (C_H * 360 * DΓ) / T_j ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_pow2_4
    have ha_b : ‖WithLp.toLp 2 (a₁ a t)‖ < η := by
      have ha_eq : WithLp.toLp 2 (a₁ a t) =
          WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 2 a t) +
            WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (2, (c, a))) := by ext c; rfl
      rw [ha_eq]
      calc ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 2 a t) +
              WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (2, (c, a)))‖
          ≤ ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 2 a t)‖ +
              ‖WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (2, (c, a)))‖ := norm_add_le _ _
        _ ≤ wMax * dMax * (360 / T_j ^ 2) + ‖x₁_duh t‖ :=
            add_le_add (norm_seg1Deriv_le W₀ Γ₀ Γ₁ hT_ge1 ht 0 a) (hcomp_le _ 2 a)
        _ ≤ wMax * dMax * (360 / T_j ^ 2) + (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 :=
            add_le_add le_rfl hiss_t
        _ ≤ K_tot / T_j ^ 2 := by
            have hle : wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ) ≤ K_tot := by
              rw [show K_tot = wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ) +
                  ((‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ) + 1) by dsimp [K_tot]; ring]
              exact le_add_of_nonneg_right (by positivity)
            calc wMax * dMax * (360 / T_j ^ 2) + (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2
                = (wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ)) / T_j ^ 2 := by ring
              _ ≤ K_tot / T_j ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
        _ < η := hKtot_lt
    have hj_b : ‖WithLp.toLp 2 (j₁ a t)‖ < η := by
      have hj_eq : WithLp.toLp 2 (j₁ a t) =
          WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 3 a t) +
            WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (3, (c, a))) := by ext c; rfl
      rw [hj_eq]
      calc ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 3 a t) +
              WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (3, (c, a)))‖
          ≤ ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 3 a t)‖ +
              ‖WithLp.toLp 2 (fun c ↦ (x₁_duh t).ofLp (3, (c, a)))‖ := norm_add_le _ _
        _ ≤ wMax * dMax * (360 / T_j ^ 2) + ‖x₁_duh t‖ :=
            add_le_add (norm_seg1Deriv_le W₀ Γ₀ Γ₁ hT_ge1 ht 1 a) (hcomp_le _ 3 a)
        _ ≤ wMax * dMax * (360 / T_j ^ 2) + (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 :=
            add_le_add le_rfl hiss_t
        _ ≤ K_tot / T_j ^ 2 := by
            have hle : wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ) ≤ K_tot := by
              rw [show K_tot = wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ) +
                  ((‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ) + 1) by dsimp [K_tot]; ring]
              exact le_add_of_nonneg_right (by positivity)
            calc wMax * dMax * (360 / T_j ^ 2) + (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2
                = (wMax * dMax * 360 + (C_iss / α) * (C_H * 360 * DΓ)) / T_j ^ 2 := by ring
              _ ≤ K_tot / T_j ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
        _ < η := hKtot_lt
    have hs_b : ‖WithLp.toLp 2 (s₁ a t)‖ < η := by
      have hs_eq : WithLp.toLp 2 (s₁ a t) =
          WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 4 a t) +
            WithLp.toLp 2 (fun c ↦ (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a))) := by ext c; rfl
      have hm_le : ‖WithLp.toLp 2 (fun c ↦ (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a)))‖ ≤
          ‖M_clm‖ * ‖x₁_duh t‖ + ‖g₀ t‖ := by
        calc ‖WithLp.toLp 2 (fun c ↦ (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a)))‖
            ≤ ‖M_clm (x₁_duh t) + g₀ t‖ := hcomp_le _ 3 a
          _ ≤ ‖M_clm (x₁_duh t)‖ + ‖g₀ t‖ := norm_add_le _ _
          _ ≤ ‖M_clm‖ * ‖x₁_duh t‖ + ‖g₀ t‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
      rw [hs_eq]
      calc ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 4 a t) +
              WithLp.toLp 2 (fun c ↦ (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a)))‖
          ≤ ‖WithLp.toLp 2 (seg1Deriv W₀ Γ₀ Γ₁ T_j 4 a t)‖ +
              ‖WithLp.toLp 2 (fun c ↦ (M_clm (x₁_duh t) + g₀ t).ofLp (3, (c, a)))‖ :=
            norm_add_le _ _
        _ ≤ wMax * dMax * (360 / T_j ^ 2) + (‖M_clm‖ * ‖x₁_duh t‖ + ‖g₀ t‖) :=
            add_le_add (norm_seg1Deriv_le W₀ Γ₀ Γ₁ hT_ge1 ht 2 a) hm_le
        _ ≤ wMax * dMax * (360 / T_j ^ 2) +
              (‖M_clm‖ * ((C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2) +
                (C_H * 360 * DΓ) / T_j ^ 2) := by gcongr
        _ ≤ K_tot / T_j ^ 2 := by
            have hle : wMax * dMax * 360 +
                (‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ) ≤ K_tot := by
              rw [show K_tot = wMax * dMax * 360 +
                  (‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ) +
                  ((C_iss / α) * (C_H * 360 * DΓ) + 1) by dsimp [K_tot]; ring]
              exact le_add_of_nonneg_right (by positivity)
            calc wMax * dMax * (360 / T_j ^ 2) +
                    (‖M_clm‖ * ((C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2) +
                      (C_H * 360 * DΓ) / T_j ^ 2)
                = (wMax * dMax * 360 +
                    (‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ)) / T_j ^ 2 := by ring
              _ ≤ K_tot / T_j ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
        _ < η := hKtot_lt
    exact ⟨ha_b, hj_b, hs_b⟩
  have hbound2 : ∀ a, ∀ t ≥ T_j,
      ‖WithLp.toLp 2 (a₂ a t)‖ < η ∧ ‖WithLp.toLp 2 (j₂ a t)‖ < η ∧
        ‖WithLp.toLp 2 (s₂ a t)‖ < η := fun a t ht ↦ by
    have heq : x₂_duh t = x_duh t := (hduh2 t ht).symm
    have hiss_t : ‖x₂_duh t‖ ≤ (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 := by
      rw [heq]
      calc ‖x_duh t‖ ≤ (C_iss / α) * M_g := hduh_iss t (hT_pos.le.trans ht)
        _ = (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 4 := by dsimp [M_g]; ring
        _ ≤ (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_pow2_4
    have hKsub1 : (C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2 < η := by
      have hle : (C_iss / α) * (C_H * 360 * DΓ) ≤ K_tot := by
        rw [show K_tot = (C_iss / α) * (C_H * 360 * DΓ) +
            (wMax * dMax * 360 + (‖M_clm‖ * (C_iss / α) + 1) * (C_H * 360 * DΓ) + 1) by
          dsimp [K_tot]; ring]
        exact le_add_of_nonneg_right (by positivity)
      exact (div_le_div_of_nonneg_right hle (by positivity)).trans_lt hKtot_lt
    have hKsub2 : (‖M_clm‖ * (C_iss / α)) * (C_H * 360 * DΓ) / T_j ^ 2 < η := by
      have hle : (‖M_clm‖ * (C_iss / α)) * (C_H * 360 * DΓ) ≤ K_tot := by
        rw [show K_tot = (‖M_clm‖ * (C_iss / α)) * (C_H * 360 * DΓ) +
            (wMax * dMax * 360 + (C_iss / α + 1) * (C_H * 360 * DΓ) + 1) by
          dsimp [K_tot]; ring]
        exact le_add_of_nonneg_right (by positivity)
      exact (div_le_div_of_nonneg_right hle (by positivity)).trans_lt hKtot_lt
    refine ⟨(((hcomp_le (x₂_duh t) 2 a).trans hiss_t).trans_lt hKsub1),
      (((hcomp_le (x₂_duh t) 3 a).trans hiss_t).trans_lt hKsub1), ?_⟩
    calc ‖WithLp.toLp 2 (s₂ a t)‖ ≤ ‖M_clm (x₂_duh t)‖ := hcomp_le _ 3 a
      _ ≤ ‖M_clm‖ * ‖x₂_duh t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖M_clm‖ * ((C_iss / α) * (C_H * 360 * DΓ) / T_j ^ 2) := by gcongr
      _ = (‖M_clm‖ * (C_iss / α)) * (C_H * 360 * DΓ) / T_j ^ 2 := by ring
      _ < η := hKsub2
  let x₁_quad : AgentIdx m → ℝ → Fin 14 → ℝ :=
    fun i t ↦ flatState14 p (r₁ i t) (v₁ i t) (a₁ i t) (j₁ i t)
  let u₁_quad : AgentIdx m → ℝ → Fin 4 → ℝ :=
    fun i t ↦ flatControl4 p (a₁ i t) (j₁ i t) (s₁ i t)
  let x₂_quad : AgentIdx m → ℝ → Fin 14 → ℝ :=
    fun i t ↦ flatState14 p (r₂ i t) (v₂ i t) (a₂ i t) (j₂ i t)
  let u₂_quad : AgentIdx m → ℝ → Fin 4 → ℝ :=
    fun i t ↦ flatControl4 p (a₂ i t) (j₂ i t) (s₂ i t)
  let x : AgentIdx m → ℝ → Fin 14 → ℝ :=
    fun i t ↦ if t ≤ T_j then x₁_quad i t else x₂_quad i t
  let u : AgentIdx m → ℝ → Fin 4 → ℝ :=
    fun i t ↦ if t ≤ T_j then u₁_quad i t else u₂_quad i t
  let ω : AgentIdx m → Fin 4 → ℝ → ℝ := fun i j t ↦
    Real.sqrt ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![x i t 12, u i t 1, u i t 2, u i t 3]) j)
  refine ⟨x, u, ω, fun i ↦ ⟨?_, ?_, ?_, ?_⟩,
    (satisfiesRotorSpeedSafety_iff ω ωMax 0).mpr fun i j t ht ↦ ?_⟩
  · intro t ht q
    have hE : E_jet t (0, (q, i)) = (x_duh t).ofLp (0, (q, i)) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) ↦
        v.ofLp (0, (q, i))) (hE_eq_duh t ht)
    have hr_eq : r i t q = clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j i t q + E_jet t (0, (q, i)) := by
      linarith [hdiff t ht i q]
    rw [hr_eq, hE]
    by_cases htT : t ≤ T_j
    · have hclamp : clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j i t q =
          seg1Deriv W₀ Γ₀ Γ₁ T_j 0 i t q := by
        have hclamp_eq : max 0 (min t T_j) = t := by rw [min_eq_left htT, max_eq_right ht]
        rcases i with l | f <;> simp [seg1Deriv, hclamp_eq, followerDesiredPos_def]
      have hduh1' : (x_duh t).ofLp (0, (q, i)) = (x₁_duh t).ofLp (0, (q, i)) := by
        dsimp only [x_duh, x₁_duh]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htT h]
      dsimp only [x, x₁_quad]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd htT h, flatState14_pos, hclamp, hduh1']
    · have hTlt : T_j < t := not_le.mp htT
      have hclamp : clampedQuinticDesiredPos W₀ Γ₀ Γ₁ T_j i t q = seg2Traj i q := by
        have hclamp_eq : max 0 (min t T_j) = T_j := by
          rw [min_eq_right hTlt.le, max_eq_right hT_pos.le]
        rcases i with l | f <;> simp [seg2Traj, hclamp_eq,
          quinticSegmentTraj_self _ _ hT_pos.ne', followerDesiredPos_def]
      have hduh2' : (x_duh t).ofLp (0, (q, i)) = (x₂_duh t).ofLp (0, (q, i)) := by
        dsimp only [x_duh, x₂_duh]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h htT]
      dsimp only [x, x₂_quad]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htT, flatState14_pos, hclamp, hduh2']
  · intro t ht
    obtain ⟨ha_b, hj_b, hs_b⟩ := hbound1 i t ht
    obtain ⟨hvert, _, _⟩ := hflat _ _ _ ha_b hj_b hs_b
    have hd := hasDerivWithinAt_flatState14 hp (hr₁_d i t) (hv₁_d i t) (ha₁_d i t) (hj₁_d i t)
      hvert (S := Icc 0 T_j)
    have hxt : x i t = x₁_quad i t := by
      dsimp only [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hut : u i t = u₁_quad i t := by
      dsimp only [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    rw [hxt, hut]
    exact hd.congr
      (fun s hs ↦ by dsimp only [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h) hxt
  · intro t ht
    obtain ⟨ha_b, hj_b, hs_b⟩ := hbound2 i t ht.le
    obtain ⟨hvert, _, _⟩ := hflat _ _ _ ha_b hj_b hs_b
    have hd := hasDerivAt_flatState14 hp (hr₂_d i t) (hv₂_d i t) (ha₂_d i t) (hj₂_d i t) hvert
    have hev : (fun τ ↦ x i τ) =ᶠ[𝓝 t] (fun τ ↦ x₂_quad i τ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi T_j, isOpen_Ioi.mem_nhds ht, fun τ hτ ↦ by
        dsimp only [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)⟩
    have hxt : x i t = x₂_quad i t := by
      dsimp only [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
    have hut : u i t = u₂_quad i t := by
      dsimp only [u]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
    rw [hxt, hut]
    exact hd.congr_of_eventuallyEq hev
  · have hvec_help : ∀ (rv vv av jv sv : Fin 3 → ℝ),
        ![flatState14 p rv vv av jv 12, flatControl4 p av jv sv 1,
          flatControl4 p av jv sv 2, flatControl4 p av jv sv 3] =
        ![flatThrust p av, flatTau p av jv sv 0, flatTau p av jv sv 1, flatTau p av jv sv 2] :=
      fun rv vv av jv sv ↦ by
        ext k; fin_cases k
        · exact flatState14_twelve p rv vv av jv
        · exact flatControl4_tail p av jv sv 0
        · exact flatControl4_tail p av jv sv 1
        · exact flatControl4_tail p av jv sv 2
    intro t ht
    by_cases htT : t ≤ T_j
    · obtain ⟨ha_b, hj_b, hs_b⟩ := hbound1 i t ⟨ht, htT⟩
      obtain ⟨_, hp_b, hτ_b⟩ := hflat _ _ _ ha_b hj_b hs_b
      have hrt := (hrot (flatThrust p (a₁ i t)) (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0)
        (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1) (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2)
        hp_b (hτ_b 0) (hτ_b 1) (hτ_b 2)).2
      have hvec : ![x i t 12, u i t 1, u i t 2, u i t 3] =
          ![flatThrust p (a₁ i t), flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2] := by
        dsimp only [x, u, x₁_quad, u₁_quad]; split_ifs; exact hvec_help ..
      have hωeq : (fun j : Fin 4 ↦ ω i j t ^ 2) = fun j : Fin 4 ↦
          Real.sqrt ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![flatThrust p (a₁ i t),
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2]) j) ^ 2 := by
        ext j; dsimp only [ω]; rw [hvec]
      rw [hvec, hωeq]; exact hrt
    · obtain ⟨ha_b, hj_b, hs_b⟩ := hbound2 i t (not_le.mp htT).le
      obtain ⟨_, hp_b, hτ_b⟩ := hflat _ _ _ ha_b hj_b hs_b
      have hrt := (hrot (flatThrust p (a₂ i t)) (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0)
        (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1) (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2)
        hp_b (hτ_b 0) (hτ_b 1) (hτ_b 2)).2
      have hvec : ![x i t 12, u i t 1, u i t 2, u i t 3] =
          ![flatThrust p (a₂ i t), flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2] := by
        dsimp only [x, u, x₂_quad, u₂_quad]; split_ifs; exact hvec_help ..
      have hωeq : (fun j : Fin 4 ↦ ω i j t ^ 2) = fun j : Fin 4 ↦
          Real.sqrt ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![flatThrust p (a₂ i t),
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2]) j) ^ 2 := by
        ext j; dsimp only [ω]; rw [hvec]
      rw [hvec, hωeq]; exact hrt
  · have hvec_help : ∀ (rv vv av jv sv : Fin 3 → ℝ),
        ![flatState14 p rv vv av jv 12, flatControl4 p av jv sv 1,
          flatControl4 p av jv sv 2, flatControl4 p av jv sv 3] =
        ![flatThrust p av, flatTau p av jv sv 0, flatTau p av jv sv 1, flatTau p av jv sv 2] :=
      fun rv vv av jv sv ↦ by
        ext k; fin_cases k
        · exact flatState14_twelve p rv vv av jv
        · exact flatControl4_tail p av jv sv 0
        · exact flatControl4_tail p av jv sv 1
        · exact flatControl4_tail p av jv sv 2
    by_cases htT : t ≤ T_j
    · obtain ⟨ha_b, hj_b, hs_b⟩ := hbound1 i t ⟨ht, htT⟩
      obtain ⟨_, hp_b, hτ_b⟩ := hflat _ _ _ ha_b hj_b hs_b
      have hrt := (hrot (flatThrust p (a₁ i t)) (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0)
        (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1) (flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2)
        hp_b (hτ_b 0) (hτ_b 1) (hτ_b 2)).1 j
      have hvec : ![x i t 12, u i t 1, u i t 2, u i t 3] =
          ![flatThrust p (a₁ i t), flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2] := by
        dsimp only [x, u, x₁_quad, u₁_quad]; split_ifs; exact hvec_help ..
      have hωeq : ω i j t =
          Real.sqrt ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![flatThrust p (a₁ i t),
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 0,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 1,
            flatTau p (a₁ i t) (j₁ i t) (s₁ i t) 2]) j) := by
        dsimp only [ω]; rw [hvec]
      rw [hωeq]; exact And.intro hrt.2.1 hrt.2.2
    · obtain ⟨ha_b, hj_b, hs_b⟩ := hbound2 i t (not_le.mp htT).le
      obtain ⟨_, hp_b, hτ_b⟩ := hflat _ _ _ ha_b hj_b hs_b
      have hrt := (hrot (flatThrust p (a₂ i t)) (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0)
        (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1) (flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2)
        hp_b (hτ_b 0) (hτ_b 1) (hτ_b 2)).1 j
      have hvec : ![x i t 12, u i t 1, u i t 2, u i t 3] =
          ![flatThrust p (a₂ i t), flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2] := by
        dsimp only [x, u, x₂_quad, u₂_quad]; split_ifs; exact hvec_help ..
      have hωeq : ω i j t =
          Real.sqrt ((rotorMixingMatrixInv p.b p.l p.k *ᵥ ![flatThrust p (a₂ i t),
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 0,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 1,
            flatTau p (a₂ i t) (j₂ i t) (s₂ i t) 2]) j) := by
        dsimp only [ω]; rw [hvec]
      rw [hωeq]; exact And.intro hrt.2.1 hrt.2.2

private lemma norm_exp_sub_linear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) :
    ‖NormedSpace.exp (r • B) - (1 + r • B)‖ ≤ (r * ‖B‖) ^ 2 * Real.exp (r * ‖B‖) := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • B)
  have htail := (hasSum_nat_add_iff' 2).mpr hsum
  have hpart : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • (r • B) ^ i) = 1 + r • B := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, pow_one, Nat.factorial_one]
  rw [← hpart, ← htail.tsum_eq]
  have hscalar : HasSum (fun k : ℕ ↦ (r * ‖B‖) ^ 2 * ((k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ k))
      ((r * ‖B‖) ^ 2 * Real.exp (r * ‖B‖)) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r * ‖B‖)).mul_left ((r * ‖B‖) ^ 2)
    simpa only [← Real.exp_eq_exp_ℝ, smul_eq_mul] using hs
  refine tsum_of_norm_bounded hscalar fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ (k.factorial : ℝ)⁻¹ := inv_anti₀ (by positivity) hfac
  have hpow : ‖(r • B) ^ (k + 2)‖ ≤ (r * ‖B‖) ^ (k + 2) := by
    calc ‖(r • B) ^ (k + 2)‖ ≤ ‖r • B‖ ^ (k + 2) := norm_pow_le' _ (by omega)
      _ = (r * ‖B‖) ^ (k + 2) := by rw [norm_smul, Real.norm_of_nonneg hr]
  calc (((k + 2).factorial : ℝ))⁻¹ * ‖(r • B) ^ (k + 2)‖
      ≤ (k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ (k + 2) :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
    _ = (r * ‖B‖) ^ 2 * ((k.factorial : ℝ)⁻¹ * (r * ‖B‖) ^ k) := by rw [pow_add]; ring

/-- **Small-`T` rotor-speed violation (`safety omega`, `mainECC.tex:191–198, 400`)**: whenever a
leader moves between distinct waypoints `Γ₀ j₀ ≠ Γ₁ j₀`, any physical quadcopter `p` with cap
`ωMax` admits `lo > 0` for which `IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax lo` fails. -/
theorem exists_unsafeTime_rotorSafety {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (Γ₀ Γ₁ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (p : RigidQuadcopter) (hp : p.IsPhysical) (ωMax : ℝ)
    (hne : ∃ j₀ : Fin 3, Γ₀ j₀ ≠ Γ₁ j₀) :
    ∃ lo : ℝ, 0 < lo ∧ ¬ IsQuinticRotorSafeAt K₁ K₂ K₃ K₄ W₀ Γ₀ Γ₁ p ωMax lo := by
  rcases hne with ⟨j₀, hj₀⟩
  have hdist_pos : 0 < dist (Γ₀ j₀) (Γ₁ j₀) := dist_pos.mpr hj₀
  obtain ⟨C_H, hCH, hFH⟩ := exists_bound_errorForcingVec W₀
  let A := collectiveSysA K₁ K₂ K₃ K₄ W₀
  let M := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let DΓ : ℝ := Real.sqrt (∑ j : Fin 3, dist (Γ₀ j) (Γ₁ j) ^ 2)
  let C_rem_rot : ℝ := (‖M‖ ^ 2 * Real.exp ‖M‖ * (C_H * 360 * DΓ)) / 4
  let C_rot : ℝ := 4 * p.b * (max ωMax 0) ^ 2 / p.m + p.g
  have hCrem : 0 ≤ C_rem_rot := by positivity
  have hCrot : 0 < C_rot := by
    have := hp.m_pos
    have := hp.b_pos
    have := hp.g_pos
    positivity
  let lo : ℝ := min 1 ((15 * dist (Γ₀ j₀) (Γ₁ j₀)) / (2 * (C_rem_rot + C_rot + 1)))
  have hlo : 0 < lo := by
    have hnum : 0 < 15 * dist (Γ₀ j₀) (Γ₁ j₀) := by positivity
    have hden : 0 < 2 * (C_rem_rot + C_rot + 1) := by positivity
    exact lt_min one_pos (div_pos hnum hden)
  have hlo1 : lo ≤ 1 := min_le_left _ _
  refine ⟨lo, hlo, fun ⟨_, hsafe⟩ ↦ ?_⟩
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun s ↦ -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s)))
  have hg₀_cont : Continuous g₀ := (continuous_toLp_errorForcing_quintic W₀ Γ₀ Γ₁ lo).neg
  obtain ⟨hx1_deriv, _, hduh1, _, hduh0, hduh_sol⟩ := duhamelCutoff_branches M hg₀_cont hlo
  let y₀ : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • M) (g₀ s)
  let x₁_duh : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M) (y₀ t)
  let x_duh : ℝ → EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) :=
    fun t ↦ NormedSpace.exp (t • M) (if t ≤ lo then y₀ t else y₀ lo)
  let E_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ := fun t i ↦ (x_duh t).ofLp i
  let r_d := clampedQuinticDesiredPos W₀ Γ₀ Γ₁ lo
  let r : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a t ↦ r_d a t + WithLp.toLp 2 (fun c ↦ E_jet t (0, (c, a)))
  have hdiff : ∀ t ≥ 0, ∀ a : AgentIdx m, ∀ c : Fin 3,
      r a t c - r_d a t c = E_jet t (0, (c, a)) := fun _ _ _ _ ↦ by simp [r]
  have hx_duh0 : x_duh 0 = 0 := hduh0
  have hE0 : E_jet 0 = 0 := by ext i; change (x_duh 0).ofLp i = 0; rw [hx_duh0]; rfl
  have hsol : ODE.IsLinearCaratheodorySolFrom M
      (Set.indicator (Icc 0 lo) fun s ↦
        -(WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s))))
      0 (fun s ↦ WithLp.toLp 2 (E_jet s)) := by
    simpa [E_jet, g₀, x_duh, y₀] using hduh_sol
  obtain ⟨x, u, ω, hreal, hrot⟩ := hsafe r E_jet hdiff hE0 hsol
  rcases hreal (Sum.inl j₀) with ⟨hpos, hode, _, hmix⟩
  let r₁ : ℝ → Fin 3 → ℝ :=
    fun t c ↦ quinticSegmentTraj (Γ₀ j₀) (Γ₁ j₀) lo t c + (x₁_duh t).ofLp (0, (c, Sum.inl j₀))
  let v₁ : ℝ → Fin 3 → ℝ :=
    fun t c ↦ quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) lo t c + (x₁_duh t).ofLp (1, (c, Sum.inl j₀))
  let a₁ : ℝ → Fin 3 → ℝ :=
    fun t c ↦ quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t c + (x₁_duh t).ofLp (2, (c, Sum.inl j₀))
  have hrow_M : ∀ (v : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)))
      (k : Fin 3) (c : Fin 3),
      (M v).ofLp (k.castSucc, (c, Sum.inl j₀)) = v.ofLp (k.succ, (c, Sum.inl j₀)) := fun v k c ↦ by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 v.ofLp)).ofLp
      (k.castSucc, (c, Sum.inl j₀)) = _
    rw [Matrix.toEuclideanCLM_toLp, collectiveSysA_mulVec]
    fin_cases k <;> rfl
  have hg₀_row : ∀ (t : ℝ) (k : Fin 3) (c : Fin 3),
      (g₀ t).ofLp (k.castSucc, (c, Sum.inl j₀)) = 0 := fun t k c ↦ by
    fin_cases k <;> simp [g₀, errorForcingVec_apply_zero, errorForcingVec_apply_one,
      errorForcingVec_apply_two]
  have hr₁_v : ∀ t : ℝ, ∀ q : Fin 3, HasDerivAt (fun s ↦ r₁ s q) (v₁ t q) t := fun t q ↦ by
    have ht : HasDerivAt (fun s ↦ quinticSegmentTraj (Γ₀ j₀) (Γ₁ j₀) lo s q)
        (quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) lo t q) t :=
      hasDerivAt_euc_coord (hasDerivAt_quinticSegmentTraj (Γ₀ j₀) (Γ₁ j₀) hlo.ne' t) q
    have he : HasDerivAt (fun s ↦ (x₁_duh s).ofLp (0, (q, Sum.inl j₀)))
        ((M (x₁_duh t) + g₀ t).ofLp (0, (q, Sum.inl j₀))) t :=
      hasDerivAt_jet_coord (hx1_deriv t) (0, (q, Sum.inl j₀))
    dsimp only [r₁, v₁]
    exact (ht.add he).congr_deriv (by
      have hm := hrow_M (x₁_duh t) 0 q
      have hg := hg₀_row t 0 q
      change quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) lo t q +
          ((M (x₁_duh t)).ofLp ((0 : Fin 3).castSucc, (q, Sum.inl j₀)) +
            (g₀ t).ofLp ((0 : Fin 3).castSucc, (q, Sum.inl j₀))) =
        quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) lo t q + (x₁_duh t).ofLp (1, (q, Sum.inl j₀))
      rw [hm, hg, add_zero]; rfl)
  have hv₁_a : ∀ t : ℝ, ∀ q : Fin 3, HasDerivAt (fun s ↦ v₁ s q) (a₁ t q) t := fun t q ↦ by
    have hv : HasDerivAt (fun s ↦ quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) lo s q)
        (quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t q) t :=
      hasDerivAt_euc_coord (hasDerivAt_quinticSegmentVel (Γ₀ j₀) (Γ₁ j₀) hlo.ne' t) q
    have he : HasDerivAt (fun s ↦ (x₁_duh s).ofLp (1, (q, Sum.inl j₀)))
        ((M (x₁_duh t) + g₀ t).ofLp (1, (q, Sum.inl j₀))) t :=
      hasDerivAt_jet_coord (hx1_deriv t) (1, (q, Sum.inl j₀))
    dsimp only [v₁, a₁]
    exact (hv.add he).congr_deriv (by
      have hm := hrow_M (x₁_duh t) 1 q
      have hg := hg₀_row t 1 q
      change quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t q +
          ((M (x₁_duh t)).ofLp ((1 : Fin 3).castSucc, (q, Sum.inl j₀)) +
            (g₀ t).ofLp ((1 : Fin 3).castSucc, (q, Sum.inl j₀))) =
        quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t q + (x₁_duh t).ofLp (2, (q, Sum.inl j₀))
      rw [hm, hg, add_zero]; rfl)
  have hx_open : ∀ s ∈ Ioo 0 lo, HasDerivAt (x (Sum.inl j₀))
      (extQuadDrift p (x (Sum.inl j₀) s) +
        ∑ k : Fin 4, u (Sum.inl j₀) s k • extQuadControlCol p k (x (Sum.inl j₀) s)) s :=
    fun s hs ↦ (hode s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hx_vel : ∀ s ∈ Ioo 0 lo, ∀ q : Fin 3,
      x (Sum.inl j₀) s ⟨3 + q.1, by omega⟩ = v₁ s q := fun s hs q ↦ by
    have hev : (fun τ ↦ x (Sum.inl j₀) τ ⟨q.1, by omega⟩) =ᶠ[𝓝 s] (fun τ ↦ r₁ τ q) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 lo, isOpen_Ioo.mem_nhds hs, ?_⟩
      intro τ hτ
      dsimp only
      have hclamp : max 0 (min τ lo) = τ := by rw [min_eq_left hτ.2.le, max_eq_right hτ.1.le]
      rw [hpos τ hτ.1.le q]
      have hduhτ : (x_duh τ).ofLp (0, (q, Sum.inl j₀)) =
          (x₁_duh τ).ofLp (0, (q, Sum.inl j₀)) := by
        dsimp only [x_duh, x₁_duh]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ.2.le h]
      dsimp only [r, r_d, E_jet, r₁]
      rw [PiLp.add_apply, clampedQuinticDesiredPos_inl, hclamp, WithLp.ofLp_toLp, hduhτ]
    have hx_d : HasDerivAt (fun τ ↦ x (Sum.inl j₀) τ ⟨q.1, by omega⟩)
        (x (Sum.inl j₀) s ⟨3 + q.1, by omega⟩) s := by
      have hc := hasDerivAt_coord_pi (hx_open s hs) ⟨q.1, by omega⟩
      have hrhs : (extQuadDrift p (x (Sum.inl j₀) s) +
            ∑ k : Fin 4, u (Sum.inl j₀) s k • extQuadControlCol p k (x (Sum.inl j₀) s))
            ⟨q.1, by omega⟩ = x (Sum.inl j₀) s ⟨3 + q.1, by omega⟩ := by
        have hctrl : (∑ k : Fin 4, u (Sum.inl j₀) s k •
              extQuadControlCol p k (x (Sum.inl j₀) s)) ⟨q.1, by omega⟩ = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
          rw [extQuadControlCol_pos, extQuadControlCol_pos, extQuadControlCol_pos,
            extQuadControlCol_pos]
          simp
        rw [Pi.add_apply, hctrl, add_zero, extQuadDrift_pos]
      exact hc.congr_deriv hrhs
    exact hx_d.unique ((hr₁_v s q).congr_of_eventuallyEq hev)
  let t_mid : ℝ := lo / 4
  have ht_mid_mem : t_mid ∈ Ioo 0 lo := by
    dsimp only [t_mid]
    exact ⟨by linarith, by linarith⟩
  have ha_deriv_x : ∀ q : Fin 3,
      HasDerivAt (fun s ↦ x (Sum.inl j₀) s ⟨3 + q.1, by omega⟩) (a₁ t_mid q) t_mid := fun q ↦ by
    have hev : (fun τ ↦ x (Sum.inl j₀) τ ⟨3 + q.1, by omega⟩) =ᶠ[𝓝 t_mid] (fun τ ↦ v₁ τ q) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 lo, isOpen_Ioo.mem_nhds ht_mid_mem, fun τ hτ ↦ hx_vel τ hτ q⟩
    exact (hv₁_a t_mid q).congr_of_eventuallyEq hev
  have hω_mid : ∀ j : Fin 4, 0 ≤ ω (Sum.inl j₀) j t_mid ∧ ω (Sum.inl j₀) j t_mid ≤ max ωMax 0 :=
    fun j ↦
    ⟨((satisfiesRotorSpeedSafety_iff ω ωMax 0).mp hrot (Sum.inl j₀) j t_mid ht_mid_mem.1.le).1.le,
      ((satisfiesRotorSpeedSafety_iff ω ωMax 0).mp hrot
        (Sum.inl j₀) j t_mid ht_mid_mem.1.le).2.trans (le_max_left _ _)⟩
  have ha_ub : ‖WithLp.toLp 2 (a₁ t_mid)‖ ≤ C_rot :=
    norm_accel_add_grav_le_of_extQuad_rotor hp hω_mid (hx_open t_mid ht_mid_mem) ha_deriv_x
      (congrFun (hmix t_mid ht_mid_mem.1.le) 0)
  let P1 : ℝ → (EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))) := fun τ ↦ 1 + τ • M
  let rem1 : ℝ → (EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m))) := fun τ ↦ NormedSpace.exp (τ • M) - P1 τ
  have hexp_neg_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • M) (g₀ s)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((differentiable_exp_smul_const ℝ M).continuous.comp continuous_neg).prodMk hg₀_cont)
  have hP1_cont : Continuous (fun s ↦ P1 (t_mid - s) (g₀ s)) := by
    have hτ : Continuous (fun s : ℝ ↦ t_mid - s) := continuous_const.sub continuous_id
    have hpe : ∀ s : ℝ, P1 (t_mid - s) (g₀ s) = g₀ s + (t_mid - s) • M (g₀ s) := fun s ↦ by
      simp [P1]
    simp_rw [hpe]
    exact hg₀_cont.add (hτ.smul (M.continuous.comp hg₀_cont))
  have hrem1_cont : Continuous (fun s ↦ rem1 (t_mid - s) (g₀ s)) :=
    (isBoundedBilinearMap_apply.continuous.comp
      (((differentiable_exp_smul_const ℝ M).continuous.comp
        (continuous_const.sub continuous_id)).prodMk hg₀_cont)).sub hP1_cont
  have hx1_eq : x₁_duh t_mid =
      (∫ s in (0 : ℝ)..t_mid, P1 (t_mid - s) (g₀ s)) +
        ∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s) := by
    have hcomm := (NormedSpace.exp (t_mid • M)).intervalIntegral_comp_comm
      (hexp_neg_cont.intervalIntegrable (μ := volume) 0 t_mid)
    have heq : (fun s : ℝ ↦ NormedSpace.exp (t_mid • M) (NormedSpace.exp ((-s) • M) (g₀ s))) =
        fun s : ℝ ↦ P1 (t_mid - s) (g₀ s) + rem1 (t_mid - s) (g₀ s) := funext fun s ↦ by
      rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
      simp [rem1]
    dsimp [x₁_duh, y₀]
    rw [← hcomm, heq]
    exact intervalIntegral.integral_add (hP1_cont.intervalIntegrable 0 t_mid)
      (hrem1_cont.intervalIntegrable 0 t_mid)
  let proj2 : EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun c : Fin 3 ↦ v.ofLp (2, (c, Sum.inl j₀)))
       map_add' := fun u v ↦ by ext c; simp
       map_smul' := fun r v ↦ by ext c; simp } :
      EuclideanSpace ℝ (Fin 4 × (Fin 3 × AgentIdx m)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap
  have hproj2_norm : ∀ v, ‖proj2 v‖ ≤ ‖v‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    let f : Fin 3 ↪ Fin 4 × (Fin 3 × AgentIdx m) :=
      ⟨fun c ↦ (2, (c, Sum.inl j₀)), fun c₁ c₂ h ↦ by cases h; rfl⟩
    calc ∑ c : Fin 3, ‖(proj2 v).ofLp c‖ ^ 2
        = ∑ c : Fin 3, ‖v.ofLp (f c)‖ ^ 2 := rfl
      _ = ∑ i ∈ Finset.univ.map f, ‖v.ofLp i‖ ^ 2 :=
          (Finset.sum_map Finset.univ f fun i ↦ ‖v.ofLp i‖ ^ 2).symm
      _ ≤ ∑ i : Fin 4 × (Fin 3 × AgentIdx m), ‖v.ofLp i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hproj2_P1 : ∀ s : ℝ, proj2 (P1 (t_mid - s) (g₀ s)) =
      ((t_mid - s) * (-quinticBlendSnap lo s)) • (Γ₁ j₀ - Γ₀ j₀) := fun s ↦ by
    ext c
    have hm2 : (M (g₀ s)).ofLp (2, (c, Sum.inl j₀)) = (g₀ s).ofLp (3, (c, Sum.inl j₀)) :=
      hrow_M (g₀ s) 2 c
    have hg2 : (g₀ s).ofLp (2, (c, Sum.inl j₀)) = 0 := hg₀_row s 2 c
    have hg3 : (g₀ s).ofLp (3, (c, Sum.inl j₀)) =
        (-quinticBlendSnap lo s) * (Γ₁ j₀ c - Γ₀ j₀ c) := by
      simp [g₀, errorForcingVec_apply_three, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.one_apply, followerExtensionMatrix_apply_inl, quinticLeaderS₄_apply,
        quinticSegmentSnap_apply]
    simp only [proj2, P1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, one_apply_eq_self, smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_toLp]
    rw [hg2, zero_add, hm2, hg3]
    ring
  have hint_snap2 : ∫ s in (0 : ℝ)..t_mid, (t_mid - s) * (-quinticBlendSnap lo s) =
      75 / (8 * lo ^ 2) := by
    let F : ℝ → ℝ :=
      fun s ↦ -((90 / lo ^ 4) * (t_mid - s) ^ 2 + (240 / lo ^ 5) * (t_mid - s) ^ 3)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F ((t_mid - s) * (-quinticBlendSnap lo s)) s := fun s ↦ by
      have hts : HasDerivAt (fun u ↦ t_mid - u) (-1) s := (hasDerivAt_id s).const_sub t_mid
      have h2 := (hts.pow 2).const_mul (90 / lo ^ 4)
      have h3 := (hts.pow 3).const_mul (240 / lo ^ 5)
      refine (h2.add h3).neg.congr_deriv ?_
      rw [quinticBlendSnap_def]; dsimp [t_mid]; field_simp [hlo.ne']; ring
    have hcont2 : Continuous (fun s ↦ (t_mid - s) * (-quinticBlendSnap lo s)) := by
      simp_rw [quinticBlendSnap_def]
      exact (continuous_const.sub continuous_id).mul
        (((continuous_const.mul continuous_id).sub continuous_const).neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (hcont2.intervalIntegrable 0 t_mid)]
    dsimp [F, t_mid]
    field_simp [hlo.ne']
    ring
  have hmain_int2 : proj2 (∫ s in (0 : ℝ)..t_mid, P1 (t_mid - s) (g₀ s)) =
      (75 / (8 * lo ^ 2)) • (Γ₁ j₀ - Γ₀ j₀) := by
    rw [← proj2.intervalIntegral_comp_comm (hP1_cont.intervalIntegrable 0 t_mid)]
    simp_rw [hproj2_P1]
    rw [intervalIntegral.integral_smul_const, hint_snap2]
  have hrem_bound : ∀ s ∈ uIcc (0 : ℝ) t_mid,
      ‖rem1 (t_mid - s) (g₀ s)‖ ≤ (‖M‖ ^ 2 * Real.exp ‖M‖ * (C_H * 360 * DΓ)) / lo ^ 2 :=
    fun s hs ↦ by
    rw [uIcc_of_le ht_mid_mem.1.le] at hs
    have hτ0 : 0 ≤ t_mid - s := sub_nonneg.mpr hs.2
    have hτ_le : t_mid - s ≤ lo := by linarith [hs.1, ht_mid_mem.2]
    have hτ_le1 : t_mid - s ≤ 1 := hτ_le.trans hlo1
    have hs_lo : s ∈ Icc 0 lo := ⟨hs.1, hs.2.trans ht_mid_mem.2.le⟩
    have hrem_op := norm_exp_sub_linear_le M hτ0
    have hgs_bound : ‖g₀ s‖ ≤ C_H * ((360 / lo ^ 4) * DΓ) := by
      calc ‖g₀ s‖
          = ‖WithLp.toLp 2 (errorForcingVec W₀ (quinticLeaderS₄ Γ₀ Γ₁ lo s))‖ := by
            simp [g₀, norm_neg]
        _ ≤ C_H * ‖WithLp.toLp 2 (quinticLeaderS₄ Γ₀ Γ₁ lo s)‖ := hFH _
        _ ≤ C_H * ((360 / lo ^ 4) * DΓ) :=
            mul_le_mul_of_nonneg_left (norm_toLp_quinticLeaderS₄_le Γ₀ Γ₁ hlo hs_lo) hCH.le
    have hexp_le : Real.exp ((t_mid - s) * ‖M‖) ≤ Real.exp ‖M‖ := by
      rw [Real.exp_le_exp]
      exact mul_le_of_le_one_left (norm_nonneg M) hτ_le1
    have hpow_le : (t_mid - s) ^ 2 ≤ lo ^ 2 := by gcongr
    calc ‖rem1 (t_mid - s) (g₀ s)‖
        ≤ ‖rem1 (t_mid - s)‖ * ‖g₀ s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((t_mid - s) * ‖M‖) ^ 2 * Real.exp ((t_mid - s) * ‖M‖)) *
            (C_H * ((360 / lo ^ 4) * DΓ)) :=
          mul_le_mul hrem_op hgs_bound (norm_nonneg _) (by positivity)
      _ ≤ (lo ^ 2 * ‖M‖ ^ 2 * Real.exp ‖M‖) * (C_H * ((360 / lo ^ 4) * DΓ)) := by
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (‖M‖ ^ 2 * Real.exp ‖M‖ * (C_H * 360 * DΓ)) / lo ^ 2 := by
          field_simp [hlo.ne']
  have hrem_int2 : ‖proj2 (∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s))‖ ≤
      C_rem_rot / lo := by
    calc ‖proj2 (∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s))‖
        ≤ ‖∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s)‖ := hproj2_norm _
      _ ≤ ∫ s in (0 : ℝ)..t_mid, ‖rem1 (t_mid - s) (g₀ s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht_mid_mem.1.le
      _ ≤ ∫ _ in (0 : ℝ)..t_mid, (‖M‖ ^ 2 * Real.exp ‖M‖ * (C_H * 360 * DΓ)) / lo ^ 2 :=
          intervalIntegral.integral_mono_on ht_mid_mem.1.le
            (hrem1_cont.norm.intervalIntegrable 0 t_mid) intervalIntegrable_const fun s hs ↦
              hrem_bound s (by rwa [uIcc_of_le ht_mid_mem.1.le])
      _ = C_rem_rot / lo := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          dsimp [t_mid, C_rem_rot]; field_simp [hlo.ne']
  have hacc_des : quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t_mid =
      (45 / (8 * lo ^ 2)) • (Γ₁ j₀ - Γ₀ j₀) := by
    calc quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t_mid
        = quinticBlendAccel lo t_mid • (Γ₁ j₀ - Γ₀ j₀) :=
          quinticSegmentAccel_def (Γ₀ j₀) (Γ₁ j₀) lo t_mid
      _ = (45 / (8 * lo ^ 2)) • (Γ₁ j₀ - Γ₀ j₀) := by
          rw [quinticBlendAccel_def]
          congr 1; dsimp [t_mid]; field_simp [hlo.ne']; ring
  have ha_eq : WithLp.toLp 2 (a₁ t_mid) =
      (15 / lo ^ 2) • (Γ₁ j₀ - Γ₀ j₀) +
        proj2 (∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s)) := by
    have hsum1 : WithLp.toLp 2 (a₁ t_mid) =
        quinticSegmentAccel (Γ₀ j₀) (Γ₁ j₀) lo t_mid + proj2 (x₁_duh t_mid) := by
      ext c; simp [a₁, proj2]
    rw [hsum1, hx1_eq, map_add, hmain_int2, hacc_des, ← add_assoc, ← add_smul]
    congr 1
    congr 1
    field_simp [hlo.ne']; ring
  have h15norm : 15 * dist (Γ₀ j₀) (Γ₁ j₀) / lo ^ 2 =
      ‖(15 / lo ^ 2) • (Γ₁ j₀ - Γ₀ j₀)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_comm, dist_eq_norm]
    ring
  have hsplit15 : (15 / lo ^ 2) • (Γ₁ j₀ - Γ₀ j₀) =
      WithLp.toLp 2 (a₁ t_mid) - proj2 (∫ s in (0 : ℝ)..t_mid, rem1 (t_mid - s) (g₀ s)) := by
    rw [ha_eq]; abel
  have hlow : 15 * dist (Γ₀ j₀) (Γ₁ j₀) / lo ^ 2 ≤ C_rot + C_rem_rot / lo := by
    rw [h15norm, hsplit15]
    exact (norm_sub_le _ _).trans (add_le_add ha_ub hrem_int2)
  have hlt_contra : lo * (C_rem_rot + lo * C_rot) < 15 * dist (Γ₀ j₀) (Γ₁ j₀) := by
    have hle_lo : lo ≤ (15 * dist (Γ₀ j₀) (Γ₁ j₀)) / (2 * (C_rem_rot + C_rot + 1)) :=
      min_le_right _ _
    have hden : 0 < C_rem_rot + C_rot + 1 := by positivity
    calc lo * (C_rem_rot + lo * C_rot)
        ≤ lo * (C_rem_rot + C_rot + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hlo.le
          have : lo * C_rot ≤ C_rot := mul_le_of_le_one_left hCrot.le hlo1
          linarith
      _ ≤ ((15 * dist (Γ₀ j₀) (Γ₁ j₀)) / (2 * (C_rem_rot + C_rot + 1))) *
            (C_rem_rot + C_rot + 1) :=
          mul_le_mul_of_nonneg_right hle_lo hden.le
      _ = (15 * dist (Γ₀ j₀) (Γ₁ j₀)) / 2 := by field_simp [hden.ne']
      _ < 15 * dist (Γ₀ j₀) (Γ₁ j₀) := by linarith
  have hdiv_contra : C_rot + C_rem_rot / lo < 15 * dist (Γ₀ j₀) (Γ₁ j₀) / lo ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hlo 2)]
    calc (C_rot + C_rem_rot / lo) * lo ^ 2 = lo * (C_rem_rot + lo * C_rot) := by
          field_simp [hlo.ne']; ring
      _ < 15 * dist (Γ₀ j₀) (Γ₁ j₀) := hlt_contra
  linarith

end RotorSafety

attribute [nolint defsWithUnderscore] clampedQuinticDesiredPos IsQuadcopterRealization
  IsQuinticRotorSafeAt

end Papers.arxiv_2111_05821

end
