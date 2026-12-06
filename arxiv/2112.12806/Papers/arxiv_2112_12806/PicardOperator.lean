module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2112_12806.DelayEquation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Picard Operator for the Delayed Cucker–Smale Particle System

Construction of the complete metric ball $\mathbb{W}_{\mathfrak{m}}^T$ of velocity trajectories,
the trajectory extension operators, and the local Picard operator $\Upsilon$ (`picardOp`), together
with its self-mapping property on $\mathbb{W}_{\mathfrak{m}}^T$.

## Main declarations

* `localPicardTime`, `localPicardTime_pos`, `localPicardTime_le`: explicit local Picard
  contraction time step for $0 \le \mathfrak{s} < \mathfrak{m} < \mathfrak{c}$.
* `VelMap`, `velBall`, `isComplete_velBall`, `constVelMap_mem_velBall`: the nonempty closed
  ball $\mathbb{W}_{\mathfrak{m}}^T$ inside $C_b([0, T]; \mathbb{R}^{Nd})$.
* `extVel`, `extPos`, `delayOfVel`, `subDelayOfVel`: global continuous velocity and position
  extensions on $(-\infty, \infty)$ and associated pairwise state-dependent delays.
* `picardIntegrand`, `picardOp`, `picardOp_apply`, `picardOp_mapsTo`: the local Picard operator
  $\Upsilon$ and its self-mapping invariance on $\mathbb{W}_{\mathfrak{m}}^T$.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 3 (`\label{sec:ex}`, L662–732): `\eqref{Picard}`, `\eqref{def:xi}`, `\eqref{Picard:tau}`,
  and self-mapping of $\Upsilon : \mathbb{W}_{\mathfrak{m}}^T \to \mathbb{W}_{\mathfrak{m}}^T$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2112_12806

section LocalPicardTime

/-- Explicit local Picard contraction time step for `0 ≤ s < m < c` and Lipschitz constant
`Lψ ≥ 0`, ensuring both self-mapping into `W_m^T` and contractivity with constant `1 / 2`. -/
noncomputable def localPicardTime (s m c Lψ : ℝ) : ℝ :=
  let q : ℝ := (c - m)⁻¹
  let A : ℝ := 2 * m * (Lψ + c⁻¹) * (1 - m * c⁻¹)⁻¹
  let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
  let Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
  let K₀ : ℝ :=
    3 + 4 * m * q + 6 * m * Lψ * c * q + 10 * m * (c + m) * q ^ 2 +
      m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)
  min ((m - s) / (2 * m)) (min (1 / 8) (min (1 / (1 + A)) (1 / (2 * K₀))))

/-- Definitional unfolding of `localPicardTime`. -/
lemma localPicardTime_def (s m c Lψ : ℝ) :
    localPicardTime s m c Lψ =
      let q : ℝ := (c - m)⁻¹
      let A : ℝ := 2 * m * (Lψ + c⁻¹) * (1 - m * c⁻¹)⁻¹
      let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
      let Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
      let K₀ : ℝ :=
        3 + 4 * m * q + 6 * m * Lψ * c * q + 10 * m * (c + m) * q ^ 2 +
          m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)
      min ((m - s) / (2 * m)) (min (1 / 8) (min (1 / (1 + A)) (1 / (2 * K₀)))) := by
  rfl

/-- Strict positivity of `localPicardTime` when `0 ≤ s < m < c` and `0 ≤ Lψ`. -/
lemma localPicardTime_pos {s m c Lψ : ℝ} (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hL : 0 ≤ Lψ) : 0 < localPicardTime s m c Lψ := by
  have hm0 : 0 < m := hs0.trans_lt hsm
  have hc0 : 0 < c := hm0.trans hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hmc_inv : 0 < 1 - m * c⁻¹ := by
    rw [sub_pos, ← div_eq_mul_inv]
    exact (div_lt_one hc0).mpr hmc
  have hA : 0 ≤ 2 * m * (Lψ + c⁻¹) * (1 - m * c⁻¹)⁻¹ := by positivity
  have hq : 0 < (c - m)⁻¹ := inv_pos.mpr hcm
  let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * (c - m)⁻¹ ^ 2 * (m * (c + m) * (c - m)⁻¹ ^ 2 + 1)
  let Cs : ℝ := m * (c - m)⁻¹ * Ce +
    (c + m) * (c - m)⁻¹ ^ 2 * (m * Ce + 2 * m * (c + m) * (c - m)⁻¹ ^ 2 + 1)
  have hCe : 0 ≤ Ce := by positivity
  have hCs : 0 ≤ Cs := by positivity
  have hK₀ : 0 < 3 + 4 * m * (c - m)⁻¹ + 6 * m * Lψ * c * (c - m)⁻¹ +
      10 * m * (c + m) * (c - m)⁻¹ ^ 2 +
      m * (c + m) * (c - m)⁻¹ * (Lψ * c * (c + m) ^ 2 * (c - m)⁻¹ ^ 3 + Cs) := by positivity
  rw [localPicardTime_def]
  exact lt_min (div_pos (sub_pos.mpr hsm) (by positivity))
    (lt_min (by norm_num) (lt_min (div_pos zero_lt_one (by linarith))
      (div_pos zero_lt_one (by positivity))))

/-- Upper bounds on `localPicardTime` ensuring velocity-ball invariance and `1 / 2` contraction. -/
lemma localPicardTime_le {s m c Lψ : ℝ} (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hL : 0 ≤ Lψ) :
    localPicardTime s m c Lψ ≤ (m - s) / (2 * m) ∧
      2 * localPicardTime s m c Lψ *
          (1 + 2 * m * (Lψ + c⁻¹) * (1 - m * c⁻¹)⁻¹ * localPicardTime s m c Lψ) ≤
        1 / 2 := by
  have hm0 : 0 < m := hs0.trans_lt hsm
  have hc0 : 0 < c := hm0.trans hmc
  have hmc_inv : 0 < 1 - m * c⁻¹ := by
    rw [sub_pos, ← div_eq_mul_inv]
    exact (div_lt_one hc0).mpr hmc
  set A : ℝ := 2 * m * (Lψ + c⁻¹) * (1 - m * c⁻¹)⁻¹
  have hA : 0 ≤ A := by positivity
  refine ⟨by rw [localPicardTime_def]; exact min_le_left _ _, ?_⟩
  have hT_eight : localPicardTime s m c Lψ ≤ 1 / 8 := by
    rw [localPicardTime_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hT_inv : localPicardTime s m c Lψ ≤ 1 / (1 + A) := by
    rw [localPicardTime_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_nn : 0 ≤ localPicardTime s m c Lψ := (localPicardTime_pos hs0 hsm hmc hL).le
  have hAT : A * localPicardTime s m c Lψ ≤ 1 := by
    calc
      A * localPicardTime s m c Lψ ≤ A * (1 / (1 + A)) := mul_le_mul_of_nonneg_left hT_inv hA
      _ = A / (1 + A) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hprod : 2 * localPicardTime s m c Lψ * (1 + A * localPicardTime s m c Lψ) ≤
      2 * (1 / 8) * (1 + 1) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hT_eight zero_le_two)
      (add_le_add le_rfl hAT) (by positivity) (by positivity)
  exact hprod.trans (by norm_num)

end LocalPicardTime

section VelBallAndPicard

private noncomputable def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma clampIcc_of_mem {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    clampIcc hT t = ⟨t, ht⟩ :=
  Subtype.ext (by simp [clampIcc, min_eq_left ht.2, max_eq_right ht.1])

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

/-- Space of bounded continuous `N`-agent velocity trajectories on `[0, T]`. -/
abbrev VelMap (N d : ℕ) (T : ℝ) :=
  BoundedContinuousFunction (Set.Icc (0 : ℝ) T) (Fin N → EuclideanSpace ℝ (Fin d))

/-- Closed Picard ball `W_m^T` of `2m`-Lipschitz velocity maps bounded by `m` matching `v₀ · 0`. -/
@[expose] def velBall {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (m T : ℝ) (hT : 0 ≤ T) : Set (VelMap N d T) :=
  {ω | (∀ i : Fin N, ω ⟨0, left_mem_Icc.mpr hT⟩ i = v₀ i 0) ∧
    (∀ i : Fin N, ∀ t : Set.Icc (0 : ℝ) T, ‖ω t i‖ ≤ m) ∧
    ∀ i : Fin N, ∀ t₁ t₂ : Set.Icc (0 : ℝ) T,
      ‖ω t₁ i - ω t₂ i‖ ≤ 2 * m * |(t₁ : ℝ) - (t₂ : ℝ)|}

private lemma isClosed_velBall {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (m T : ℝ) (hT : 0 ≤ T) : IsClosed (velBall v₀ m T hT) := by
  have hev : ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin N),
      Continuous fun ω : VelMap N d T ↦ ω t i := fun t i ↦ (continuous_apply i).comp
    (BoundedContinuousFunction.evalCLM ℝ (β := Fin N → EuclideanSpace ℝ (Fin d)) t).continuous
  have h1 : IsClosed {ω : VelMap N d T |
      ∀ i : Fin N, ω ⟨0, left_mem_Icc.mpr hT⟩ i = v₀ i 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hev ⟨0, left_mem_Icc.mpr hT⟩ i) continuous_const
  have h2 : IsClosed {ω : VelMap N d T |
      ∀ i : Fin N, ∀ t : Set.Icc (0 : ℝ) T, ‖ω t i‖ ≤ m} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_iInter fun t ↦ isClosed_le (hev t i).norm continuous_const
  have h3 : IsClosed {ω : VelMap N d T | ∀ i : Fin N, ∀ t₁ t₂ : Set.Icc (0 : ℝ) T,
      ‖ω t₁ i - ω t₂ i‖ ≤ 2 * m * |(t₁ : ℝ) - (t₂ : ℝ)|} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
      isClosed_le ((hev t₁ i).sub (hev t₂ i)).norm continuous_const
  exact h1.inter (h2.inter h3)

/-- Completeness of `velBall v₀ m T hT` inside `VelMap N d T`. -/
lemma isComplete_velBall {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (m T : ℝ) (hT : 0 ≤ T) : IsComplete (velBall v₀ m T hT) :=
  (isClosed_velBall v₀ m T hT).isComplete

/-- Constant velocity map equal to `v₀ · 0` on `[0, T]`. -/
noncomputable def constVelMap {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) : VelMap N d T :=
  BoundedContinuousFunction.const _ fun i ↦ v₀ i 0

/-- `constVelMap v₀ T` belongs to `velBall v₀ m T hT` whenever `v₀ ∈ V_s^0` and `0 ≤ s ≤ m`. -/
lemma constVelMap_mem_velBall {N d : ℕ} {s m T : ℝ}
    {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hT : 0 ≤ T) (hv₀ : InVelSpace s 0 v₀) : constVelMap v₀ T ∈ velBall v₀ m T hT := by
  refine ⟨fun _ ↦ rfl, fun i _ ↦ (hv₀.norm_le i le_rfl).trans hsm, fun i t₁ t₂ ↦ ?_⟩
  simp only [constVelMap, BoundedContinuousFunction.const_apply, sub_self, norm_zero]
  exact mul_nonneg (mul_nonneg zero_le_two (hs0.trans hsm)) (abs_nonneg _)

/-- Extension of `ω : VelMap N d T` to `ℝ`, agreeing with `v₀` on `(-∞, 0]` and clamped past `T`. -/
noncomputable def extVel {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T) (i : Fin N) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if t ≤ 0 then v₀ i t else ω (clampIcc hT t) i

/-- Evaluation of `extVel` on `(-∞, 0]` recovers `v₀`. -/
lemma extVel_of_nonpos {N d : ℕ} (v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    {T t : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T) (i : Fin N) (ht : t ≤ 0) :
    extVel v₀ hT ω i t = v₀ i t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `extVel` on `[0, T]` for `ω ∈ velBall` agrees with `ω`. -/
lemma extVel_of_mem_Icc {N d : ℕ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {m T : ℝ} {hT : 0 ≤ T} {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : extVel v₀ hT ω i t = ω ⟨t, ht⟩ i := by
  by_cases ht0 : t ≤ 0
  · obtain rfl : t = 0 := le_antisymm ht0 ht.1
    exact (extVel_of_nonpos v₀ hT ω i le_rfl).trans (hω.1 i).symm
  · rw [extVel, ite_eq_right_iff.mpr fun h ↦ absurd h ht0, clampIcc_of_mem hT ht]

/-- Continuity of `extVel v₀ hT ω i` on `ℝ` when `ω ∈ velBall`. -/
lemma continuous_extVel {N d : ℕ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {m T : ℝ} {hT : 0 ≤ T} (hv₀ : ∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0))
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N) :
    Continuous (extVel v₀ hT ω i) := by
  have h1 : ContinuousOn (extVel v₀ hT ω i) (Iic 0) :=
    (hv₀ i).congr fun t ht ↦ extVel_of_nonpos v₀ hT ω i ht
  have h2_fn : Continuous fun t : ℝ ↦ ω (clampIcc hT t) i :=
    (continuous_apply i).comp (ω.continuous.comp (continuous_clampIcc hT))
  have h2 : ContinuousOn (extVel v₀ hT ω i) (Ici 0) := h2_fn.continuousOn.congr fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · dsimp only
      exact (extVel_of_nonpos v₀ hT ω i le_rfl).trans
        (by rw [clampIcc_of_mem hT (left_mem_Icc.mpr hT), hω.1 i])
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  rw [← continuousOn_univ, ← Iic_union_Ici]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- Membership `extVel v₀ hT ω ∈ V_m^T` for `ω ∈ velBall v₀ m T hT`. -/
lemma extVel_inVelSpace {N d : ℕ} {s m T : ℝ}
    {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T} {ω : VelMap N d T}
    (hsm : s ≤ m) (hv₀ : InVelSpace s 0 v₀) (hω : ω ∈ velBall v₀ m T hT) :
    InVelSpace m T (extVel v₀ hT ω) := by
  refine ⟨fun i ↦ (continuous_extVel hv₀.continuousOn hω i).continuousOn, fun i t _ ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [extVel_of_nonpos v₀ hT ω i ht0]; exact (hv₀.norm_le i ht0).trans hsm
  · rw [extVel, ite_eq_right_iff.mpr fun h ↦ absurd h ht0]; exact hω.2.1 i (clampIcc hT t)

/-- `2m`-Lipschitz bound on `extVel` over `[0, T]` for `ω ∈ velBall`. -/
lemma extVel_norm_sub_le {N d : ℕ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {m T : ℝ} {hT : 0 ≤ T} {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖extVel v₀ hT ω i t₁ - extVel v₀ hT ω i t₂‖ ≤ 2 * m * |t₁ - t₂| := by
  rw [extVel_of_mem_Icc hω i ht₁, extVel_of_mem_Icc hω i ht₂]; exact hω.2.2 i ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩

/-- Position trajectory `ξ_i(t) = x₀ i 0 + ∫_0^t extVel(u) du` generated by `ω : VelMap N d T`. -/
noncomputable def extPos {N d : ℕ}
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x₀ i 0 + ∫ u in (0 : ℝ)..t, extVel v₀ hT ω i u

/-- Unfolding lemma for `extPos`. -/
lemma extPos_def {N d : ℕ}
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i : Fin N) (t : ℝ) :
    extPos x₀ v₀ hT ω i t = x₀ i 0 + ∫ u in (0 : ℝ)..t, extVel v₀ hT ω i u := by
  rfl

/-- `extPos` agrees with compatible initial positions `x₀` on `(-∞, 0]`. -/
lemma extPos_of_nonpos {N d : ℕ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hic : IsCompatibleIC x₀ v₀) (ω : VelMap N d T) (i : Fin N) {t : ℝ} (ht : t ≤ 0) :
    extPos x₀ v₀ hT ω i t = x₀ i t := by
  rw [extPos, hic.pos_eq i ht]
  exact congrArg (x₀ i 0 + ·) (intervalIntegral.integral_congr fun u hu ↦
    extVel_of_nonpos v₀ hT ω i (by rw [uIcc_of_ge ht] at hu; exact hu.2))

/-- Differentiability `HasDerivAt (extPos ...) (extVel ... t) t` for all `t : ℝ`. -/
lemma extPos_hasDerivAt {N d : ℕ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {m T : ℝ} {hT : 0 ≤ T}
    (hv₀ : ∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0)) {ω : VelMap N d T}
    (hω : ω ∈ velBall v₀ m T hT) (i : Fin N) (t : ℝ) :
    HasDerivAt (extPos x₀ v₀ hT ω i) (extVel v₀ hT ω i t) t :=
  have hc := continuous_extVel hv₀ hω i
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ t))
    hc.continuousAt).const_add (x₀ i 0)

/-- Continuity of `extPos` on `(-∞, T]`. -/
lemma extPos_continuousOn {N d : ℕ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {m T : ℝ} {hT : 0 ≤ T}
    (hv₀ : ∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0)) {ω : VelMap N d T}
    (hω : ω ∈ velBall v₀ m T hT) (i : Fin N) : ContinuousOn (extPos x₀ v₀ hT ω i) (Iic T) :=
  (continuous_iff_continuousAt.mpr
    fun t ↦ (extPos_hasDerivAt hv₀ hω i t).continuousAt).continuousOn

/-- Global `m`-Lipschitz continuity of `extPos` on `(-∞, T]`. -/
lemma extPos_lip {N d : ℕ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {s m T : ℝ} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N) :
    ∀ u ≤ T, ∀ w ≤ T, ‖extPos x₀ v₀ hT ω i u - extPos x₀ v₀ hT ω i w‖ ≤ m * |u - w| :=
  norm_sub_le_of_ic_hasDerivWithinAt (v := extVel v₀ hT ω i) hT
    (fun u hu w hw ↦ by
      rw [extPos_of_nonpos hT hic ω i hu, extPos_of_nonpos hT hic ω i hw]
      exact (hic.norm_pos_sub_le hv₀ i hu hw).trans (mul_le_mul_of_nonneg_right hsm (abs_nonneg _)))
    (fun u _ ↦ (extPos_hasDerivAt hv₀.continuousOn hω i u).hasDerivWithinAt)
    fun u hu ↦ (extVel_inVelSpace hsm hv₀ hω).norm_le i hu.2

/-- Stability bound `‖extPos ω i r - extPos κ i r‖ ≤ max r 0 * dist ω κ` for `r ≤ T`. -/
lemma extPos_sub_norm_le {N d : ℕ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {m T : ℝ} {hT : 0 ≤ T}
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : ∀ i : Fin N, ContinuousOn (v₀ i) (Iic 0))
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i : Fin N) {r : ℝ} (hr : r ≤ T) :
    ‖extPos x₀ v₀ hT ω i r - extPos x₀ v₀ hT κ i r‖ ≤ max r 0 * dist ω κ := by
  by_cases hr0 : r ≤ 0
  · rw [extPos_of_nonpos hT hic ω i hr0, extPos_of_nonpos hT hic κ i hr0, sub_self, norm_zero]
    exact mul_nonneg (le_max_right _ _) dist_nonneg
  · have hrp : 0 < r := not_le.mp hr0
    have h1 := (continuous_extVel hv₀ hω i).intervalIntegrable (μ := volume) 0 r
    have h2 := (continuous_extVel hv₀ hκ i).intervalIntegrable (μ := volume) 0 r
    rw [extPos, extPos, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2,
      max_eq_left hrp.le]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := r) (f := fun u ↦ extVel v₀ hT ω i u - extVel v₀ hT κ i u) (C := dist ω κ)
      fun u hu ↦ by
        rw [uIoc_of_le hrp.le] at hu
        have hu_mem : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2.trans hr⟩
        rw [extVel_of_mem_Icc hω i hu_mem, extVel_of_mem_Icc hκ i hu_mem]
        exact (dist_le_pi_dist (ω (⟨u, hu_mem⟩ : Set.Icc 0 T)) _ i).trans
          (BoundedContinuousFunction.dist_coe_le_dist (⟨u, hu_mem⟩ : Set.Icc 0 T))
    rwa [sub_zero, abs_of_nonneg hrp.le, mul_comm (dist ω κ) r] at hle

/-- Pointwise evaluation bound `‖extVel ω i r - extVel κ i r‖ ≤ dist ω κ` on `[0, T]`. -/
lemma velBall_dist_apply {N d : ℕ} {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {m T : ℝ} {hT : 0 ≤ T} {ω κ : VelMap N d T}
    (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i : Fin N) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖extVel v₀ hT ω i r - extVel v₀ hT κ i r‖ ≤ dist ω κ := by
  rw [extVel_of_mem_Icc hω i hr, extVel_of_mem_Icc hκ i hr]
  exact (dist_le_pi_dist (ω ⟨r, hr⟩) (κ ⟨r, hr⟩) i).trans
    (BoundedContinuousFunction.dist_coe_le_dist (⟨r, hr⟩ : Set.Icc (0 : ℝ) T))

/-- State-dependent delay `τ_{ij}^ω(r)` induced by `extPos x₀ v₀ hT ω`. -/
@[expose] noncomputable def delayOfVel {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i j : Fin N) (r : ℝ) : ℝ :=
  delayTime c (extPos x₀ v₀ hT ω j) (extPos x₀ v₀ hT ω i r) r

/-- Unfolding lemma for `delayOfVel`. -/
lemma delayOfVel_def {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i j : Fin N) (r : ℝ) :
    delayOfVel c x₀ v₀ hT ω i j r =
      delayTime c (extPos x₀ v₀ hT ω j) (extPos x₀ v₀ hT ω i r) r := by
  rfl

/-- Retarded evaluation time `u_{ij}^ω(r) = r - τ_{ij}^ω(r)`. -/
@[expose] noncomputable def subDelayOfVel {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i j : Fin N) (r : ℝ) : ℝ :=
  r - delayOfVel c x₀ v₀ hT ω i j r

/-- Unfolding lemma for `subDelayOfVel`. -/
lemma subDelayOfVel_def {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i j : Fin N) (r : ℝ) :
    subDelayOfVel c x₀ v₀ hT ω i j r = r - delayOfVel c x₀ v₀ hT ω i j r := by
  rfl

/-- Self-retarded time satisfies `subDelayOfVel ... i i r = r`. -/
lemma subDelayOfVel_self {N d : ℕ} {c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hmc : m < c) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N)
    {r : ℝ} (hr : r ≤ T) : subDelayOfVel c x₀ v₀ hT ω i i r = r := by
  have hself : delayOfVel c x₀ v₀ hT ω i i r = 0 := delayTime_self hmc fun u hu w hw ↦
    extPos_lip hsm hic hv₀ hω i u (hu.trans hr) w (hw.trans hr)
  dsimp only [subDelayOfVel]; rw [hself, sub_zero]

/-- Continuity on `[0, T]` of `subDelayOfVel` and the delayed interaction weight and velocity. -/
lemma continuousOn_subDelay_parts {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hψ : IsInfluenceFn ψ Lψ) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N) :
    ContinuousOn (subDelayOfVel c x₀ v₀ hT ω i j) (Set.Icc 0 T) ∧
      ContinuousOn (fun r ↦ ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) -
          extPos x₀ v₀ hT ω i r‖) (Set.Icc 0 T) ∧
      ContinuousOn (fun r ↦ extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r))
        (Set.Icc 0 T) := by
  have hxi : ContinuousOn (extPos x₀ v₀ hT ω i) (Set.Icc 0 T) :=
    (extPos_continuousOn (x₀ := x₀) hv₀.continuousOn hω i).mono Icc_subset_Iic_self
  have hdel := continuousOn_delayTime (S := Set.Icc 0 T) (T := T) Icc_subset_Iic_self hmc
    (extPos_lip hsm hic hv₀ hω j) hxi
  have hmaps : MapsTo (subDelayOfVel c x₀ v₀ hT ω i j) (Set.Icc 0 T) (Iic T) :=
    fun r hr ↦ (sub_delayTime_le c _ _ r).trans hr.2
  have hu : ContinuousOn (subDelayOfVel c x₀ v₀ hT ω i j) (Set.Icc 0 T) :=
    continuousOn_id.sub hdel.1
  refine ⟨hu, hψ.continuous_comp_norm.comp_continuousOn (hdel.2.sub hxi),
    (continuous_extVel hv₀.continuousOn hω j).continuousOn.comp hu hmaps⟩

/-- Fundamental theorem of calculus on `[0, T]` for continuous integrands. -/
lemma integral_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {T r : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T))
    (hr : r ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (g r) (Set.Icc 0 T) r := by
  rcases eq_or_lt_of_le hT with rfl | hTp
  · obtain rfl : r = 0 := le_antisymm hr.2 hr.1
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    intro s hs; simpa using mem_of_mem_nhds hs
  · have hint : IntervalIntegrable g volume 0 r :=
      (hg.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · have hstr : StronglyMeasurableAtFilter g (𝓝[>] (0 : ℝ)) volume :=
        ⟨Set.Icc 0 T, Icc_mem_nhdsGT hTp, hg.aestronglyMeasurable measurableSet_Icc⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) hint hstr
        ((hg 0 hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hTp))).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with rfl | hrT
      · have hstr : StronglyMeasurableAtFilter g (𝓝[≤] r) volume :=
          ⟨Set.Icc 0 r, Icc_mem_nhdsLE hTp, hg.aestronglyMeasurable measurableSet_Icc⟩
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic r) hint hstr
          ((hg r hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hTp))).mono Icc_subset_Iic_self
      · have hmem : Set.Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr0 hrT
        have hstr : StronglyMeasurableAtFilter g (𝓝 r) volume :=
          ⟨Set.Icc 0 T, hmem, hg.aestronglyMeasurable measurableSet_Icc⟩
        exact (intervalIntegral.integral_hasDerivAt_right hint hstr
          ((hg r hr).continuousAt hmem)).hasDerivWithinAt

/-- Unnormalized interaction sum inside the Picard operator `\Upsilon_i[\omega]`. -/
noncomputable def picardIntegrand {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i : Fin N) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N,
    ψ ‖extPos x₀ v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
      (extVel v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r)

/-- Unfolding lemma for `picardIntegrand`. -/
lemma picardIntegrand_def {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (ω : VelMap N d T)
    (i : Fin N) (r : ℝ) :
    picardIntegrand ψ c x₀ v₀ hT ω i r = ∑ j : Fin N,
      ψ ‖extPos x₀ v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
        (extVel v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r) := by
  rfl

/-- Continuity of `picardIntegrand` on `[0, T]`. -/
lemma continuousOn_picardIntegrand {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hψ : IsInfluenceFn ψ Lψ) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N) :
    ContinuousOn (picardIntegrand ψ c x₀ v₀ hT ω i) (Set.Icc 0 T) := by
  have hterm : ∀ j : Fin N, ContinuousOn
      (fun r ↦ ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) -
          extPos x₀ v₀ hT ω i r‖ •
        (extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r))
      (Set.Icc 0 T) := fun j ↦
    have hp := continuousOn_subDelay_parts hψ hsm hmc hic hv₀ hω i j
    hp.2.1.smul (hp.2.2.sub (continuous_extVel hv₀.continuousOn hω i).continuousOn)
  change ContinuousOn (fun r ↦ ∑ j : Fin N, _) (Set.Icc 0 T)
  refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun a S ha ih ↦ ?_
  exact ((hterm a).add ih).congr fun r _ ↦ Finset.sum_insert ha

/-- Uniform bound `‖(1 / (N - 1)) • picardIntegrand ...‖ ≤ 2 * m` on `[0, T]`. -/
lemma norm_picardIntegrand_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i : Fin N)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖(1 / ((N : ℝ) - 1)) • picardIntegrand ψ c x₀ v₀ hT ω i r‖ ≤ 2 * m := by
  have hm0 : 0 ≤ m := hs0.trans hsm
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · have : N = 0 := by omega
    subst this; exact Fin.elim0 i
  · simp only [Nat.cast_one, sub_self, div_zero, zero_smul, norm_zero]; positivity
  · have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hself := subDelayOfVel_self hsm hmc hic hv₀ hω i hr.2
    dsimp only [subDelayOfVel] at hself
    have hsum : picardIntegrand ψ c x₀ v₀ hT ω i r = ∑ j ∈ Finset.univ.erase i,
        ψ ‖extPos x₀ v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
          (extVel v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r) := by
      rw [picardIntegrand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp [hself]
    have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hN1.le), hsum]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * m) fun j _ ↦ ?_).trans_eq
        (by rw [nsmul_eq_mul, hcard]))) (div_nonneg zero_le_one hN1.le)).trans_eq
      (by field_simp [hN1.ne'])
    rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
    have hdiff : ‖extVel v₀ hT ω j (r - delayOfVel c x₀ v₀ hT ω i j r) -
        extVel v₀ hT ω i r‖ ≤ 2 * m := ((norm_sub_le _ _).trans (add_le_add
      ((extVel_inVelSpace hsm hv₀ hω).norm_le j ((sub_delayTime_le c _ _ r).trans hr.2))
      ((extVel_inVelSpace hsm hv₀ hω).norm_le i hr.2))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right (hψ.le_one (norm_nonneg _)) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hdiff)

/-- Local Picard operator `\Upsilon` on `VelMap N d T` (`\eqref{Picard}`). -/
noncomputable def picardOp {N d : ℕ} (ψ : ℝ → ℝ) {Lψ c s m T : ℝ}
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) (ω : VelMap N d T) :
    VelMap N d T := by
  classical
  exact if hω : ω ∈ velBall v₀ m T hT then
    BoundedContinuousFunction.mkOfCompact ⟨fun t i ↦ v₀ i 0 +
      (1 / ((N : ℝ) - 1)) • ∫ r in (0 : ℝ)..(t : ℝ), picardIntegrand ψ c x₀ v₀ hT ω i r, by
      refine continuous_pi fun i ↦ continuous_const.add ?_
      have hint_T : IntervalIntegrable (picardIntegrand ψ c x₀ v₀ hT ω i) volume 0 T :=
        ((continuousOn_picardIntegrand hψ hsm hmc hic hv₀ hω i).mono
          (by rw [uIcc_of_le hT])).intervalIntegrable
      have hpr : ContinuousOn
          (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, picardIntegrand ψ c x₀ v₀ hT ω i r) (Set.Icc 0 T) := by
        simpa only [uIcc_of_le hT] using
          intervalIntegral.continuousOn_primitive_interval' hint_T left_mem_uIcc
      exact (continuousOn_iff_continuous_domRestrict.mp hpr).const_smul (1 / ((N : ℝ) - 1))⟩
  else constVelMap v₀ T

/-- Pointwise evaluation formula for `picardOp` on `velBall`. -/
lemma picardOp_apply {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) {ω : VelMap N d T}
    (hω : ω ∈ velBall v₀ m T hT) (t : Set.Icc (0 : ℝ) T) (i : Fin N) :
    picardOp ψ x₀ v₀ hT hψ hsm hmc hic hv₀ ω t i =
      v₀ i 0 + (1 / ((N : ℝ) - 1)) •
        ∫ r in (0 : ℝ)..(t : ℝ), picardIntegrand ψ c x₀ v₀ hT ω i r := by
  classical rw [picardOp, dite_eq_left hω]; rfl

/-- Self-mapping of `picardOp` on `velBall v₀ m T hT` when `T ≤ (m - s) / (2 * m)`. -/
lemma picardOp_mapsTo {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hTm : T ≤ (m - s) / (2 * m)) (hm_pos : 0 < m)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    MapsTo (picardOp ψ x₀ v₀ hT hψ hsm hmc hic hv₀) (velBall v₀ m T hT) (velBall v₀ m T hT) := by
  intro ω hω
  refine ⟨fun i ↦ by simp [picardOp_apply hT hψ hsm hmc hic hv₀ hω],
    fun i t ↦ ?_, fun i t₁ t₂ ↦ ?_⟩
  · rw [picardOp_apply hT hψ hsm hmc hic hv₀ hω, ← intervalIntegral.integral_smul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := 2 * m) fun r hr ↦ norm_picardIntegrand_le hψ hs0 hsm hmc hic hv₀ hω i
        (by rw [uIoc_of_le t.2.1] at hr; exact ⟨hr.1.le, hr.2.trans t.2.2⟩)
    rw [sub_zero, abs_of_nonneg t.2.1] at hle
    have h2mT : 2 * m * T ≤ m - s := (le_div_iff₀' (by positivity)).mp hTm
    calc
      ‖v₀ i 0 + ∫ r in (0 : ℝ)..(t : ℝ),
          (1 / ((N : ℝ) - 1)) • picardIntegrand ψ c x₀ v₀ hT ω i r‖
          ≤ ‖v₀ i 0‖ + ‖∫ r in (0 : ℝ)..(t : ℝ),
              (1 / ((N : ℝ) - 1)) • picardIntegrand ψ c x₀ v₀ hT ω i r‖ := norm_add_le _ _
      _ ≤ s + 2 * m * (t : ℝ) := add_le_add (hv₀.norm_le i le_rfl) hle
      _ ≤ s + 2 * m * T := add_le_add le_rfl (mul_le_mul_of_nonneg_left t.2.2 (by positivity))
      _ ≤ m := by linarith
  · rw [picardOp_apply hT hψ hsm hmc hic hv₀ hω, picardOp_apply hT hψ hsm hmc hic hv₀ hω,
      add_sub_add_left_eq_sub, ← smul_sub]
    have hint_T : IntervalIntegrable (picardIntegrand ψ c x₀ v₀ hT ω i) volume 0 T :=
      ((continuousOn_picardIntegrand hψ hsm hmc hic hv₀ hω i).mono
        (by rw [uIcc_of_le hT])).intervalIntegrable
    rw [intervalIntegral.integral_interval_sub_left
      (hint_T.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact t₁.2)))
      (hint_T.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact t₂.2))),
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      norm_picardIntegrand_le hψ hs0 hsm hmc hic hv₀ hω i
        ⟨(le_min t₂.2.1 t₁.2.1).trans hr.1.le, hr.2.trans (max_le t₂.2.2 t₁.2.2)⟩

end VelBallAndPicard

end Papers.arxiv_2112_12806
