module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12597.Estimator
public import Papers.arxiv_2105_12597.Mixing

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Compactness.Compact
import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributed Zeroth-Order Stochastic Optimization: Lipschitz Convex Convergence

Convergence rate analysis for distributed single-point zeroth-order stochastic optimization of
non-smooth Lipschitz convex objectives over time-varying networks with uniform spherical
perturbations and constant step-sizes for Wenjie Li and Mohamad Assaad, *Distributed Zeroth-Order
Stochastic Optimization in Time-varying Networks* (`arXiv:2105.12597v1`), under standard Lean
axioms.

## Source correspondence

* Section V (`arxiv_siam.tex`, lines 616–635): `avgLipschitz`, `lipschitzNetQuad`, `optStepAlpha`,
  `optStepBeta`, `expected_globalCost_sub_le_lipschitz_rate`,
  `exists_intended_domain_lipschitzConvex`.
* Section V.A & Appendices G–H (`arxiv_siam.tex`, lines 661–736, 1144–1251):
  `abs_smoothedLocalCost_sub_le`,
  `expected_globalCost_sub_le_smoothed_regret`, `smoothed_regret_le_const_step`,
  `exists_isMinOn_smoothedGlobalCost_ballErodedSet`,
  `expected_globalCost_sub_le_lipschitz_parametric`, `optStep_pos_and_amgm`,
  `optStep_residual_eq_and_le`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory
  TauCeti.Probability Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

private abbrev Euc (M : ℕ) := EuclideanSpace ℝ (Fin M)
private abbrev netQuadTwo (N τ : ℕ) (a : ℝ) : ℝ := 14 + 10 * (N : ℝ) * nedicRho N τ a *
  (nedicEta N τ a / (1 - nedicEta N τ a)) +
  2 * ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2

/-! ### 1. Public Constants, Optimal Step-Sizes, and Ball-Smoothing Gap -/

/-- Node-averaged Lipschitz constant `ℓ = N⁻¹ * ∑ i, ℓ_i` (`arxiv_siam.tex`, line 1155). -/
def avgLipschitz {N : ℕ} (ℓ : Fin N → ℝ≥0) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, (ℓ i : ℝ)

/-- Definitional unfolding of `avgLipschitz`. -/
theorem avgLipschitz_def {N : ℕ} :
    avgLipschitz (N := N) = fun ℓ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (ℓ i : ℝ) := by rfl

@[simp, grind =] theorem avgLipschitz_apply {N : ℕ} (ℓ : Fin N → ℝ≥0) :
    avgLipschitz ℓ = (N : ℝ)⁻¹ * ∑ i : Fin N, (ℓ i : ℝ) := by rfl

/-- Nonnegativity of `avgLipschitz ℓ`. -/
theorem avgLipschitz_nonneg {N : ℕ} (ℓ : Fin N → ℝ≥0) : 0 ≤ avgLipschitz ℓ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sum_nonneg fun i _ ↦ NNReal.coe_nonneg (ℓ i))

/-- Network mixing quadratic factor `7 + 5 * N * ρ * (η / (1 - η)) + (N * ρ * (η / (1 - η))) ^ 2`
appearing in the Lipschitz convex step-size and rate bounds (`arxiv_siam.tex`, lines 623, 696). -/
def lipschitzNetQuad (N τ : ℕ) (a : ℝ) : ℝ :=
  7 + 5 * (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) +
    ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2

/-- Definitional unfolding of `lipschitzNetQuad`. -/
theorem lipschitzNetQuad_def (N τ : ℕ) (a : ℝ) : lipschitzNetQuad N τ a = 7 + 5 * (N : ℝ) *
    nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) +
    ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2 := by rfl

/-- Strict positivity of `lipschitzNetQuad N τ a` via square completion. -/
theorem lipschitzNetQuad_pos (N τ : ℕ) (a : ℝ) : 0 < lipschitzNetQuad N τ a := by
  rw [lipschitzNetQuad_def]; linarith [sq_nonneg
    ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) + 5 / 2)]

/-- Optimal constant gradient step-size `α*` (`arxiv_siam.tex`, line 623). -/
def optStepAlpha (N τ M : ℕ) (a R C ℓ_avg : ℝ) (T : ℕ) : ℝ := Real.sqrt (2 * Real.sqrt 2 *
  (M : ℝ) * R ^ 3 / (C * ℓ_avg * Real.sqrt (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(3 : ℝ) / 4)

/-- Definitional unfolding of `optStepAlpha`. -/
theorem optStepAlpha_def (N τ M : ℕ) (a R C ℓ_avg : ℝ) : optStepAlpha N τ M a R C ℓ_avg =
    fun (T : ℕ) ↦ Real.sqrt (2 * Real.sqrt 2 * (M : ℝ) * R ^ 3 /
      (C * ℓ_avg * Real.sqrt (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(3 : ℝ) / 4) := by rfl

@[simp, grind =] theorem optStepAlpha_apply (N τ M : ℕ) (a R C ℓ_avg : ℝ) (T : ℕ) :
    optStepAlpha N τ M a R C ℓ_avg T = Real.sqrt (2 * Real.sqrt 2 * (M : ℝ) * R ^ 3 /
      (C * ℓ_avg * Real.sqrt (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(3 : ℝ) / 4) := by rfl

/-- Optimal constant smoothing radius `β*` (`arxiv_siam.tex`, line 624). -/
def optStepBeta (N τ M : ℕ) (a R C ℓ_avg : ℝ) (T : ℕ) : ℝ := Real.sqrt ((M : ℝ) * R * C / ℓ_avg *
  Real.sqrt (14 + 10 * (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) + 2 *
    ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) *
  (T : ℝ) ^ (-(1 : ℝ) / 4)

/-- Definitional unfolding of `optStepBeta`. -/
theorem optStepBeta_def (N τ M : ℕ) (a R C ℓ_avg : ℝ) : optStepBeta N τ M a R C ℓ_avg =
    fun (T : ℕ) ↦ Real.sqrt ((M : ℝ) * R * C / ℓ_avg * Real.sqrt (14 + 10 * (N : ℝ) *
      nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) + 2 * ((N : ℝ) * nedicRho N τ a *
        (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) * (T : ℝ) ^ (-(1 : ℝ) / 4) := by rfl

@[simp, grind =] theorem optStepBeta_apply (N τ M : ℕ) (a R C ℓ_avg : ℝ) (T : ℕ) :
    optStepBeta N τ M a R C ℓ_avg T = Real.sqrt ((M : ℝ) * R * C / ℓ_avg * Real.sqrt (14 + 10 *
      (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) + 2 * ((N : ℝ) *
        nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) *
      (T : ℝ) ^ (-(1 : ℝ) / 4) := by rfl

/-- Pointwise Lipschitz approximation bound `|smoothedLocalCost β f_i x - f_i x| ≤ ℓ_i * β` on
`ballErodedSet K β` (`arxiv_siam.tex`, lines 1168–1177). -/
theorem abs_smoothedLocalCost_sub_le {M : ℕ} {K : Set (EuclideanSpace ℝ (Fin M))}
    (hK : Convex ℝ K) {ℓ_i : ℝ≥0} {f_i : EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_lip : LipschitzOnWith ℓ_i f_i K) {β : ℝ} (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin M)} (hx : x ∈ ballErodedSet K β) :
    |smoothedLocalCost β f_i x - f_i x| ≤ (ℓ_i : ℝ) * β := by
  have hxK := ballErodedSet_subset K β hx
  rw [(smoothedLocalCost_eq_ballSmoothedFun_extend hK hf_lip hx).1,
    ← convexLipschitzExtend_eq_of_mem hf_lip hxK, mul_comm]
  exact abs_ballSmoothedFun_sub_le (lipschitzWith_convexLipschitzExtend ⟨x, hxK⟩ hf_lip) hβ x

/-! ### 2. Smoothed Approximation Error and Regret Decomposition -/

private lemma ae_norm_eq_one_of_map_sphere {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} {ν_it : Ω → Euc M} (hν : Measurable ν_it)
    (hlaw : μP.map ν_it = (uniformSphereMeasure (Euc M)).map Subtype.val) :
    ∀ᵐ ω ∂μP, ‖ν_it ω‖ = 1 := by
  have hs : MeasurableSet {v : Euc M | ‖v‖ = (1 : ℝ)} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [← ae_map_iff hν.aemeasurable hs, hlaw, ae_map_iff measurable_subtype_coe.aemeasurable hs]
  exact Eventually.of_forall norm_eq_of_mem_sphere

private lemma integrable_comp_lipschitz_of_bdd {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] {L : ℝ≥0} {g : Euc M → ℝ} (hg : LipschitzWith L g)
    {X : Ω → Euc M} (hX : Measurable X) {B : ℝ} (hB : ∀ ω, ‖X ω‖ ≤ B) :
    Integrable (fun ω ↦ g (X ω)) μP :=
  Integrable.of_bound (hg.continuous.measurable.comp hX).aestronglyMeasurable
    (|g 0| + (L : ℝ) * max B 0) (Eventually.of_forall fun ω ↦ by
      have hd := hg.dist_le_mul (X ω) 0; rw [Real.dist_eq, dist_zero_right] at hd
      rw [Real.norm_eq_abs]; linarith [abs_add_le (g 0) (g (X ω) - g 0),
        show |g 0 + (g (X ω) - g 0)| = |g (X ω)| by ring_nf,
        mul_le_mul_of_nonneg_left ((hB ω).trans (le_max_left B 0)) (NNReal.coe_nonneg L)])

private lemma sum_Icc_sub_succ (d : ℕ → ℝ) :
    ∀ T, ∑ t ∈ Icc 1 T, (d t - d (t + 1)) = d 1 - d (T + 1)
  | 0 | 1 => by simp
  | T + 2 => by rw [sum_Icc_succ_top (by omega), sum_Icc_sub_succ d (T + 1)]; ring

section TrajectoryAnalysis

variable {N τ M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μP : Measure Ω} [IsProbabilityMeasure μP] {a R α β C : ℝ}
  {A : ℕ → Matrix (Fin N) (Fin N) ℝ} {K : Set (EuclideanSpace ℝ (Fin M))}
  {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ} {μξ : Fin N → Measure Ξ}
  {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ} {ℓ : Fin N → ℝ≥0}
  {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}

private lemma ballIter_facts (hN : 2 ≤ N) (ha : 0 < a) (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ
    (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i) (hA_lb : ∀ s (i j : Fin N), 0 < A s i j →
    a ≤ A s i j) (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hKc : IsClosed K)
    (hK : Convex ℝ K) (hα : 0 ≤ α) (hβ : 0 < β) (h0 : (0 : Euc M) ∈ ballErodedSet K β)
    (hKb : ∀ x ∈ K, ‖x‖ ≤ R) (hFm : ∀ i, Measurable (Function.uncurry (F i)))
    (hFb : ∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ C) (hfl : ∀ i, LipschitzOnWith (ℓ i) (f i) K)
    (hνm : ∀ i s, Measurable (ν i s)) (hξm : ∀ i s, Measurable (ξ i s))
    (hνu : ∀ i s, ∀ᵐ ω ∂μP, ‖ν i s ω‖ = 1) : (0 : Euc M) ∈ K ∧ 0 ≤ C ∧
    (∀ {t}, 1 ≤ t → ∀ ω i, dzoscoBallIter K A F α β ν ξ t ω i ∈ ballErodedSet K β) ∧
    (∀ t i, Measurable (fun ω ↦ dzoscoBallIter K A F α β ν ξ t ω i)) ∧ (∀ {t}, 1 ≤ t → ∀ i,
      Integrable (fun ω ↦ smoothedLocalCost β (f i) (dzoscoBallIter K A F α β ν ξ t ω i)) μP) ∧
    (∀ {t}, 1 ≤ t → ∀ᵐ ω ∂μP, ∀ j : Fin N, ‖dzoscoBallIter K A F α β ν ξ t ω j -
      nodeAvg (dzoscoBallIter K A F α β ν ξ) t ω‖ ≤ disagreementBoundConst N τ a C α β) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra! h; have h1 : μP Set.univ = 1 := measure_univ
    simp [Set.eq_empty_of_isEmpty Set.univ] at h1
  have h0K := ballErodedSet_subset K β h0
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFb ⟨0, by omega⟩ 0 h0K (ξ ⟨0, by omega⟩ 0 ω₀))
  have hmem : ∀ {t}, 1 ≤ t → ∀ ω i, dzoscoBallIter K A F α β ν ξ t ω i ∈ ballErodedSet K β :=
    fun ht ω i ↦ (dzoscoBallIter_mem_and_query_mem hKc hK h0 A F α ν ξ ht ω i).1
  have hm : ∀ t i, Measurable (fun ω ↦ dzoscoBallIter K A F α β ν ξ t ω i) := fun t i ↦ by
    rw [dzoscoBallIter_def]
    exact measurable_dzoscoIter _ A hFm _ _ (fun j s _ _ ↦ hνm j s) (fun j s _ _ ↦ hξm j s) i
  refine ⟨h0K, hC, hmem, hm, fun {t} ht i ↦ ?_, fun {t} ht ↦ ?_⟩
  · rw [show (fun ω ↦ smoothedLocalCost β (f i) (dzoscoBallIter K A F α β ν ξ t ω i)) = fun ω ↦
        ballSmoothedFun β (convexLipschitzExtend K (ℓ i) (f i)) (dzoscoBallIter K A F α β ν ξ t
          ω i) from funext fun ω ↦
      (smoothedLocalCost_eq_ballSmoothedFun_extend hK (hfl i) (hmem ht ω i)).1]
    exact integrable_comp_lipschitz_of_bdd (lipschitzWith_ballSmoothedFun
      (lipschitzWith_convexLipschitzExtend ⟨0, h0K⟩ (hfl i)) β) (hm t i) fun ω ↦
      hKb _ (ballErodedSet_subset K β (hmem ht ω i))
  · exact (ae_all_iff.mpr fun j ↦ (ae_ball_iff (Finset.countable_toSet (Icc 1 t))).mpr
      fun s _ ↦ hνu j s).mono fun ω hω j ↦ norm_dzoscoBallIter_sub_nodeAvg_le_const hN ha hA_ds
        hA_diag hA_lb hA_conn hKc hK hC hα hβ h0 hFb ht (fun u s hs ↦ hω u s (mem_Icc.mpr
          ⟨(mem_Icc.mp hs).1, by have := (mem_Icc.mp hs).2; omega⟩)) j

omit mΩ [MeasurableSpace Ξ] in
private lemma step_one_proj_bound {δ : ℝ} {t : ℕ} {θ_tilde_star : Euc M} (hN1 : 1 ≤ N)
    (hN_ne : (N : ℝ) ≠ 0) (hA : A t ∈ doublyStochastic ℝ (Fin N)) (hKc : IsClosed K)
    (hK : Convex ℝ K) (hα : 0 < α) (hβ : 0 < β) (h0 : (0 : Euc M) ∈ ballErodedSet K β)
    (hFb : ∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ C) (hθ_tilde : θ_tilde_star ∈ ballErodedSet K β)
    (ht1 : 1 ≤ t) {ω : Ω} (hω : ∀ i, ‖ν i t ω‖ = 1) (hdis_j : ∀ j,
    ‖dzoscoBallIter K A F α β ν ξ t ω j - nodeAvg (dzoscoBallIter K A F α β ν ξ) t ω‖ ≤ δ) :
    let θ := dzoscoBallIter K A F α β ν ξ; let Y := nodeAvg θ t ω - θ_tilde_star
    let g_hat := fun i ↦ singlePointGradEst (F i) β (θ t ω i) (ν i t ω) (ξ i t ω)
    ∑ i : Fin N, ‖θ (t + 1) ω i - θ_tilde_star‖ ^ 2 ≤ ∑ i : Fin N, ‖θ t ω i - θ_tilde_star‖ ^ 2 +
      (2 * (N : ℝ) * δ ^ 2 + 2 * (N : ℝ) * C ^ 2 * (α ^ 2 / β ^ 2)) -
      2 * α * ∑ i : Fin N, ⟪Y, g_hat i⟫ := by
  intro θ Y g_hat
  have hi_le : ∀ i : Fin N, ‖θ (t + 1) ω i - θ_tilde_star‖ ^ 2 ≤ ‖Y‖ ^ 2 + 2 * ⟪Y,
      (∑ j : Fin N, A t i j • θ t ω j) - nodeAvg θ t ω⟫ - 2 * α * ⟪Y, g_hat i⟫ +
      (2 * δ ^ 2 + 2 * C ^ 2 * (α ^ 2 / β ^ 2)) := fun i ↦ by
    have hproj := (Optimization.lipschitzWith_one_metricProj (ballErodedSet K β)).dist_le_mul
      ((∑ j : Fin N, A t i j • θ t ω j) - α • g_hat i) θ_tilde_star
    rw [Optimization.metricProj_eq_self hθ_tilde, NNReal.coe_one, one_mul, dist_eq_norm,
      dist_eq_norm, show Optimization.metricProj (ballErodedSet K β)
        ((∑ j : Fin N, A t i j • θ t ω j) - α • g_hat i) = θ (t + 1) ω i by
      simp [θ, g_hat, dzoscoBallIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ ht1]] at hproj
    let v_i := ((∑ j : Fin N, A t i j • θ t ω j) - nodeAvg θ t ω) - α • g_hat i
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hproj 2
    rw [show ((∑ j : Fin N, A t i j • θ t ω j) - α • g_hat i) - θ_tilde_star = Y + v_i by
      dsimp only [Y, v_i]; abel, @norm_add_sq_real] at hsq
    have havg_le : ‖(∑ j : Fin N, A t i j • θ t ω j) - nodeAvg θ t ω‖ ≤ δ := by
      rw [show (∑ j : Fin N, A t i j • θ t ω j) - nodeAvg θ t ω = ∑ j : Fin N, A t i j •
        (θ t ω j - nodeAvg θ t ω) by simp_rw [smul_sub, sum_sub_distrib, ← sum_smul,
          sum_row_of_mem_doublyStochastic hA i, one_smul]]
      exact (norm_sum_le _ _).trans ((sum_le_sum (g := fun j ↦ A t i j * δ) fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hA)]
        exact mul_le_mul_of_nonneg_left (hdis_j j)
          (nonneg_of_mem_doublyStochastic hA)).trans_eq (by
        rw [← sum_mul, sum_row_of_mem_doublyStochastic hA i, one_mul]))
    have hg_le : ‖α • g_hat i‖ ≤ α * (C / β) := by
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      exact mul_le_mul_of_nonneg_left ((norm_singlePointGradEst_le hβ (hFb i _
        ((dzoscoBallIter_mem_and_query_mem hKc hK h0 A F α ν ξ ht1 ω i).2 (hω i)) _)).trans_eq
        (by rw [hω i, mul_one])) hα.le
    have hpar := sq_nonneg ‖((∑ j, A t i j • θ t ω j) - nodeAvg θ t ω) + α • g_hat i‖
    have h2sq : ‖v_i‖ ^ 2 ≤ 2 * δ ^ 2 + 2 * C ^ 2 * (α ^ 2 / β ^ 2) := by
      dsimp only [v_i]; rw [@norm_add_sq_real] at hpar; rw [@norm_sub_sq_real]
      linarith [pow_le_pow_left₀ (norm_nonneg _) havg_le 2,
        (pow_le_pow_left₀ (norm_nonneg _) hg_le 2).trans_eq
          (show (α * (C / β)) ^ 2 = C ^ 2 * (α ^ 2 / β ^ 2) by field_simp [hβ.ne'])]
    have hin : 2 * ⟪Y, v_i⟫ = 2 * ⟪Y, (∑ j, A t i j • θ t ω j) - nodeAvg θ t ω⟫ -
        2 * α * ⟪Y, g_hat i⟫ := by
      dsimp only [v_i]; rw [inner_sub_right, real_inner_smul_right]; ring
    linarith
  have hsum_in : ∑ i : Fin N, ⟪Y, (∑ j, A t i j • θ t ω j) - nodeAvg θ t ω⟫ = 0 := by
    rw [← inner_sum, sum_sub_distrib, sum_comm, show ∑ j : Fin N, ∑ i : Fin N,
        A t i j • θ t ω j = ∑ j : Fin N, θ t ω j from sum_congr rfl fun j _ ↦ by
      rw [← sum_smul, sum_col_of_mem_doublyStochastic hA j, one_smul]]
    rw [sum_const, card_univ, Fintype.card_fin, nodeAvg_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self, inner_zero_right]
  have hsum_Y : (N : ℝ) * ‖Y‖ ^ 2 ≤ ∑ i : Fin N, ‖θ t ω i - θ_tilde_star‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (norm_nodeAvg_sub_sq_le hN1 θ t ω θ_tilde_star)
      (Nat.cast_nonneg N)).trans_eq (by field_simp [hN_ne])
  have htot := sum_le_sum fun i (_ : i ∈ univ) ↦ hi_le i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hsum_in,
    mul_zero, add_zero, card_univ, Fintype.card_fin] at htot
  linarith [htot.trans_eq (by ring : _ = (N : ℝ) * ‖Y‖ ^ 2 +
    (2 * (N : ℝ) * δ ^ 2 + 2 * (N : ℝ) * C ^ 2 * (α ^ 2 / β ^ 2)) - 2 * α * ∑ i, ⟪Y, g_hat i⟫)]

private lemma node_smoothed_inner_lb {δ : ℝ} {t : ℕ} {θ_tilde_star : Euc M} (hM : 1 ≤ M)
    (hKc : IsClosed K) (hK : Convex ℝ K) (hβ : 0 < β) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ_nn : 0 ≤ δ)
    (h0 : (0 : Euc M) ∈ ballErodedSet K β) (hFm : ∀ i, Measurable (Function.uncurry (F i)))
    (hFb : ∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ C)
    (hf_eq : ∀ i, ∀ x ∈ K, expectedLocalCost F μξ i x = f i x)
    (hf_conv : ∀ i, ConvexOn ℝ K (f i)) (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K)
    (hν_m : ∀ i s, Measurable (ν i s)) (hξ_m : ∀ i s, Measurable (ξ i s))
    (hind_s : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ i s, IndepFun (ν i s) (ξ i s) μP)
    (hν_law : ∀ i s, μP.map (ν i s) = (uniformSphereMeasure (Euc M)).map Subtype.val)
    (hξ_law : ∀ i s, μP.map (ξ i s) = μξ i) (hν_unit : ∀ i s, ∀ᵐ ω ∂μP, ‖ν i s ω‖ = 1)
    (ht1 : 1 ≤ t) (hθ_mem : ∀ ω i, dzoscoBallIter K A F α β ν ξ t ω i ∈ ballErodedSet K β)
    (hθ_m : ∀ i, Measurable (fun ω ↦ dzoscoBallIter K A F α β ν ξ t ω i)) (hint_sm : ∀ i,
      Integrable (fun ω ↦ smoothedLocalCost β (f i) (dzoscoBallIter K A F α β ν ξ t ω i)) μP)
    (hθ_tilde : θ_tilde_star ∈ ballErodedSet K β) (hm_t : iterHistorySigma ν ξ t ≤ mΩ)
    {Y_t : Ω → Euc M}
    (hY_def : Y_t = fun ω ↦ nodeAvg (dzoscoBallIter K A F α β ν ξ) t ω - θ_tilde_star)
    (hY_sm : StronglyMeasurable[iterHistorySigma ν ξ t] Y_t) (hY_bdd : ∀ ω, ‖Y_t ω‖ ≤ 2 * R)
    (hdis_ae : ∀ᵐ ω ∂μP, ∀ j : Fin N, ‖dzoscoBallIter K A F α β ν ξ t ω j -
      nodeAvg (dzoscoBallIter K A F α β ν ξ) t ω‖ ≤ δ) (i : Fin N) :
    let θ := dzoscoBallIter K A F α β ν ξ
    let g_hat : Ω → Euc M := fun ω ↦ singlePointGradEst (F i) β (θ t ω i) (ν i t ω) (ξ i t ω)
    Integrable (fun ω ↦ ⟪Y_t ω, g_hat ω⟫) μP ∧ (M : ℝ)⁻¹ * ((∫ ω, smoothedLocalCost β (f i)
      (θ t ω i) ∂μP) - smoothedLocalCost β (f i) θ_tilde_star) - C * (δ / β) ≤
        ∫ ω, ⟪Y_t ω, g_hat ω⟫ ∂μP := by
  intro θ g_hat
  have hg_m : Measurable g_hat := by
    dsimp only [g_hat]; simp_rw [singlePointGradEst_def]
    exact (((hFm i).comp (((hθ_m i).add ((hν_m i t).const_smul β)).prodMk
      (hξ_m i t))).div_const β).smul (hν_m i t)
  have hYg_int : Integrable (fun ω ↦ ⟪Y_t ω, g_hat ω⟫) μP := Integrable.of_bound
    ((hY_sm.mono hm_t).inner hg_m.stronglyMeasurable).aestronglyMeasurable (2 * R * (C / β))
    ((hν_unit i t).mono fun ω hνω ↦ by
      rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hY_bdd ω)
        ((norm_singlePointGradEst_le hβ (hFb i _ ((dzoscoBallIter_mem_and_query_mem hKc hK h0 A F
          α ν ξ ht1 ω i).2 hνω) _)).trans_eq (show C / β * ‖ν i t ω‖ = C / β by
            rw [hνω, mul_one])) (norm_nonneg _) (by positivity)))
  refine ⟨hYg_int, ?_⟩
  have hX_m : Measurable[iterHistorySigma ν ξ t] (fun ω ↦ θ t ω i) := by
    dsimp only [θ]; rw [dzoscoBallIter_def]
    exact measurable_dzoscoIter_iterHistorySigma _ A hFm _ _ ν ξ t i
  have hind_m := indep_step_iterHistorySigma_of_iIndepFun hind_s (fun j s ↦ ⟨hν_m j s, hξ_m j s⟩)
    i t
  have hν_bdd1 : ∀ᵐ ω ∂μP, ‖ν i t ω‖ ≤ (1 : ℝ) := (hν_unit i t).mono fun _ h ↦ h.le
  have hF_step : ∀ᵐ ω ∂μP, |F i (θ t ω i + β • ν i t ω) (ξ i t ω)| ≤ C :=
    (hν_unit i t).mono fun ω hνω ↦ hFb i _
      ((dzoscoBallIter_mem_and_query_mem hKc hK h0 A F α ν ξ ht1 ω i).2 hνω) _
  let ce_i := μP[g_hat | iterHistorySigma ν ξ t]
  have horth := (integral_inner_sub_condExp_comap_singlePointGradEst_eq_zero hm_t (hFm i) hβ
    hX_m (hν_m i t) (hξ_m i t) hind_m (hind_νξ i t) hν_bdd1 hF_step hY_sm
    (Eventually.of_forall hY_bdd)).2.1
  have hce_norm := ae_norm_condExp_singlePointGradEst_le (iterHistorySigma ν ξ t) hC hβ hν_bdd1
    hF_step
  have hYce_int : Integrable (fun ω ↦ ⟪Y_t ω, ce_i ω⟫) μP := Integrable.of_bound
    ((hY_sm.mono hm_t).inner (stronglyMeasurable_condExp.mono hm_t)).aestronglyMeasurable
    (2 * R * ((C / β) * 1)) (hce_norm.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hY_bdd ω) hω (norm_nonneg _) (by positivity)))
  have hint_eq : ∫ ω, ⟪Y_t ω, g_hat ω⟫ ∂μP = ∫ ω, ⟪Y_t ω, ce_i ω⟫ ∂μP := by
    have hsub : ∫ ω, (⟪Y_t ω, g_hat ω⟫ - ⟪Y_t ω, ce_i ω⟫) ∂μP = 0 := by
      simpa [inner_sub_right] using horth
    rw [integral_sub hYg_int hYce_int] at hsub; linarith
  have hce_grad := condExp_singlePointGradEst_eq_inv_dim_gradient_ballSmoothedFun_extend hM hm_t
    (hFm i) hβ hX_m (hν_m i t) (hξ_m i t) (hν_law i t) hind_m (hind_νξ i t) hF_step (hf_lip i)
    (fun x hx ↦ by rw [hξ_law i t, ← expectedLocalCost_apply, hf_eq i x hx])
    (Eventually.of_forall fun ω ↦ hθ_mem ω i)
  let smTerm : Ω → ℝ := fun ω ↦
    (M : ℝ)⁻¹ * (smoothedLocalCost β (f i) (θ t ω i) - smoothedLocalCost β (f i) θ_tilde_star)
  have hpt_ce : ∀ᵐ ω ∂μP, smTerm ω - C * (δ / β) ≤ ⟪Y_t ω, ce_i ω⟫ := by
    filter_upwards [hdis_ae, hce_grad, hce_norm] with ω hdis_j hgradω hnormω
    have h1 : -C * (δ / β) ≤ ⟪nodeAvg θ t ω - θ t ω i, ce_i ω⟫ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm (nodeAvg θ t ω - θ t ω i) (ce_i ω)),
        mul_le_mul ((norm_sub_rev _ _).trans_le (hdis_j i)) hnormω (norm_nonneg _) hδ_nn,
        show δ * ((C / β) * 1) = C * (δ / β) by ring]
    have h2 : smTerm ω ≤ ⟪θ t ω i - θ_tilde_star, ce_i ω⟫ := by
      dsimp only [smTerm, ce_i]; rw [hgradω, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left
        (smoothedLocalCost_sub_le_inner_gradient_ballSmoothedFun_extend (hf_conv i) (hf_lip i) hβ
          (hθ_mem ω i) hθ_tilde) (by positivity)
    rw [show ⟪Y_t ω, ce_i ω⟫ = ⟪nodeAvg θ t ω - θ t ω i, ce_i ω⟫ +
        ⟪θ t ω i - θ_tilde_star, ce_i ω⟫ by
      rw [← inner_add_left]; congr 1; simp only [hY_def, θ]; abel]; linarith
  have hint_smt : Integrable smTerm μP := ((hint_sm i).sub (integrable_const _)).const_mul _
  rw [hint_eq]; refine le_trans ?_ (integral_mono_ae
    (show Integrable (fun ω ↦ smTerm ω - C * (δ / β)) μP from hint_smt.sub (integrable_const _))
    hYce_int hpt_ce)
  refine (le_of_eq ?_).trans_eq (integral_sub hint_smt (integrable_const _)).symm
  rw [show ∫ ω, smTerm ω ∂μP = (M : ℝ)⁻¹ * ((∫ ω, smoothedLocalCost β (f i) (θ t ω i) ∂μP) -
      smoothedLocalCost β (f i) θ_tilde_star) by
    dsimp only [smTerm]; rw [integral_const_mul, integral_sub (hint_sm i) (integrable_const _),
      integral_const, probReal_univ, one_smul], integral_const, probReal_univ, one_smul]

/-- Decomposition of the expected optimization error of `timeNodeAvg (dzoscoBallIter ...)` into
ball-smoothed cumulative regret, smoothing bias, and network disagreement
(`arxiv_siam.tex`, lines 661–671, 1144–1191). -/
theorem expected_globalCost_sub_le_smoothed_regret (hN : 2 ≤ N) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hα : 0 ≤ α) (hβ : 0 < β)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R)
    (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C) (hf_conv : ∀ i, ConvexOn ℝ K (f i))
    (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K) (hν_meas : ∀ i s, Measurable (ν i s))
    (hξ_meas : ∀ i s, Measurable (ξ i s)) (hν_unit : ∀ i s, ∀ᵐ ω ∂μP, ‖ν i s ω‖ = 1) {T : ℕ}
    (hT : 1 ≤ T) {θ_star θ_tilde_star : EuclideanSpace ℝ (Fin M)}
    (hθ_star : θ_star ∈ ballErodedSet K β)
    (hmin_tilde : IsMinOn (smoothedGlobalCost β f) (ballErodedSet K β) θ_tilde_star) :
    ∫ ω, (globalCost f (timeNodeAvg (dzoscoBallIter K A F α β ν ξ) T ω) -
        globalCost f θ_star) ∂μP ≤ ((N : ℝ) * (T : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N,
      ((∫ ω, smoothedLocalCost β (f i) (dzoscoBallIter K A F α β ν ξ t ω i) ∂μP) -
        smoothedLocalCost β (f i) θ_tilde_star) + 2 * avgLipschitz ℓ * β +
      avgLipschitz ℓ * disagreementBoundConst N τ a C α β := by
  obtain ⟨h0K, _, hθ_mem, _, hint_sm, hdis_t⟩ := ballIter_facts hN ha hA_ds hA_diag hA_lb hA_conn
    hK_closed hK_conv hα hβ h0 hK_bdd hF_meas hF_bdd hf_lip hν_meas hξ_meas hν_unit
  set θ := dzoscoBallIter K A F α β ν ξ; set δ := disagreementBoundConst N τ a C α β
  have hN1 : 1 ≤ N := (by omega); have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbar_mem : ∀ ω, timeNodeAvg θ T ω ∈ K := fun ω ↦ timeNodeAvg_mem_convex hN1 hT hK_conv
    fun t ht j ↦ ballErodedSet_subset K β (hθ_mem (mem_Icc.mp ht).1 ω j)
  have hint_barT : Integrable (fun ω ↦ globalCost f (timeNodeAvg θ T ω)) μP := by
    have hbm : Measurable (timeNodeAvg θ T) := by
      dsimp only [θ]; rw [dzoscoBallIter_def]
      exact measurable_timeNodeAvg_dzoscoIter _ A hF_meas _ _ T (fun j s _ _ ↦ hν_meas j s)
        (fun j s _ _ ↦ hξ_meas j s)
    rw [show (fun ω ↦ globalCost f (timeNodeAvg θ T ω)) = fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        convexLipschitzExtend K (ℓ i) (f i) (timeNodeAvg θ T ω) from funext fun ω ↦ by
      rw [globalCost_apply]; congr 1; exact sum_congr rfl fun i _ ↦
        (convexLipschitzExtend_eq_of_mem (hf_lip i) (hbar_mem ω)).symm]
    exact (integrable_finsetSum univ fun i _ ↦ integrable_comp_lipschitz_of_bdd
      (lipschitzWith_convexLipschitzExtend ⟨0, h0K⟩ (hf_lip i)) hbm
      fun ω ↦ hK_bdd _ (hbar_mem ω)).const_mul _
  have hopt_gap : smoothedGlobalCost β f θ_tilde_star - globalCost f θ_star ≤
      avgLipschitz ℓ * β := (sub_le_sub_right (hmin_tilde hθ_star) _).trans (by
    rw [smoothedGlobalCost_apply, globalCost_apply, ← mul_sub, ← sum_sub_distrib,
      avgLipschitz_apply, mul_assoc, sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (le_abs_self _).trans
      (abs_smoothedLocalCost_sub_le hK_conv (hf_lip i) hβ.le hθ_star)) (by positivity))
  let regFun : Ω → ℝ := fun ω ↦ ((N : ℝ) * (T : ℝ))⁻¹ * ∑ t ∈ Icc 1 T, ∑ i : Fin N,
    (smoothedLocalCost β (f i) (θ t ω i) - smoothedLocalCost β (f i) θ_tilde_star)
  let c_bias := 2 * avgLipschitz ℓ * β + avgLipschitz ℓ * δ
  have hpt : ∀ᵐ ω ∂μP, globalCost f (timeNodeAvg θ T ω) - globalCost f θ_star ≤
      regFun ω + c_bias := ((ae_ball_iff (Finset.countable_toSet (Icc 1 T))).mpr fun t ht ↦
      hdis_t (mem_Icc.mp ht).1).mono fun ω hω ↦ by
    have hjensen : globalCost f (timeNodeAvg θ T ω) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, globalCost f (nodeAvg θ t ω) := by
      rw [timeNodeAvg_eq_avg_nodeAvg, smul_sum, mul_sum]
      simpa [smul_eq_mul] using (convexOn_globalCost hK_conv hf_conv).map_sum_le (t := Icc 1 T)
        (w := fun _ ↦ (T : ℝ)⁻¹) (p := fun t ↦ nodeAvg θ t ω) (fun _ _ ↦ by positivity)
        (by simp [sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, hT_ne])
        (fun t ht ↦ nodeAvg_mem_convex hN1 hK_conv fun i ↦
          ballErodedSet_subset K β (hθ_mem (mem_Icc.mp ht).1 ω i))
    have hstep : ∀ t ∈ Icc 1 T, ∀ i : Fin N, f i (nodeAvg θ t ω) ≤
        smoothedLocalCost β (f i) (θ t ω i) + (ℓ i : ℝ) * β + (ℓ i : ℝ) * δ := fun t ht i ↦ by
      have ht1 := (mem_Icc.mp ht).1
      have hlip_i := (hf_lip i).dist_le_mul (nodeAvg θ t ω)
        (nodeAvg_mem_convex hN1 hK_conv fun j ↦ ballErodedSet_subset K β (hθ_mem ht1 ω j))
        (θ t ω i) (ballErodedSet_subset K β (hθ_mem ht1 ω i))
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip_i
      linarith [(le_abs_self _).trans hlip_i,
        mul_le_mul_of_nonneg_left (hω t ht i) (NNReal.coe_nonneg (ℓ i)),
        (abs_le.mp (abs_smoothedLocalCost_sub_le hK_conv (hf_lip i) hβ.le (hθ_mem ht1 ω i))).1]
    have hsum_step : (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, globalCost f (nodeAvg θ t ω) ≤
        ((N : ℝ) * (T : ℝ))⁻¹ * ∑ t ∈ Icc 1 T, ∑ i : Fin N,
          smoothedLocalCost β (f i) (θ t ω i) + avgLipschitz ℓ * β + avgLipschitz ℓ * δ := by
      simp_rw [globalCost_apply, ← mul_sum, ← mul_assoc, ← mul_inv]; rw [mul_comm (T : ℝ) (N : ℝ)]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ sum_le_sum fun i _ ↦
        hstep t ht i) (by positivity)).trans_eq ?_
      simp only [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc,
        show T + 1 - 1 = T by omega, nsmul_eq_mul, avgLipschitz_apply]; field_simp [hN_ne, hT_ne]
    have hsplit : regFun ω = ((N : ℝ) * (T : ℝ))⁻¹ * ∑ t ∈ Icc 1 T, ∑ i : Fin N,
        smoothedLocalCost β (f i) (θ t ω i) - smoothedGlobalCost β f θ_tilde_star := by
      dsimp only [regFun]; simp_rw [sum_sub_distrib, mul_sub]; congr 1
      simp only [sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul,
        smoothedGlobalCost_apply]; field_simp [hN_ne, hT_ne]
    dsimp only [c_bias]; linarith [hjensen.trans hsum_step]
  have hint_d : ∀ t ∈ Icc 1 T, ∀ i : Fin N, Integrable
      (fun ω ↦ smoothedLocalCost β (f i) (θ t ω i) - smoothedLocalCost β (f i) θ_tilde_star) μP :=
    fun t ht i ↦ (hint_sm (mem_Icc.mp ht).1 i).sub (integrable_const _)
  have hint_reg : Integrable regFun μP := (integrable_finsetSum (Icc 1 T) fun t ht ↦
    integrable_finsetSum univ fun i _ ↦ hint_d t ht i).const_mul _
  refine (integral_mono_ae (hint_barT.sub (integrable_const _))
    (show Integrable (fun ω ↦ regFun ω + c_bias) μP from hint_reg.add (integrable_const _))
    hpt).trans_eq ?_
  change ∫ ω, regFun ω + c_bias ∂μP = _
  rw [integral_add hint_reg (integrable_const c_bias), integral_const, probReal_univ, one_smul]
  dsimp only [regFun, c_bias]; rw [integral_const_mul, integral_finsetSum _ fun t ht ↦
    integrable_finsetSum univ fun i _ ↦ hint_d t ht i, ← add_assoc]
  congr 2; congr 1; refine sum_congr rfl fun t ht ↦ ?_
  rw [integral_finsetSum univ fun i _ ↦ hint_d t ht i]; exact sum_congr rfl fun i _ ↦ by
    rw [integral_sub (hint_sm (mem_Icc.mp ht).1 i) (integrable_const _), integral_const,
      probReal_univ, one_smul]

/-- Upper bound on the cumulative ball-smoothed regret under constant step-sizes `α, β` and
uniform spherical perturbations (`arxiv_siam.tex`, lines 680–686, 1192–1251). -/
theorem smoothed_regret_le_const_step (hN : 2 ≤ N) (hM : 1 ≤ M) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hα : 0 < α) (hβ : 0 < β)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R)
    (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C)
    (hf_eq : ∀ i, ∀ x ∈ K, expectedLocalCost F μξ i x = f i x)
    (hf_conv : ∀ i, ConvexOn ℝ K (f i)) (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K)
    (hν_meas : ∀ i s, Measurable (ν i s)) (hξ_meas : ∀ i s, Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ i s, IndepFun (ν i s) (ξ i s) μP) (hν_law : ∀ i s,
      μP.map (ν i s) = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hξ_law : ∀ i s, μP.map (ξ i s) = μξ i) {T : ℕ} (hT : 1 ≤ T)
    {θ_tilde_star : EuclideanSpace ℝ (Fin M)} (hθ_tilde : θ_tilde_star ∈ ballErodedSet K β) :
    ((N : ℝ) * (T : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N,
        ((∫ ω, smoothedLocalCost β (f i) (dzoscoBallIter K A F α β ν ξ t ω i) ∂μP) -
          smoothedLocalCost β (f i) θ_tilde_star) ≤ 2 * (M : ℝ) * R ^ 2 / (α * (T : ℝ)) +
      (M : ℝ) * (disagreementBoundConst N τ a C α β ^ 2 / α) + (M : ℝ) * C ^ 2 * (α / β ^ 2) +
      (M : ℝ) * C * (disagreementBoundConst N τ a C α β / β) := by
  have hν_unit : ∀ i s, ∀ᵐ ω ∂μP, ‖ν i s ω‖ = 1 :=
    fun i s ↦ ae_norm_eq_one_of_map_sphere (hν_meas i s) (hν_law i s)
  obtain ⟨h0K, hC, hθ_mem, hθ_meas, hint_sm, hdis_t⟩ := ballIter_facts hN ha hA_ds hA_diag hA_lb
    hA_conn hK_closed hK_conv hα.le hβ h0 hK_bdd hF_meas hF_bdd hf_lip hν_meas hξ_meas hν_unit
  have hR : 0 ≤ R := by simpa using hK_bdd 0 h0K
  have hN1 : 1 ≤ N := (by omega); have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ := dzoscoBallIter K A F α β ν ξ; set δ := disagreementBoundConst N τ a C α β
  have hδ_nn : 0 ≤ δ := by
    have ha1 : a < 1 :=
      (a_le_half_of_isPeriodicStronglyConnected hN hA_ds hA_diag hA_lb hA_conn).trans_lt
        (by norm_num)
    have := nedicRho_pos hN hA_conn.one_le ha ha1; have := nedicEta_pos hN hA_conn.one_le ha ha1
    have : 0 < 1 - nedicEta N τ a := sub_pos.mpr (nedicEta_lt_one hN hA_conn.one_le ha ha1)
    dsimp only [δ]; rw [disagreementBoundConst_def]; positivity
  let D : ℕ → Ω → ℝ := fun t ω ↦ ∑ i : Fin N, ‖θ t ω i - θ_tilde_star‖ ^ 2
  let d : ℕ → ℝ := fun t ↦ ∫ ω, D t ω ∂μP
  have hD_int : ∀ {t : ℕ}, 1 ≤ t → Integrable (D t) μP := fun {t} ht ↦ by
    refine Integrable.of_bound (Finset.measurable_sum univ fun i _ ↦
      (((hθ_meas t i).sub measurable_const).norm).pow_const 2).aestronglyMeasurable
      (4 * (N : ℝ) * R ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine (sum_le_sum (g := fun _ ↦ (2 * R) ^ 2) fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le (θ t ω i) θ_tilde_star).trans (by
        linarith [hK_bdd _ (ballErodedSet_subset K β (hθ_mem ht ω i)),
          hK_bdd _ (ballErodedSet_subset K β hθ_tilde)])) 2).trans_eq
      (by simp [sum_const, nsmul_eq_mul]; ring)
  have hstep_ineq : ∀ t ∈ Icc 1 T, ∑ i : Fin N, ((∫ ω, smoothedLocalCost β (f i) (θ t ω i) ∂μP) -
        smoothedLocalCost β (f i) θ_tilde_star) ≤ ((M : ℝ) / (2 * α)) * (d t - d (t + 1)) +
      (N : ℝ) * (M : ℝ) * (δ ^ 2 / α) + (N : ℝ) * (M : ℝ) * C ^ 2 * (α / β ^ 2) +
        (N : ℝ) * (M : ℝ) * C * (δ / β) := fun t ht ↦ by
    have ht1 := (mem_Icc.mp ht).1
    have hm_t : iterHistorySigma ν ξ t ≤ mΩ :=
      iterHistorySigma_le (fun j s _ _ ↦ hν_meas j s) (fun j s _ _ ↦ hξ_meas j s)
    let Y_t : Ω → Euc M := fun ω ↦ nodeAvg θ t ω - θ_tilde_star
    have hY_sm : StronglyMeasurable[iterHistorySigma ν ξ t] Y_t := by
      dsimp only [Y_t, θ]; rw [dzoscoBallIter_def]
      exact (stronglyMeasurable_nodeAvg_iterHistorySigma _ A hF_meas _ _ ν ξ t).sub
        stronglyMeasurable_const
    have hY_bdd : ∀ ω, ‖Y_t ω‖ ≤ 2 * R := fun ω ↦ (norm_sub_le _ _).trans (by
      linarith [hK_bdd _ (nodeAvg_mem_convex hN1 hK_conv fun i ↦
        ballErodedSet_subset K β (hθ_mem ht1 ω i)), hK_bdd _ (ballErodedSet_subset K β hθ_tilde)])
    have hdis_ae := hdis_t ht1
    have hnode := fun i : Fin N ↦ node_smoothed_inner_lb hM hK_closed hK_conv hβ hC hR hδ_nn h0
      hF_meas hF_bdd hf_eq hf_conv hf_lip hν_meas hξ_meas hind_step hind_νξ hν_law hξ_law hν_unit
      ht1 (fun ω j ↦ hθ_mem ht1 ω j) (fun j ↦ hθ_meas t j) (fun j ↦ hint_sm ht1 j) hθ_tilde hm_t
      rfl hY_sm hY_bdd hdis_ae i
    let g_hat : Fin N → Ω → Euc M :=
      fun i ω ↦ singlePointGradEst (F i) β (θ t ω i) (ν i t ω) (ξ i t ω)
    let cD := 2 * (N : ℝ) * δ ^ 2 + 2 * (N : ℝ) * C ^ 2 * (α ^ 2 / β ^ 2)
    let inSum : Ω → ℝ := fun ω ↦ 2 * α * ∑ i : Fin N, ⟪Y_t ω, g_hat i ω⟫
    have hD_ae : ∀ᵐ ω ∂μP, D (t + 1) ω ≤ (D t ω + cD) - inSum ω :=
      ((ae_all_iff.mpr fun i ↦ hν_unit i t).and hdis_ae).mono fun ω ⟨hω, hdis_j⟩ ↦
        step_one_proj_bound hN1 hN_ne (hA_ds t) hK_closed hK_conv hα hβ h0 hF_bdd hθ_tilde ht1 hω
          hdis_j
    have hint_Dc : Integrable (fun ω ↦ D t ω + cD) μP := (hD_int ht1).add (integrable_const cD)
    have hint_in : Integrable inSum μP :=
      (integrable_finsetSum univ fun i _ ↦ (hnode i).1).const_mul _
    have hd_step : d (t + 1) ≤ d t + cD - 2 * α * ∑ i : Fin N, ∫ ω, ⟪Y_t ω, g_hat i ω⟫ ∂μP := by
      refine (integral_mono_ae (hD_int (by omega)) (show Integrable (fun ω ↦ (D t ω + cD) -
        inSum ω) μP from hint_Dc.sub hint_in) hD_ae).trans_eq ?_
      change ∫ ω, (D t ω + cD) - inSum ω ∂μP = _
      rw [integral_sub hint_Dc hint_in, integral_add (hD_int ht1) (integrable_const cD)]
      dsimp only [inSum]; rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ (hnode i).1]
      simp only [d, integral_const, probReal_univ, one_smul]; rfl
    have hsum_lb := sum_le_sum fun i (_ : i ∈ univ) ↦ (hnode i).2
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin] at hsum_lb
    have hmul_lb := mul_le_mul_of_nonneg_left hsum_lb (show 0 ≤ 2 * α by positivity)
    have hcomb : 2 * α * (M : ℝ)⁻¹ * ∑ i : Fin N, ((∫ ω, smoothedLocalCost β (f i) (θ t ω i) ∂μP)
        - smoothedLocalCost β (f i) θ_tilde_star) ≤ (d t - d (t + 1)) + cD +
          2 * α * (C * ((N : ℝ) * (δ / β))) := by rw [← sum_sub_distrib] at hmul_lb; linarith
    refine (le_of_eq (by field_simp [hM_ne, hα.ne'])).trans
      ((mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (M : ℝ) / (2 * α) by positivity)).trans_eq ?_)
    dsimp only [cD]; field_simp [hα.ne']; ring
  have hsum_T := sum_le_sum hstep_ineq
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_Icc_sub_succ, Nat.card_Icc,
    show T + 1 - 1 = T by omega] at hsum_T
  have hd_nn : 0 ≤ d (T + 1) := integral_nonneg fun ω ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd1_le : d 1 ≤ 4 * (N : ℝ) * R ^ 2 := by
    refine (integral_mono (hD_int le_rfl) (integrable_const (4 * (N : ℝ) * R ^ 2))
      fun ω ↦ ?_).trans_eq (by simp [integral_const, probReal_univ])
    have hθ1 : ∀ i, θ 1 ω i = 0 := fun i ↦ by simp [θ, dzoscoBallIter_def]
    simp only [D, hθ1, zero_sub, norm_neg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _)
      (hK_bdd θ_tilde_star (ballErodedSet_subset K β hθ_tilde)) 2, show (0 : ℝ) ≤ N by positivity]
  have hsum_T_le : ∑ t ∈ Icc 1 T, ∑ i : Fin N, ((∫ ω, smoothedLocalCost β (f i) (θ t ω i) ∂μP) -
        smoothedLocalCost β (f i) θ_tilde_star) ≤
      ((M : ℝ) / (2 * α)) * (4 * (N : ℝ) * R ^ 2) + (N : ℝ) * (M : ℝ) * ((T : ℝ) * (δ ^ 2 / α)) +
        (N : ℝ) * (M : ℝ) * C ^ 2 * ((T : ℝ) * (α / β ^ 2)) +
        (N : ℝ) * (M : ℝ) * C * ((T : ℝ) * (δ / β)) := by
    linarith [mul_le_mul_of_nonneg_left (show d 1 - d (T + 1) ≤ 4 * (N : ℝ) * R ^ 2 by linarith)
      (show 0 ≤ (M : ℝ) / (2 * α) by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum_T_le
    (show 0 ≤ ((N : ℝ) * (T : ℝ))⁻¹ by positivity)).trans_eq ?_
  field_simp [hN_ne, hT_ne, hα.ne']; ring

/-- Existence of a minimizer of `smoothedGlobalCost β f` on `ballErodedSet K β` when `K` is
closed, convex, bounded, and `ballErodedSet K β` contains `0` (`arxiv_siam.tex`, line 655). -/
theorem exists_isMinOn_smoothedGlobalCost_ballErodedSet (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β)
    (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R) (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K) :
    ∃ θ_tilde_star ∈ ballErodedSet K β,
      IsMinOn (smoothedGlobalCost β f) (ballErodedSet K β) θ_tilde_star := by
  have h0K := ballErodedSet_subset K β h0
  have hcomp : IsCompact (ballErodedSet K β) := (isCompact_closedBall (0 : Euc M) R
    ).of_isClosed_subset (isClosed_ballErodedSet hK_closed β) fun x hx ↦
      mem_closedBall_zero_iff.mpr (hK_bdd x (ballErodedSet_subset K β hx))
  have hc_i : ∀ i : Fin N, Continuous (ballSmoothedFun β (convexLipschitzExtend K (ℓ i) (f i))) :=
    fun i ↦ (lipschitzWith_ballSmoothedFun
      (lipschitzWith_convexLipschitzExtend ⟨0, h0K⟩ (hf_lip i)) β).continuous
  exact hcomp.exists_isMinOn ⟨0, h0⟩ ((show Continuous (fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ballSmoothedFun β (convexLipschitzExtend K (ℓ i) (f i)) x) by fun_prop).continuousOn.congr
    fun x hx ↦ by rw [smoothedGlobalCost_apply]; congr 1; exact sum_congr rfl fun i _ ↦
      (smoothedLocalCost_eq_ballSmoothedFun_extend hK_conv (hf_lip i) hx).1)

/-- Combined parametric upper bound on the expected optimization error as a function of constant
step-sizes `0 < α, 0 < β` (`arxiv_siam.tex`, line 696). -/
theorem expected_globalCost_sub_le_lipschitz_parametric (hN : 2 ≤ N) (hM : 1 ≤ M) (ha : 0 < a)
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hα : 0 < α) (hβ : 0 < β)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R)
    (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C)
    (hf_eq : ∀ i, ∀ x ∈ K, expectedLocalCost F μξ i x = f i x)
    (hf_conv : ∀ i, ConvexOn ℝ K (f i)) (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K)
    (hν_meas : ∀ i s, Measurable (ν i s)) (hξ_meas : ∀ i s, Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ i s, IndepFun (ν i s) (ξ i s) μP) (hν_law : ∀ i s,
      μP.map (ν i s) = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hξ_law : ∀ i s, μP.map (ξ i s) = μξ i) {T : ℕ} (hT : 1 ≤ T)
    {θ_star : EuclideanSpace ℝ (Fin M)} (hθ_star : θ_star ∈ ballErodedSet K β) :
    ∫ ω, (globalCost f (timeNodeAvg (dzoscoBallIter K A F α β ν ξ) T ω) -
        globalCost f θ_star) ∂μP ≤ 2 * (M : ℝ) * R ^ 2 / (α * (T : ℝ)) +
      (M : ℝ) * C ^ 2 * lipschitzNetQuad N τ a * (α / β ^ 2) + 2 * avgLipschitz ℓ * β +
      C * avgLipschitz ℓ *
        (2 + (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) * (α / β) := by
  obtain ⟨θ_tilde, hθ_tilde, hmin_tilde⟩ :=
    exists_isMinOn_smoothedGlobalCost_ballErodedSet hK_closed hK_conv h0 hK_bdd hf_lip
  have hν_unit : ∀ i s, ∀ᵐ ω ∂μP, ‖ν i s ω‖ = 1 :=
    fun i s ↦ ae_norm_eq_one_of_map_sphere (hν_meas i s) (hν_law i s)
  have h1 := expected_globalCost_sub_le_smoothed_regret hN ha hA_ds hA_diag hA_lb hA_conn
    hK_closed hK_conv hα.le hβ h0 hK_bdd hF_meas hF_bdd hf_conv hf_lip hν_meas hξ_meas hν_unit hT
    hθ_star hmin_tilde
  have h2 := smoothed_regret_le_const_step hN hM ha hA_ds hA_diag hA_lb hA_conn hK_closed hK_conv
    hα hβ h0 hK_bdd hF_meas hF_bdd hf_eq hf_conv hf_lip hν_meas hξ_meas hind_step hind_νξ
    hν_law hξ_law hT hθ_tilde
  set δ := disagreementBoundConst N τ a C α β
  refine (show ∫ ω, (globalCost f (timeNodeAvg (dzoscoBallIter K A F α β ν ξ) T ω) -
        globalCost f θ_star) ∂μP ≤
      (2 * (M : ℝ) * R ^ 2 / (α * (T : ℝ)) + (M : ℝ) * (δ ^ 2 / α) +
        (M : ℝ) * C ^ 2 * (α / β ^ 2) + (M : ℝ) * C * (δ / β)) +
        2 * avgLipschitz ℓ * β + avgLipschitz ℓ * δ by linarith).trans_eq ?_
  dsimp only [δ]; rw [disagreementBoundConst_def, lipschitzNetQuad_def]
  set u := (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))
  field_simp [hα.ne', hβ.ne']; ring

end TrajectoryAnalysis

/-! ### 3. Step-Size AM-GM Optimality and Main Lipschitz Convex Rate -/

private lemma two_mul_sqrt_mul_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, mul_assoc 2, ← Real.sqrt_mul hx] at hsq; linarith

private lemma optStep_identities (N τ : ℕ) (a : ℝ) {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {R C ℓ_avg : ℝ} (hR : 0 < R) (hC : 0 < C) (hℓ : 0 < ℓ_avg) :
    0 < optStepAlpha N τ M a R C ℓ_avg T ∧ 0 < optStepBeta N τ M a R C ℓ_avg T ∧
      netQuadTwo N τ a = 2 * lipschitzNetQuad N τ a ∧ optStepAlpha N τ M a R C ℓ_avg T =
        optStepBeta N τ M a R C ℓ_avg T * (Real.sqrt 2 * R / (C * Real.sqrt
          (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hQ_pos := lipschitzNetQuad_pos N τ a
  have hQ₂_eq : netQuadTwo N τ a = 2 * lipschitzNetQuad N τ a := by
    dsimp only [netQuadTwo]; rw [lipschitzNetQuad_def]; ring
  have hQ₂_pos : 0 < netQuadTwo N τ a := by linarith
  have hsQ_pos := Real.sqrt_pos.mpr hQ_pos
  have hα_pos : 0 < optStepAlpha N τ M a R C ℓ_avg T := by
    rw [optStepAlpha_apply]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))
      (Real.rpow_pos_of_pos hT_pos _)
  have hβ_pos : 0 < optStepBeta N τ M a R C ℓ_avg T := by
    rw [optStepBeta_apply]; exact mul_pos (Real.sqrt_pos.mpr (mul_pos (div_pos (by positivity) hℓ)
      (Real.sqrt_pos.mpr hQ₂_pos))) (Real.rpow_pos_of_pos hT_pos _)
  refine ⟨hα_pos, hβ_pos, hQ₂_eq, (sq_eq_sq₀ hα_pos.le (by positivity)).mp ?_⟩
  have ht_sq : ((T : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 =
      ((T : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 * ((T : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 := by
    simp_rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]; norm_num
  have hsQ₂ : Real.sqrt (netQuadTwo N τ a) =
      Real.sqrt 2 * Real.sqrt (lipschitzNetQuad N τ a) := by
    rw [hQ₂_eq, Real.sqrt_mul two_pos.le]
  rw [optStepAlpha_apply, optStepBeta_apply, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow, mul_pow (Real.sqrt 2) R,
    mul_pow C, Real.sq_sqrt two_pos.le, Real.sq_sqrt hQ_pos.le, ht_sq]
  change _ = _ * Real.sqrt (netQuadTwo N τ a) * _ * _ * _; rw [hsQ₂]
  field_simp [hC.ne', hℓ.ne', hsQ_pos.ne', hQ_pos.ne']; rw [Real.sq_sqrt hQ_pos.le]

/-- Positivity of `optStepAlpha` and `optStepBeta`, together with the two-stage AM-GM lower bound
and exact attainment on the dominant three-term step-size objective
(`arxiv_siam.tex`, lines 709–725). -/
theorem optStep_pos_and_amgm (N τ : ℕ) (a : ℝ) {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {R C ℓ_avg : ℝ} (hR : 0 < R) (hC : 0 < C) (hℓ : 0 < ℓ_avg) :
    0 < optStepAlpha N τ M a R C ℓ_avg T ∧ 0 < optStepBeta N τ M a R C ℓ_avg T ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → 4 * Real.sqrt ((M : ℝ) * R * C * ℓ_avg * Real.sqrt (14 + 10 *
        (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) + 2 * ((N : ℝ) *
          nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) *
        (T : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (M : ℝ) * R ^ 2 / (α * (T : ℝ)) +
          (M : ℝ) * C ^ 2 * lipschitzNetQuad N τ a * (α / β ^ 2) + 2 * ℓ_avg * β) ∧
      (2 * (M : ℝ) * R ^ 2 / (optStepAlpha N τ M a R C ℓ_avg T * (T : ℝ)) + (M : ℝ) * C ^ 2 *
          lipschitzNetQuad N τ a * (optStepAlpha N τ M a R C ℓ_avg T /
            optStepBeta N τ M a R C ℓ_avg T ^ 2) + 2 * ℓ_avg * optStepBeta N τ M a R C ℓ_avg T =
        4 * Real.sqrt ((M : ℝ) * R * C * ℓ_avg * Real.sqrt (14 + 10 * (N : ℝ) * nedicRho N τ a *
          (nedicEta N τ a / (1 - nedicEta N τ a)) + 2 * ((N : ℝ) * nedicRho N τ a *
            (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) * (T : ℝ) ^ (-(1 : ℝ) / 4)) := by
  obtain ⟨hα_pos, hβ_pos, hQ₂_eq, hα_eq⟩ := optStep_identities N τ a hM hT hR hC hℓ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hQ_pos := lipschitzNetQuad_pos N τ a; have hQ₂_pos : 0 < netQuadTwo N τ a := by linarith
  have ht14_sq : ((T : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt (T : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
      show -(1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = -((1 : ℝ) / 2) by norm_num,
      Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
  refine ⟨hα_pos, hβ_pos, fun {α β} hα hβ ↦ ?_, ?_⟩
  · let p := 2 * (M : ℝ) * R ^ 2 / (α * (T : ℝ))
    let q := (M : ℝ) * C ^ 2 * lipschitzNetQuad N τ a * (α / β ^ 2)
    let p' := 2 * (M : ℝ) * R * C * Real.sqrt (netQuadTwo N τ a) * (1 / (Real.sqrt (T : ℝ) * β))
    have hstep1 : p' ≤ p + q := by
      have hpq : p * q = ((M : ℝ) * R * C * Real.sqrt (netQuadTwo N τ a) *
          (1 / (Real.sqrt (T : ℝ) * β))) ^ 2 := by
        dsimp only [p, q]; rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hQ₂_pos.le,
          hQ₂_eq, one_div, inv_pow, mul_pow, Real.sq_sqrt hT_pos.le]
        field_simp [hα.ne', hβ.ne', hT_pos.ne']
      have ham := two_mul_sqrt_mul_le_add (show 0 ≤ p by positivity) (show 0 ≤ q by positivity)
      rw [hpq, Real.sqrt_sq (by positivity)] at ham; dsimp only [p']; linarith
    have hstep2 : 4 * Real.sqrt ((M : ℝ) * R * C * ℓ_avg * Real.sqrt (netQuadTwo N τ a)) *
        (T : ℝ) ^ (-(1 : ℝ) / 4) ≤ p' + 2 * ℓ_avg * β := by
      have hpq' : p' * (2 * ℓ_avg * β) = (2 * Real.sqrt ((M : ℝ) * R * C * ℓ_avg *
          Real.sqrt (netQuadTwo N τ a)) * (T : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 := by
        dsimp only [p']; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ht14_sq]
        field_simp [hβ.ne', (Real.sqrt_pos.mpr hT_pos).ne']
      have ham := two_mul_sqrt_mul_le_add (show 0 ≤ p' by positivity)
        (show 0 ≤ 2 * ℓ_avg * β by positivity)
      rw [hpq', Real.sqrt_sq (by positivity)] at ham; linarith
    exact hstep2.trans (by linarith)
  · set K₀ := Real.sqrt ((M : ℝ) * R * C * ℓ_avg * Real.sqrt (netQuadTwo N τ a))
    set t14 := (T : ℝ) ^ (-(1 : ℝ) / 4)
    have ht14_pos := Real.rpow_pos_of_pos hT_pos (-(1 : ℝ) / 4)
    have ht12 : (T : ℝ) ^ (-(1 : ℝ) / 2) = t14 ^ 2 := by
      dsimp only [t14]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have ht_eq : (T : ℝ) = (t14 ^ 4)⁻¹ := by
      dsimp only [t14]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
        show -(1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    have hβ_k : ℓ_avg * optStepBeta N τ M a R C ℓ_avg T = K₀ * t14 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        change (ℓ_avg * (Real.sqrt ((M : ℝ) * R * C / ℓ_avg * Real.sqrt (netQuadTwo N τ a)) *
          t14)) ^ 2 = (K₀ * t14) ^ 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow K₀ t14,
          Real.sq_sqrt (by positivity)]; field_simp [hℓ.ne'])
    have hβ_val : optStepBeta N τ M a R C ℓ_avg T = K₀ * t14 / ℓ_avg := by
      field_simp [hℓ.ne']; linarith
    have hsQ₂ : Real.sqrt (netQuadTwo N τ a) = Real.sqrt 2 * Real.sqrt (lipschitzNetQuad N τ a) :=
      by rw [hQ₂_eq, Real.sqrt_mul two_pos.le]
    have hsQ_pos := Real.sqrt_pos.mpr hQ_pos
    have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
    have hK₀_sq : K₀ ^ 2 = (M : ℝ) * R * C * ℓ_avg * Real.sqrt (netQuadTwo N τ a) :=
      Real.sq_sqrt (by positivity)
    change _ + _ + _ = 4 * K₀ * t14; rw [hα_eq, ht12, hβ_val, ht_eq]
    field_simp [hR.ne', hC.ne', hℓ.ne', hsQ_pos.ne', (Real.sqrt_pos.mpr two_pos).ne',
      hK₀_pos.ne', ht14_pos.ne']
    rw [hK₀_sq, hsQ₂]; ring_nf; rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt hQ_pos.le]; ring

/-- Closed-form ratio identity and `√2 * R * ℓ_avg * T ^ (-1 / 2)` upper bound on the residual
disagreement term at `optStepAlpha` and `optStepBeta` (`arxiv_siam.tex`, lines 730–733). -/
theorem optStep_residual_eq_and_le (N τ : ℕ) (a : ℝ) {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    {R C ℓ_avg : ℝ} (hR : 0 < R) (hC : 0 < C) (hℓ : 0 < ℓ_avg) :
    0 < optStepBeta N τ M a R C ℓ_avg T ∧ optStepAlpha N τ M a R C ℓ_avg T /
      optStepBeta N τ M a R C ℓ_avg T = (Real.sqrt 2 * R / (C * Real.sqrt
        (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(1 : ℝ) / 2) ∧ C * ℓ_avg * (2 + (N : ℝ) *
          nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) * (optStepAlpha N τ M a R C
            ℓ_avg T / optStepBeta N τ M a R C ℓ_avg T) ≤ Real.sqrt 2 * R * ℓ_avg *
              (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨_, hβ_pos, _, hα_eq⟩ := optStep_identities N τ a hM hT hR hC hℓ
  have hsQ_pos := Real.sqrt_pos.mpr (lipschitzNetQuad_pos N τ a)
  have hratio : optStepAlpha N τ M a R C ℓ_avg T / optStepBeta N τ M a R C ℓ_avg T =
      (Real.sqrt 2 * R / (C * Real.sqrt (lipschitzNetQuad N τ a))) *
        (T : ℝ) ^ (-(1 : ℝ) / 2) := by rw [hα_eq, mul_assoc, mul_div_cancel_left₀ _ hβ_pos.ne']
  set u := (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))
  have hu_le : 2 + u ≤ Real.sqrt (lipschitzNetQuad N τ a) := by
    rcases le_or_gt (2 + u) 0 with hle | hgt
    · exact hle.trans hsQ_pos.le
    · rw [← Real.sqrt_sq hgt.le]
      exact Real.sqrt_le_sqrt (by dsimp only [u]; rw [lipschitzNetQuad_def]; linarith)
  refine ⟨hβ_pos, hratio, ?_⟩; rw [hratio]
  refine (le_of_eq (show C * ℓ_avg * (2 + u) * ((Real.sqrt 2 * R /
        (C * Real.sqrt (lipschitzNetQuad N τ a))) * (T : ℝ) ^ (-(1 : ℝ) / 2)) =
      (Real.sqrt 2 * R * ℓ_avg * (T : ℝ) ^ (-(1 : ℝ) / 2)) *
        ((2 + u) / Real.sqrt (lipschitzNetQuad N τ a)) by
    field_simp [hC.ne', hsQ_pos.ne'])).trans ?_
  simpa using mul_le_mul_of_nonneg_left ((div_le_one hsQ_pos).mpr hu_le)
    (show 0 ≤ Real.sqrt 2 * R * ℓ_avg * (T : ℝ) ^ (-(1 : ℝ) / 2) by positivity)

/-- Convergence rate `O(√M * T ^ (-1 / 4)) + O(T ^ (-1 / 2))` for distributed single-point
zeroth-order optimization of Lipschitz convex objectives over time-varying networks
(`arxiv_siam.tex`, lines 616–635). -/
theorem expected_globalCost_sub_le_lipschitz_rate {N τ M : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μP : Measure Ω} [IsProbabilityMeasure μP]
    (hN : 2 ≤ N) (hM : 1 ≤ M) {a : ℝ} (ha : 0 < a) {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hA_ds : ∀ s, A s ∈ doublyStochastic ℝ (Fin N)) (hA_diag : ∀ s (i : Fin N), 0 < A s i i)
    (hA_lb : ∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j)
    (hA_conn : Matrix.IsPeriodicStronglyConnected A τ)
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF_meas : ∀ i, Measurable (Function.uncurry (F i)))
    (hF_bdd : ∀ (j : Fin N), ∀ x ∈ K, ∀ z, |F j x z| ≤ C)
    {μξ : Fin N → Measure Ξ} {f : Fin N → EuclideanSpace ℝ (Fin M) → ℝ} {ℓ : Fin N → ℝ≥0}
    (hf_eq : ∀ i, ∀ x ∈ K, expectedLocalCost F μξ i x = f i x)
    (hf_conv : ∀ i, ConvexOn ℝ K (f i)) (hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K)
    (hℓ : 0 < avgLipschitz ℓ) {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Fin N → ℕ → Ω → Ξ} (hν_meas : ∀ i s, Measurable (ν i s))
    (hξ_meas : ∀ i s, Measurable (ξ i s))
    (hind_step : iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP)
    (hind_νξ : ∀ i s, IndepFun (ν i s) (ξ i s) μP) (hν_law : ∀ i s,
      μP.map (ν i s) = (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map Subtype.val)
    (hξ_law : ∀ i s, μP.map (ξ i s) = μξ i) {T : ℕ} (hT : 1 ≤ T)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈
      ballErodedSet K (optStepBeta N τ M a R C (avgLipschitz ℓ) T))
    {θ_star : EuclideanSpace ℝ (Fin M)}
    (hθ_star : θ_star ∈ ballErodedSet K (optStepBeta N τ M a R C (avgLipschitz ℓ) T)) :
    ∫ ω, (globalCost f (timeNodeAvg (dzoscoBallIter K A F (optStepAlpha N τ M a R C
        (avgLipschitz ℓ) T) (optStepBeta N τ M a R C (avgLipschitz ℓ) T) ν ξ) T ω) -
        globalCost f θ_star) ∂μP ≤ 4 * Real.sqrt ((M : ℝ) * R * C * avgLipschitz ℓ *
      Real.sqrt (14 + 10 * (N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a)) +
        2 * ((N : ℝ) * nedicRho N τ a * (nedicEta N τ a / (1 - nedicEta N τ a))) ^ 2)) *
      (T : ℝ) ^ (-(1 : ℝ) / 4) + Real.sqrt 2 * R * avgLipschitz ℓ * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨hα_pos, hβ_pos, _, hamgm_eq⟩ := optStep_pos_and_amgm N τ a hM hT hR hC hℓ
  obtain ⟨_, _, hres_le⟩ := optStep_residual_eq_and_le N τ a hM hT hR hC hℓ
  linarith [expected_globalCost_sub_le_lipschitz_parametric hN hM ha hA_ds hA_diag hA_lb hA_conn
    hK_closed hK_conv hα_pos hβ_pos h0 hK_bdd hF_meas hF_bdd hf_eq hf_conv hf_lip hν_meas hξ_meas
    hind_step hind_νξ hν_law hξ_law hT hθ_star]

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witness -/

private def switchingFourNet (t : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if Even t then Matrix.of fun i j ↦ if i.val / 2 = j.val / 2 then (1 / 2 : ℝ) else 0
  else Matrix.of fun i j ↦
    if ((i.val + 1) % 4) / 2 = ((j.val + 1) % 4) / 2 then (1 / 2 : ℝ) else 0

private lemma switchingFourNet_properties :
    (∀ s, switchingFourNet s ∈ doublyStochastic ℝ (Fin 4)) ∧
      (∀ s (i : Fin 4), 0 < switchingFourNet s i i) ∧
      (∀ s (i j : Fin 4), 0 < switchingFourNet s i j → (1 / 2 : ℝ) ≤ switchingFourNet s i j) ∧
      Matrix.IsPeriodicStronglyConnected switchingFourNet 2 := by
  refine ⟨fun s ↦ ?_, fun s i ↦ ?_, fun s i j hpos ↦ ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hs : Even s <;> fin_cases i <;> fin_cases j <;> simp [switchingFourNet, hs]
    · by_cases hs : Even s <;> fin_cases i <;>
        simp [switchingFourNet, hs, Fin.sum_univ_four] <;> norm_num
    · by_cases hs : Even s <;> fin_cases j <;>
        simp [switchingFourNet, hs, Fin.sum_univ_four] <;> norm_num
  · by_cases hs : Even s <;> fin_cases i <;> simp [switchingFourNet, hs]
  · by_cases hs : Even s <;> fin_cases i <;> fin_cases j <;> simp [switchingFourNet, hs] at hpos ⊢
  · rw [Matrix.isPeriodicStronglyConnected_iff]; refine ⟨by omega, fun k ↦ ?_⟩
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    let D := Digraph.ofArcSet
      {(j, i) : Fin 4 × Fin 4 | ∃ l ∈ Icc 1 2, 0 < switchingFourNet (k + l) i j}
    obtain ⟨le, hle_m, hle_ev⟩ : ∃ l ∈ Icc 1 2, Even (k + l) := if hk : Even (k + 1) then
      ⟨1, by simp, hk⟩ else ⟨2, by simp, by rw [Nat.even_iff] at hk ⊢; omega⟩
    obtain ⟨lo, hlo_m, hlo_od⟩ : ∃ l ∈ Icc 1 2, ¬ Even (k + l) := if hk : Even (k + 1) then
      ⟨2, by simp, by rw [Nat.even_iff] at hk ⊢; omega⟩ else ⟨1, by simp, hk⟩
    have hnxt : ∀ i : Fin 4, D.Adj i (i + 1) := fun i ↦ by
      rw [Digraph.ofArcSet_adj]; fin_cases i
      · exact ⟨le, hle_m, by simp [switchingFourNet, hle_ev]⟩
      · exact ⟨lo, hlo_m, by simp [switchingFourNet, hlo_od]⟩
      · exact ⟨le, hle_m, by simp [switchingFourNet, hle_ev]⟩
      · exact ⟨lo, hlo_m, by simp [switchingFourNet, hlo_od]⟩
    intro u v; fin_cases u <;> fin_cases v <;>
      first | exact .refl | exact Relation.ReflTransGen.single (hnxt _) |
        exact (Relation.ReflTransGen.single (hnxt _)).tail (hnxt _) |
        exact ((Relation.ReflTransGen.single (hnxt _)).tail (hnxt _)).tail (hnxt _)

/-- Concrete intended-domain joint non-vacuity witness on a switching `4`-node network (`τ = 2`)
in `ℝ²` with genuinely non-smooth `1`-Lipschitz convex local objectives `f_i(θ) = ‖θ - θ_star‖`
(`θ_star ≠ 0`), zero-mean Rademacher query noise, and i.i.d. uniform spherical perturbations on
`Measure.infinitePi`, satisfying all hypotheses and the convergence bound of
`expected_globalCost_sub_le_lipschitz_rate`. -/
theorem exists_intended_domain_lipschitzConvex :
    ∃ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ) (μP : Measure Ω)
      (_ : IsProbabilityMeasure μP) (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
      (K : Set (EuclideanSpace ℝ (Fin 2))) (F : Fin 4 → EuclideanSpace ℝ (Fin 2) → Ξ → ℝ)
      (μξ : Fin 4 → Measure Ξ) (f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ : Fin 4 → ℝ≥0)
      (ν : Fin 4 → ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 4 → ℕ → Ω → Ξ)
      (T : ℕ) (θ_star : EuclideanSpace ℝ (Fin 2)),
      (∀ s, A s ∈ doublyStochastic ℝ (Fin 4)) ∧ (∀ s i, 0 < A s i i) ∧
      (∀ s i j, 0 < A s i j → (1 / 2 : ℝ) ≤ A s i j) ∧ Matrix.IsPeriodicStronglyConnected A 2 ∧
      IsClosed K ∧ Convex ℝ K ∧ (∀ x ∈ K, ‖x‖ ≤ (2 : ℝ)) ∧
      (∀ i, Measurable (Function.uncurry (F i))) ∧ (∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ (3 : ℝ)) ∧
      (∀ i, ∀ x ∈ K, expectedLocalCost F μξ i x = f i x) ∧ (∀ i, ConvexOn ℝ K (f i)) ∧
      (∀ i, LipschitzOnWith (ℓ i) (f i) K) ∧ (∀ i, ¬ DifferentiableAt ℝ (f i) θ_star) ∧
      0 < avgLipschitz ℓ ∧ (∀ i s, Measurable (ν i s)) ∧ (∀ i s, Measurable (ξ i s)) ∧
      iIndepFun (fun p : Fin 4 × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP ∧
      (∀ i s, IndepFun (ν i s) (ξ i s) μP) ∧ (∀ i s,
        μP.map (ν i s) = (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map Subtype.val) ∧
      (∀ i s, μP.map (ξ i s) = μξ i) ∧ 1 ≤ T ∧ θ_star ≠ 0 ∧ IsMinOn (globalCost f) K θ_star ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        ballErodedSet K (optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T) ∧
      θ_star ∈ ballErodedSet K (optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T) ∧
      ∫ ω, (globalCost f (timeNodeAvg (dzoscoBallIter K A F (optStepAlpha 4 2 2 (1 / 2) 2 3
          (avgLipschitz ℓ) T) (optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T) ν ξ) T ω) -
        globalCost f θ_star) ∂μP ≤ 4 * Real.sqrt ((2 : ℝ) * 2 * 3 * avgLipschitz ℓ * Real.sqrt
          (14 + 10 * (4 : ℝ) * nedicRho 4 2 (1 / 2) * (nedicEta 4 2 (1 / 2) /
            (1 - nedicEta 4 2 (1 / 2))) + 2 * ((4 : ℝ) * nedicRho 4 2 (1 / 2) *
              (nedicEta 4 2 (1 / 2) / (1 - nedicEta 4 2 (1 / 2)))) ^ 2)) *
          (T : ℝ) ^ (-(1 : ℝ) / 4) + Real.sqrt 2 * 2 * avgLipschitz ℓ *
            (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  let radVal : Bool → ℝ := fun b ↦ if b then (1 / 4 : ℝ) else (-1 / 4 : ℝ)
  let μ_rad : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμ_rad_prob : IsProbabilityMeasure μ_rad :=
    ⟨by simpa [μ_rad] using ENNReal.inv_two_add_inv_two⟩
  let μ_ν : Measure (Euc 2) := (uniformSphereMeasure (Euc 2)).map Subtype.val
  have hμ_ν_prob : IsProbabilityMeasure μ_ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  let Ω := (Fin 4 × ℕ) → Euc 2 × Bool
  let μP : Measure Ω := Measure.infinitePi fun _ : Fin 4 × ℕ ↦ μ_ν.prod μ_rad
  let K : Set (Euc 2) := Metric.closedBall 0 2
  let θ_star : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), (-1 / 4 : ℝ)]
  let F : Fin 4 → Euc 2 → Bool → ℝ := fun _ θ b ↦ ‖θ - θ_star‖ + radVal b * θ 0
  let f : Fin 4 → Euc 2 → ℝ := fun _ θ ↦ ‖θ - θ_star‖; let ℓ : Fin 4 → ℝ≥0 := fun _ ↦ 1
  let ν : Fin 4 → ℕ → Ω → Euc 2 := fun i s ω ↦ (ω (i, s)).1
  let ξ : Fin 4 → ℕ → Ω → Bool := fun i s ω ↦ (ω (i, s)).2
  have hℓ_eq : avgLipschitz ℓ = 1 := by simp [ℓ, avgLipschitz_apply, sum_const, nsmul_eq_mul]
  let cβ : ℝ := optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) 1
  let T : ℕ := Nat.ceil (cβ ^ (4 : ℕ)) + 1; have hT : 1 ≤ T := Nat.le_add_left 1 _
  have hβ_le_one : optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T ≤ 1 := by
    rw [show optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T = cβ * (T : ℝ) ^ (-(1 : ℝ) / 4) by
      simp [cβ, optStepBeta_apply]]
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hc_nn : 0 ≤ cβ := by dsimp only [cβ]; rw [optStepBeta_apply]; positivity
    have hc4 : cβ ^ (4 : ℕ) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (cβ ^ (4 : ℕ))))
    have hr := Real.rpow_le_rpow (pow_nonneg hc_nn 4) hc4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast cβ 4, ← Real.rpow_mul hc_nn,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hr
    exact (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hT_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hT_pos]; norm_num)
  obtain ⟨hA_ds, hA_diag, hA_lb, hA_conn⟩ := switchingFourNet_properties
  have hθ_star_norm : ‖θ_star‖ ≤ 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; refine (Real.sqrt_le_sqrt (y := (1 / 2 : ℝ) ^ 2) ?_).trans_eq
      (Real.sqrt_sq (by norm_num)); simp [θ_star, Fin.sum_univ_two]; norm_num
  have hθ_star_ne : θ_star ≠ 0 := fun h0 ↦ by
    have hc : θ_star 0 = 0 := by simp [h0]
    simp [θ_star] at hc
  have hK_closed : IsClosed K := isClosed_closedBall; have hK_conv : Convex ℝ K :=
    convex_closedBall 0 2
  have hK_bdd : ∀ x ∈ K, ‖x‖ ≤ (2 : ℝ) :=
    fun x hx ↦ by simpa [K] using mem_closedBall_zero_iff.mp hx
  have hF_meas : ∀ i, Measurable (Function.uncurry (F i)) := fun _ ↦
    ((measurable_fst.sub measurable_const).norm).add (((measurable_of_countable radVal).comp
      measurable_snd).mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
        measurable_fst))
  have hF_bdd : ∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ (3 : ℝ) := fun _ x hx b ↦ by
    dsimp only [F]; have hx2 := hK_bdd x hx
    have h1 : ‖x - θ_star‖ ≤ 5 / 2 := (norm_sub_le _ _).trans (by linarith)
    have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hb : |radVal b| = 1 / 4 := by cases b <;> norm_num [radVal]
    have h2 : |radVal b * x 0| ≤ 1 / 2 := by rw [abs_mul, hb]; linarith
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (norm_nonneg _)]; linarith)
  have hf_eq : ∀ i, ∀ x ∈ K, expectedLocalCost F (fun _ ↦ μ_rad) i x = f i x := fun i x _ ↦ by
    rw [expectedLocalCost_apply]; have hd : ∀ b₀ : Bool, Integrable (F i x) (Measure.dirac b₀) :=
      fun _ ↦ integrable_dirac (by simp)
    simp only [μ_rad]; rw [integral_add_measure ((hd false).smul_measure (by norm_num))
      ((hd true).smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp [F, f, radVal]; ring
  have hf_conv : ∀ i, ConvexOn ℝ K (f i) := fun _ ↦ ⟨hK_conv, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [f]; simp only [smul_eq_mul]
    rw [show a • x + b • y - θ_star = a • (x - θ_star) + b • (y - θ_star) by
      calc a • x + b • y - θ_star = a • x + b • y - (a + b) • θ_star := by rw [hab, one_smul]
        _ = a • (x - θ_star) + b • (y - θ_star) := by rw [add_smul, smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])⟩
  have hf_lip : ∀ i, LipschitzOnWith (ℓ i) (f i) K := fun _ ↦
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      dsimp only [f, ℓ]; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - θ_star) (y - θ_star)
  have hf_nondiff : ∀ i, ¬ DifferentiableAt ℝ (f i) θ_star := fun i hd ↦ by
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
    have hγ : DifferentiableAt ℝ (fun t : ℝ ↦ θ_star + t • e₀) 0 :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const e₀)
    have hcomp :=
      (show DifferentiableAt ℝ (f i) (θ_star + (0 : ℝ) • e₀) by simpa using hd).comp 0 hγ
    rw [show (f i ∘ fun t : ℝ ↦ θ_star + t • e₀) = (abs : ℝ → ℝ) from funext fun t ↦ by
      dsimp only [Function.comp_apply, f]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he₀, mul_one]] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hν_meas : ∀ i s, Measurable (ν i s) := fun i s ↦ (measurable_pi_apply (i, s)).fst
  have hξ_meas : ∀ i s, Measurable (ξ i s) := fun i s ↦ (measurable_pi_apply (i, s)).snd
  have hind_step : iIndepFun (fun p : Fin 4 × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 4 × ℕ ↦ μ_ν.prod μ_rad)
  have hpair_law : ∀ i s, μP.map (fun ω ↦ (ν i s ω, ξ i s ω)) = μ_ν.prod μ_rad := fun i s ↦
    Measure.infinitePi_map_eval (fun _ : Fin 4 × ℕ ↦ μ_ν.prod μ_rad) (i, s)
  have hν_law : ∀ i s, μP.map (ν i s) = μ_ν := fun i s ↦ by
    rw [show ν i s = Prod.fst ∘ fun ω ↦ (ν i s ω, ξ i s ω) from rfl,
      ← Measure.map_map measurable_fst ((hν_meas i s).prodMk (hξ_meas i s)), hpair_law i s,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hξ_law : ∀ i s, μP.map (ξ i s) = μ_rad := fun i s ↦ by
    rw [show ξ i s = Prod.snd ∘ fun ω ↦ (ν i s ω, ξ i s ω) from rfl,
      ← Measure.map_map measurable_snd ((hν_meas i s).prodMk (hξ_meas i s)), hpair_law i s,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hind_νξ : ∀ i s, IndepFun (ν i s) (ξ i s) μP := fun i s ↦ by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hν_meas i s).aemeasurable
      (hξ_meas i s).aemeasurable, hpair_law i s, hν_law i s, hξ_law i s]
  have hℓ_pos : 0 < avgLipschitz ℓ := by rw [hℓ_eq]; norm_num
  obtain ⟨_, hβ_pos, _, _⟩ := optStep_identities 4 2 (1 / 2) (by omega : 1 ≤ 2) hT
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hℓ_pos
  have h0_er : (0 : Euc 2) ∈ ballErodedSet K (optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T) :=
    mem_ballErodedSet_iff.mpr ⟨by simp [K], fun v hv ↦ by
      rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_of_nonneg hβ_pos.le, hv,
        mul_one]
      exact hβ_le_one.trans (by norm_num)⟩
  have hθ_er : θ_star ∈ ballErodedSet K (optStepBeta 4 2 2 (1 / 2) 2 3 (avgLipschitz ℓ) T) :=
    mem_ballErodedSet_iff.mpr ⟨mem_closedBall_zero_iff.mpr (hθ_star_norm.trans (by norm_num)),
      fun v hv ↦ mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, hv, mul_one]; linarith))⟩
  have hmin_star : IsMinOn (globalCost f) K θ_star := fun x _ ↦ by
    change globalCost f θ_star ≤ globalCost f x
    simp only [globalCost_apply, f, sub_self, norm_zero, sum_const_zero, mul_zero]; positivity
  exact ⟨Ω, Bool, inferInstance, inferInstance, μP, inferInstance, switchingFourNet, K, F,
    fun _ ↦ μ_rad, f, ℓ, ν, ξ, T, θ_star, hA_ds, hA_diag, hA_lb, hA_conn, hK_closed, hK_conv,
    hK_bdd, hF_meas, hF_bdd, hf_eq, hf_conv, hf_lip, hf_nondiff, hℓ_pos, hν_meas, hξ_meas,
    hind_step, hind_νξ, hν_law, hξ_law, hT, hθ_star_ne, hmin_star, h0_er, hθ_er,
    expected_globalCost_sub_le_lipschitz_rate (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) hA_ds hA_diag hA_lb hA_conn hK_closed hK_conv
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hK_bdd hF_meas hF_bdd hf_eq
      hf_conv hf_lip hℓ_pos hν_meas hξ_meas hind_step hind_νξ hν_law hξ_law hT h0_er hθ_er⟩

end Papers.arxiv_2105_12597
