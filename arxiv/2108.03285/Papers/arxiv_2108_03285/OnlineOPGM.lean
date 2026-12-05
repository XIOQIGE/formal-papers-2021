module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghyun Kim, Liam Madden, Emiliano
   Dall'Anese, "Online Stochastic Gradient Methods Under Sub-Weibull Noise and the
   Polyak-{\L}ojasiewicz Condition", arXiv:2108.03285 (v1), https://arxiv.org/abs/2108.03285,
   DOI: https://doi.org/10.1109/CDC51059.2022.9993166. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03285.OnlineOGD

/-!
# Stochastic Online Proximal-Gradient Method Under Sub-Weibull Noise

Formalization of Section 4 ("Stochastic Proximal-Gradient Method") of Kim, Madden, and Dall'Anese,
*Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-Łojasiewicz Condition*
(`arXiv:2108.03285v1`).

## Main declarations

* `Papers.arxiv_2108_03285.IsStochasticOPGM`: stochastic online proximal-gradient iteration
  `x_{t+1} = prox_{(1/L) g_t}(x_t - (1 / L) • (∇ f_t(x_t) + e_t))` (`\label{eq:opgm}`),
  together with exact proximal target containment `y^* ∈ D`.
* `Papers.arxiv_2108_03285.inexactProxPLQuantity`: perturbed proximal curvature functional
  `\tilde{\mathcal{A}}_{g_t}(x_t, 1/L)` (`\label{eq:tildeA}`).
* `Papers.arxiv_2108_03285.opgm_expected_regret_le` and
  `Papers.arxiv_2108_03285.opgm_high_prob_regret_le`: Theorem 4.1 (`\label{thm:regretOPGM}`,
  `\label{eq:expected_regretOPGM}`, `\label{eq:high_regretOPGM}`), establishing linear convergence
  of expected and high-probability regret up to a noise-and-variability floor.
* `Papers.arxiv_2108_03285.isProximalPLOn_l1_leastSquares`: intended-domain witness verifying
  that `\ell_1`-regularized least squares `f(x) + |x|` satisfies `IsProximalPLOn` on a bounded
  convex domain (Section 4).

## Source correspondence

* Iteration (`\label{eq:opgm}`, `\label{eq:opgm2}`): `IsStochasticOPGM`.
* Inexact proximal curvature quantity (`\label{eq:tildeA}`): `inexactProxPLQuantity`.
* Theorem 4.1 (`\label{thm:regretOPGM}`, `\label{eq:expected_regretOPGM}`,
  `\label{eq:high_regretOPGM}`): `opgm_expected_regret_le`, `opgm_high_prob_regret_le`,
  `opgm_high_prob_regret_le_of_theta_le`.
* Section 4 `\ell_1`-regularized least squares example: `isProperConvexLsc_abs_ereal`,
  `isProximalPLOn_l1_leastSquares`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_03285

section Definitions

/-- **Stochastic online proximal-gradient method (OPGM)** (`\label{eq:opgm}`): iterates `x t ω ∈ D`
remain in the effective domain of `g t` and update via
`x (t + 1) ω = TauCeti.proximalMap (g t) (1 / L) (x t ω - (1 / L) • (grad t (x t ω) + e t ω))`,
with exact proximal target also lying in `D`. -/
def IsStochasticOPGM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (g : ℕ → H → EReal)
    (grad : ℕ → H → H) (x e : ℕ → Ω → H) : Prop :=
  (∀ t ω, x t ω ∈ D) ∧
  (∀ t ω, g t (x t ω) ≠ ⊤) ∧
  (∀ t ω, TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
    (x t ω - (1 / L) • grad t (x t ω)) ∈ D) ∧
  (∀ t ω, x (t + 1) ω =
    TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
      (x t ω - (1 / L) • (grad t (x t ω) + e t ω)))

/-- Defining formula for `IsStochasticOPGM`. -/
theorem isStochasticOPGM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (g : ℕ → H → EReal)
    (grad : ℕ → H → H) (x e : ℕ → Ω → H) :
    IsStochasticOPGM D L g grad x e =
      ((∀ t ω, x t ω ∈ D) ∧
      (∀ t ω, g t (x t ω) ≠ ⊤) ∧
      (∀ t ω, TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
        (x t ω - (1 / L) • grad t (x t ω)) ∈ D) ∧
      (∀ t ω, x (t + 1) ω =
        TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
          (x t ω - (1 / L) • (grad t (x t ω) + e t ω)))) := by rfl

/-- Unfolding equivalence for `IsStochasticOPGM`. -/
@[simp, grind =]
theorem isStochasticOPGM_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} (D : Set H) (L : ℝ) (g : ℕ → H → EReal)
    (grad : ℕ → H → H) (x e : ℕ → Ω → H) :
    IsStochasticOPGM D L g grad x e ↔
      (∀ t ω, x t ω ∈ D) ∧
      (∀ t ω, g t (x t ω) ≠ ⊤) ∧
      (∀ t ω, TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
        (x t ω - (1 / L) • grad t (x t ω)) ∈ D) ∧
      (∀ t ω, x (t + 1) ω =
        TauCeti.proximalMap (g t) (Real.toNNReal (1 / L))
          (x t ω - (1 / L) • (grad t (x t ω) + e t ω))) := by rfl

/-- Perturbed proximal curvature quantity `\tilde{\mathcal{A}}_g(x, 1/L)` (`\label{eq:tildeA}`),
obtained by replacing the exact gradient `grad x` with the noisy estimate `v = grad x + e`. -/
def inexactProxPLQuantity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (v x : H) (L : ℝ) : ℝ :=
  proxPLQuantity g v x (1 / L)

/-- Defining formula for `inexactProxPLQuantity`. -/
theorem inexactProxPLQuantity_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (v x : H) (L : ℝ) :
    inexactProxPLQuantity g v x L = proxPLQuantity g v x (1 / L) := by rfl

end Definitions

section ConvergenceTheorems

private lemma opgm_nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : μP Set.univ = 1 := IsProbabilityMeasure.measure_univ
  simp [Set.univ_eq_empty_iff.mpr h] at huniv

private lemma opgm_integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma opgm_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (opgm_integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 4.1(1) — Expected regret bound for stochastic OPGM** (`\label{thm:regretOPGM}`,
`\label{eq:expected_regretOPGM}`): on a bounded convex domain `D` of diameter `≤ D_diam`, for
`ζ = 1 - μ / L ≥ 0`,
`∫ ω, ((f t (x t ω) + (g t (x t ω)).toReal) - FStar t) ∂μP ≤
  ζ ^ t * ∫ ω, ((f 0 (x 0 ω) + (g 0 (x 0 ω)).toReal) - FStar 0) ∂μP +
    ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
      (2 * D_diam * ∫ ω, ‖e (τ - 1) ω‖ ∂μP +
        totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ)`. -/
theorem opgm_expected_regret_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {D_diam L μ θ : ℝ}
    {f : ℕ → H → ℝ} {g : ℕ → H → EReal} {grad : ℕ → H → H} {FStar : ℕ → ℝ}
    {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hg : ∀ t, IsProperConvexLsc (g t))
    (hpl : ∀ t, IsProximalPLOn D μ (FStar t) (f t) (g t) (grad t) (1 / L))
    (hdiam : ∀ y ∈ D, ∀ z ∈ D, ‖y - z‖ ≤ D_diam)
    (hbdd : ∀ t, BddAbove (pointwiseVariation (fun k z ↦ f k z + (g k z).toReal) t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hopgm : IsStochasticOPGM D L g grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr0 : Integrable (fun ω ↦ (f 0 (x 0 ω) + (g 0 (x 0 ω)).toReal) - FStar 0) μP)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ f t (x t ω) + (g t (x t ω)).toReal) μP)
    (t : ℕ) :
    ∫ ω, ((f t (x t ω) + (g t (x t ω)).toReal) - FStar t) ∂μP ≤
      (1 - μ / L) ^ t * ∫ ω, ((f 0 (x 0 ω) + (g 0 (x 0 ω)).toReal) - FStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
          (2 * D_diam * ∫ ω, ‖e (τ - 1) ω‖ ∂μP +
            totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ) := by
  have he' := (hasSubWeibullGradNoise_iff e μP θ K).mp he
  have hL : 0 < L := (hf 0).pos
  have hγ_eq : Real.toNNReal (1 / L) = ⟨1 / L, div_nonneg zero_le_one hL.le⟩ :=
    Subtype.ext (Real.coe_toNNReal (1 / L) (div_nonneg zero_le_one hL.le))
  set F : ℕ → H → ℝ := fun k z ↦ f k z + (g k z).toReal
  set ζ : ℝ := 1 - μ / L
  set R : Ω → ℝ := fun ω ↦
    ζ ^ t * (F 0 (x 0 ω) - FStar 0) +
      ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
        (2 * D_diam * ‖e (τ - 1) ω‖ + totalVariation F D FStar τ)
  have hpoint : ∀ ω, F t (x t ω) - FStar t ≤ R ω := fun ω ↦
    opgm_regret_unravel_le hf hconv hg hpl hdiam hbdd hζ
      (fun k ↦ hopgm.1 k ω) (fun k ↦ hopgm.2.1 k ω)
      (fun k ↦ hγ_eq ▸ hopgm.2.2.1 k ω) (fun k ↦ hγ_eq ▸ hopgm.2.2.2 k ω) t
  have hterm_int : ∀ τ ∈ Finset.Icc 1 t, Integrable
      (fun ω ↦ ζ ^ (t - τ) * (2 * D_diam * ‖e (τ - 1) ω‖ + totalVariation F D FStar τ)) μP :=
    fun τ _ ↦
      (((he' (τ - 1)).integrable.const_mul (2 * D_diam)).add (integrable_const _)).const_mul _
  have h0_int : Integrable (fun ω ↦ ζ ^ t * (F 0 (x 0 ω) - FStar 0)) μP := hr0.const_mul (ζ ^ t)
  have hsum_int : Integrable (fun ω ↦ ∑ τ ∈ Finset.Icc 1 t,
      ζ ^ (t - τ) * (2 * D_diam * ‖e (τ - 1) ω‖ + totalVariation F D FStar τ)) μP :=
    opgm_integrable_finset_sum _ hterm_int
  have hR_int : Integrable R μP := h0_int.add hsum_int
  have hr_int : Integrable (fun ω ↦ F t (x t ω) - FStar t) μP := by
    refine Integrable.mono' hR_int ((hmeas t).sub aestronglyMeasurable_const)
      (ae_of_all _ fun ω ↦ ?_)
    have hpl_t := (isProximalPLOn_iff D μ (FStar t) (f t) (g t) (grad t) (1 / L)).mp (hpl t)
    rw [Real.norm_of_nonneg
      (sub_nonneg.mpr (hpl_t.2.2 (x t ω) (hopgm.1 t ω) (hopgm.2.1 t ω)).1)]
    exact hpoint ω
  have hint_le : ∫ ω, (F t (x t ω) - FStar t) ∂μP ≤ ∫ ω, R ω ∂μP :=
    integral_mono hr_int hR_int hpoint
  have hR_eval : ∫ ω, R ω ∂μP =
      ζ ^ t * ∫ ω, (F 0 (x 0 ω) - FStar 0) ∂μP +
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (2 * D_diam * ∫ ω, ‖e (τ - 1) ω‖ ∂μP + totalVariation F D FStar τ) := by
    dsimp only [R]
    rw [integral_add h0_int hsum_int, integral_const_mul, opgm_integral_finset_sum _ hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul,
      integral_add ((he' (τ - 1)).integrable.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  exact hint_le.trans_eq hR_eval

/-- **Theorem 4.1(2) — High-probability regret bound for stochastic OPGM**
(`\label{thm:regretOPGM}`,
`\label{eq:high_regretOPGM}`): for `0 < K''` and `0 < δ ≤ 2 * exp (-(θ / 2))`, with probability
at least `1 - δ`,
`(f t (x t ω) + (g t (x t ω)).toReal) - FStar t ≤
  Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ * K''`. -/
theorem opgm_high_prob_regret_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {D : Set H} {D_diam L μ θ r0Bound : ℝ}
    {f : ℕ → H → ℝ} {g : ℕ → H → EReal} {grad : ℕ → H → H} {FStar : ℕ → ℝ}
    {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hg : ∀ t, IsProperConvexLsc (g t))
    (hpl : ∀ t, IsProximalPLOn D μ (FStar t) (f t) (g t) (grad t) (1 / L))
    (hdiam : ∀ y ∈ D, ∀ z ∈ D, ‖y - z‖ ≤ D_diam)
    (hbdd : ∀ t, BddAbove (pointwiseVariation (fun k z ↦ f k z + (g k z).toReal) t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hopgm : IsStochasticOPGM D L g grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hr0 : ∀ ω, (f 0 (x 0 ω) + (g 0 (x 0 ω)).toReal) - FStar 0 ≤ r0Bound)
    (t : ℕ)
    (hK'' : 0 < (1 - μ / L) ^ t * r0Bound +
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
        (2 * D_diam * K (τ - 1) +
          totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.exp (-(θ / 2))) :
    1 - δ ≤ μP.real {ω | (f t (x t ω) + (g t (x t ω)).toReal) - FStar t ≤
      Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ *
        ((1 - μ / L) ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
            (2 * D_diam * K (τ - 1) +
              totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ))} := by
  have he' := (hasSubWeibullGradNoise_iff e μP θ K).mp he
  have : Nonempty Ω := opgm_nonempty_of_isProbabilityMeasure μP
  have ω0 : Ω := Classical.arbitrary Ω
  have hL : 0 < L := (hf 0).pos
  have hθ : 0 < θ := (he' 0).theta_pos
  have hγ_eq : Real.toNNReal (1 / L) = ⟨1 / L, div_nonneg zero_le_one hL.le⟩ :=
    Subtype.ext (Real.coe_toNNReal (1 / L) (div_nonneg zero_le_one hL.le))
  have hD_ne : D.Nonempty := ⟨x 0 ω0, hopgm.1 0 ω0⟩
  have hD_diam_nonneg : 0 ≤ D_diam := by
    have h0 := hdiam (x 0 ω0) (hopgm.1 0 ω0) (x 0 ω0) (hopgm.1 0 ω0)
    simpa using h0
  set F : ℕ → H → ℝ := fun k z ↦ f k z + (g k z).toReal
  set ζ : ℝ := 1 - μ / L
  set κ : ℝ := ζ ^ t * r0Bound + ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) * totalVariation F D FStar τ
  have hκ_nonneg : 0 ≤ κ := by
    have hpl_0 := (isProximalPLOn_iff D μ (FStar 0) (f 0) (g 0) (grad 0) (1 / L)).mp (hpl 0)
    have hr0_nonneg : 0 ≤ r0Bound :=
      (sub_nonneg.mpr (hpl_0.2.2 (x 0 ω0) (hopgm.1 0 ω0) (hopgm.2.1 0 ω0)).1).trans (hr0 ω0)
    refine add_nonneg (mul_nonneg (pow_nonneg hζ t) hr0_nonneg) (Finset.sum_nonneg fun τ _ ↦ ?_)
    exact mul_nonneg (pow_nonneg hζ _) (totalVariation_nonneg hD_ne (hbdd τ))
  set U : Ω → ℝ := fun ω ↦
    κ + ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (2 * D_diam)) * ‖e (τ - 1) ω‖
  set K_sum : ℝ :=
    ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (2 * D_diam)) * K (τ - 1)
  have hU_subW : IsSubWeibullMoment U μP θ (κ + K_sum) :=
    isSubWeibullMoment_const_add_sum hθ hκ_nonneg
      (fun τ ↦ he' (τ - 1))
      (fun τ ↦ mul_nonneg (pow_nonneg hζ _) (mul_nonneg zero_le_two hD_diam_nonneg))
      (Finset.Icc 1 t)
  have hK''_eq : κ + K_sum =
      ζ ^ t * r0Bound +
        ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
          (2 * D_diam * K (τ - 1) + totalVariation F D FStar τ) := by
    dsimp only [κ, K_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  rw [← hK''_eq] at hK'' ⊢
  have hprob := hU_subW.prob_abs_le hK'' hδ0 hδ
  refine hprob.trans (measureReal_mono (ofPred_subset_ofPred.mpr fun ω hle ↦ ?_))
  have hr_unravel := opgm_regret_unravel_le hf hconv hg hpl hdiam hbdd hζ
    (fun k ↦ hopgm.1 k ω) (fun k ↦ hopgm.2.1 k ω)
    (fun k ↦ hγ_eq ▸ hopgm.2.2.1 k ω) (fun k ↦ hγ_eq ▸ hopgm.2.2.2 k ω) t
  have hr_le_U : F t (x t ω) - FStar t ≤ U ω := by
    have hsplit : κ + ∑ τ ∈ Finset.Icc 1 t, (ζ ^ (t - τ) * (2 * D_diam)) * ‖e (τ - 1) ω‖ =
        ζ ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, ζ ^ (t - τ) *
            (2 * D_diam * ‖e (τ - 1) ω‖ + totalVariation F D FStar τ) := by
      dsimp only [κ]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    dsimp only [U]
    rw [hsplit]
    have h0 := mul_le_mul_of_nonneg_left (hr0 ω) (pow_nonneg hζ t)
    linarith
  have hpl_t := (isProximalPLOn_iff D μ (FStar t) (f t) (g t) (grad t) (1 / L)).mp (hpl t)
  have hU_nonneg : 0 ≤ U ω :=
    (sub_nonneg.mpr (hpl_t.2.2 (x t ω) (hopgm.1 t ω) (hopgm.2.1 t ω)).1).trans hr_le_U
  rw [abs_of_nonneg hU_nonneg] at hle
  exact hr_le_U.trans (hle.trans_eq (by ring))

/-- **Theorem 4.1(2) for `θ ≤ 2 * log 2` and unrestricted `δ ∈ (0, 1)`** (covering both
sub-Gaussian `θ = 1/2` and sub-exponential `θ = 1` noise): holds for all `δ ∈ (0, 1)`. -/
theorem opgm_high_prob_regret_le_of_theta_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] {D : Set H} {D_diam L μ θ r0Bound : ℝ}
    {f : ℕ → H → ℝ} {g : ℕ → H → EReal} {grad : ℕ → H → H} {FStar : ℕ → ℝ}
    {x e : ℕ → Ω → H} {K : ℕ → ℝ}
    (hf : ∀ t, HasSmoothGradOn D L (f t) (grad t)) (hconv : Convex ℝ D)
    (hg : ∀ t, IsProperConvexLsc (g t))
    (hpl : ∀ t, IsProximalPLOn D μ (FStar t) (f t) (g t) (grad t) (1 / L))
    (hdiam : ∀ y ∈ D, ∀ z ∈ D, ‖y - z‖ ≤ D_diam)
    (hbdd : ∀ t, BddAbove (pointwiseVariation (fun k z ↦ f k z + (g k z).toReal) t '' D))
    (hζ : 0 ≤ 1 - μ / L)
    (hopgm : IsStochasticOPGM D L g grad x e)
    (he : HasSubWeibullGradNoise e μP θ K)
    (hθ : θ ≤ 2 * Real.log 2)
    (hr0 : ∀ ω, (f 0 (x 0 ω) + (g 0 (x 0 ω)).toReal) - FStar 0 ≤ r0Bound)
    (t : ℕ)
    (hK'' : 0 < (1 - μ / L) ^ t * r0Bound +
      ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
        (2 * D_diam * K (τ - 1) +
          totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μP.real {ω | (f t (x t ω) + (g t (x t ω)).toReal) - FStar t ≤
      Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ *
        ((1 - μ / L) ^ t * r0Bound +
          ∑ τ ∈ Finset.Icc 1 t, (1 - μ / L) ^ (t - τ) *
            (2 * D_diam * K (τ - 1) +
              totalVariation (fun k z ↦ f k z + (g k z).toReal) D FStar τ))} := by
  refine opgm_high_prob_regret_le hf hconv hg hpl hdiam hbdd hζ hopgm he hr0 t hK'' hδ0 ?_
  have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-(θ / 2)) := by
    have hlog : -Real.log 2 ≤ -(θ / 2) := by linarith
    calc (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]
      _ ≤ Real.exp (-(θ / 2)) := Real.exp_le_exp.mpr hlog
  linarith

end ConvergenceTheorems

section ProximalPLWitness

/-- The `ℓ₁`-norm regularizer `x ↦ ((|x| : ℝ) : EReal)` on `ℝ` is proper, convex-epigraph, and
lower semicontinuous (`IsProperConvexLsc`). -/
theorem isProperConvexLsc_abs_ereal :
    IsProperConvexLsc (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  refine (isProperConvexLsc_iff _).mpr
    ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
      _ = a * |p.1| + b * |q.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * p.2 + b * q.2 := by nlinarith
  · exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous

/-- **Intended-domain Proximal-PL witness (Section 4)**: the `\ell_1`-regularized least-squares
composite objective `F(x) = x ^ 2 / 2 + |x|` satisfies `IsProximalPLOn (Set.Icc (-1) 1) 1 0` at
step scale `ξ = 1`. -/
theorem isProximalPLOn_l1_leastSquares :
    IsProximalPLOn (Set.Icc (-1 : ℝ) 1) 1 0
      (fun x ↦ x ^ 2 / 2) (fun x ↦ ((|x| : ℝ) : EReal)) (fun x ↦ x) 1 := by
  refine (isProximalPLOn_iff _ _ _ _ _ _ _).mpr ⟨zero_lt_one, zero_lt_one, fun x _ _ ↦ ?_⟩
  simp only [EReal.toReal_coe, sub_zero]
  refine ⟨by positivity, ?_⟩
  set S : Set ℝ := {v : ℝ | ∃ y : ℝ, ((|y| : ℝ) : EReal) ≠ ⊤ ∧
    v = ⟪x, y - x⟫ + 1 / (2 * 1) * ‖y - x‖ ^ 2 + |y| - |x|}
  have hsInf_le : sInf S ≤ -(x ^ 2 / 2 + |x|) := by
    refine csInf_le ⟨-(x ^ 2 / 2 + |x|), ?_⟩ ⟨0, EReal.coe_ne_top _, ?_⟩
    · rintro v ⟨y, _, rfl⟩
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg y, abs_nonneg y]
    · simp only [zero_sub, RCLike.inner_apply, conj_trivial, abs_zero, Real.norm_eq_abs, sq_abs]
      ring
  rw [proxPLQuantity_def]
  simp only [EReal.toReal_coe]
  have h21 : -(2 / (1 : ℝ)) = -2 := by norm_num
  rw [h21]
  dsimp only [S] at hsInf_le
  linarith

end ProximalPLWitness

end Papers.arxiv_2108_03285

end
