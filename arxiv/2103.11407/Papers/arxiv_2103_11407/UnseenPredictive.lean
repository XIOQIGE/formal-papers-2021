module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.PredictiveBayes
public import TauCeti.Probability.Distributions.Gamma.Poisson

/-!
# Unseen-Group Prediction (Corollary 3.3) and Generalized Gamma Predictive Formulas

Formalizes Corollary 3.3 (`Z_{J+1}^{(1)}` predictive law for a previously unseen group) and the
Section 3.5.1 generalized Gamma predictive calculations (`ggMtpPMF`, Negative Binomial failure
probability `q_j`, `\tilde{\psi}_{0,J}`) under standard Lean axioms.

## Main declarations

- Zero-customer thinning & Corollary 3.3: `ibpRate_zero`, `ibpRateStep_zero`,
  `posteriorUnseenPredictiveLaw`, `posteriorUnseenPredictiveLaw_def`,
  `isProbabilityMeasure_posteriorUnseenPredictiveLaw`,
  `posteriorUnseenPredictiveLaw_eq_posteriorGroupPredictiveLaw`,
  `posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs`,
  `posteriorUnseenPredictiveKernel`, `posteriorUnseenPredictiveKernel_apply`,
  `isMarkovKernel_posteriorUnseenPredictiveKernel`.
- Section 3.5.1 GG calculations: `gg_tildePsi0_eq`, `gg_hatZ_mtp_eq_mtpUnivariateMeasure`,
  `gg_hatZ_mtp_singleton`, `gg_hatZ_Ntilde_eq_negativeBinomial`, `gg_predictive_failure_prob_eq`.

## Source correspondence

Formalizes Section 3.5 Corollary 3.3 (`Z_{J+1}^{(1)}`) and Section 3.5.1 (``)
of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `MarkSpecializations` regarding conditioning
Proposition 3.5 on uncollapsed subcluster counts `(N_{j,k} = n_{j,k}, \hat{A}_{j,k,l})`. Also
note that `TauCeti.Probability.negativeBinomialMeasure` is parameterized by success probability
`1 - q_j` rather than failure probability `q_j`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

/-! ### Section 1: Zero-Customer Thinning and Corollary 3.3 (Unseen Group `Z_{J+1}^{(1)}`) -/

/-- At `M = 0`, `ibpRate ν G 0 = 0`. -/
@[simp, grind =] theorem ibpRate_zero (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) :
    ibpRate ν G 0 = 0 := by
  rw [ibpRate_def]
  simp

/-- At `M = 0`, `ibpRateStep ν G 0 = ibpRate ν G 1`. -/
@[simp, grind =] theorem ibpRateStep_zero (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] : ibpRateStep ν G 0 = ibpRate ν G 1 := by
  rw [← ibpRate_postThinnedLevyMeasure_one, postThinnedLevyMeasure_zero]

/-- **Corollary 3.3**: posterior predictive law of a first customer `Z_{J+1}^{(1)}` in a previously
unseen group `(ν_new, G_new)` given observed atoms `Y` and group counts `n` across `J` groups. -/
def posteriorUnseenPredictiveLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ) (Y : Fin r → X) : Measure (Measure X) :=
  hatZPredictiveLaw G₀ τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal)
    ν_new G_new 0 (fun k ↦ ∑ l : Fin J, n l k) Y

/-- Defining equation for `posteriorUnseenPredictiveLaw`. -/
theorem posteriorUnseenPredictiveLaw_def {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ) (Y : Fin r → X) :
    posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y =
      hatZPredictiveLaw G₀ τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal)
        ν_new G_new 0 (fun k ↦ ∑ l : Fin J, n l k) Y := (rfl)

/-- Every `posteriorUnseenPredictiveLaw` is a probability measure whenever each active base jump
posterior measure is a probability measure. -/
instance isProbabilityMeasure_posteriorUnseenPredictiveLaw {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    IsProbabilityMeasure (posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y) := by
  rw [posteriorUnseenPredictiveLaw_def]
  infer_instance

private lemma hatZPredictiveLaw_congr_new {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    {κ₁ κ₂ : ℝ≥0} (hκ : κ₁ = κ₂) {ν₁ ν₂ : Measure ℝ≥0} [s₁ : SigmaFinite ν₁] [s₂ : SigmaFinite ν₂]
    (hν : ν₁ = ν₂) {G₁ G₂ : Kernel ℝ≥0 ℝ≥0} [k₁ : IsMarkovKernel G₁] [k₂ : IsMarkovKernel G₂]
    (hG : G₁ = G₂) {M₁ M₂ : ℕ} (hM : M₁ = M₂) {c₁ c₂ : Fin r → ℕ} (hc : c₁ = c₂)
    (Y : Fin r → X) :
    hatZPredictiveLaw G₀ τ₀ κ₁ ν₁ G₁ M₁ c₁ Y = hatZPredictiveLaw G₀ τ₀ κ₂ ν₂ G₂ M₂ c₂ Y := by
  subst hκ; subst hν; subst hG; subst hM; subst hc
  have h1 : s₁ = s₂ := Subsingleton.elim _ _
  have h2 : k₁ = k₂ := Subsingleton.elim _ _
  subst h1; subst h2; rfl

/-- **Corollary 3.3 (group-extension identification)**: `posteriorUnseenPredictiveLaw` agrees with
`posteriorGroupPredictiveLaw` for the `(J + 1)`-group system extended by `ν_new`, `G_new`, and
`M_{J+1} = 0` observed customers at index `Fin.last J`. -/
theorem posteriorUnseenPredictiveLaw_eq_posteriorGroupPredictiveLaw {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_new]
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a_ext : ∀ j : Fin (J + 1), ∀ k : Fin r,
      Fin (Fin.snoc (α := fun _ ↦ Fin r → ℕ) n (fun _ ↦ 0) j k) →
        Fin (Fin.snoc (α := fun _ ↦ ℕ) M 0 j) → ℝ≥0) :
    let ν' : Fin (J + 1) → Measure ℝ≥0 := Fin.snoc (α := fun _ ↦ Measure ℝ≥0) ν ν_new
    let G' : Fin (J + 1) → Kernel ℝ≥0 ℝ≥0 := Fin.snoc (α := fun _ ↦ Kernel ℝ≥0 ℝ≥0) G G_new
    let M' : Fin (J + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) M 0
    let n' : Fin (J + 1) → Fin r → ℕ := Fin.snoc (α := fun _ ↦ Fin r → ℕ) n (fun _ ↦ 0)
    let _ : ∀ j, SigmaFinite (ν' j) := fun j ↦ Fin.lastCases
      (by dsimp only [ν']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [ν']; rw [Fin.snoc_castSucc]; infer_instance) j
    let _ : ∀ j, IsMarkovKernel (G' j) := fun j ↦ Fin.lastCases
      (by dsimp only [G']; rw [Fin.snoc_last]; infer_instance)
      (fun i ↦ by dsimp only [G']; rw [Fin.snoc_castSucc]; infer_instance) j
    posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y =
      posteriorGroupPredictiveLaw G₀ τ₀ ν' G' M' (Fin.last J) n' Y a_ext := by
  intro ν' G' M' n' _ _
  have hκ : ∑ l : Fin (J + 1), (ibpRate (ν' l) (G' l) (M' l)).toNNReal =
      ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (ibpRate (ν' (Fin.last J)) (G' (Fin.last J)) (M' (Fin.last J))).toNNReal = 0 := by
      dsimp only [ν', G', M']
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, ibpRate_zero, ENNReal.toNNReal_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [ν', G', M']
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hcounts : (fun k : Fin r ↦ ∑ l : Fin (J + 1), n' l k) = fun k ↦ ∑ l : Fin J, n l k := by
    funext k
    rw [Fin.sum_univ_castSucc]
    have hlast : n' (Fin.last J) k = 0 := by dsimp only [n']; rw [Fin.snoc_last]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [n']; rw [Fin.snoc_castSucc]
  have hν_last : ν' (Fin.last J) = ν_new := by dsimp only [ν']; rw [Fin.snoc_last]
  have hG_last : G' (Fin.last J) = G_new := by dsimp only [G']; rw [Fin.snoc_last]
  have hM_last : M' (Fin.last J) = 0 := by dsimp only [M']; rw [Fin.snoc_last]
  have hhat_eq :
      hatZPredictiveLaw G₀ τ₀ (∑ l : Fin (J + 1), (ibpRate (ν' l) (G' l) (M' l)).toNNReal)
        (ν' (Fin.last J)) (G' (Fin.last J)) (M' (Fin.last J)) (fun k ↦ ∑ l, n' l k) Y =
      hatZPredictiveLaw G₀ τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal)
        ν_new G_new 0 (fun k ↦ ∑ l, n l k) Y :=
    hatZPredictiveLaw_congr_new G₀ τ₀ hκ hν_last hG_last hM_last hcounts Y
  have _ : IsProbabilityMeasure
      (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n' (Fin.last J) k) ↦
        (groupJumpPosteriorKernel (ν' (Fin.last J)) (G' (Fin.last J)) (M' (Fin.last J))
          (a_ext (Fin.last J) k l)).bind (G' (Fin.last J))) := by
    have _ (k : Fin r) (l : Fin (n' (Fin.last J) k)) : IsProbabilityMeasure
        ((groupJumpPosteriorKernel (ν' (Fin.last J)) (G' (Fin.last J)) (M' (Fin.last J))
          (a_ext (Fin.last J) k l)).bind (G' (Fin.last J))) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ (G' _).measurable.aemeasurable]; simp⟩
    infer_instance
  have hzero_sum (q : Measure X × (∀ k : Fin r, Fin (n' (Fin.last J) k) → ℝ≥0)) :
      (∑ k : Fin r, (∑ l : Fin (n' (Fin.last J) k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk0 : n' (Fin.last J) k = 0 := by dsimp only [n']; rw [Fin.snoc_last]
      have hsum0 : (∑ l : Fin (n' (Fin.last J) k), (q.2 k l : ℝ≥0∞)) = 0 :=
        Finset.sum_eq_zero fun l ↦ absurd l.isLt (by simp [hk0])
      rw [hsum0, zero_smul]
  rw [posteriorGroupPredictiveLaw_def]
  dsimp only
  simp_rw [hzero_sum, add_zero]
  rw [hhat_eq, ← posteriorUnseenPredictiveLaw_def]
  change posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y =
    ((posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y).prod _).map Prod.fst
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- **Corollary 3.3 (explicit Poisson--`MtP` and observed-jump decomposition)**: unconditional
representation of `posteriorUnseenPredictiveLaw` with `γ = (ibpRate ν_new G_new 1).toNNReal` and
i.i.d. `univariateTruncMarkMeasure ν_new G_new 0` marks. -/
theorem posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (hnew0 : ibpRate ν_new G_new 1 ≠ 0)
    (hnewtop : ibpRate ν_new G_new 1 < ∞)
    (hmtp_post0 : mtpTotalRate
      (tiltedLevyMeasure τ₀ (∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal))
      (ibpRate ν_new G_new 1).toNNReal ≠ 0)
    (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let γ : ℝ≥0 := (ibpRate ν_new G_new 1).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        ((Measure.pi fun k : Fin r ↦
            (baseJumpPosteriorMeasure τ₀ κ (∑ l, n l k)).bind
              (fun L ↦ poissonMeasure (γ * L))).prod
          (Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν_new G_new 0))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1,
            (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + r) l : ℝ≥0∞)) •
              Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r,
            (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) • Measure.dirac (Y k))) := by
  intro κ γ τ_post φ G0_bar
  rw [posteriorUnseenPredictiveLaw_def]
  have hstep0 : ibpRateStep ν_new G_new 0 ≠ 0 := by rwa [ibpRateStep_zero]
  have hsteptop : ibpRateStep ν_new G_new 0 < ∞ := by rwa [ibpRateStep_zero]
  have hmtp' : mtpTotalRate (tiltedLevyMeasure τ₀ κ) (ibpRateStep ν_new G_new 0).toNNReal ≠ 0 := by
    rwa [ibpRateStep_zero]
  simpa only [ibpRateStep_zero] using hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs G₀ hG₀ τ₀ hτ₀ κ
    ν_new G_new 0 hstep0 hsteptop hmtp' (fun k ↦ ∑ l, n l k) Y

/-- Giry-measurable Markov kernel mapping `(Y, Â)` to `posteriorUnseenPredictiveLaw`. -/
def posteriorUnseenPredictiveKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    Kernel ((Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))
      (Measure X) :=
  let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
  let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
  let K_ibp : Kernel (Measure X) (Measure X) :=
    (ibpKernel (postThinnedLevyMeasure ν_new G_new 0) G_new 1).map (fun z ↦ z 0)
  (K_ibp.comp (posteriorBaseCRMKernel G₀ τ₀ κ counts)).comap Prod.fst measurable_fst

/-- Evaluation of `posteriorUnseenPredictiveKernel`. -/
@[simp, grind =] theorem posteriorUnseenPredictiveKernel_apply {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))]
    (p : (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) :
    posteriorUnseenPredictiveKernel G₀ τ₀ ν G M ν_new G_new n p =
      posteriorUnseenPredictiveLaw G₀ τ₀ ν G M ν_new G_new n p.1 := by
  dsimp only [posteriorUnseenPredictiveKernel]
  rw [Kernel.comap_apply, Kernel.comp_apply, posteriorBaseCRMKernel_apply,
    posteriorUnseenPredictiveLaw_def, hatZPredictiveLaw_def]
  refine Measure.bind_congr_right (ae_of_all _ fun B₀ ↦ ?_)
  exact Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)) B₀

/-- `posteriorUnseenPredictiveKernel` is a Markov kernel. -/
instance isMarkovKernel_posteriorUnseenPredictiveKernel {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    (M : Fin J → ℕ) (ν_new : Measure ℝ≥0) [SigmaFinite ν_new] (G_new : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G_new] (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    IsMarkovKernel (posteriorUnseenPredictiveKernel G₀ τ₀ ν G M ν_new G_new n) :=
  ⟨fun p ↦ by rw [posteriorUnseenPredictiveKernel_apply]; infer_instance⟩

/-! ### Section 2: Generalized Gamma Prediction Calculations (Section 3.5.1 ``) -/

/-- **Section 3.5.1 `\tilde{\psi}_{0,J}(\gamma)`**: for `B₀ ~ GG(α, ζ; θ₀ G₀)`, the tilted
posterior Laplace exponent equals `ENNReal.ofReal (θ₀ * ggLaplaceExponent α (ζ + κ) γ)`. -/
theorem gg_tildePsi0_eq {α ζ θ₀ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ₀ : 0 ≤ θ₀) (κ γ : ℝ≥0) :
    mtpTotalRate (tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ) γ =
      ENNReal.ofReal (θ₀ * ggLaplaceExponent α (ζ + (κ : ℝ)) (γ : ℝ)) := by
  have hζκ : 0 ≤ ζ + (κ : ℝ) := add_nonneg hζ κ.coe_nonneg
  have hζκ_pos : α ≤ 0 → 0 < ζ + (κ : ℝ) := fun h ↦
    add_pos_of_pos_of_nonneg (hζ_pos h) κ.coe_nonneg
  rw [tiltedLevyMeasure_ggLevyMeasureNNReal hα hθ₀ κ, mtpTotalRate_def]
  simpa only [mul_comm (γ : ℝ≥0∞) _] using
    lintegral_one_sub_expNeg_ggLevyMeasureNNReal hα hζκ hζκ_pos hθ₀ γ

/-- In the generalized Gamma case (`B₀ ~ GG(α, ζ; θ₀ G₀)`), the predictive new-cluster count law
`(mtpMeasureNNReal (tiltedLevyMeasure τ₀ κ) (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)` equals
`mtpUnivariateMeasure (ggLevyDensity α (ζ + κ) θ₀) γ`. -/
theorem gg_hatZ_mtp_eq_mtpUnivariateMeasure {α ζ θ₀ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ₀ : 0 < θ₀) (κ : ℝ≥0) {γ : ℝ≥0} (hγ : 0 < γ) :
    (mtpMeasureNNReal (tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ)
        (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0) =
      mtpUnivariateMeasure (ggLevyDensity α (ζ + (κ : ℝ)) θ₀) (γ : ℝ) := by
  have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hζκ : 0 ≤ ζ + (κ : ℝ) := add_nonneg hζ κ.coe_nonneg
  have hζκ_pos : α ≤ 0 → 0 < ζ + (κ : ℝ) := fun h ↦
    add_pos_of_pos_of_nonneg (hζ_pos h) κ.coe_nonneg
  have hw : ∑ _ : Fin 1, γ ≠ 0 := by simpa using hγ.ne'
  have hsum_w : (∑ _ : Fin 1, (γ : ℝ)) = (γ : ℝ) := by simp
  have hpos : 0 < ∫ x in Ioi (0 : ℝ),
      (1 - Real.exp (-x * ∑ _ : Fin 1, (γ : ℝ))) * ggLevyDensity α (ζ + (κ : ℝ)) θ₀ x := by
    rw [hsum_w, integral_one_sub_exp_mul_ggLevyDensity hα hζκ hζκ_pos hγR.le]
    exact mul_pos hθ₀ (ggLaplaceExponent_pos_val hζκ hζκ_pos hγR)
  rw [tiltedLevyMeasure_ggLevyMeasureNNReal hα hθ₀.le κ, ggLevyMeasureNNReal_def,
    show (fun x : Fin 1 → ℕ ↦ x 0) = fun x : Fin 1 → ℕ ↦ ∑ i, x i from
      funext fun x ↦ (Fin.sum_univ_one x).symm]
  have hint : IntegrableOn
      (fun x ↦ (1 - Real.exp (-x * (γ : ℝ))) * ggLevyDensity α (ζ + (κ : ℝ)) θ₀ x) (Ioi 0) :=
    integrableOn_one_sub_exp_mul_ggLevyDensity hα hζκ hζκ_pos hγR.le
  simpa only [hsum_w] using map_sum_mtpMeasureNNReal_pushRealToNNReal
    (measurable_ggLevyDensity α (ζ + (κ : ℝ)) θ₀)
    (fun _ hx ↦ ggLevyDensity_of_nonpos α (ζ + (κ : ℝ)) θ₀ hx)
    (fun _ _ ↦ ggLevyDensity_nonneg hα hθ₀.le _) hw (by rw [hsum_w]; exact hint) hpos

/-- **Section 3.5.1 `p_α(m | γ, ζ + κ)`**: singleton probability mass of the new-cluster count
`X̃_{j,k}` in `hatZPredictiveLaw` under `B₀ ~ GG(α, ζ; θ₀ G₀)`. -/
theorem gg_hatZ_mtp_singleton {α ζ θ₀ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ₀ : 0 < θ₀) (κ : ℝ≥0) {γ : ℝ≥0} (hγ : 0 < γ) (m : ℕ) :
    (mtpMeasureNNReal (tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ)
        (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0) {m} =
      ENNReal.ofReal (ggMtpPMF α (ζ + (κ : ℝ)) (γ : ℝ) m) := by
  have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hζκ : 0 ≤ ζ + (κ : ℝ) := add_nonneg hζ κ.coe_nonneg
  have hζκ_pos : α ≤ 0 → 0 < ζ + (κ : ℝ) := fun h ↦
    add_pos_of_pos_of_nonneg (hζ_pos h) κ.coe_nonneg
  rw [gg_hatZ_mtp_eq_mtpUnivariateMeasure hα hζ hζ_pos hθ₀ κ hγ]
  exact mtpUnivariateMeasure_gg_singleton hα hγR hζκ hθ₀ hζκ_pos m

/-- **Section 3.5.1 `Ñ_{j,k} ~ NB(n_k - α, q_j)`**: for `B₀ ~ GG(α, ζ; θ₀ G₀)`, mixing
`poissonMeasure (γ * L)` against `baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ n_k`
equals `negativeBinomialMeasure (n_k - α) ((ζ + κ) / (ζ + κ + γ))` (success probability
`1 - q_j = (ζ + κ) / (ζ + κ + γ)`). -/
theorem gg_hatZ_Ntilde_eq_negativeBinomial {α ζ θ₀ : ℝ} (hα : α < 1) {κ : ℝ≥0} (hκ : 0 < κ)
    (hζ : 0 ≤ ζ) (hθ₀ : 0 < θ₀) (γ : ℝ≥0) {n_k : ℕ} (hn : 1 ≤ n_k) :
    (baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ₀) κ n_k).bind
        (fun L ↦ poissonMeasure (γ * L)) =
      negativeBinomialMeasure ((n_k : ℝ) - α)
        ((ζ + (κ : ℝ)) / (ζ + (κ : ℝ) + (γ : ℝ))) := by
  have hshape : 0 < (n_k : ℝ) - α := by
    have hnR : (1 : ℝ) ≤ (n_k : ℝ) := by exact_mod_cast hn
    linarith
  have hrate : 0 < ζ + (κ : ℝ) := by
    have hκR : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hm_pois : Measurable fun L : ℝ≥0 ↦ poissonMeasure (γ * L) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
  rw [baseJumpPosteriorMeasure_ggLevyMeasureNNReal hα hκ hζ hθ₀ hn,
    Measure.bind_map measurable_real_toNNReal.aemeasurable hm_pois.aemeasurable]
  exact TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal hshape hrate γ

/-- **Section 3.5.1 failure-probability identity `q_j`**: relates `1 - (ζ + κ) / (ζ + κ + γ)`
to `(ψ_{j₀}(M_{j₀} + 1) - ψ_{j₀}(M_{j₀})) / (ζ + ∑_{l ≠ j₀} ψ_l(M_l) + ψ_{j₀}(M_{j₀} + 1))`. -/
theorem gg_predictive_failure_prob_eq {J : ℕ} {ζ : ℝ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hfin : ∀ j, ibpRate (ν j) (G j) (M j) < ∞) (j₀ : Fin J)
    (hstep_top : ibpRateStep (ν j₀) (G j₀) (M j₀) < ∞)
    (hpos : 0 < ζ + ∑ l : Fin J, ((ibpRate (ν l) (G l) (M l)).toNNReal : ℝ)) :
    let ψ : Fin J → ℝ := fun l ↦ ((ibpRate (ν l) (G l) (M l)).toNNReal : ℝ)
    let γ : ℝ := ((ibpRateStep (ν j₀) (G j₀) (M j₀)).toNNReal : ℝ)
    let κ : ℝ := ∑ l : Fin J, ψ l
    1 - (ζ + κ) / (ζ + κ + γ) =
      (((ibpRate (ν j₀) (G j₀) (M j₀ + 1)).toNNReal : ℝ) - ψ j₀) /
        (ζ + (∑ l ∈ Finset.univ.erase j₀, ψ l) +
          ((ibpRate (ν j₀) (G j₀) (M j₀ + 1)).toNNReal : ℝ)) := by
  intro ψ γ κ
  have hsucc : ((ibpRate (ν j₀) (G j₀) (M j₀ + 1)).toNNReal : ℝ) = ψ j₀ + γ := by
    have h1 := ENNReal.toNNReal_add (hfin j₀).ne hstep_top.ne
    rw [← ibpRate_succ] at h1
    simpa only [NNReal.coe_add] using congrArg NNReal.toReal h1
  have hsplit : κ = (∑ l ∈ Finset.univ.erase j₀, ψ l) + ψ j₀ := by
    dsimp only [κ]
    rw [← Finset.add_sum_erase _ ψ (Finset.mem_univ j₀), add_comm]
  have hden_pos : 0 < ζ + κ + γ := add_pos_of_pos_of_nonneg hpos (NNReal.coe_nonneg _)
  rw [hsucc, show ζ + (∑ l ∈ Finset.univ.erase j₀, ψ l) + (ψ j₀ + γ) = ζ + κ + γ by
    rw [hsplit]; ring]
  have hden_ne : ζ + κ + γ ≠ 0 := hden_pos.ne'
  field_simp [hden_ne]
  ring

end Papers.arxiv_2103_11407
