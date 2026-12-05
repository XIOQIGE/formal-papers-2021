module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.PredictiveCouplingDefs

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Multi-Group Customer `(M_{j₀} + 1)` Bayes Predictive Coupling (Proposition 3.5)

Formalizes the `(M_{j₀} + 1)` customer-extension Bayes coupling for `hibpJointLaw` and the
associated slice predictive conditioning theorem `coupledSubclusterLaw_slice_predictive_eq_compProd`
yielding `posteriorGroupPredictiveKernel` under standard Lean axioms.

## Main declarations

- `hibpJointLaw_update_succ_eq_coupledSubclusterLaw_compProd`
- `coupledSubclusterLaw_slice_predictive_eq_compProd`

## Source correspondence

Formalizes the multi-group `(M_{j₀} + 1)` Bayes predictive conditioning claims of Section 3.5
Proposition 3.5 (``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`)
under standard Lean axioms.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `MarkSpecializations` regarding conditioning
Proposition 3.5 on uncollapsed subcluster counts `(N_{j,k} = n_{j,k}, \hat{A}_{j,k,l})`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

private lemma lintegral_finset_sum_measure_cpc {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_prod_infinitePi_cpc {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma lintegral_pow_poissonMeasure_cpc (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∫⁻ k : ℕ, q ^ k ∂poissonMeasure r =
      (ENNReal.expNeg ((r : ℝ≥0∞) * (1 - q)) : ℝ≥0∞) := by
  set z : ℝ := q.toReal
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hz1 : z ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  have hq_eq : q = ENNReal.ofReal z :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)).symm
  simp_rw [show ∀ k : ℕ, q ^ k = ENNReal.ofReal (z ^ k) from fun k ↦ by
    rw [hq_eq, ENNReal.ofReal_pow hz0]]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg hz0 k) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r z)]
  have hexp : (r : ℝ≥0∞) * (1 - q) = (((r : ℝ) * (1 - z)).toNNReal : ℝ≥0∞) := by
    rw [hq_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hz0, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]; rfl
  rw [hexp, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
    Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg r) (sub_nonneg.mpr hz1))]
  congr 2; ring

private lemma lintegral_coupledMarkArrayLaw_expNeg_cpc {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (j₀ : Fin J) [SigmaFinite (ν j₀)] (ξ : ℕ) (X_cnt : ℕ → Fin J → ℕ)
    (v : ∀ j : Fin J, ℕ → Fin (M j) → ℝ≥0∞) (g_j0 : ℕ → ℝ≥0∞) :
    let w_next (k : ℕ) (a : Fin (M j₀) → ℝ≥0) : ℝ≥0∞ :=
      (ENNReal.expNeg (∑ i : Fin (M j₀), (a i : ℝ≥0∞) * v j₀ k i) : ℝ≥0∞) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 k) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) a).bind (G j₀))
    ∫⁻ A_hat,
        (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
          ∑ i : Fin (M j), (A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞) *
        ∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j₀),
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 k) : ℝ≥0∞)
            ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
              (A_hat j₀ (k, l))).bind (G j₀))
        ∂coupledMarkArrayLaw ν G M =
      ∏ k ∈ Finset.range ξ,
        ((∏ j ∈ Finset.univ.erase j₀,
          (∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞)
            ∂jointTruncMarkMeasure (ν j) (G j) (M j)) ^ (X_cnt k j)) *
          (∫⁻ a, w_next k a ∂jointTruncMarkMeasure (ν j₀) (G j₀) (M j₀)) ^ (X_cnt k j₀)) := by
  intro w_next
  let μ (j : Fin J) := jointTruncMarkMeasure (ν j) (G j) (M j)
  let _ (j : Fin J) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let S (j : Fin J) : Finset (ℕ × ℕ) :=
    (Finset.range ξ).biUnion fun k ↦ (Finset.range (X_cnt k j)).map (emb k)
  have hdisj (j : Fin J) : ∀ k₁ ∈ Finset.range ξ, ∀ k₂ ∈ Finset.range ξ, k₁ ≠ k₂ →
      Disjoint ((Finset.range (X_cnt k₁ j)).map (emb k₁))
        ((Finset.range (X_cnt k₂ j)).map (emb k₂)) := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_map.mp hp₁ with ⟨l₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨l₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hS_sum (j : Fin J) (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) :
      ∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
          ∑ i : Fin (M j), (A_j (k, l) i : ℝ≥0∞) * v j k i =
        ∑ p ∈ S j, ∑ i : Fin (M j), (A_j p i : ℝ≥0∞) * v j p.1 i := by
    dsimp [S]; rw [Finset.sum_biUnion (hdisj j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_map]; rfl
  have hm_post (k : ℕ) : Measurable fun a : Fin (M j₀) → ℝ≥0 ↦
      ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 k) : ℝ≥0∞)
        ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) a).bind (G j₀)) :=
    (show Measurable fun r : (Fin (M j₀) → ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g_j0 k) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right'
      (κ := (G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)))
  let fac (j : Fin J) (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) : ℝ≥0∞ :=
    if h : j = j₀ then
      ∏ p ∈ S j₀, w_next p.1 (h ▸ A_j p)
    else
      ∏ p ∈ S j, (ENNReal.expNeg (∑ i, (A_j p i : ℝ≥0∞) * v j p.1 i) : ℝ≥0∞)
  have hfac_eq (A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) :
      (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
          ∑ i : Fin (M j), (A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞) *
        ∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j₀),
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 k) : ℝ≥0∞)
            ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
              (A_hat j₀ (k, l))).bind (G j₀)) =
        ∏ j : Fin J, fac j (A_hat j) := by
    simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀)]
    have hprod_ne :
        (∏ j ∈ Finset.univ.erase j₀, ∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
          ∏ i : Fin (M j), (ENNReal.expNeg ((A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)) =
          ∏ j ∈ Finset.univ.erase j₀, fac j (A_hat j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      dsimp only [fac]
      split_ifs with h
      · exact absurd h hjne
      · have h1 : (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j),
          ∏ i, (ENNReal.expNeg ((A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞)) =
          (ENNReal.expNeg (∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j),
            ∑ i, (A_hat j (k, l) i : ℝ≥0∞) * v j k i) : ℝ≥0∞) := by
          simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
        rw [h1, hS_sum j (A_hat j), ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    rw [mul_assoc, hprod_ne]
    congr 1
    dsimp only [fac]
    simp only [↓reduceDIte]
    have h0 : (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j₀),
        ∏ i, (ENNReal.expNeg ((A_hat j₀ (k, l) i : ℝ≥0∞) * v j₀ k i) : ℝ≥0∞)) =
        ∏ p ∈ S j₀, (ENNReal.expNeg (∑ i, (A_hat j₀ p i : ℝ≥0∞) * v j₀ p.1 i) : ℝ≥0∞) := by
      have h1 : (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j₀),
          ∏ i, (ENNReal.expNeg ((A_hat j₀ (k, l) i : ℝ≥0∞) * v j₀ k i) : ℝ≥0∞)) =
          (ENNReal.expNeg (∑ k ∈ Finset.range ξ, ∑ l ∈ Finset.range (X_cnt k j₀),
            ∑ i, (A_hat j₀ (k, l) i : ℝ≥0∞) * v j₀ k i) : ℝ≥0∞) := by
        simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      rw [h1, hS_sum j₀ (A_hat j₀), ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    have hpost : (∏ k ∈ Finset.range ξ, ∏ l ∈ Finset.range (X_cnt k j₀),
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 k) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
            (A_hat j₀ (k, l))).bind (G j₀))) =
        ∏ p ∈ S j₀, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g_j0 p.1) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (A_hat j₀ p)).bind (G j₀)) := by
      dsimp only [S]
      rw [Finset.prod_biUnion (hdisj j₀)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_map]; rfl
    rw [h0, hpost, ← Finset.prod_mul_distrib]
  simp_rw [hfac_eq]
  have hm_fac (j : Fin J) : Measurable (fac j) := by
    dsimp only [fac]
    by_cases h : j = j₀
    · subst h; simp only [↓reduceDIte]
      exact Finset.measurable_prod (S j) fun p _ ↦
        (by fun_prop : Measurable fun A_j : ℕ × ℕ → Fin (M j) → ℝ≥0 ↦
          (ENNReal.expNeg (∑ i, (A_j p i : ℝ≥0∞) * v j p.1 i) : ℝ≥0∞)).mul
          ((hm_post p.1).comp (measurable_pi_apply p))
    · have hne0 : ¬ j = j₀ := h
      simp only [hne0, ↓reduceDIte]
      exact Finset.measurable_prod (S j) fun p _ ↦ by fun_prop
  rw [coupledMarkArrayLaw_def, lintegral_pi_prod_of_isProbabilityMeasure _ hm_fac]
  have hj_ne (j : Fin J) (hjne : j ≠ j₀) :
      ∫⁻ A_j, fac j A_j ∂Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ j) =
        ∏ k ∈ Finset.range ξ,
          (∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞) ∂μ j) ^ (X_cnt k j) := by
    have hne0 : ¬ j = j₀ := hjne
    dsimp only [fac]; simp only [hne0, ↓reduceDIte]
    rw [lintegral_finset_prod_infinitePi_cpc (fun _ : ℕ × ℕ ↦ μ j) (S j)
      (g := fun (p : ℕ × ℕ) (a : Fin (M j) → ℝ≥0) ↦
        (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j p.1 i) : ℝ≥0∞))
      fun p ↦ by fun_prop]
    dsimp only [S]; rw [Finset.prod_biUnion (hdisj j)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]
    have hc : ∀ l ∈ Finset.range (X_cnt k j),
        ∫⁻ y, (ENNReal.expNeg (∑ i, (y i : ℝ≥0∞) * v j (emb k l).1 i) : ℝ≥0∞) ∂μ j =
          ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j k i) : ℝ≥0∞) ∂μ j := fun _ _ ↦ rfl
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  have hj_eq : ∫⁻ A_j, fac j₀ A_j ∂Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ j₀) =
      ∏ k ∈ Finset.range ξ, (∫⁻ a, w_next k a ∂μ j₀) ^ (X_cnt k j₀) := by
    dsimp only [fac]; simp only [↓reduceDIte]
    rw [lintegral_finset_prod_infinitePi_cpc (fun _ : ℕ × ℕ ↦ μ j₀) (S j₀)
      (g := fun (p : ℕ × ℕ) (a : Fin (M j₀) → ℝ≥0) ↦ w_next p.1 a)
      fun p ↦ (by fun_prop : Measurable fun a : Fin (M j₀) → ℝ≥0 ↦
        (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * v j₀ p.1 i) : ℝ≥0∞)).mul (hm_post p.1)]
    dsimp only [S]; rw [Finset.prod_biUnion (hdisj j₀)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]
    have hc : ∀ l ∈ Finset.range (X_cnt k j₀),
        ∫⁻ y, w_next (emb k l).1 y ∂μ j₀ = ∫⁻ a, w_next k a ∂μ j₀ := fun _ _ ↦ rfl
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀), hj_eq,
    Finset.prod_congr rfl fun j hj ↦ hj_ne j (Finset.mem_erase.mp hj).1, Finset.prod_comm,
    ← Finset.prod_mul_distrib]

private lemma lintegral_jointTruncMarkMeasure_one_sub_expNeg_cpc {M : ℕ}
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) (u : Fin M → ℝ≥0∞) :
    (ibpRate ν G M) *
        (1 - ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
          ∂jointTruncMarkMeasure ν G M) =
      ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν := by
  let _ : IsProbabilityMeasure (jointTruncMarkMeasure ν G M) :=
    isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  have hm : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by fun_prop
  have hle (a : Fin M → ℝ≥0) : (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have h1 : 1 - ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
        ∂jointTruncMarkMeasure ν G M =
      ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
        ∂jointTruncMarkMeasure ν G M := by
    rw [lintegral_sub hm (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
      mul_one]
  rw [h1, jointTruncMarkMeasure_def, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop.ne, one_mul, activeMarkMeasure_def]
  have hcompl : ∫⁻ a in (activeMarkEvent M)ᶜ,
      (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)) ∂(ν.bind (piMarkKernel G M)) =
      0 := by
    rw [compl_activeMarkEvent_eq_singleton_zero]
    exact setLIntegral_eq_zero (measurableSet_singleton 0) fun a ha ↦ by
      simp [mem_singleton_iff.mp ha]
  have hunion := lintegral_add_compl
    (fun a ↦ 1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
    (measurableSet_activeMarkEvent M) (μ := ν.bind (piMarkKernel G M))
  change _ + ∫⁻ a in (activeMarkEvent M)ᶜ, _ ∂(ν.bind (piMarkKernel G M)) =
    ∫⁻ a, _ ∂(ν.bind (piMarkKernel G M)) at hunion
  rw [hcompl, add_zero] at hunion
  rw [hunion, Measure.lintegral_bind (piMarkKernel G M).measurable.aemeasurable
    (Measurable.aemeasurable (measurable_const.sub hm :
      Measurable fun a ↦ 1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)))]
  refine lintegral_congr fun s ↦ ?_
  rw [piMarkKernel_apply]
  change ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
      ∂(Measure.pi fun _ : Fin M ↦ G s) = _
  rw [lintegral_sub hm (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ,
    mul_one]
  congr 1; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  exact lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
    fun i ↦ measurable_expNeg_mul_nnreal (u i)

private lemma one_sub_jointTruncMarkMeasure_w_next {M : ℕ}
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞)
    (u : Fin M → ℝ≥0∞) (v : ℝ≥0∞) :
    let w_next (a : Fin M → ℝ≥0) : ℝ≥0∞ :=
      (ENNReal.expNeg (∑ i : Fin M, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel ν G M a).bind G)
    ibpRate ν G M * (1 - ∫⁻ a, w_next a ∂jointTruncMarkMeasure ν G M) +
      ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s)
        ∂postThinnedLevyMeasure ν G M =
      ∫⁻ s, (1 - (∏ i : Fin M, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s) ∂ν := by
  intro w_next
  let _ : IsProbabilityMeasure (jointTruncMarkMeasure ν G M) :=
    isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) :=
    ⟨by rw [activeMarkJumpJoint_univ]; exact htop⟩
  let g_joint (p : (Fin M → ℝ≥0) × ℝ≥0) : ℝ≥0∞ :=
    (ENNReal.expNeg (∑ i : Fin M, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞) *
      ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G p.2
  have hg_le (p : (Fin M → ℝ≥0) × ℝ≥0) : g_joint p ≤ 1 :=
    mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      ((lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
        (by simp))
  have hm_gjoint : Measurable g_joint :=
    (by fun_prop : Measurable fun p : (Fin M → ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞)).mul
      ((show Measurable fun r : ((Fin M → ℝ≥0) × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * v) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right' (κ := G.comap Prod.snd measurable_snd))
  have hw_eq (a : Fin M → ℝ≥0) :
      w_next a = ∫⁻ s : ℝ≥0, g_joint (a, s) ∂groupJumpPosteriorKernel ν G M a := by
    dsimp only [w_next, g_joint]
    have hm_b : Measurable fun b : ℝ≥0 ↦ (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) := by fun_prop
    have hm_gs : Measurable fun s : ℝ≥0 ↦
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s :=
      (show Measurable fun r : ℝ≥0 × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * v) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right' (κ := G)
    rw [Measure.lintegral_bind G.measurable.aemeasurable hm_b.aemeasurable,
      ← lintegral_const_mul _ hm_gs]
  have hW_eq : ∫⁻ a, w_next a ∂jointTruncMarkMeasure ν G M =
      ∫⁻ p, g_joint p ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) := by
    simp_rw [hw_eq]
    rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel ν G htop]
    exact (Measure.lintegral_compProd hm_gjoint).symm
  have hW_le : ∫⁻ a, w_next a ∂jointTruncMarkMeasure ν G M ≤ 1 := by
    rw [hW_eq]
    exact (lintegral_mono hg_le).trans (by
      rw [lintegral_one, smul_apply, smul_eq_mul, activeMarkJumpJoint_univ,
        ENNReal.inv_mul_cancel h0 htop.ne])
  have hW_top : ∫⁻ p, g_joint p ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) ≠ ∞ := by
    rw [← hW_eq]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hW_le
  have h1_sub : 1 - ∫⁻ a, w_next a ∂jointTruncMarkMeasure ν G M =
      (ibpRate ν G M)⁻¹ * ∫⁻ p, (1 - g_joint p) ∂activeMarkJumpJoint ν G M := by
    have hsub : ∫⁻ p, (1 - g_joint p) ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) =
        1 - ∫⁻ p, g_joint p ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) := by
      rw [lintegral_sub hm_gjoint hW_top (ae_of_all _ hg_le), lintegral_one, smul_apply,
        smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]
    rw [hW_eq, ← hsub, lintegral_smul_measure, smul_eq_mul]
  rw [h1_sub, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop.ne, one_mul, add_comm]
  let h_fn (s : ℝ≥0) : ℝ≥0∞ := ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s
  have hm_h : Measurable h_fn :=
    (show Measurable fun r : ℝ≥0 × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * v) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right' (κ := G)
  have hh_le (s : ℝ≥0) : h_fn s ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans (by simp)
  have hm0 : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ M :=
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M
  have h1 : ∫⁻ s, (1 - h_fn s) ∂postThinnedLevyMeasure ν G M =
      ∫⁻ s, (G s {0}) ^ M * (1 - h_fn s) ∂ν := by
    rw [postThinnedLevyMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (g := fun s ↦ 1 - h_fn s) hm0.aemeasurable (measurable_const.sub hm_h).aemeasurable]
    rfl
  have h2 : ∫⁻ p, (1 - g_joint p) ∂activeMarkJumpJoint ν G M =
      ∫⁻ s, ∫⁻ a in activeMarkEvent M,
        (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h_fn s)
          ∂piMarkKernel G M s ∂ν := by
    have hm_g' : Measurable fun q : ℝ≥0 × (Fin M → ℝ≥0) ↦
        1 - (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * u i) : ℝ≥0∞) * h_fn q.1 :=
      measurable_const.sub ((by fun_prop : Measurable fun q : ℝ≥0 × (Fin M → ℝ≥0) ↦
        (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * u i) : ℝ≥0∞)).mul (hm_h.comp measurable_fst))
    rw [activeMarkJumpJoint_def, lintegral_map (f := fun p ↦ 1 - g_joint p)
      (measurable_const.sub hm_gjoint) measurable_swap]
    dsimp only [Function.comp_apply, g_joint, Prod.fst_swap, Prod.snd_swap]
    rw [← lintegral_indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)),
      Measure.lintegral_compProd
        (hm_g'.indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
    refine lintegral_congr fun s ↦ ?_
    rw [← lintegral_indicator (measurableSet_activeMarkEvent M)]
    exact lintegral_congr fun a ↦ by by_cases ha : a ∈ activeMarkEvent M <;> simp [ha, h_fn]
  rw [h1, h2, ← lintegral_add_left (f := fun s ↦ (G s {0}) ^ M * (1 - h_fn s))
    (hm0.mul (measurable_const.sub hm_h))]
  refine lintegral_congr fun s ↦ ?_
  have hcomp_s : (G s {0}) ^ M * (1 - h_fn s) =
      ∫⁻ a in (activeMarkEvent M)ᶜ,
        (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h_fn s)
          ∂piMarkKernel G M s := by
    rw [compl_activeMarkEvent_eq_singleton_zero, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' 0 (by fun_prop), piMarkKernel_singleton_zero,
      smul_eq_mul]
    simp
  rw [hcomp_s, add_comm, lintegral_add_compl _ (measurableSet_activeMarkEvent M),
    piMarkKernel_apply]
  have hmE : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h_fn s := by fun_prop
  have hle (a : Fin M → ℝ≥0) :
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h_fn s ≤ 1 :=
    mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)) (hh_le s)
  rw [lintegral_sub hmE (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
    lintegral_const, measure_univ, mul_one]
  congr 1
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
      fun i ↦ measurable_expNeg_mul_nnreal (u i)]

/-- Joint Laplace functional of `hibpJointLaw G₀ τ₀ ν G M`. -/
theorem laplace_hibpJointLaw_eq {X : Type*} [MeasurableSpace X] {J : ℕ}
    {M : Fin J → ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀) {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞}
    (hf : ∀ j i, Measurable (f j i)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞)
        ∂hibpJointLaw G₀ τ₀ ν G M =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ∑ j : Fin J, ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞)
          ∂G j s) ∂ν j)) : ℝ≥0∞)) ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  let Ψ (y : X) : ℝ≥0∞ := ∑ j : Fin J, ∫⁻ s,
    (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j
  have hm_lap : Measurable fun p : Measure X × (∀ j : Fin J, Fin (M j) → Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ j, ∑ i, ∫⁻ x, f j i x ∂p.2 j i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_lintegral hf₀).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp
            ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))))
  have hΨ_inner (j : Fin J) : Measurable fun q : X × ℝ≥0 ↦
      (1 : ℝ≥0∞) - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) ∂G j q.2 :=
    measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦
      (show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f j i r.1.1) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right' (κ := (G j).comap Prod.snd measurable_snd))
  have hΨ_m : Measurable Ψ := Finset.measurable_sum Finset.univ fun j _ ↦
    (hΨ_inner j).lintegral_prod_right'
  rw [lintegral_hibpJointLaw G₀ τ₀ ν G M hm_lap]
  have hae : (fun B₀ ↦ ∫⁻ Z,
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀ + ∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)
        ∂hibpGroupKernel ν G M B₀) =ᵐ[crmLaw τ₀ G₀]
      fun B₀ ↦ (ENNReal.expNeg (∫⁻ y, (f₀ y + Ψ y) ∂B₀) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    rw [hibpGroupKernel_apply_of_isFiniteMeasure]
    simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul]
    have hm_Z : Measurable fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
        (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) := by fun_prop
    rw [lintegral_const_mul _ hm_Z,
      show (fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
        (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞)) =
        fun Z ↦ ∏ j : Fin J, (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) from
        funext fun _ ↦ by simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ ibpLaw B₀ (ν j) (G j) (M j))
      (g := fun j (Zj : Fin (M j) → Measure X) ↦
        (ENNReal.expNeg (∑ i, ∫⁻ x, f j i x ∂Zj i) : ℝ≥0∞))
      fun j ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf j i)).comp (measurable_pi_apply i)))]
    simp_rw [laplaceFunctional_ibpLaw B₀ _ _ _ (hf _), ← ENNReal.ofNNReal_finsetProd,
      ← ENNReal.expNeg_sum, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
    congr 2; rw [lintegral_add_left hf₀, ← lintegral_finsetSum Finset.univ fun j _ ↦
      (hΨ_inner j).lintegral_prod_right']
  rw [lintegral_congr_ae hae]
  have hL := laplaceFunctional_crmLaw τ₀ G₀ (f := fun y ↦ f₀ y + Ψ y) (hf₀.add hΨ_m)
  rw [Measure.laplaceFunctional_def] at hL; simpa only [id_eq] using hL

private lemma laplace_hibpJointLaw_update_succ_split {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J)
    {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀)
    {f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞} (hf : ∀ j i, Measurable (f j i))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, (ENNReal.expNeg (∫⁻ x, f₀ x ∂q.1 +
        (∑ j : Fin J, ∑ i : Fin (M j), ∫⁻ x, f j i x ∂(splitCustomerZ M j₀ q.2).1 j i) +
        ∫⁻ x, g x ∂(splitCustomerZ M j₀ q.2).2) : ℝ≥0∞)
        ∂hibpJointLaw G₀ τ₀ ν G (Function.update M j₀ (M j₀ + 1)) =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ((∑ j ∈ Finset.univ.erase j₀, ∫⁻ s,
            (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j) +
          ∫⁻ s, (1 - (∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j₀ i y) : ℝ≥0∞) ∂G j₀ s) *
            ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g y) : ℝ≥0∞) ∂G j₀ s) ∂ν j₀))) : ℝ≥0∞))
        ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  let M' := Function.update M j₀ (M j₀ + 1)
  let f' : ∀ j : Fin J, Fin (M' j) → X → ℝ≥0∞ := fun j i ↦
    if h : j = j₀ then
      Fin.snoc (α := fun _ ↦ X → ℝ≥0∞) (f j₀) g (Fin.cast (by simp [h, M']) i)
    else f j (Fin.cast (by simp [h, M']) i)
  have hf' (j : Fin J) (i : Fin (M' j)) : Measurable (f' j i) := by
    dsimp only [f']
    by_cases h : j = j₀
    · simp only [h, ↓reduceDIte]
      let i' : Fin (M j₀ + 1) := Fin.cast (by simp [h, M']) i
      change Measurable (Fin.snoc (α := fun _ ↦ X → ℝ≥0∞) (f j₀) g i')
      induction i' using Fin.lastCases with
      | last => simpa using hg
      | cast l => simpa using hf j₀ l
    · simp only [h, ↓reduceDIte]; exact hf j _
  have hsum_q (q : Measure X × (∀ j : Fin J, Fin (M' j) → Measure X)) :
      (∑ j, ∑ i, ∫⁻ x, f j i x ∂(splitCustomerZ M j₀ q.2).1 j i) +
        ∫⁻ x, g x ∂(splitCustomerZ M j₀ q.2).2 =
      ∑ j, ∑ i, ∫⁻ x, f' j i x ∂q.2 j i :=
    lintegral_sum_splitCustomerZ M j₀ f g q.2
  simp_rw [add_assoc (∫⁻ x, f₀ x ∂_), hsum_q]
  rw [laplace_hibpJointLaw_eq G₀ τ₀ hτ₀ ν G hf₀ hf']
  congr 2; refine lintegral_congr fun y ↦ lintegral_congr fun lam ↦ ?_
  refine congrArg (fun z : ℝ≥0∞ ↦ 1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + z)) : ℝ≥0∞)) ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), add_comm
      (∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f' j₀ i y) : ℝ≥0∞) ∂G j₀ s) ∂ν j₀)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hm : M' j = M j := by simp [M', hjne]
    refine lintegral_congr fun s ↦ ?_; congr 1
    refine Fintype.prod_equiv (finCongr hm) _ _ fun i ↦ ?_
    dsimp only [f']
    simp only [hjne, ↓reduceDIte, finCongr, Equiv.coe_fn_mk]
  · refine lintegral_congr fun s ↦ ?_; congr 1
    have hm0 : M' j₀ = M j₀ + 1 := by simp [M']
    rw [Fintype.prod_equiv (finCongr hm0) _
      (fun i : Fin (M j₀ + 1) ↦ ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) *
        f' j₀ (Fin.cast hm0.symm i) y) : ℝ≥0∞) ∂G j₀ s)
      fun i ↦ by simp [finCongr], Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [f']; simp only [↓reduceDIte]
      have hc : Fin.cast (by simp [M']) (Fin.cast hm0.symm i.castSucc) = i.castSucc :=
        Fin.ext rfl
      rw [hc, Fin.snoc_castSucc]
    · dsimp only [f']; simp only [↓reduceDIte]
      have hc : Fin.cast (by simp [M']) (Fin.cast hm0.symm (Fin.last (M j₀))) = Fin.last (M j₀) :=
        Fin.ext rfl
      rw [hc, Fin.snoc_last]

private lemma measurable_prod_range_fun_cpc {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℕ} (hN : Measurable N) {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ l, Measurable (g l)) :
    Measurable fun ω ↦ ∏ l ∈ Finset.range (N ω), g l ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∏ l ∈ Finset.range p.1, g l p.2) fun m ↦ by
      dsimp only; exact Finset.measurable_prod (Finset.range m) fun l _ ↦ hg l).comp
    (hN.prodMk measurable_id)

private lemma measurable_sum_range_fun_cpc {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℕ} (hN : Measurable N) {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ l, Measurable (g l)) :
    Measurable fun ω ↦ ∑ l ∈ Finset.range (N ω), g l ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ l ∈ Finset.range p.1, g l p.2) fun m ↦ by
      dsimp only; exact Finset.measurable_sum (Finset.range m) fun l _ ↦ hg l).comp
    (hN.prodMk measurable_id)

/-- **Multi-group `(M_{j₀} + 1)` predictive Bayes coupling (`hibpJointLaw` level)**: coupling
`coupledSubclusterLaw G₀ τ₀ ν G M` with `groupPredictiveCouplingKernel ν G M j₀` and pushing
forward to `(B₀, Z_{≤ M}, Z_{j₀}^{(M_{j₀} + 1)})` recovers the exact joint law of
`hibpJointLaw G₀ τ₀ ν G (Function.update M j₀ (M j₀ + 1))` split along `splitCustomerZ M j₀`. -/
theorem hibpJointLaw_update_succ_eq_coupledSubclusterLaw_compProd {X : Type*} [MeasurableSpace X]
    {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    (((coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ groupPredictiveCouplingKernel ν G M j₀).map
        (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
          (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) =
      (hibpJointLaw G₀ τ₀ ν G (Function.update M j₀ (M j₀ + 1))).map
        (fun q ↦ (q.1, splitCustomerZ M j₀ q.2)) := by
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
  let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
  let J_law : Measure ((Fin J → ℕ) × ℝ≥0) := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := by
    rw [coupledMarkArrayLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := by
    rw [coupledSubclusterLaw_def]; infer_instance
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  let Ω_sub := Measure X × (ℕ × Ω₂)
  have hm_L : Measurable fun q : Ω_sub × Measure X ↦
      (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
        (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)) :=
    (measurable_coupledBaseCRM_sub.comp measurable_fst).prodMk
      ((measurable_coupledIBP_sub.comp measurable_fst).prodMk measurable_snd)
  have hm_R : Measurable fun q : Measure X ×
      (∀ j : Fin J, Fin (Function.update M j₀ (M j₀ + 1) j) → Measure X) ↦
      (q.1, splitCustomerZ M j₀ q.2) :=
    measurable_fst.prodMk ((measurable_splitCustomerZ M j₀).comp measurable_snd)
  let _ : IsProbabilityMeasure
      (((coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ groupPredictiveCouplingKernel ν G M j₀).map
        (fun q ↦ (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
          (coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2, q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff hm_L.aemeasurable).mpr inferInstance
  refine measure_hibp_split_eq_of_joint_laplaceFunctional_eq fun f₀ f g hf₀ hf hg ↦ ?_
  rw [lintegral_map (by fun_prop) hm_L, lintegral_map (by fun_prop) hm_R,
    laplace_hibpJointLaw_update_succ_split G₀ τ₀ hτ₀ ν G M j₀ hf₀ hf hg]
  have hm_exp : Measurable fun q : Ω_sub × Measure X ↦ (ENNReal.expNeg
      (∫⁻ x, f₀ x ∂coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2) +
        (∑ j, ∑ i, ∫⁻ x, f j i x
          ∂coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2 j i) +
        ∫⁻ x, g x ∂q.2) : ℝ≥0∞) :=
    (by fun_prop : Measurable fun r :
        Measure X × ((∀ j : Fin J, Fin (M j) → Measure X) × Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂r.1 + (∑ j, ∑ i, ∫⁻ x, f j i x ∂r.2.1 j i) +
        ∫⁻ x, g x ∂r.2.2) : ℝ≥0∞)).comp hm_L
  rw [Measure.lintegral_compProd hm_exp]
  let ρ_j0 := postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)
  let h_g (y : X) : ℝ≥0∞ := ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g y) : ℝ≥0∞)
    ∂G j₀ s) ∂ρ_j0
  have hm_hg : Measurable h_g :=
    (measurable_const.sub ((show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g r.1.1) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right'
      (κ := (G j₀).comap Prod.snd measurable_snd))).lintegral_prod_right'
  let f₀_tot (y : X) : ℝ≥0∞ := f₀ y + h_g y
  have hf₀_tot : Measurable f₀_tot := hf₀.add hm_hg
  have hae_inner :
      (fun ω : Ω_sub ↦ ∫⁻ z : Measure X, (ENNReal.expNeg
          (∫⁻ x, f₀ x ∂coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2) +
            (∑ j, ∑ i, ∫⁻ x, f j i x
              ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 j i) +
            ∫⁻ x, g x ∂z) : ℝ≥0∞) ∂groupPredictiveCouplingKernel ν G M j₀ ω) =ᵐ[
        coupledSubclusterLaw G₀ τ₀ ν G M]
      (fun ω : Ω_sub ↦ (ENNReal.expNeg (∫⁻ x, f₀_tot x ∂ω.1) : ℝ≥0∞) *
        ((∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀_tot (ω.2.2.1 k)) : ℝ≥0∞)) *
          ((ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) *
            ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
              ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)
                ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                  (ω.2.2.2.2 j₀ (k, l))).bind (G j₀))))) := by
    filter_upwards [ae_isFiniteMeasure_coupledBaseCRM_sub G₀ hG₀ τ₀ hτ₀ ν G M hψ hmtp0
      hmtptop] with ω hB₀_fin
    let B₀ := coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)
    have _ : IsFiniteMeasure B₀ := hB₀_fin
    have hm_sumZ : Measurable fun r : Measure X × (ℕ × ℕ → ℝ≥0) ↦
        r.1 + ∑ k ∈ Finset.range ω.2.1,
          (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
            Measure.dirac (ω.2.2.1 k) :=
      measurable_fst.add (Finset.measurable_sum (Finset.range ω.2.1) fun k _ ↦
        Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          simp_rw [smul_apply, smul_eq_mul]
          exact (Finset.measurable_sum (Finset.range ((ω.2.2.2.1 k).1 j₀)) fun l _ ↦ by
            fun_prop).mul measurable_const)
    rw [groupPredictiveCouplingKernel_apply]
    change ∫⁻ z, (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀ +
        (∑ j, ∑ i, ∫⁻ x, f j i x
          ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 j i) +
        ∫⁻ x, g x ∂z) : ℝ≥0∞) ∂(Measure.map _ _) = _
    rw [lintegral_map (by fun_prop) hm_sumZ]
    have hsplit_r (r : Measure X × (ℕ × ℕ → ℝ≥0)) :
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀ +
            (∑ j, ∑ i, ∫⁻ x, f j i x
              ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 j i) +
            ∫⁻ x, g x ∂(r.1 + ∑ k ∈ Finset.range ω.2.1,
              (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
                Measure.dirac (ω.2.2.1 k))) : ℝ≥0∞) =
          ((ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀) : ℝ≥0∞) *
            (ENNReal.expNeg (∑ j, ∑ k ∈ Finset.range ω.2.1,
              ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                ∑ i : Fin (M j),
                  (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)) *
            ((ENNReal.expNeg (∫⁻ x, g x ∂r.1) : ℝ≥0∞) *
              ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
                (ENNReal.expNeg ((r.2 (k, l) : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)) := by
      have hibp_exp : (∑ j, ∑ i, ∫⁻ x, f j i x
            ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1) ω.2.2.2.2 j i) =
          ∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1, ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [coupledIBP_def, lintegral_finset_sum_measure_cpc, lintegral_smul_measure,
          lintegral_dirac' _ (hf j _), smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      have hr_exp : ∫⁻ x, g x ∂(r.1 + ∑ k ∈ Finset.range ω.2.1,
            (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
              Measure.dirac (ω.2.2.1 k)) =
          ∫⁻ x, g x ∂r.1 + ∑ k ∈ Finset.range ω.2.1, ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
            (r.2 (k, l) : ℝ≥0∞) * g (ω.2.2.1 k) := by
        rw [lintegral_add_measure, lintegral_finset_sum_measure_cpc]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul, Finset.sum_mul]
      rw [hibp_exp, hr_exp, ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_add,
        ENNReal.coe_mul, ENNReal.expNeg_add, ENNReal.coe_mul]
      simp only [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, mul_assoc]
    simp_rw [hsplit_r]
    have hm1 : Measurable fun r : Measure X ↦ (ENNReal.expNeg (∫⁻ x, g x ∂r) : ℝ≥0∞) := by
      fun_prop
    have hm2 : Measurable fun B : ℕ × ℕ → ℝ≥0 ↦
        ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
          (ENNReal.expNeg ((B (k, l) : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞) := by fun_prop
    rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    have h_B0_lap :
        ∫⁻ z : Measure X, (ENNReal.expNeg (∫⁻ x, g x ∂z) : ℝ≥0∞)
            ∂((ibpKernel ρ_j0 (G j₀) 1 B₀).map (fun z ↦ z 0)) =
          (ENNReal.expNeg (∫⁻ x, h_g x ∂B₀) : ℝ≥0∞) := by
      rw [lintegral_map hm1 (measurable_pi_apply (0 : Fin 1)), ibpKernel_apply_of_isFiniteMeasure]
      have hL1 := laplaceFunctional_ibpLaw B₀ ρ_j0 (G j₀) 1 (f := fun _ ↦ g) (fun _ ↦ hg)
      simpa only [Fin.sum_univ_one, Fin.prod_univ_one] using hL1
    have h_prod_post :
        ∫⁻ B : ℕ × ℕ → ℝ≥0,
            (∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
              (ENNReal.expNeg ((B (k, l) : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞))
            ∂Measure.infinitePi (fun p : ℕ × ℕ ↦
              (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                (ω.2.2.2.2 j₀ p)).bind (G j₀)) =
          ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
            ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)
              ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                (ω.2.2.2.2 j₀ (k, l))).bind (G j₀)) := by
      let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      let S : Finset (ℕ × ℕ) :=
        (Finset.range ω.2.1).biUnion fun k ↦ (Finset.range ((ω.2.2.2.1 k).1 j₀)).map (emb k)
      have hdisj : ∀ k₁ ∈ Finset.range ω.2.1, ∀ k₂ ∈ Finset.range ω.2.1, k₁ ≠ k₂ →
          Disjoint ((Finset.range ((ω.2.2.2.1 k₁).1 j₀)).map (emb k₁))
            ((Finset.range ((ω.2.2.2.1 k₂).1 j₀)).map (emb k₂)) := by
        intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
        rcases Finset.mem_map.mp hp₁ with ⟨l₁, _, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨l₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      have hrew (B : ℕ × ℕ → ℝ≥0) :
          (∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
            (ENNReal.expNeg ((B (k, l) : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)) =
            ∏ p ∈ S, (ENNReal.expNeg ((B p : ℝ≥0∞) * g (ω.2.2.1 p.1)) : ℝ≥0∞) := by
        dsimp only [S]; rw [Finset.prod_biUnion hdisj]
        refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]; rfl
      have _ (p : ℕ × ℕ) : IsProbabilityMeasure
          ((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
            (ω.2.2.2.2 j₀ p)).bind (G j₀)) :=
        ⟨by rw [Measure.bind_apply MeasurableSet.univ (G j₀).measurable.aemeasurable]; simp⟩
      simp_rw [hrew]
      rw [lintegral_finset_prod_infinitePi_cpc _ S
        (g := fun (p : ℕ × ℕ) (b : ℝ≥0) ↦
          (ENNReal.expNeg ((b : ℝ≥0∞) * g (ω.2.2.1 p.1)) : ℝ≥0∞))
        fun p ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (measurable_coe_nnreal_ennreal.mul_const _))]
      dsimp only [S]; rw [Finset.prod_biUnion hdisj]
      refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]; rfl
    rw [h_B0_lap, h_prod_post]
    have hB0_split : (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀) : ℝ≥0∞) *
          (ENNReal.expNeg (∫⁻ x, h_g x ∂B₀) : ℝ≥0∞) =
        (ENNReal.expNeg (∫⁻ x, f₀_tot x ∂ω.1) : ℝ≥0∞) *
          ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀_tot (ω.2.2.1 k)) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← lintegral_add_left hf₀]
      dsimp only [B₀]; rw [coupledBaseCRM_def, lintegral_add_measure,
        lintegral_finset_sum_measure_cpc]
      simp_rw [lintegral_smul_measure,
        lintegral_dirac' (f := fun x ↦ f₀ x + h_g x) _ (hf₀.add hm_hg), smul_eq_mul]
      change (ENNReal.expNeg (∫⁻ x, f₀_tot x ∂ω.1 +
          ∑ k ∈ Finset.range ω.2.1,
            ((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀_tot (ω.2.2.1 k)) : ℝ≥0∞) = _
      rw [ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    rw [show (ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀) : ℝ≥0∞) *
          (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) *
            ((ENNReal.expNeg (∫⁻ x, h_g x ∂B₀) : ℝ≥0∞) *
              ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
                ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)
                  ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                    (ω.2.2.2.2 j₀ (k, l))).bind (G j₀))) =
        ((ENNReal.expNeg (∫⁻ x, f₀ x ∂B₀) : ℝ≥0∞) *
          (ENNReal.expNeg (∫⁻ x, h_g x ∂B₀) : ℝ≥0∞)) *
          ((ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) *
            ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀),
              ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (ω.2.2.1 k)) : ℝ≥0∞)
                ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                  (ω.2.2.2.2 j₀ (k, l))).bind (G j₀))) by ring,
      hB0_split]
    ring
  rw [lintegral_congr_ae hae_inner]
  let u (j : Fin J) (y : X) : ℝ≥0∞ :=
    ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
      ∂jointTruncMarkMeasure (ν j) (G j) (M j)
  let w_next (y : X) (a : Fin (M j₀) → ℝ≥0) : ℝ≥0∞ :=
    (ENNReal.expNeg (∑ i : Fin (M j₀), (a i : ℝ≥0∞) * f j₀ i y) : ℝ≥0∞) *
      ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g y) : ℝ≥0∞)
        ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) a).bind (G j₀))
  let u' (j : Fin J) (y : X) : ℝ≥0∞ :=
    if j = j₀ then ∫⁻ a, w_next y a ∂jointTruncMarkMeasure (ν j₀) (G j₀) (M j₀) else u j y
  have hm_w_pair : Measurable fun q : X × (Fin (M j₀) → ℝ≥0) ↦ w_next q.1 q.2 := by
    refine (by fun_prop : Measurable fun q : X × (Fin (M j₀) → ℝ≥0) ↦
      (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * f j₀ i q.1) : ℝ≥0∞)).mul ?_
    exact (show Measurable fun r : (X × (Fin (M j₀) → ℝ≥0)) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g r.1.1) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right'
      (κ := ((G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀))).comap
        Prod.snd measurable_snd)
  have hu_m (j : Fin J) : Measurable (u j) :=
    (show Measurable fun q : X × (Fin (M j) → ℝ≥0) ↦
      (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) by fun_prop).lintegral_prod_right'
  have hu'_m (j : Fin J) : Measurable (u' j) := by
    dsimp only [u']; split_ifs
    · exact hm_w_pair.lintegral_prod_right'
    · exact hu_m j
  have hu'_le (j : Fin J) (y : X) : u' j y ≤ 1 := by
    dsimp only [u']; split_ifs
    · exact (lintegral_mono fun a ↦
        mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
          ((lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
            (by simp))).trans (by simp)
    · exact (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
        (by simp)
  let V' (y : X) : ℝ≥0∞ := ∫⁻ p : (Fin J → ℕ) × ℝ≥0,
    (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) * (∏ j : Fin J, (u' j y) ^ (p.1 j)) ∂J_law
  have hm_Vp : Measurable fun q : X × ((Fin J → ℕ) × ℝ≥0) ↦
      (ENNReal.expNeg ((q.2.2 : ℝ≥0∞) * f₀_tot q.1) : ℝ≥0∞) *
        (∏ j : Fin J, (u' j q.1) ^ (q.2.1 j)) :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)).mul
        (hf₀_tot.comp measurable_fst)))).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ Measurable.pow ((hu'_m j).comp measurable_fst)
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
  have hV'_m : Measurable V' := hm_Vp.lintegral_prod_right'
  have hV'_le (y : X) : V' y ≤ 1 :=
    (lintegral_mono fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu'_le j y))).trans (by simp)
  let F_act : ℕ × Ω₂ → ℝ≥0∞ := fun q ↦
    (∏ k ∈ Finset.range q.1,
        (ENNReal.expNeg (((q.2.2.1 k).2 : ℝ≥0∞) * f₀_tot (q.2.1 k)) : ℝ≥0∞)) *
      ((ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range q.1,
        ∑ l ∈ Finset.range ((q.2.2.1 k).1 j),
          ∑ i : Fin (M j), (q.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (q.2.1 k)) : ℝ≥0∞) *
        ∏ k ∈ Finset.range q.1, ∏ l ∈ Finset.range ((q.2.2.1 k).1 j₀),
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (q.2.1 k)) : ℝ≥0∞)
            ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (q.2.2.2 j₀ (k, l))).bind (G j₀)))
  have hm_post_all (k : ℕ) : Measurable fun w : Ω₂ ↦
      ∏ l ∈ Finset.range ((w.2.1 k).1 j₀),
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (w.1 k)) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (w.2.2 j₀ (k, l))).bind (G j₀)) :=
    measurable_prod_range_fun_cpc
      ((measurable_pi_apply j₀).comp (measurable_fst.comp ((measurable_pi_apply k).comp
        (measurable_fst.comp measurable_snd))))
      fun l ↦ (show Measurable fun r : Ω₂ × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g (r.1.1 k)) : ℝ≥0∞) from
        measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
            (hg.comp ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)))))
        ).lintegral_kernel_prod_right'
        (κ := ((G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀))).comap
          (fun w : Ω₂ ↦ w.2.2 j₀ (k, l))
          ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j₀).comp
            (measurable_snd.comp measurable_snd))))
  have hm_rhs : Measurable F_act := by
    refine measurable_from_prod_countable_right fun r ↦ ?_
    have hm1 : Measurable fun w : Ω₂ ↦ ∏ k ∈ Finset.range r,
        (ENNReal.expNeg (((w.2.1 k).2 : ℝ≥0∞) * f₀_tot (w.1 k)) : ℝ≥0∞) :=
      Finset.measurable_prod (Finset.range r) fun k _ ↦
        measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          ((measurable_coe_nnreal_ennreal.comp (measurable_snd.comp
            ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))).mul
            (hf₀_tot.comp ((measurable_pi_apply k).comp measurable_fst))))
    have hm2 : Measurable fun w : Ω₂ ↦ (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range r,
        ∑ l ∈ Finset.range ((w.2.1 k).1 j),
          ∑ i : Fin (M j), (w.2.2 j (k, l) i : ℝ≥0∞) * f j i (w.1 k)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum (Finset.range r)
          fun k _ ↦ measurable_sum_range_fun_cpc
            ((measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
              (measurable_fst.comp measurable_snd))))
            fun l ↦ Finset.measurable_sum Finset.univ fun i _ ↦
              (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
                ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
                  (measurable_snd.comp measurable_snd))))).mul
                ((hf j i).comp ((measurable_pi_apply k).comp measurable_fst))))
    exact hm1.mul (hm2.mul (Finset.measurable_prod (Finset.range r) fun k _ ↦ hm_post_all k))
  let P_act : Measure (ℕ × Ω₂) := (poissonMeasure rate).prod
    ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
      ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)))
  rw [coupledSubclusterLaw_def, show (∫⁻ ω : Measure X × (ℕ × Ω₂),
      (ENNReal.expNeg (∫⁻ x, f₀_tot x ∂ω.1) : ℝ≥0∞) * F_act ω.2
        ∂(crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod P_act) =
      (∫⁻ B, (ENNReal.expNeg (∫⁻ x, f₀_tot x ∂B) : ℝ≥0∞) ∂crmLaw (tiltedLevyMeasure τ₀ κ) G₀) *
        ∫⁻ q, F_act q ∂P_act from
    lintegral_prod_mul (Measure.measurable_expNeg_lintegral measurable_id hf₀_tot).aemeasurable
      hm_rhs.aemeasurable]
  have hact : ∫⁻ q : ℕ × Ω₂, F_act q ∂P_act =
      (ENNReal.expNeg (∫⁻ y, mtpTotalRate τ₀ κ * (1 - V' y) ∂G₀) : ℝ≥0∞) := by
    dsimp only [P_act]
    rw [lintegral_prod _ hm_rhs.aemeasurable]
    have hxi (r : ℕ) : ∫⁻ w : Ω₂, F_act (r, w) ∂((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M))) =
        (∫⁻ y, V' y ∂G0_bar) ^ r := by
      rw [show (fun w : Ω₂ ↦ F_act (r, w)) = F_act ∘ Prod.mk r from rfl,
        lintegral_prod _ (hm_rhs.comp measurable_prodMk_left).aemeasurable]
      have hy (Y_t : ℕ → X) : ∫⁻ z, F_act (r, (Y_t, z))
            ∂((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)) =
          ∏ k ∈ Finset.range r, V' (Y_t k) := by
        rw [show (fun z ↦ F_act (r, (Y_t, z))) = (F_act ∘ Prod.mk r) ∘ Prod.mk Y_t from rfl,
          lintegral_prod _ ((hm_rhs.comp measurable_prodMk_left).comp
            measurable_prodMk_left).aemeasurable]
        have hxl (XL : ℕ → (Fin J → ℕ) × ℝ≥0) :
            ∫⁻ A_hat, F_act (r, (Y_t, (XL, A_hat))) ∂coupledMarkArrayLaw ν G M =
              ∏ k ∈ Finset.range r, ((ENNReal.expNeg (((XL k).2 : ℝ≥0∞) * f₀_tot (Y_t k)) :
                ℝ≥0∞) * ∏ j : Fin J, (u' j (Y_t k)) ^ ((XL k).1 j)) := by
          dsimp only [F_act]
          have hm_expA : Measurable fun A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0 ↦
              (ENNReal.expNeg (∑ j : Fin J, ∑ k ∈ Finset.range r,
                ∑ l ∈ Finset.range ((XL k).1 j),
                  ∑ i : Fin (M j), (A_hat j (k, l) i : ℝ≥0∞) * f j i (Y_t k)) : ℝ≥0∞) *
              ∏ k ∈ Finset.range r, ∏ l ∈ Finset.range ((XL k).1 j₀),
                ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (Y_t k)) : ℝ≥0∞)
                  ∂((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
                    (A_hat j₀ (k, l))).bind (G j₀)) := by
            refine (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum (Finset.range r)
                fun k _ ↦ Finset.measurable_sum (Finset.range ((XL k).1 j)) fun l _ ↦
                  Finset.measurable_sum Finset.univ fun i _ ↦
                    (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
                      ((measurable_pi_apply (k, l)).comp (measurable_pi_apply j)))).mul_const
                        _))).mul
              (Finset.measurable_prod (Finset.range r) fun k _ ↦
                Finset.measurable_prod (Finset.range ((XL k).1 j₀)) fun l _ ↦
                  (show Measurable fun r : (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) × ℝ≥0 ↦
                    (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g (Y_t k)) : ℝ≥0∞) by
                    fun_prop).lintegral_kernel_prod_right'
                    (κ := ((G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀))).comap
                      (fun A : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0 ↦ A j₀ (k, l))
                      ((measurable_pi_apply (k, l)).comp (measurable_pi_apply j₀))))
          rw [lintegral_const_mul _ hm_expA,
            lintegral_coupledMarkArrayLaw_expNeg_cpc ν G M hψ j₀ r (fun k ↦ (XL k).1)
              (fun j k i ↦ f j i (Y_t k)) (fun k ↦ g (Y_t k)),
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          congr 1
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀)]
          congr 1
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            dsimp only [u', u]; rw [ite_eq_right hjne]
          · dsimp only [u', w_next]; rw [ite_eq_left rfl]
        refine Eq.trans (lintegral_congr fun XL ↦ hxl XL) ?_
        exact lintegral_finset_prod_infinitePi_cpc (fun _ : ℕ ↦ J_law) (Finset.range r) fun k ↦
          hm_Vp.comp (measurable_prodMk_left (x := Y_t k))
      refine Eq.trans (lintegral_congr fun Y_t ↦ hy Y_t) ?_
      rw [lintegral_finset_prod_infinitePi_cpc (fun _ : ℕ ↦ G0_bar) (Finset.range r)
        fun _ ↦ hV'_m, Finset.prod_const, Finset.card_range]
    refine Eq.trans (lintegral_congr fun r ↦ hxi r) ?_
    have hVbar_le : ∫⁻ y, V' y ∂G0_bar ≤ 1 := (lintegral_mono hV'_le).trans (by simp)
    rw [lintegral_pow_poissonMeasure_cpc rate hVbar_le]; congr 2
    have h1sub : 1 - ∫⁻ y, V' y ∂G0_bar = (G₀ Set.univ)⁻¹ * ∫⁻ y, (1 - V' y) ∂G₀ := by
      have h1eq : ∫⁻ y, (1 - V' y) ∂G0_bar = 1 - ∫⁻ y, V' y ∂G0_bar := by
        rw [lintegral_sub hV'_m (ne_top_of_le_ne_top ENNReal.one_ne_top hVbar_le)
            (ae_of_all _ hV'_le), lintegral_one (μ := G0_bar), measure_univ]
      rw [← h1eq, lintegral_smul_measure, smul_eq_mul]
    rw [show (rate : ℝ≥0∞) = G₀ Set.univ * mtpTotalRate τ₀ κ from
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top (measure_ne_top G₀ _) hmtptop.ne),
      h1sub, mul_comm (G₀ Set.univ), mul_assoc, ← mul_assoc (G₀ Set.univ),
      ENNReal.mul_inv_cancel hG₀ (measure_ne_top G₀ _), one_mul]
    exact (lintegral_const_mul _ (measurable_const.sub hV'_m)).symm
  rw [hact]
  have hB_lap := laplaceFunctional_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ hf₀_tot
  rw [Measure.laplaceFunctional_def] at hB_lap; simp only [id_eq] at hB_lap
  rw [hB_lap, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]; congr 2
  have hwt (y : X) : ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞))
        ∂(τ₀.withDensity fun s : ℝ≥0 ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) =
      ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞)) ∂τ₀ :=
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)
  have hm_wt : Measurable fun y : X ↦ ∫⁻ lam,
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞)) ∂τ₀ :=
    ((measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_coe_nnreal_ennreal.comp measurable_snd)))).mul
      (measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
          (hf₀_tot.comp measurable_fst)))))).lintegral_prod_right'
  rw [tiltedLevyMeasure_def]; simp_rw [hwt]; rw [← lintegral_add_left hm_wt]
  refine lintegral_congr fun y ↦ ?_
  have hy_step : ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞)) ∂τ₀ +
      mtpTotalRate τ₀ κ * (1 - V' y) =
      ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀_tot y +
        ∑ j : Fin J, (ψ j : ℝ≥0∞) * (1 - u' j y))) : ℝ≥0∞)) ∂τ₀ := by
    have h1 : mtpTotalRate τ₀ κ * (1 - V' y) = ∫⁻ lam, ∫⁻ n in ({0} : Set (Fin J → ℕ))ᶜ,
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) * ∏ j : Fin J, (u' j y) ^ (n j))
          ∂piPoissonKernel ψ lam ∂τ₀ := by
      have hg_m : Measurable (Function.uncurry fun (lam : ℝ≥0) (n : Fin J → ℕ) ↦
          1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) *
            ∏ j : Fin J, (u' j y) ^ (n j)) :=
        measurable_const.sub (((measurable_expNeg_mul_nnreal (f₀_tot y)).comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            Measurable.pow measurable_const ((measurable_pi_apply j).comp measurable_snd)))
      have h1' : 1 - V' y = ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) *
          ∏ j : Fin J, (u' j y) ^ (p.1 j)) ∂J_law := by
        rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top (hV'_le y))
          (ae_of_all _ fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu'_le j y))),
          lintegral_const, measure_univ, mul_one]
      rw [h1', show J_law = (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ from rfl,
        lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hmtp0 hmtptop.ne, one_mul, activeBaseClusterJoint_def]
      let g_fn (lam : ℝ≥0) (n : Fin J → ℕ) : ℝ≥0∞ :=
        1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) * ∏ j : Fin J, (u' j y) ^ (n j)
      change ∫⁻ p : (Fin J → ℕ) × ℝ≥0, (Function.uncurry g_fn ∘ Prod.swap) p
          ∂(((τ₀ ⊗ₘ piPoissonKernel ψ).restrict (Set.univ ×ˢ {n | 0 < ∑ i, n i})).map
            Prod.swap) = _
      rw [lintegral_map (hg_m.comp measurable_swap) measurable_swap,
        show (fun a : ℝ≥0 × (Fin J → ℕ) ↦ (Function.uncurry g_fn ∘ Prod.swap) a.swap) =
          Function.uncurry g_fn from rfl,
        ← lintegral_indicator (MeasurableSet.univ.prod .of_discrete),
        Measure.lintegral_compProd (hg_m.indicator (MeasurableSet.univ.prod .of_discrete))]
      refine lintegral_congr fun lam ↦ ?_; rw [← lintegral_indicator .of_discrete]
      refine lintegral_congr fun n ↦ ?_
      have hpos_iff : (0 < ∑ j, n j) ↔ n ≠ 0 := by
        simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
          forall_true_left, funext_iff, Pi.zero_apply, not_forall]
      by_cases hn : n = 0 <;> simp [hn, hpos_iff, Function.uncurry]
    have hslice0 (lam : ℝ≥0) :
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
            (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞)) =
          ∫⁻ n in ({0} : Set (Fin J → ℕ)),
            (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) *
              ∏ j : Fin J, (u' j y) ^ (n j)) ∂piPoissonKernel ψ lam := by
      have hzero_pi : piPoissonKernel ψ lam {0} =
          (ENNReal.expNeg (((∑ i, ψ i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
        rw [piPoissonKernel_apply, Measure.pi_singleton]; simp only [Pi.zero_apply]
        have hpt (i : Fin J) : poissonMeasure (ψ i * lam) {(0 : ℕ)} =
            (ENNReal.expNeg ((ψ i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
          rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
            div_one, ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
            NNReal.coe_mul]
        simp_rw [hpt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul]
        push_cast; rfl
      rw [← lintegral_indicator .of_discrete,
        show ({0} : Set (Fin J → ℕ)).indicator (fun n : Fin J → ℕ ↦
          1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) * ∏ j, (u' j y) ^ (n j)) =
          ({0} : Set (Fin J → ℕ)).indicator (fun _ ↦
            1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞)) by
          ext n; by_cases hn : n = 0 <;> simp [hn],
        lintegral_indicator_const .of_discrete, hzero_pi]
      dsimp only [κ]; simp [mul_comm]
    rw [h1]; simp_rw [hslice0]
    rw [← lintegral_add_left (by simp_rw [← hslice0]; exact by fun_prop)]
    refine lintegral_congr fun lam ↦ ?_
    rw [lintegral_add_compl _ .of_discrete]
    have hprod_le (n : Fin J → ℕ) :
        (ENNReal.expNeg ((lam : ℝ≥0∞) * f₀_tot y) : ℝ≥0∞) * ∏ j : Fin J, (u' j y) ^ (n j) ≤ 1 :=
      mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
        (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu'_le j y))
    rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((lintegral_mono hprod_le).trans (by simp))) (ae_of_all _ hprod_le),
      lintegral_const, measure_univ, mul_one, lintegral_const_mul _ .of_discrete,
      piPoissonKernel_apply,
      lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ poissonMeasure (ψ j * lam))
        (g := fun j m ↦ (u' j y) ^ m) fun _ ↦ .of_discrete]
    simp_rw [lintegral_pow_poissonMeasure_cpc _ (hu'_le _ _), ← ENNReal.ofNNReal_finsetProd,
      ← ENNReal.expNeg_sum, ENNReal.coe_mul, mul_comm _ (lam : ℝ≥0∞), mul_assoc (lam : ℝ≥0∞),
      ← Finset.mul_sum, ← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← mul_add]
  rw [hy_step]; refine lintegral_congr fun lam ↦ ?_; congr 3
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  dsimp only [f₀_tot]
  rw [show f₀ y + h_g y +
      (↑(ψ j₀) * (1 - u' j₀ y) + ∑ x ∈ Finset.univ.erase j₀, ↑(ψ x) * (1 - u' x y)) =
    f₀ y + ((∑ x ∈ Finset.univ.erase j₀, ↑(ψ x) * (1 - u' x y)) +
      (↑(ψ j₀) * (1 - u' j₀ y) + h_g y)) by ring]
  congr 3
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    dsimp only [ψ, u', u]
    rw [ite_eq_right hjne, ENNReal.coe_toNNReal (hψ j).2.ne]
    exact lintegral_jointTruncMarkMeasure_one_sub_expNeg_cpc (ν j) (G j) (hψ j).1 (hψ j).2
      (fun i ↦ f j i y)
  · dsimp only [ψ, u', w_next, h_g, ρ_j0]
    rw [ite_eq_left rfl, ENNReal.coe_toNNReal (hψ j₀).2.ne]
    exact one_sub_jointTruncMarkMeasure_w_next (ν j₀) (G j₀) (hψ j₀).1 (hψ j₀).2
      (fun i ↦ f j₀ i y) (g y)

/-- **Proposition 3.5 slice Bayes predictive conditioning (`posteriorGroupPredictiveKernel`)**:
restricting the coupled `(M_{j₀} + 1)` law to `{ξ = r ∧ ∀ k, X_k = fun j ↦ n j k}` and
marginalizing out `(coupledBaseCRM, coupledIBP)` yields `((c_r * c_xl) • (Y_law.prod A_obs_law))
⊗ₘ posteriorGroupPredictiveKernel G₀ τ₀ ν G M j₀ n`. -/
theorem coupledSubclusterLaw_slice_predictive_eq_compProd {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) (j₀ : Fin J)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (n : Fin J → Fin r → ℕ) (hn : ∀ k, 0 < ∑ j, n j k)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
    ∀ [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (∑ j, n j k))],
    ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict
        {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}) ⊗ₘ
        groupPredictiveCouplingKernel ν G M j₀).map
        (fun q ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
            (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2))) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        posteriorGroupPredictiveKernel G₀ τ₀ ν G M j₀ n := by
  intro ψ κ G0_bar rate hprob_L
  obtain ⟨_, _, _, _⟩ :=
    isProbabilityMeasure_coupledSubclusterLaw G₀ hG₀ τ₀ ν G M hψ hmtp0 hmtptop
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let Ω_sub := Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
    (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))
  let S_sl : Set Ω_sub := {ω | ω.2.1 = r ∧ ∀ k : Fin r, (ω.2.2.2.1 k).1 = fun j ↦ n j k}
  let Obs_n := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
  let obsProj : Ω_sub → Obs_n := fun ω ↦
    (fun k : Fin r ↦ ω.2.2.1 k,
      fun j (k : Fin r) (l : Fin (n j k)) ↦ ω.2.2.2.2 j (k.val, l.val))
  have hm_obs : Measurable obsProj := by
    dsimp only [obsProj]
    exact (measurable_pi_iff.mpr fun k : Fin r ↦
      ((measurable_pi_apply (k : ℕ)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)) :
          Measurable fun ω : Ω_sub ↦ ω.2.2.1 k)).prodMk
      (measurable_pi_iff.mpr fun j : Fin J ↦ measurable_pi_iff.mpr fun k : Fin r ↦
        measurable_pi_iff.mpr fun l : Fin (n j k) ↦
          ((measurable_pi_apply (k.val, l.val)).comp ((measurable_pi_apply j).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
              measurable_snd)))) :
              Measurable fun ω : Ω_sub ↦ ω.2.2.2.2 j (k.val, l.val)))
  let midProj : Ω_sub → Obs_n × Measure X := fun ω ↦
    (obsProj ω, coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2))
  have hm_mid : Measurable midProj := hm_obs.prodMk measurable_coupledBaseCRM_sub
  let e : (Σ k : Fin r, Fin (n j₀ k)) ≃ Fin (∑ k, n j₀ k) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  let K_mid : Kernel (Obs_n × Measure X) (Measure X) :=
    (singleGroupPredictiveKernel (ν j₀) (G j₀) (M j₀) (∑ k, n j₀ k)).comap
      (fun p : Obs_n × Measure X ↦
        (p.2, fun ℓ ↦ (p.1.1 (e.symm ℓ).1, p.1.2 j₀ (e.symm ℓ).1 (e.symm ℓ).2)))
      (measurable_snd.prodMk (measurable_pi_iff.mpr fun ℓ ↦
        ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
            ((measurable_pi_apply j₀).comp (measurable_snd.comp measurable_fst))))))
  have hK_eq (ω : Ω_sub) (hω : ω ∈ S_sl) :
      groupPredictiveCouplingKernel ν G M j₀ ω = K_mid (midProj ω) := by
    let B₀ := coupledBaseCRM ω.1 ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).2)
    let P_post : Measure (ℕ × ℕ → ℝ≥0) := Measure.infinitePi fun p : ℕ × ℕ ↦
      (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀)
    let _ (p : ℕ × ℕ) : IsProbabilityMeasure
        ((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀)) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ (G j₀).measurable.aemeasurable]; simp⟩
    let _ : IsProbabilityMeasure
        ((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1 B₀).map
          (fun z ↦ z 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
    let proj_e : (ℕ × ℕ → ℝ≥0) → (Fin (∑ k, n j₀ k) → ℝ≥0) :=
      fun R ℓ ↦ R ((e.symm ℓ).1.val, (e.symm ℓ).2.val)
    have hm_pe : Measurable proj_e := by fun_prop
    have hpe_law : P_post.map proj_e = Measure.pi fun ℓ : Fin (∑ k, n j₀ k) ↦
        (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
          (ω.2.2.2.2 j₀ ((e.symm ℓ).1.val, (e.symm ℓ).2.val))).bind (G j₀) := by
      let emb : (Σ _ : Fin 1, Fin (∑ k, n j₀ k)) → ℕ × ℕ :=
        fun ⟨_, ℓ⟩ ↦ ((e.symm ℓ).1.val, (e.symm ℓ).2.val)
      have hemb : Function.Injective emb := by
        intro ⟨a₁, ℓ₁⟩ ⟨a₂, ℓ₂⟩ h
        have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
        subst ha
        have h1 : (e.symm ℓ₁).1 = (e.symm ℓ₂).1 := Fin.ext (Prod.mk.inj h).1
        have h2 : (e.symm ℓ₁).2.val = (e.symm ℓ₂).2.val := (Prod.mk.inj h).2
        have hp : e.symm ℓ₁ = e.symm ℓ₂ := by
          rcases h1' : e.symm ℓ₁ with ⟨k₁, m₁⟩
          rcases h2' : e.symm ℓ₂ with ⟨k₂, m₂⟩
          rw [h1', h2'] at h1 h2
          dsimp only at h1 h2
          subst h1
          exact congrArg (Sigma.mk k₁) (Fin.ext h2)
        have hℓ : ℓ₁ = ℓ₂ := e.symm.injective hp
        subst hℓ; rfl
      have h0 := map_infinitePi_sigma_emb (fun p : ℕ × ℕ ↦
        (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (ω.2.2.2.2 j₀ p)).bind (G j₀))
        (fun _ : Fin 1 ↦ ∑ k, n j₀ k) emb hemb
      have hmap0 := congrArg (Measure.map fun f : Fin 1 → Fin (∑ k, n j₀ k) → ℝ≥0 ↦ f 0) h0
      rw [Measure.map_map (measurable_pi_apply 0) (by fun_prop),
        (measurePreserving_eval (fun _ : Fin 1 ↦ Measure.pi fun ℓ : Fin (∑ k, n j₀ k) ↦
          (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀)
            (ω.2.2.2.2 j₀ (emb ⟨0, ℓ⟩))).bind (G j₀)) 0).map_eq] at hmap0
      exact hmap0
    have hm_sum_e : Measurable fun r : Measure X × (Fin (∑ k, n j₀ k) → ℝ≥0) ↦
        r.1 + ∑ ℓ : Fin (∑ k, n j₀ k), (r.2 ℓ : ℝ≥0∞) •
          Measure.dirac (ω.2.2.1 (e.symm ℓ).1.val) :=
      measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          simp_rw [smul_apply, smul_eq_mul]
          exact (measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply ℓ).comp
            measurable_snd)).mul measurable_const)
    have hcomp_sum : (fun r : Measure X × (ℕ × ℕ → ℝ≥0) ↦
        r.1 + ∑ k ∈ Finset.range ω.2.1,
          (∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j₀), (r.2 (k, l) : ℝ≥0∞)) •
            Measure.dirac (ω.2.2.1 k)) =
        (fun r : Measure X × (Fin (∑ k, n j₀ k) → ℝ≥0) ↦
          r.1 + ∑ ℓ : Fin (∑ k, n j₀ k), (r.2 ℓ : ℝ≥0∞) •
            Measure.dirac (ω.2.2.1 (e.symm ℓ).1.val)) ∘ Prod.map id proj_e := by
      ext1 ⟨b, R⟩
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, proj_e]
      congr 1
      rw [hω.1, ← Fin.sum_univ_eq_sum_range]
      have hterm (k : Fin r) : (∑ l ∈ Finset.range ((ω.2.2.2.1 k.val).1 j₀),
            (R (k.val, l) : ℝ≥0∞)) • Measure.dirac (ω.2.2.1 k.val) =
          ∑ l : Fin (n j₀ k), (R (k.val, l.val) : ℝ≥0∞) • Measure.dirac (ω.2.2.1 k.val) := by
        have hk : (ω.2.2.2.1 k.val).1 j₀ = n j₀ k := congrFun (hω.2 k) j₀
        rw [hk, ← Fin.sum_univ_eq_sum_range]
        classical
        induction (Finset.univ : Finset (Fin (n j₀ k))) using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          exact Measure.ext fun B _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul, add_mul]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
        ← Fintype.sum_sigma (f := fun p : Σ k : Fin r, Fin (n j₀ k) ↦
          (R (p.1.val, p.2.val) : ℝ≥0∞) • Measure.dirac (ω.2.2.1 p.1.val))]
      exact Fintype.sum_equiv e _ _ fun p ↦ by rw [Equiv.symm_apply_apply]
    rw [groupPredictiveCouplingKernel_apply, hcomp_sum,
      ← Measure.map_map hm_sum_e (measurable_id.prodMap hm_pe),
      ← Measure.map_prod_map _ _ measurable_id hm_pe, Measure.map_id, hpe_law]
    dsimp only [K_mid]
    rw [Kernel.comap_apply, singleGroupPredictiveKernel_apply]
  have hmid_law : (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl).map midProj) =
      ((poissonMeasure rate {r} * ∏ k : Fin r, mtpMeasureNNReal τ₀ ψ {fun j ↦ n j k}) •
        ((Measure.pi fun _ : Fin r ↦ G0_bar).prod
          (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
            jointTruncMarkMeasure (ν j) (G j) (M j)))) ⊗ₘ
        ((posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap
          Prod.fst measurable_fst) :=
    coupledSubclusterLaw_slice_midProj_eq G₀ hG₀ τ₀ ν G M hψ n hn hmtp0 hmtptop
  have hm_Ssl : MeasurableSet S_sl := by
    rw [show S_sl = ((fun ω : Ω_sub ↦ ω.2.1) ⁻¹' {r}) ∩ ⋂ k : Fin r,
        ((fun ω : Ω_sub ↦ (ω.2.2.2.1 k.val).1) ⁻¹' {fun j ↦ n j k}) by ext ω; simp [S_sl]]
    exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton r)).inter
      (MeasurableSet.iInter fun k : Fin r ↦
        (by fun_prop : Measurable fun ω : Ω_sub ↦ (ω.2.2.2.1 k.val).1)
          (measurableSet_singleton _))
  have hm_out : Measurable fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2) :=
    (hm_obs.comp measurable_fst).prodMk measurable_snd
  have hm_proj_out : Measurable fun p : (Obs_n × Measure X) × Measure X ↦ (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hstep_mid :
      (((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl) ⊗ₘ
          groupPredictiveCouplingKernel ν G M j₀).map
          (fun q ↦ (obsProj q.1, q.2)) =
        ((((coupledSubclusterLaw G₀ τ₀ ν G M).restrict S_sl).map midProj) ⊗ₘ K_mid).map
          (fun p ↦ (p.1.1, p.2)) := by
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    rw [Measure.map_apply hm_out (hE.prod hF), Measure.compProd_apply (hm_out (hE.prod hF)),
      Measure.map_apply hm_proj_out (hE.prod hF),
      Measure.compProd_apply (hm_proj_out (hE.prod hF)),
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hm_proj_out (hE.prod hF))) hm_mid]
    refine setLIntegral_congr_fun hm_Ssl fun ω hω ↦ ?_
    rw [hK_eq ω hω]
    by_cases ho : obsProj ω ∈ E
    · have hpre1 : Prod.mk ω ⁻¹' ((fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2)) ⁻¹'
          (E ×ˢ F)) = F := by ext z; simp [ho]
      have hpre2 : Prod.mk (midProj ω) ⁻¹' ((fun p : (Obs_n × Measure X) × Measure X ↦
          (p.1.1, p.2)) ⁻¹' (E ×ˢ F)) = F := by ext z; simp [midProj, ho]
      rw [hpre1, hpre2]
    · have hpre1 : Prod.mk ω ⁻¹' ((fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2)) ⁻¹'
          (E ×ˢ F)) = ∅ := by ext z; simp [ho]
      have hpre2 : Prod.mk (midProj ω) ⁻¹' ((fun p : (Obs_n × Measure X) × Measure X ↦
          (p.1.1, p.2)) ⁻¹' (E ×ˢ F)) = ∅ := by ext z; simp [midProj, ho]
      rw [hpre1, hpre2, measure_empty]
  rw [show (fun q : Ω_sub × Measure X ↦ (((fun k : Fin r ↦ q.1.2.2.1 k),
      (fun j (k : Fin r) (l : Fin (n j k)) ↦ q.1.2.2.2.2 j (k.val, l.val))), q.2)) =
      fun q : Ω_sub × Measure X ↦ (obsProj q.1, q.2) from rfl,
    hstep_mid, hmid_law, Measure.compProd_smul_left, Measure.compProd_smul_left,
    Measure.map_smul _ hm_proj_out.aemeasurable, Measure.compProd_smul_left]
  congr 1
  let P_obs := (Measure.pi fun _ : Fin r ↦ G0_bar).prod
    (Measure.pi fun j : Fin J ↦ Measure.pi fun k : Fin r ↦ Measure.pi fun _ : Fin (n j k) ↦
      jointTruncMarkMeasure (ν j) (G j) (M j))
  let _ : IsProbabilityMeasure P_obs := inferInstance
  let K_crm : Kernel Obs_n (Measure X) :=
    (posteriorBaseCRMKernel G₀ τ₀ κ (fun k ↦ ∑ j, n j k)).comap Prod.fst measurable_fst
  let _ : IsProbabilityMeasure (((P_obs ⊗ₘ K_crm) ⊗ₘ K_mid).map
      (fun p : (Obs_n × Measure X) × Measure X ↦ (p.1.1, p.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm_proj_out.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply hm_proj_out (hE.prod hF),
    Measure.compProd_apply (hm_proj_out (hE.prod hF)),
    Measure.compProd_apply_prod hE hF]
  have hm_k : Measurable fun p : Obs_n × Measure X ↦
      (K_mid p) (Prod.mk p ⁻¹' ((fun r : (Obs_n × Measure X) × Measure X ↦
        (r.1.1, r.2)) ⁻¹' (E ×ˢ F))) :=
    Kernel.measurable_kernel_prodMk_left (hm_proj_out (hE.prod hF))
  rw [Measure.lintegral_compProd hm_k, ← lintegral_indicator hE]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ E
  · rw [Set.indicator_of_mem hq]
    have hpre (B₀ : Measure X) : Prod.mk (q, B₀) ⁻¹'
        ((fun r : (Obs_n × Measure X) × Measure X ↦ (r.1.1, r.2)) ⁻¹' (E ×ˢ F)) = F := by
      ext z; simp [hq]
    simp_rw [hpre, Kernel.comap_apply, posteriorBaseCRMKernel_apply]
    rw [posteriorGroupPredictiveKernel_apply,
      posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveKernel G₀ τ₀ ν G M j₀ n q.1 q.2 e,
      Measure.bind_apply hF (by
        refine (singleGroupPredictiveKernel (ν j₀) (G j₀) (M j₀) (∑ k, n j₀ k)).measurable.comp
          (measurable_id.prodMk measurable_const) |>.aemeasurable)]
    rfl
  · rw [Set.indicator_of_notMem hq]
    have hpre (B₀ : Measure X) : Prod.mk (q, B₀) ⁻¹'
        ((fun r : (Obs_n × Measure X) × Measure X ↦ (r.1.1, r.2)) ⁻¹' (E ×ˢ F)) = ∅ := by
      ext z; simp [hq]
    simp_rw [hpre, measure_empty, lintegral_zero]

end Papers.arxiv_2103_11407
