module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.DeltaGraphs
public import Papers.arxiv_2112_05995.TensorExpectations
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Variance Expansions, Union-Graph Bounds, and Summability of Normalized Traces

This module establishes square-integrability, $k$-fold second-moment tensor factorizations,
disjoint-column independence cancellation, exact non-disjoint variance decompositions, union-graph
single-edge vanishing, uniform dimension-free variance bounds of order $O(n^{-k})$, and series
summability of $\mathrm{Var}(n^{-k} \mathrm{Tr}\, M_{n,k,m}^p)$ across both the linear-growth
regime $k / n \to d > 0$ and the slow-growth regime $k / n \to 0$ with $k \ge 2$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.memLp_two_normalizedTrace_randomTensorMatrix`:
  $L^2$-integrability of $n^{-k} \mathrm{Re}\,\mathrm{Tr}(M_{n,k,m}^p)$.
* `Papers.arxiv_2112_05995.sum_jointTraceFactorExpectation_eq_sum_jointGraphFactorExpectation`,
  `Papers.arxiv_2112_05995.integral_sq_normalizedTrace_randomTensorMatrix`:
  cyclic-shift equivalence and $k$-fold tensor factorization of the second moment.
* `Papers.arxiv_2112_05995.jointGraphFactorExpectation_eq_mul_of_seqsDisjoint`,
  `Papers.arxiv_2112_05995.variance_normalizedTrace_eq_sum_nonDisjoint`:
  factorization on vertex-disjoint sequences $(\alpha, \beta)$ and exact non-disjoint variance
  formula.
* `Papers.arxiv_2112_05995.jointGraphFactorExpectation_eq_zero_of_unionEdgeMult_eq_one`,
  `Papers.arxiv_2112_05995.norm_jointGraphFactorExpectation_le_momentBound`,
  `Papers.arxiv_2112_05995.varianceConst`,
  `Papers.arxiv_2112_05995.variance_normalizedTrace_le`:
  single-edge vanishing on $g(w, \alpha) \cup g(z, \beta)$, uniform moment bounds, and the
  quantitative bound $\mathrm{Var}(n^{-k} \mathrm{Tr}\, M_{n,k,m}^p) \le (C_p / n)^k$.
* `Papers.arxiv_2112_05995.summable_variance_normalizedTrace`,
  `Papers.arxiv_2112_05995.summable_variance_normalizedTrace_single`,
  `Papers.arxiv_2112_05995.eventually_two_le_of_tendsto_div_pos`,
  `Papers.arxiv_2112_05995.summable_variance_normalizedTrace_of_d_pos`,
  `Papers.arxiv_2112_05995.summable_variance_normalizedTrace_single_of_d_pos`:
  variance series summability for $k \ge 2$ and for $k / n \to d > 0$.

## Source correspondence

* `LSD-1211.tex`, lines 148--151, 201--204 (`arXiv:2112.05995`): variance summability statements
  in the regimes $d > 0$ and $d = 0$.
* `LSD-1211.tex`, lines 541--620 (`\label{sec:part(ii)}`, `\label{eq-3.1-variance}` --
  `\label{eq-3.6-variance}`) and lines 625--628: second-moment expansion,
  disjoint-vertex cancellation, union-graph degree bound, $O(n^{-k})$ variance estimate, and
  summability for $k \ge 2$.

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in
`LSD-1211.tex` (`arXiv:2112.05995`).
-/

public section
noncomputable section
namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset Filter
open scoped NNReal ENNReal

/-- Decidability of `seqsDisjoint α₁ α₂` when `β` has decidable equality. -/
instance instDecidableSeqsDisjoint {p : ℕ} {β : Type*} [DecidableEq β] (α₁ α₂ : Fin p → β) :
    Decidable (seqsDisjoint α₁ α₂) :=
  decidable_of_iff' (Disjoint (Finset.univ.image α₁) (Finset.univ.image α₂)) seqsDisjoint_iff

/-! ### Square-integrability and second-moment $k$-fold tensor expansion -/

private lemma scaled_pair_mul_star_vb (n : ℕ) (z w : ℂ) :
    (((n : ℝ).sqrt : ℂ)⁻¹ * z) * star (((n : ℝ).sqrt : ℂ)⁻¹ * w) =
      ((n : ℝ)⁻¹ : ℂ) * (z * star w) := by
  have hsq : (((n : ℝ).sqrt : ℂ)⁻¹) * (((n : ℝ).sqrt : ℂ)⁻¹) = ((n : ℝ)⁻¹ : ℂ) := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [show (((n : ℝ).sqrt : ℂ)⁻¹ * z) * (((n : ℝ).sqrt : ℂ)⁻¹ * (starRingEnd ℂ) w) =
    ((((n : ℝ).sqrt : ℂ)⁻¹) * (((n : ℝ).sqrt : ℂ)⁻¹)) * (z * (starRingEnd ℂ) w) by ring, hsq]

private lemma integrable_scaled_prod_pair₀ {Ω Ω₀ ι κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] [Fintype κ] {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P]
    {ξ₁ : Ω₀ → ℂ} {ξ : ι → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (n : ℕ) (u₁ u₂ : κ → ι) :
    Integrable (fun ω ↦ ∏ u : κ, (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₁ u) ω) *
      star (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₂ u) ω)) P := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨u₀⟩⟩
  · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1
  · have hId₀ : ∀ idx, IdentDistrib (ξ idx) (ξ (u₁ u₀)) P P :=
      fun idx ↦ (hIdent idx).trans (hIdent (u₁ u₀)).symm
    have hMom₀ : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ (u₁ u₀) ω‖ ^ q) P :=
      fun q ↦ (((hIdent (u₁ u₀)).norm).pow).integrable_iff.mpr (hMom q)
    have hrew (ω : Ω) : (∏ u : κ, (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₁ u) ω) *
        star (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₂ u) ω)) = (((n : ℝ)⁻¹ : ℂ) ^ Fintype.card κ) *
          ∏ v : κ ⊕ κ, Sum.elim (fun u ↦ ξ (u₁ u) ω) (fun u ↦ star (ξ (u₂ u) ω)) v := by
      simp only [scaled_pair_mul_star_vb, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib]
    simp_rw [hrew]; refine Integrable.const_mul (integrable_prod_of_norm_le_entry hId₀ hMom₀
      Finset.univ (Sum.elim u₁ u₂) ?_ fun v _ _ ↦ by cases v <;> simp) _
    rintro (u | u) _
    exacts [(hId₀ (u₁ u)).aestronglyMeasurable_fst, (hId₀ (u₂ u)).aestronglyMeasurable_fst.star]

private lemma integrable_trace_pow_randomTensorMatrix₀ {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] {ξ₁ : Ω₀ → ℂ}
    {n k m : ℕ} {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (τ : ℕ → ℝ) (p : ℕ) :
    Integrable (fun ω ↦ (randomTensorMatrix ξ τ ω ^ p).trace) P := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero]; exact integrable_const _
  · rcases isEmpty_or_nonempty (Fin m × Fin k × Fin n) with hE | ⟨⟨idx₀⟩⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : IsEmpty (Fin p → Fin 0) := ⟨fun α ↦ Fin.elim0 (α ⟨0, hp⟩)⟩
        have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace = 0 := by
          rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp
        simp_rw [h0]; exact integrable_const 0
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace =
              ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) := by
            rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp
          simp_rw [h0]; exact integrable_const _
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · have : IsEmpty (Fin p → Fin 0) := ⟨fun j ↦ Fin.elim0 (j ⟨0, hp⟩)⟩
            have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace = 0 := by
              rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp [zero_pow hk.ne']
            simp_rw [h0]; exact integrable_const 0
          · exact (hE.false (⟨0, hm⟩, ⟨0, hk⟩, ⟨0, hn⟩)).elim
    · exact integrable_trace_pow_randomTensorMatrix
        (fun idx ↦ (hIdent idx).trans (hIdent idx₀).symm)
        (fun q ↦ (((hIdent idx₀).norm).pow).integrable_iff.mpr (hMom q)) τ p

private lemma integrable_joint_prod_slices {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ}
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (α β : Fin p → Fin m) :
    Integrable (fun ω ↦ ∏ l : Fin k, ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
      (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ t) *
        star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ (finRotate p t)))) *
      (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ t) *
        star (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ (finRotate p t))))) P := by
  have hrew (ω : Ω) :
      (∏ l : Fin k, ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
        (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ t) *
          star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ (finRotate p t)))) *
        (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ t) *
          star (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ (finRotate p t))))) =
        ∑ ij : Fin k → (Fin p → Fin n) × (Fin p → Fin n),
          ∏ v : (Fin k × Fin p) ⊕ (Fin k × Fin p),
            (((n : ℝ).sqrt : ℂ)⁻¹ *
              ξ (Sum.elim (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, (ij lt.1).1 lt.2))
                  (fun lt : Fin k × Fin p ↦ (β lt.2, lt.1, (ij lt.1).2 lt.2)) v) ω) *
            star (((n : ℝ).sqrt : ℂ)⁻¹ *
              ξ (Sum.elim
                  (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, (ij lt.1).1 (finRotate p lt.2)))
                  (fun lt : Fin k × Fin p ↦ (β lt.2, lt.1, (ij lt.1).2 (finRotate p lt.2))) v)
                ω) := by
    simp_rw [← Fintype.sum_prod_type', Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, scaledBaseVec_apply]
    simp_rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type']
  simp_rw [hrew]
  exact integrable_finsetSum _ fun ij _ ↦ integrable_scaled_prod_pair₀ hIdent hMom n _ _

private lemma mul_trace_pow_randomTensorMatrix_eq {Ω : Type*} {n k m p : ℕ} (hp : 1 ≤ p)
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (ω : Ω) :
    (randomTensorMatrix ξ τ ω ^ p).trace * (randomTensorMatrix ξ τ ω ^ p).trace =
      ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
        (∏ t : Fin p, (τ (α t).val * τ (β t).val : ℂ)) *
          ∏ l : Fin k, ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
            (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ t) *
              star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ (finRotate p t)))) *
            (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ t) *
              star (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ (finRotate p t)))) := by
  rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₁ _ ↦ (Finset.prod_mul_distrib).symm

private lemma integrable_mul_trace_pow_randomTensorMatrix {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] {ξ₁ : Ω₀ → ℂ}
    {n k m : ℕ} {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (τ : ℕ → ℝ) (p : ℕ) :
    Integrable (fun ω ↦
      (randomTensorMatrix ξ τ ω ^ p).trace * (randomTensorMatrix ξ τ ω ^ p).trace) P := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero]; exact integrable_const _
  · simp_rw [mul_trace_pow_randomTensorMatrix_eq hp]
    exact integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
      (integrable_joint_prod_slices hIdent hMom α β).const_mul _

private lemma normalizedTrace_sq_eq {Ω : Type*} {n k m : ℕ}
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (p : ℕ) (ω : Ω) :
    (normalizedTrace (randomTensorMatrix ξ τ ω) p) ^ 2 =
      ((n : ℝ) ^ (2 * k))⁻¹ *
        ((randomTensorMatrix ξ τ ω ^ p).trace * (randomTensorMatrix ξ τ ω ^ p).trace).re := by
  rw [normalizedTrace_def]; set T : ℂ := (randomTensorMatrix ξ τ ω ^ p).trace
  have hTim : T.im = 0 := by
    simpa using (congrArg Complex.im (ofReal_re_trace_pow_randomTensorMatrix ξ τ p ω)).symm
  have hre_sq : (RCLike.re T) ^ 2 = (T * T).re := by
    change T.re ^ 2 = (T * T).re; rw [Complex.mul_re, hTim]; ring
  rw [mul_pow, hre_sq, inv_pow, ← pow_mul, mul_comm k 2]

/-- Square-integrability (`MemLp ... 2 P`) of the normalized real trace moment
`normalizedTrace (randomTensorMatrix ξ τ ω) p` whenever all base moments are finite. -/
theorem memLp_two_normalizedTrace_randomTensorMatrix {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] {ξ₁ : Ω₀ → ℂ}
    {n k m : ℕ} {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (τ : ℕ → ℝ) (p : ℕ) :
    MemLp (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) 2 P := by
  have hint1 : Integrable (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) P := by
    simp_rw [normalizedTrace_def]
    exact (Complex.reCLM.integrable_comp
      (integrable_trace_pow_randomTensorMatrix₀ hIdent hMom τ p)).const_mul _
  refine (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr ?_
  simp_rw [normalizedTrace_sq_eq]
  exact (Complex.reCLM.integrable_comp
    (integrable_mul_trace_pow_randomTensorMatrix hIdent hMom τ p)).const_mul _

private lemma prod_trace_comp_finRotate_symm {p : ℕ} {α_t β_t : Type*} (f : α_t → β_t → ℂ)
    (w : Fin p → β_t) (α : Fin p → α_t) :
    (∏ t : Fin p, f (α t) (w ((finRotate p).symm t)) *
      star (f (α t) (w ((finRotate p).symm (finRotate p t))))) =
      ∏ u : Fin p, star (f (α u) (w u)) * f (α (finRotate p u)) (w u) := by
  simp only [Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib,
    ← Equiv.prod_comp (finRotate p) (fun t ↦ f (α t) (w ((finRotate p).symm t)))]
  simp only [Equiv.symm_apply_apply]; rw [mul_comm, ← Finset.prod_mul_distrib]

/-- Reindexing `i₁ = w ∘ (finRotate p).symm` and `j₁ = z ∘ (finRotate p).symm` converts
`jointTraceFactorExpectation` into `jointGraphFactorExpectation`. -/
theorem jointTraceFactorExpectation_comp_finRotate_symm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (w : Fin p → Fin n) (α : Fin p → Fin m) (z : Fin p → Fin n) (β : Fin p → Fin m) :
    jointTraceFactorExpectation P y₁ (w ∘ (finRotate p).symm) α (z ∘ (finRotate p).symm) β =
      jointGraphFactorExpectation P y₁ w α z β := by
  rw [jointTraceFactorExpectation_def, jointGraphFactorExpectation_def]; congr 1; ext ω
  simp only [Function.comp_apply]
  rw [Finset.prod_mul_distrib, prod_trace_comp_finRotate_symm (fun a i ↦ y₁ a i ω) w α,
    prod_trace_comp_finRotate_symm (fun a i ↦ y₁ a i ω) z β, ← Finset.prod_mul_distrib]

/-- Summing `jointTraceFactorExpectation` over all row index sequences `(i₁, j₁)` agrees with
summing `jointGraphFactorExpectation` over `(w, z)`. -/
theorem sum_jointTraceFactorExpectation_eq_sum_jointGraphFactorExpectation {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (α β : Fin p → Fin m) :
    (∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, jointTraceFactorExpectation P y₁ i₁ α j₁ β) =
      ∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n, jointGraphFactorExpectation P y₁ w α z β := by
  let rotEquiv : (Fin p → Fin n) ≃ (Fin p → Fin n) :=
    Equiv.arrowCongr (finRotate p) (.refl (Fin n))
  have hrot (f : Fin p → Fin n) : rotEquiv f = f ∘ (finRotate p).symm := rfl
  rw [← Equiv.sum_comp rotEquiv]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Equiv.sum_comp rotEquiv]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hrot w, hrot z]; exact jointTraceFactorExpectation_comp_finRotate_symm P y₁ w α z β

private def jointSlicePoly {n m p : ℕ} (α β : Fin p → Fin m) (z : Fin m × Fin n → ℂ) : ℂ :=
  ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
    ((((n : ℝ).sqrt : ℂ)⁻¹ * z (α t, i₁ t)) *
      star (((n : ℝ).sqrt : ℂ)⁻¹ * z (α t, i₁ (finRotate p t)))) *
    ((((n : ℝ).sqrt : ℂ)⁻¹ * z (β t, j₁ t)) *
      star (((n : ℝ).sqrt : ℂ)⁻¹ * z (β t, j₁ (finRotate p t))))

private lemma measurable_jointSlicePoly {n m p : ℕ} (α β : Fin p → Fin m) :
    Measurable (jointSlicePoly (n := n) α β) := by
  have hpair (a b : Fin m × Fin n) : Measurable (fun z : Fin m × Fin n → ℂ ↦
      (((n : ℝ).sqrt : ℂ)⁻¹ * z a) * star (((n : ℝ).sqrt : ℂ)⁻¹ * z b)) := by fun_prop
  refine Finset.measurable_sum Finset.univ fun i₁ _ ↦
    Finset.measurable_sum Finset.univ fun j₁ _ ↦ Finset.measurable_prod Finset.univ fun t _ ↦
      (hpair (α t, i₁ t) (α t, i₁ (finRotate p t))).mul
        (hpair (β t, j₁ t) (β t, j₁ (finRotate p t)))

private lemma integral_joint_prod_slices_eq {Ω Ω' Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P : Measure Ω} {P' : Measure Ω'} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P'] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ}
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀)
    (α β : Fin p → Fin m) :
    ∫ ω, (∏ l : Fin k, ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
      (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ t) *
        star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ (finRotate p t)))) *
      (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ t) *
        star (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ (finRotate p t))))) ∂P =
      (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
        jointGraphFactorExpectation P' (singleFactorY η) w α z β) ^ k := by
  let B : Fin k → Finset (Fin m × Fin k × Fin n) := fun l ↦
    Finset.univ.image fun ai : Fin m × Fin n ↦ (ai.1, l, ai.2)
  have hDisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := by
    intro l₁ _ l₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, h1⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
    exact hne (by simpa using congr_arg (fun z ↦ z.2.1) (h1.trans h2.symm))
  have hG₀ : Measurable (jointSlicePoly (n := n) α β) := measurable_jointSlicePoly α β
  let G : (l : Fin k) → (B l → ℂ) → ℂ := fun l x ↦
    jointSlicePoly (n := n) α β
      (fun ai ↦ x ⟨(ai.1, l, ai.2), Finset.mem_image_of_mem _ (mem_univ ai)⟩)
  have hG : ∀ l ∈ (Finset.univ : Finset (Fin k)), Measurable (G l) := fun l _ ↦
    hG₀.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hprod_eq (ω : Ω) :
      (∏ l : Fin k, ∑ i₁ : Fin p → Fin n, ∑ j₁ : Fin p → Fin n, ∏ t : Fin p,
        (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ t) *
          star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (i₁ (finRotate p t)))) *
        (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ t) *
          star (scaledBaseVec (fun i ↦ ξ (β t, l, i) ω) (j₁ (finRotate p t))))) =
        ∏ l ∈ Finset.univ, G l (fun u ↦ ξ u.val ω) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp [G, jointSlicePoly]
  simp_rw [hprod_eq]
  rw [integral_prod_of_disjoint_blocks hIndep (fun idx ↦ (hIdent idx).aemeasurable_fst)
    Finset.univ B hDisj G hG]
  have hslice (l : Fin k) : ∫ ω, G l (fun u ↦ ξ u.val ω) ∂P =
      ∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
        jointGraphFactorExpectation P' (singleFactorY η) w α z β := by
    let e_l : Fin m × Fin n ↪ Fin m × Fin k × Fin n := ⟨fun ai ↦ (ai.1, l, ai.2),
      fun _ _ h ↦ by simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
    have heval : (fun ω ↦ G l (fun u ↦ ξ u.val ω)) =
        fun ω ↦ jointSlicePoly (n := n) α β (fun a ↦ ξ (e_l a) ω) := rfl
    rw [heval, integral_comp_embedding_eq hIndep hIdent hIndep' hIdent' e_l (.refl _) hG₀]
    simp only [Function.Embedding.refl_apply, jointSlicePoly]
    have hint_ij (i₁ j₁ : Fin p → Fin n) :
        Integrable (fun ω ↦ ∏ t : Fin p,
          ((((n : ℝ).sqrt : ℂ)⁻¹ * η (α t, i₁ t) ω) *
            star (((n : ℝ).sqrt : ℂ)⁻¹ * η (α t, i₁ (finRotate p t)) ω)) *
          ((((n : ℝ).sqrt : ℂ)⁻¹ * η (β t, j₁ t) ω) *
            star (((n : ℝ).sqrt : ℂ)⁻¹ * η (β t, j₁ (finRotate p t)) ω))) P' := by
      have hrew (ω : Ω') :
          (∏ t : Fin p,
            ((((n : ℝ).sqrt : ℂ)⁻¹ * η (α t, i₁ t) ω) *
              star (((n : ℝ).sqrt : ℂ)⁻¹ * η (α t, i₁ (finRotate p t)) ω)) *
            ((((n : ℝ).sqrt : ℂ)⁻¹ * η (β t, j₁ t) ω) *
              star (((n : ℝ).sqrt : ℂ)⁻¹ * η (β t, j₁ (finRotate p t)) ω))) =
            ∏ v : Fin p ⊕ Fin p,
              (((n : ℝ).sqrt : ℂ)⁻¹ *
                η (Sum.elim (fun t ↦ (α t, i₁ t)) (fun t ↦ (β t, j₁ t)) v) ω) *
              star (((n : ℝ).sqrt : ℂ)⁻¹ *
                η (Sum.elim (fun t ↦ (α t, i₁ (finRotate p t)))
                    (fun t ↦ (β t, j₁ (finRotate p t))) v) ω) := by
        simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
        exact Finset.prod_mul_distrib
      simp_rw [hrew]; exact integrable_scaled_prod_pair₀ hIdent' hMom n _ _
    rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun j₁ _ ↦ hint_ij i₁ j₁]
    simp_rw [integral_finsetSum _ fun j₁ _ ↦ hint_ij _ j₁, ← singleFactorY_apply,
      ← jointTraceFactorExpectation_def]
    exact sum_jointTraceFactorExpectation_eq_sum_jointGraphFactorExpectation P'
      (singleFactorY η) α β
  simp [hslice]

/-- Exact `k`-fold tensor factorization of the second moment
`∫ ω, (normalizedTrace (randomTensorMatrix ξ τ ω) p) ^ 2 ∂P` for `1 ≤ p`. -/
theorem integral_sq_normalizedTrace_randomTensorMatrix {Ω Ω' Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P : Measure Ω} {P' : Measure Ω'} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀) (τ : ℕ → ℝ) :
    ∫ ω, (normalizedTrace (randomTensorMatrix ξ τ ω) p) ^ 2 ∂P =
      ((n : ℝ) ^ (2 * k))⁻¹ *
        (∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
          (∏ t : Fin p, (τ (α t).val * τ (β t).val : ℂ)) *
            (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
              jointGraphFactorExpectation P' (singleFactorY η) w α z β) ^ k).re := by
  simp_rw [normalizedTrace_sq_eq]; rw [integral_const_mul]; congr 1
  change ∫ ω, Complex.reCLM
    ((randomTensorMatrix ξ τ ω ^ p).trace * (randomTensorMatrix ξ τ ω ^ p).trace) ∂P = _
  rw [Complex.reCLM.integral_comp_comm
    (integrable_mul_trace_pow_randomTensorMatrix hIdent hMom τ p)]
  change (∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace *
    (randomTensorMatrix ξ τ ω ^ p).trace ∂P).re = _; congr 1
  simp_rw [mul_trace_pow_randomTensorMatrix_eq hp]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
    (integrable_joint_prod_slices hIdent hMom α β).const_mul _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ (integrable_joint_prod_slices hIdent hMom α β).const_mul _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul, integral_joint_prod_slices_eq hIndep hIdent hMom hIndep' hIdent' α β]

/-! ### Disjoint-column independence cancellation and non-disjoint variance formula -/

/-- When `α` and `β` have disjoint vertex sets (`seqsDisjoint α β`), the joint single-factor
expectation `jointGraphFactorExpectation` factors as the product of the two marginal
`graphFactorExpectation`s. -/
theorem jointGraphFactorExpectation_eq_mul_of_seqsDisjoint {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {n m p : ℕ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep' : iIndepFun η P') (hMeas' : ∀ idx, AEMeasurable (η idx) P')
    {α β : Fin p → Fin m} (hDisj : seqsDisjoint α β) (w z : Fin p → Fin n) :
    jointGraphFactorExpectation P' (singleFactorY η) w α z β =
      graphFactorExpectation P' (singleFactorY η) w α *
        graphFactorExpectation P' (singleFactorY η) z β := by
  rw [jointGraphFactorExpectation_def, graphFactorExpectation_def, graphFactorExpectation_def]
  let B₀ : Finset (Fin m × Fin n) := (Finset.univ.image α) ×ˢ Finset.univ
  let B₁ : Finset (Fin m × Fin n) := (Finset.univ.image β) ×ˢ Finset.univ
  have hB_disj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun _ hx₀ hx₁ ↦
    Finset.disjoint_left.mp (seqsDisjoint_iff.mp hDisj)
      (Finset.mem_product.mp hx₀).1 (Finset.mem_product.mp hx₁).1
  have hmα (u : Fin p) (i : Fin n) : (α u, i) ∈ B₀ :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_univ _⟩
  have hmβ (u : Fin p) (i : Fin n) : (β u, i) ∈ B₁ :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_univ _⟩
  let G₀ : (B₀ → ℂ) → ℂ := fun x ↦ ∏ u : Fin p,
    star (((n : ℝ).sqrt : ℂ)⁻¹ * x ⟨(α u, w u), hmα u (w u)⟩) *
      (((n : ℝ).sqrt : ℂ)⁻¹ * x ⟨(α (finRotate p u), w u), hmα (finRotate p u) (w u)⟩)
  let G₁ : (B₁ → ℂ) → ℂ := fun x ↦ ∏ u : Fin p,
    star (((n : ℝ).sqrt : ℂ)⁻¹ * x ⟨(β u, z u), hmβ u (z u)⟩) *
      (((n : ℝ).sqrt : ℂ)⁻¹ * x ⟨(β (finRotate p u), z u), hmβ (finRotate p u) (z u)⟩)
  have hG₀ : Measurable G₀ := Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop
  have hG₁ : Measurable G₁ := Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop
  have hind := (hIndep'.indepFun_finset₀ B₀ B₁ hB_disj hMeas').comp hG₀ hG₁
  have hmul : ∫ ω, G₀ (fun j ↦ η j.val ω) * G₁ (fun j ↦ η j.val ω) ∂P' =
      (∫ ω, G₀ (fun j ↦ η j.val ω) ∂P') * ∫ ω, G₁ (fun j ↦ η j.val ω) ∂P' := by
    simpa only [Function.comp_apply] using hind.integral_fun_mul_eq_mul_integral
      (hG₀.aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hMeas' j.val))
      (hG₁.aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hMeas' j.val))
  have hpt (ω : Ω') :
      (∏ u : Fin p,
        (star (singleFactorY η (α u) (w u) ω) * singleFactorY η (α (finRotate p u)) (w u) ω) *
          (star (singleFactorY η (β u) (z u) ω) *
            singleFactorY η (β (finRotate p u)) (z u) ω)) =
        G₀ (fun j ↦ η j.val ω) * G₁ (fun j ↦ η j.val ω) := by
    rw [Finset.prod_mul_distrib]; simp [G₀, G₁]
  simp_rw [hpt]; rw [hmul]; simp [G₀, G₁]

private lemma integral_trace_pow_randomTensorMatrix_base {Ω Ω' Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P : Measure Ω} {P' : Measure Ω'} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀) (τ : ℕ → ℝ) :
    ∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace ∂P =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
        (∑ w : Fin p → Fin n, graphFactorExpectation P' (singleFactorY η) w α) ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin p → Fin 0) := ⟨fun α ↦ Fin.elim0 (α ⟨0, hp⟩)⟩
    have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace = 0 := by
      rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp
    simp [h0]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace =
          ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) := by
        rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp
      simp [h0]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : IsEmpty (Fin p → Fin 0) := ⟨fun w ↦ Fin.elim0 (w ⟨0, hp⟩)⟩
        have h0 (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace = 0 := by
          rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]; simp [zero_pow hk.ne']
        simp [h0, zero_pow hk.ne']
      · let idx₀ : Fin m × Fin k × Fin n := (⟨0, hm⟩, ⟨0, hk⟩, ⟨0, hn⟩)
        exact integral_trace_pow_randomTensorMatrix hp hIndep
          (fun idx ↦ (hIdent idx).trans (hIdent idx₀).symm)
          (fun q ↦ (((hIdent idx₀).norm).pow).integrable_iff.mpr (hMom q))
          hIndep' (fun idx ↦ (hIdent' idx).trans (hIdent idx₀).symm) τ

private lemma sq_integral_normalizedTrace_randomTensorMatrix {Ω Ω' Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P : Measure Ω} {P' : Measure Ω'} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀) (τ : ℕ → ℝ) :
    (∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P) ^ 2 =
      ((n : ℝ) ^ (2 * k))⁻¹ *
        (∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
          (∏ t : Fin p, (τ (α t).val * τ (β t).val : ℂ)) *
            (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
              graphFactorExpectation P' (singleFactorY η) w α *
                graphFactorExpectation P' (singleFactorY η) z β) ^ k).re := by
  let S : ℂ := ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
    (∑ w : Fin p → Fin n, graphFactorExpectation P' (singleFactorY η) w α) ^ k
  have hint_tr := integrable_trace_pow_randomTensorMatrix₀ hIdent hMom τ p
  have hS_eq : ∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace ∂P = S :=
    integral_trace_pow_randomTensorMatrix_base hp hIndep hIdent hMom hIndep' hIdent' τ
  have hSim : S.im = 0 := by
    rw [← hS_eq]
    change Complex.imCLM (∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace ∂P) = 0
    rw [← Complex.imCLM.integral_comp_comm hint_tr]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ by
      simpa using (congrArg Complex.im (ofReal_re_trace_pow_randomTensorMatrix ξ τ p ω)).symm)
  have hexp1 : ∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P = ((n : ℝ) ^ k)⁻¹ * S.re := by
    simp_rw [normalizedTrace_def]; rw [integral_const_mul]; congr 1
    change ∫ ω, Complex.reCLM ((randomTensorMatrix ξ τ ω ^ p).trace) ∂P = S.re
    rw [Complex.reCLM.integral_comp_comm hint_tr, hS_eq]; rfl
  have hS_sq : S.re ^ 2 = (S * S).re := by rw [Complex.mul_re, hSim]; ring
  rw [hexp1, mul_pow, hS_sq, inv_pow, ← pow_mul, mul_comm k 2]; congr 2
  dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← mul_pow, Finset.sum_mul_sum]

/-- Exact variance formula for `normalizedTrace (randomTensorMatrix ξ τ ω) p` (`1 ≤ p`), canceling
all vertex-disjoint sequence pairs `(α, β)` and summing over non-disjoint pairs. -/
theorem variance_normalizedTrace_eq_sum_nonDisjoint {Ω Ω' Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P : Measure Ω} {P' : Measure Ω'} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀) (τ : ℕ → ℝ) :
    ProbabilityTheory.variance (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) P =
      ((n : ℝ) ^ (2 * k))⁻¹ *
        (∑ αβ ∈ Finset.univ.filter
            (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ ¬ seqsDisjoint αβ.1 αβ.2),
          (∏ t : Fin p, (τ (αβ.1 t).val * τ (αβ.2 t).val : ℂ)) *
            ((∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
                jointGraphFactorExpectation P' (singleFactorY η) w αβ.1 z αβ.2) ^ k -
              (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
                graphFactorExpectation P' (singleFactorY η) w αβ.1 *
                  graphFactorExpectation P' (singleFactorY η) z αβ.2) ^ k)).re := by
  rw [ProbabilityTheory.variance_eq_sub
    (memLp_two_normalizedTrace_randomTensorMatrix hIdent hMom τ p)]
  change (∫ ω, (normalizedTrace (randomTensorMatrix ξ τ ω) p) ^ 2 ∂P) -
    (∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P) ^ 2 = _
  rw [integral_sq_normalizedTrace_randomTensorMatrix hp hIndep hIdent hMom hIndep' hIdent' τ,
    sq_integral_normalizedTrace_randomTensorMatrix hp hIndep hIdent hMom hIndep' hIdent' τ,
    ← mul_sub, ← Complex.sub_re]; congr 2
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ seqsDisjoint αβ.1 αβ.2)]
  have hzero : (∑ αβ ∈ Finset.univ.filter
        (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ seqsDisjoint αβ.1 αβ.2),
      (∏ t : Fin p, (τ (αβ.1 t).val * τ (αβ.2 t).val : ℂ)) *
        ((∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
            jointGraphFactorExpectation P' (singleFactorY η) w αβ.1 z αβ.2) ^ k -
          (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
            graphFactorExpectation P' (singleFactorY η) w αβ.1 *
              graphFactorExpectation P' (singleFactorY η) z αβ.2) ^ k)) = 0 := by
    refine Finset.sum_eq_zero fun αβ hαβ ↦ ?_
    have heq : (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
          jointGraphFactorExpectation P' (singleFactorY η) w αβ.1 z αβ.2) =
        ∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
          graphFactorExpectation P' (singleFactorY η) w αβ.1 *
            graphFactorExpectation P' (singleFactorY η) z αβ.2 :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦
        jointGraphFactorExpectation_eq_mul_of_seqsDisjoint hIndep'
          (fun idx ↦ (hIdent' idx).aemeasurable_fst) (Finset.mem_filter.mp hαβ).2 w z
    rw [heq, sub_self, mul_zero]
  rw [hzero, zero_add]

/-- Specialization of `variance_normalizedTrace_eq_sum_nonDisjoint` to `firstFactorSlice hk ξ`
when `1 ≤ k` and `1 ≤ p`. -/
theorem variance_normalizedTrace_eq_sum_nonDisjoint_firstFactorSlice {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIndep : iIndepFun ξ P)
    (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (τ : ℕ → ℝ) :
    ProbabilityTheory.variance (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) P =
      ((n : ℝ) ^ (2 * k))⁻¹ *
        (∑ αβ ∈ Finset.univ.filter
            (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ ¬ seqsDisjoint αβ.1 αβ.2),
          (∏ t : Fin p, (τ (αβ.1 t).val * τ (αβ.2 t).val : ℂ)) *
            ((∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
                jointGraphFactorExpectation P (firstFactorSlice hk ξ) w αβ.1 z αβ.2) ^ k -
              (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
                graphFactorExpectation P (firstFactorSlice hk ξ) w αβ.1 *
                  graphFactorExpectation P (firstFactorSlice hk ξ) z αβ.2) ^ k)).re := by
  let e₀ : Fin m × Fin n ↪ Fin m × Fin k × Fin n := ⟨fun ai ↦ (ai.1, ⟨0, hk⟩, ai.2),
    fun _ _ h ↦ by simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
  have hslice : firstFactorSlice hk ξ = singleFactorY (fun ai ω ↦ ξ (e₀ ai) ω) := by
    ext α i ω; rw [firstFactorSlice_apply, singleFactorY_apply]; rfl
  rw [hslice]; exact variance_normalizedTrace_eq_sum_nonDisjoint hp hIndep hIdent hMom
    (hIndep.precomp e₀.injective) (fun ai ↦ hIdent (e₀ ai)) τ

/-! ### Union-graph single-edge vanishing and `(C_p / n)^k` variance bound -/

private lemma prod_fiberwise_pair_vb {p m n : ℕ} (c : Fin p → Fin m) (d : Fin p → Fin n)
    (f : Fin m → Fin n → ℂ) : (∏ u : Fin p, f (c u) (d u)) = ∏ ab : Fin m × Fin n,
      (f ab.1 ab.2) ^ (Finset.univ.filter fun u : Fin p ↦ c u = ab.1 ∧ d u = ab.2).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : Fin p ↦ (c u, d u)) (fun _ _ ↦ mem_univ _)]
  refine Finset.prod_congr rfl fun ab _ ↦ ?_
  have hc : ∀ u ∈ Finset.univ.filter (fun u : Fin p ↦ (c u, d u) = ab),
      f (c u) (d u) = f ab.1 ab.2 := fun u hu ↦ by
    rcases Prod.mk.inj ((Finset.mem_filter.mp hu).2) with ⟨h1, h2⟩; rw [h1, h2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const]; congr 1

private def unionDownMult {p m n : ℕ} (α β : Fin p → Fin m) (w z : Fin p → Fin n)
    (ab : Fin m × Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin p ↦ α u = ab.1 ∧ w u = ab.2).card +
    (Finset.univ.filter fun u : Fin p ↦ β u = ab.1 ∧ z u = ab.2).card

private def unionUpMult {p m n : ℕ} (α β : Fin p → Fin m) (w z : Fin p → Fin n)
    (ab : Fin m × Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin p ↦ α (finRotate p u) = ab.1 ∧ w u = ab.2).card +
    (Finset.univ.filter fun u : Fin p ↦ β (finRotate p u) = ab.1 ∧ z u = ab.2).card

private lemma unionDownMult_add_unionUpMult {p m n : ℕ} (α β : Fin p → Fin m)
    (w z : Fin p → Fin n) (ab : Fin m × Fin n) :
    unionDownMult α β w z ab + unionUpMult α β w z ab = unionEdgeMult α β w z ab.1 ab.2 := by
  rw [unionDownMult, unionUpMult, unionEdgeMult_def]
  have h1 : (Finset.univ.filter fun u : Fin p ↦ α (finRotate p u) = ab.1 ∧ w u = ab.2).card =
      (Finset.univ.filter fun u : Fin p ↦ w u = ab.2 ∧ α (finRotate p u) = ab.1).card := by
    congr 1; ext u; simp [and_comm]
  have h2 : (Finset.univ.filter fun u : Fin p ↦ β (finRotate p u) = ab.1 ∧ z u = ab.2).card =
      (Finset.univ.filter fun u : Fin p ↦ z u = ab.2 ∧ β (finRotate p u) = ab.1).card := by
    congr 1; ext u; simp [and_comm]
  omega

private lemma jointGraphFactorExpectation_eq_prod_edges {Ω' Ω₀ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω₀] {P' : Measure Ω'} {P₀ : Measure Ω₀} {ξ₁ : Ω₀ → ℂ} {n m p : ℕ}
    {η : Fin m × Fin n → Ω' → ℂ} (hIndep' : iIndepFun η P')
    (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀)
    (w : Fin p → Fin n) (α : Fin p → Fin m) (z : Fin p → Fin n) (β : Fin p → Fin m) :
    jointGraphFactorExpectation P' (singleFactorY η) w α z β =
      ((n : ℝ)⁻¹ ^ (2 * p) : ℂ) * ∏ ab : Fin m × Fin n,
        ∫ ω, (star (ξ₁ ω)) ^ (unionDownMult α β w z ab) *
          (ξ₁ ω) ^ (unionUpMult α β w z ab) ∂P₀ := by
  rw [jointGraphFactorExpectation_def]
  have hstep (a a' : Fin m) (b : Fin n) (ω : Ω') :
      star (singleFactorY η a b ω) * singleFactorY η a' b ω =
        ((n : ℝ)⁻¹ : ℂ) * (star (η (a, b) ω) * η (a', b) ω) := by
    rw [mul_comm, singleFactorY_apply, singleFactorY_apply, scaled_pair_mul_star_vb]; ring
  have hpoint (ω : Ω') :
      (∏ u : Fin p,
        (star (singleFactorY η (α u) (w u) ω) * singleFactorY η (α (finRotate p u)) (w u) ω) *
          (star (singleFactorY η (β u) (z u) ω) *
            singleFactorY η (β (finRotate p u)) (z u) ω)) =
        ((n : ℝ)⁻¹ ^ (2 * p) : ℂ) * ∏ ab : Fin m × Fin n,
          (star (η ab ω)) ^ (unionDownMult α β w z ab) *
            (η ab ω) ^ (unionUpMult α β w z ab) := by
    simp_rw [hstep]
    have hmul4 (u : Fin p) :
        (((n : ℝ)⁻¹ : ℂ) * (star (η (α u, w u) ω) * η (α (finRotate p u), w u) ω)) *
          (((n : ℝ)⁻¹ : ℂ) * (star (η (β u, z u) ω) * η (β (finRotate p u), z u) ω)) =
          (((n : ℝ)⁻¹ : ℂ) ^ 2) *
            ((star (η (α u, w u) ω) * star (η (β u, z u) ω)) *
              (η (α (finRotate p u), w u) ω * η (β (finRotate p u), z u) ω)) := by ring
    simp_rw [hmul4]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    push_cast; congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_fiberwise_pair_vb α w (fun a b ↦ star (η (a, b) ω)),
      prod_fiberwise_pair_vb β z (fun a b ↦ star (η (a, b) ω)),
      prod_fiberwise_pair_vb (fun u ↦ α (finRotate p u)) w (fun a b ↦ η (a, b) ω),
      prod_fiberwise_pair_vb (fun u ↦ β (finRotate p u)) z (fun a b ↦ η (a, b) ω),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ab _ ↦ by rw [← pow_add, ← pow_add, unionDownMult, unionUpMult]
  simp_rw [hpoint]; rw [integral_const_mul]; congr 1
  let g : Fin m × Fin n → ℂ → ℂ := fun ab c ↦
    (star c) ^ (unionDownMult α β w z ab) * c ^ (unionUpMult α β w z ab)
  have hg (ab : Fin m × Fin n) : Measurable (g ab) := by dsimp [g]; fun_prop
  have hDisj : (↑(Finset.univ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)).PairwiseDisjoint
      (fun ab ↦ ({ab} : Finset (Fin m × Fin n))) := fun _ _ _ _ hne ↦
    Finset.disjoint_singleton.mpr hne
  have hblock := integral_prod_of_disjoint_blocks hIndep'
    (fun ab ↦ (hIdent' ab).aemeasurable_fst) Finset.univ (fun ab ↦ {ab}) hDisj
    (fun ab x ↦ g ab (x ⟨ab, Finset.mem_singleton_self ab⟩))
    (fun ab _ ↦ (hg ab).comp (measurable_pi_apply _))
  exact hblock.trans (Finset.prod_congr rfl fun ab _ ↦ ((hIdent' ab).comp (hg ab)).integral_eq)

/-- Single-edge vanishing for `jointGraphFactorExpectation`: if `ξ₁` is centered and the union
graph `g(w, α) ∪ g(z, β)` has a single edge (`unionEdgeMult α β w z a b = 1`), then
`jointGraphFactorExpectation P' (singleFactorY η) w α z β = 0`. -/
theorem jointGraphFactorExpectation_eq_zero_of_unionEdgeMult_eq_one {Ω' Ω₀ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Ω₀] {P' : Measure Ω'} {P₀ : Measure Ω₀} {ξ₁ : Ω₀ → ℂ}
    {n m p : ℕ} {η : Fin m × Fin n → Ω' → ℂ} (hIndep' : iIndepFun η P')
    (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    {w z : Fin p → Fin n} {α β : Fin p → Fin m}
    (hSingle : ∃ a b, unionEdgeMult α β w z a b = 1) :
    jointGraphFactorExpectation P' (singleFactorY η) w α z β = 0 := by
  obtain ⟨a₀, b₀, hab₀⟩ := hSingle
  rw [jointGraphFactorExpectation_eq_prod_edges hIndep' hIdent', mul_eq_zero]; right
  refine Finset.prod_eq_zero (Finset.mem_univ (a₀, b₀)) ?_
  have hsum := unionDownMult_add_unionUpMult α β w z (a₀, b₀); rw [hab₀] at hsum
  rcases (by omega :
      (unionDownMult α β w z (a₀, b₀) = 1 ∧ unionUpMult α β w z (a₀, b₀) = 0) ∨
      (unionDownMult α β w z (a₀, b₀) = 0 ∧ unionUpMult α β w z (a₀, b₀) = 1)) with
    ⟨hd, hu⟩ | ⟨hd, hu⟩
  · rw [hd, hu]; simp only [pow_one, pow_zero, mul_one]
    change ∫ ω, (starRingEnd ℂ) (ξ₁ ω) ∂P₀ = 0; rw [integral_conj, hMean, map_zero]
  · rw [hd, hu]; simpa using hMean

private lemma sum_unionEdgeMult_all {p m n : ℕ} (α β : Fin p → Fin m) (w z : Fin p → Fin n) :
    (∑ ab : Fin m × Fin n, unionEdgeMult α β w z ab.1 ab.2) = 4 * p := by
  have hpair (c : Fin p → Fin m) (d : Fin p → Fin n) :
      (∑ ab : Fin m × Fin n, (Finset.univ.filter fun u : Fin p ↦ c u = ab.1 ∧ d u = ab.2).card) =
        p := by
    have h (ab : Fin m × Fin n) :
        (Finset.univ.filter fun u : Fin p ↦ c u = ab.1 ∧ d u = ab.2).card =
          (Finset.univ.filter fun u : Fin p ↦ (c u, d u) = ab).card := by congr 1
    simp_rw [h]
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun u : Fin p ↦ (c u, d u))
      (fun _ _ ↦ mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp_rw [← unionDownMult_add_unionUpMult, unionDownMult, unionUpMult, Finset.sum_add_distrib]
  rw [hpair α w, hpair β z, hpair (fun u ↦ α (finRotate p u)) w,
    hpair (fun u ↦ β (finRotate p u)) z]; omega

/-- Uniform norm bound on `jointGraphFactorExpectation` of order `n^{-2p}` controlled by
`momentBound ξ₁ P₀ (4 * p)`. -/
theorem norm_jointGraphFactorExpectation_le_momentBound {Ω' Ω₀ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω₀] {P' : Measure Ω'} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ}
    {n m p : ℕ} {η : Fin m × Fin n → Ω' → ℂ} (hIndep' : iIndepFun η P')
    (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (w : Fin p → Fin n) (α : Fin p → Fin m) (z : Fin p → Fin n) (β : Fin p → Fin m) :
    ‖jointGraphFactorExpectation P' (singleFactorY η) w α z β‖ ≤
      (n : ℝ)⁻¹ ^ (2 * p) * momentBound ξ₁ P₀ (4 * p) := by
  rw [jointGraphFactorExpectation_eq_prod_edges hIndep' hIdent', norm_mul, norm_prod,
    ← Complex.ofReal_pow, Complex.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let F : Fin m × Fin n → ℝ := fun ab ↦
    ‖∫ ω, (star (ξ₁ ω)) ^ (unionDownMult α β w z ab) * (ξ₁ ω) ^ (unionUpMult α β w z ab) ∂P₀‖
  let S_act : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun ab ↦ 1 ≤ unionEdgeMult α β w z ab.1 ab.2
  have hsub : (∏ ab : Fin m × Fin n, F ab) = ∏ ab ∈ S_act, F ab := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun ab _ hnot ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff] at hnot
    have hsum := unionDownMult_add_unionUpMult α β w z ab; rw [hnot] at hsum; dsimp [F]
    rw [(by omega : unionDownMult α β w z ab = 0), (by omega : unionUpMult α β w z ab = 0)]; simp
  change (∏ ab : Fin m × Fin n, F ab) ≤ _; rw [hsub]
  have hsum_all := sum_unionEdgeMult_all α β w z
  have hcard : S_act.card ≤ 4 * p :=
    (by simp : S_act.card = ∑ _ab ∈ S_act, 1).trans_le <|
      (Finset.sum_le_sum fun _ hab ↦ (Finset.mem_filter.mp hab).2).trans <|
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hsum_all
  have hbase_ge : 1 ≤ 1 + rawAbsMoment ξ₁ P₀ (4 * p) := by
    rw [rawAbsMoment_def]
    linarith [show 0 ≤ ∫ ω, ‖ξ₁ ω‖ ^ (4 * p) ∂P₀ from integral_nonneg fun _ ↦ by positivity]
  calc
    (∏ ab ∈ S_act, F ab) ≤ ∏ _ab ∈ S_act, (1 + rawAbsMoment ξ₁ P₀ (4 * p)) := by
      gcongr with ab
      let q := unionDownMult α β w z ab + unionUpMult α β w z ab
      have hq : q ≤ 4 * p := by
        dsimp only [q]; rw [unionDownMult_add_unionUpMult, ← hsum_all]
        exact Finset.single_le_sum (f := fun xy : Fin m × Fin n ↦ unionEdgeMult α β w z xy.1 xy.2)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ ab)
      have hnorm_le : F ab ≤ ∫ ω, ‖ξ₁ ω‖ ^ q ∂P₀ :=
        (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <|
          Filter.Eventually.of_forall fun ω ↦ by
            dsimp only; rw [norm_mul, norm_pow, norm_star, norm_pow, ← pow_add]
      have hint_rhs : Integrable (fun ω ↦ 1 + ‖ξ₁ ω‖ ^ (4 * p)) P₀ :=
        (integrable_const (1 : ℝ)).add (hMom (4 * p))
      refine hnorm_le.trans ((integral_mono (hMom q) hint_rhs fun ω ↦ ?_).trans_eq ?_)
      · dsimp only
        rcases le_or_gt ‖ξ₁ ω‖ 1 with hle | hgt
        · have h1 : ‖ξ₁ ω‖ ^ q ≤ (1 : ℝ) ^ q := pow_le_pow_left₀ (norm_nonneg _) hle q
          rw [one_pow] at h1; linarith [show 0 ≤ ‖ξ₁ ω‖ ^ (4 * p) by positivity]
        · linarith [pow_le_pow_right₀ hgt.le hq]
      · rw [integral_add (integrable_const 1) (hMom (4 * p)), integral_const, probReal_univ,
          one_smul, rawAbsMoment_def]
    _ = (1 + rawAbsMoment ξ₁ P₀ (4 * p)) ^ S_act.card := Finset.prod_const _
    _ ≤ (1 + rawAbsMoment ξ₁ P₀ (4 * p)) ^ (4 * p) := pow_le_pow_right₀ hbase_ge hcard
    _ = momentBound ξ₁ P₀ (4 * p) := (momentBound_def _ _ _).symm

private lemma norm_graphFactorExpectation_and_vertex_le {Ω' Ω₀ : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω₀] {P' : Measure Ω'} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ}
    {n m p : ℕ} (hp : 1 ≤ p) {η : Fin m × Fin n → Ω' → ℂ} (hIndep' : iIndepFun η P')
    (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (w : Fin p → Fin n) (α : Fin p → Fin m) :
    ‖graphFactorExpectation P' (singleFactorY η) w α‖ ≤
        (n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p) ∧
      (∫ ω, ξ₁ ω ∂P₀ = 0 → graphFactorExpectation P' (singleFactorY η) w α ≠ 0 →
        seqDistinctCount w + seqDistinctCount α ≤ p + 1) := by
  let s₁ := seqDistinctCount α; let r₁ := seqDistinctCount w
  obtain ⟨⟨⟨α₁, hα₁⟩, φ₁⟩, hα_eq⟩ :=
    (canonicalRelabelEquiv s₁ p m).surjective ⟨α, by simp [s₁]⟩
  obtain ⟨⟨⟨w₁, hw₁⟩, ψ₁⟩, hw_eq⟩ :=
    (canonicalRelabelEquiv r₁ p n).surjective ⟨w, by simp [r₁]⟩
  have hα_rel : α = relabelSeq φ₁ α₁ := by
    simpa [canonicalRelabelEquiv_coe] using (Subtype.ext_iff.mp hα_eq).symm
  have hw_rel : w = relabelSeq ψ₁ w₁ := by
    simpa [canonicalRelabelEquiv_coe] using (Subtype.ext_iff.mp hw_eq).symm
  have hcan : graphFactorExpectation P' (singleFactorY η) w α =
      canonicalGraphExpectation P₀ ξ₁ n α₁ w₁ := by
    rw [hα_rel, hw_rel]
    exact graphFactorExpectation_relabelSeq_eq_canonicalGraphExpectation hIndep' hIdent'
      α₁ w₁ φ₁ ψ₁
  rw [hcan]; refine ⟨norm_canonicalGraphExpectation_le_momentBound hMom n α₁ w₁, fun hMean hne ↦ ?_⟩
  have hn2 : ¬ InDelta2 α₁ w₁ := fun h2 ↦ hne (canonicalGraphExpectation_of_inDelta2 hMean n h2)
  change r₁ + s₁ ≤ p + 1
  by_cases h1 : InDelta1 α₁ w₁
  · exact (vertex_sum_of_inDelta1 h1).le
  · exact (r_add_s_le_of_not_inDelta1_not_inDelta2 hp
      (mem_canonicalSeqs_iff.mp hα₁).1 (mem_canonicalSeqs_iff.mp hw₁).1 h1 hn2).trans
      (Nat.le_succ p)

private def splitLeft {p : ℕ} {β : Type*} (γ : Fin (2 * p) → β) (j : Fin p) : β :=
  γ ⟨j.val, by omega⟩

private def splitRight {p : ℕ} {β : Type*} (γ : Fin (2 * p) → β) (j : Fin p) : β :=
  γ ⟨p + j.val, by omega⟩

private def concatSeqEquiv (p : ℕ) (β : Type*) : (Fin p → β) × (Fin p → β) ≃ (Fin (2 * p) → β) where
  toFun wz := concatSeq wz.1 wz.2
  invFun γ := (splitLeft γ, splitRight γ)
  left_inv wz := Prod.ext (funext fun j ↦ concatSeq_left wz.1 wz.2 j)
    (funext fun j ↦ concatSeq_right wz.1 wz.2 j)
  right_inv γ := funext fun u ↦ by
    dsimp only; rw [concatSeq_def]; dsimp [splitLeft, splitRight]; split_ifs with h
    · rfl
    · refine congrArg γ (Fin.ext ?_); change p + (u.val - p) = u.val; omega

private lemma concatSeq_splitLeft_splitRight {p : ℕ} {β : Type*} (γ : Fin (2 * p) → β) :
    concatSeq (splitLeft γ) (splitRight γ) = γ := (concatSeqEquiv p β).right_inv γ

private lemma splitLeft_relabelSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (γ : Fin (2 * p) → Fin s) :
    splitLeft (relabelSeq φ γ) = relabelSeq φ (splitLeft γ) := by ext j; simp [splitLeft]

private lemma splitRight_relabelSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (γ : Fin (2 * p) → Fin s) :
    splitRight (relabelSeq φ γ) = relabelSeq φ (splitRight γ) := by ext j; simp [splitRight]

private lemma prod_concatSeq_eq {p : ℕ} {β R : Type*} [CommMonoid R] (α₁ α₂ : Fin p → β)
    (g : β → R) :
    (∏ u : Fin (2 * p), g (concatSeq α₁ α₂ u)) = ∏ t : Fin p, (g (α₁ t) * g (α₂ t)) := by
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨p + j.val, by omega⟩)
      invFun := fun u ↦ if h : u.val < p then Sum.inl ⟨u.val, h⟩ else Sum.inr ⟨u.val - p, by omega⟩
      left_inv := fun x ↦ by
        rcases x with j | j
        · simp [j.isLt]
        · have hnot : ¬ (p + j.val < p) := by omega
          simp [hnot]
      right_inv := fun u ↦ by
        dsimp only; split_ifs with h
        · rfl
        · refine Fin.ext ?_; change p + (u.val - p) = u.val; omega }
  rw [← Equiv.prod_comp e (fun u ↦ g (concatSeq α₁ α₂ u)), Fintype.prod_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, concatSeq_left, concatSeq_right,
    Finset.prod_mul_distrib]

private lemma descFactorial_le_pow (n r : ℕ) : n.descFactorial r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le n r) ih

private lemma pow_mul_inv_pow_le {n r s p : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hrs : r + s ≤ 2 * p + 1) : ((n : ℝ) ^ r) * ((n : ℝ)⁻¹ ^ (2 * p)) ≤ ((n : ℝ) ^ (s - 1))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_inv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
  let d := 2 * p - (r + (s - 1))
  have h2p : 2 * p = r + ((s - 1) + d) := by omega
  calc
    ((n : ℝ) ^ r) * ((n : ℝ)⁻¹ ^ (2 * p))
      = ((n : ℝ) ^ r * (n : ℝ)⁻¹ ^ r) * ((n : ℝ)⁻¹ ^ (s - 1) * (n : ℝ)⁻¹ ^ d) := by
          rw [h2p, pow_add, pow_add, ← mul_assoc]
    _ = (n : ℝ)⁻¹ ^ (s - 1) * (n : ℝ)⁻¹ ^ d := by
          rw [← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow, one_mul]
    _ ≤ (n : ℝ)⁻¹ ^ (s - 1) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hn_inv_le) (by positivity)
    _ = ((n : ℝ) ^ (s - 1))⁻¹ := by rw [mul_one, inv_pow]

private lemma norm_double_sum_le_of_union_bound {n p s : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hs : 1 ≤ s)
    {F : (Fin p → Fin n) → (Fin p → Fin n) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hvanish : ∀ w z, 2 * p + 1 < seqDistinctCount (concatSeq w z) + s → F w z = 0)
    (hnorm : ∀ w z, ‖F w z‖ ≤ (n : ℝ)⁻¹ ^ (2 * p) * B) :
    ‖∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n, F w z‖ ≤
      (((∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card : ℕ) : ℝ) * B) *
        ((n : ℝ) ^ (s - 1))⁻¹ := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (concatSeqEquiv p (Fin n)).symm]
  change ‖∑ δ ∈ (Finset.univ : Finset (Fin (2 * p) → Fin n)), F (splitLeft δ) (splitRight δ)‖ ≤ _
  rw [univ_eq_biUnion_sSequences (by omega : 1 ≤ 2 * p) n,
    Finset.sum_biUnion ((pairwiseDisjoint_sSequences (2 * p) n).subset (Set.subset_univ _))]
  refine (norm_sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hrs : r + s ≤ 2 * p + 1
  · calc
      ‖∑ δ ∈ sSequences r (2 * p) n, F (splitLeft δ) (splitRight δ)‖
        ≤ ∑ _δ ∈ sSequences r (2 * p) n, ((n : ℝ)⁻¹ ^ (2 * p) * B) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hnorm _ _)
      _ = ((canonicalSeqs r (2 * p)).card : ℝ) * B *
            (((n.descFactorial r : ℕ) : ℝ) * ((n : ℝ)⁻¹ ^ (2 * p))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_sSequences, Nat.cast_mul]; ring
      _ ≤ ((canonicalSeqs r (2 * p)).card : ℝ) * B * (((n : ℝ) ^ r) * ((n : ℝ)⁻¹ ^ (2 * p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast descFactorial_le_pow n r) (by positivity)) (by positivity)
      _ ≤ ((canonicalSeqs r (2 * p)).card : ℝ) * B * ((n : ℝ) ^ (s - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (pow_mul_inv_pow_le hn hs hrs) (by positivity)
  · have hzero : (∑ δ ∈ sSequences r (2 * p) n, F (splitLeft δ) (splitRight δ)) = 0 := by
      refine Finset.sum_eq_zero fun δ hδ ↦ hvanish _ _ ?_
      rw [concatSeq_splitLeft_splitRight, seqDistinctCount_apply, mem_sSequences_iff.mp hδ]; omega
    rw [hzero, norm_zero]; positivity

private def innerFactorConst {Ω₀ : Type*} [MeasurableSpace Ω₀] (ξ₁ : Ω₀ → ℂ) (P₀ : Measure Ω₀)
    (p : ℕ) : ℝ :=
  ((∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card : ℕ) : ℝ) *
    (momentBound ξ₁ P₀ (4 * p) + momentBound ξ₁ P₀ (2 * p) ^ 2)

private lemma innerFactorConst_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀] (ξ₁ : Ω₀ → ℂ)
    (P₀ : Measure Ω₀) (p : ℕ) : 0 ≤ innerFactorConst ξ₁ P₀ p :=
  mul_nonneg (Nat.cast_nonneg _)
    (by linarith [one_le_momentBound ξ₁ P₀ (4 * p), sq_nonneg (momentBound ξ₁ P₀ (2 * p))])

private def innerPowerDiff {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') {n m p : ℕ}
    (η : Fin m × Fin n → Ω' → ℂ) (k : ℕ) (α β : Fin p → Fin m) : ℂ :=
  (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
    jointGraphFactorExpectation P' (singleFactorY η) w α z β) ^ k -
  (∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
    graphFactorExpectation P' (singleFactorY η) w α *
      graphFactorExpectation P' (singleFactorY η) z β) ^ k

private lemma norm_innerPowerDiff_le {Ω' Ω₀ : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω₀]
    {P' : Measure Ω'} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {n m k p s : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P₀)
    (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    {α β : Fin p → Fin m} (hndisj : ¬ seqsDisjoint α β)
    (hs_eq : seqDistinctCount (concatSeq α β) = s) :
    ‖innerPowerDiff P' η k α β‖ ≤
      (2 * innerFactorConst ξ₁ P₀ p) ^ k * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹ := by
  let B_m : ℝ := momentBound ξ₁ P₀ (4 * p) + momentBound ξ₁ P₀ (2 * p) ^ 2
  have hm2_nn : 0 ≤ momentBound ξ₁ P₀ (2 * p) :=
    zero_le_one.trans (one_le_momentBound ξ₁ P₀ (2 * p))
  have hBm_nn : 0 ≤ B_m := by
    dsimp [B_m]; linarith [one_le_momentBound ξ₁ P₀ (4 * p), sq_nonneg (momentBound ξ₁ P₀ (2 * p))]
  have hJ : ‖∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
      jointGraphFactorExpectation P' (singleFactorY η) w α z β‖ ≤
        innerFactorConst ξ₁ P₀ p * ((n : ℝ) ^ (s - 1))⁻¹ := by
    rw [innerFactorConst]
    refine norm_double_sum_le_of_union_bound hp hn hs hBm_nn (fun w z hgt ↦ ?_) (fun w z ↦ ?_)
    · refine jointGraphFactorExpectation_eq_zero_of_unionEdgeMult_eq_one hIndep' hIdent' hMean ?_
      by_contra hno; push Not at hno; have := union_seqDistinctCount_le hp hndisj hno; omega
    · refine (norm_jointGraphFactorExpectation_le_momentBound hIndep' hIdent' hMom w α z β).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [sq_nonneg (momentBound ξ₁ P₀ (2 * p))]
  have hE : ‖∑ w : Fin p → Fin n, ∑ z : Fin p → Fin n,
      graphFactorExpectation P' (singleFactorY η) w α *
        graphFactorExpectation P' (singleFactorY η) z β‖ ≤
        innerFactorConst ξ₁ P₀ p * ((n : ℝ) ^ (s - 1))⁻¹ := by
    rw [innerFactorConst]
    refine norm_double_sum_le_of_union_bound hp hn hs hBm_nn (fun w z hgt ↦ ?_) (fun w z ↦ ?_)
    · by_contra hne; rcases mul_ne_zero_iff.mp hne with ⟨hw_ne, hz_ne⟩
      have h1 := (norm_graphFactorExpectation_and_vertex_le hp hIndep' hIdent' hMom w α).2
        hMean hw_ne
      have h2 := (norm_graphFactorExpectation_and_vertex_le hp hIndep' hIdent' hMom z β).2
        hMean hz_ne
      have := union_seqDistinctCount_le_of_factor_bounds hp hndisj h1 h2; omega
    · rw [norm_mul]
      have h1 := (norm_graphFactorExpectation_and_vertex_le hp hIndep' hIdent' hMom w α).1
      have h2 := (norm_graphFactorExpectation_and_vertex_le hp hIndep' hIdent' hMom z β).1
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
      rw [show ((n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p)) *
          ((n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p)) =
          (n : ℝ)⁻¹ ^ (2 * p) * momentBound ξ₁ P₀ (2 * p) ^ 2 by
        rw [show (n : ℝ)⁻¹ ^ (2 * p) = (n : ℝ)⁻¹ ^ p * (n : ℝ)⁻¹ ^ p by rw [← pow_add, two_mul]]
        ring]
      exact mul_le_mul_of_nonneg_left (by linarith [one_le_momentBound ξ₁ P₀ (4 * p)])
        (by positivity)
  have hk_ne : k ≠ 0 := by omega
  calc
    ‖innerPowerDiff P' η k α β‖
      ≤ ‖∑ w, ∑ z, jointGraphFactorExpectation P' (singleFactorY η) w α z β‖ ^ k +
        ‖∑ w, ∑ z, graphFactorExpectation P' (singleFactorY η) w α *
          graphFactorExpectation P' (singleFactorY η) z β‖ ^ k := by
        simpa [innerPowerDiff, norm_pow] using norm_sub_le
          ((∑ w, ∑ z, jointGraphFactorExpectation P' (singleFactorY η) w α z β) ^ k)
          ((∑ w, ∑ z, graphFactorExpectation P' (singleFactorY η) w α *
            graphFactorExpectation P' (singleFactorY η) z β) ^ k)
    _ ≤ (innerFactorConst ξ₁ P₀ p * ((n : ℝ) ^ (s - 1))⁻¹) ^ k +
          (innerFactorConst ξ₁ P₀ p * ((n : ℝ) ^ (s - 1))⁻¹) ^ k :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hJ k) (pow_le_pow_left₀ (norm_nonneg _) hE k)
    _ = (2 * innerFactorConst ξ₁ P₀ p ^ k) * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹ := by
        rw [mul_pow, inv_pow]; ring
    _ ≤ (2 * innerFactorConst ξ₁ P₀ p) ^ k * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_pow 2]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk_ne)
          (pow_nonneg (innerFactorConst_nonneg ξ₁ P₀ p) k)

private lemma sum_embedding_tau_pow_le {m p s : ℕ} {τ : ℕ → ℝ} {B_τ : ℝ}
    (hB_τ : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * p → (m : ℝ)⁻¹ * ∑ j : Fin m, |τ j.val| ^ q ≤ B_τ)
    {γ₀ : Fin (2 * p) → Fin s} (hγ₀ : γ₀ ∈ canonicalSeqs s (2 * p)) :
    (∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, |τ (φ t).val| ^ (seqDeg γ₀ t)) ≤
      (m : ℝ) ^ s * (max 0 B_τ) ^ s := by
  let B_τ' := max 0 B_τ
  have htau_sum_le {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * p) :
      (∑ j : Fin m, |τ j.val| ^ q) ≤ (m : ℝ) * B_τ' := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      calc
        (∑ j : Fin m, |τ j.val| ^ q) = (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, |τ j.val| ^ q) := by
          rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
        _ ≤ (m : ℝ) * B_τ' := mul_le_mul_of_nonneg_left
          ((hB_τ q hq1 hq2).trans (le_max_right 0 B_τ)) (Nat.cast_nonneg m)
  have hbij : (∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, |τ (φ t).val| ^ (seqDeg γ₀ t)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ Function.Injective f),
        ∏ t : Fin s, |τ (f t).val| ^ (seqDeg γ₀ t) :=
    Finset.sum_bij (fun (φ : Fin s ↪ Fin m) _ ↦ (φ : Fin s → Fin m))
      (fun φ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun f hf ↦ ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  refine (hbij.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).trans ?_
  rw [← Fintype.prod_sum (fun (t : Fin s) (j : Fin m) ↦ |τ j.val| ^ seqDeg γ₀ t)]
  have hdeg_le (t : Fin s) : seqDeg γ₀ t ≤ 2 * p :=
    (Finset.single_le_sum (f := fun r ↦ seqDeg γ₀ r) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ t)).trans_eq (sum_seqDeg_eq γ₀)
  calc
    (∏ t : Fin s, ∑ j : Fin m, |τ j.val| ^ (seqDeg γ₀ t))
      ≤ ∏ _t : Fin s, ((m : ℝ) * B_τ') := by
        gcongr with t
        exact htau_sum_le (one_le_seqDeg_of_mem_canonicalSeqs hγ₀ t) (hdeg_le t)
    _ = (m : ℝ) ^ s * B_τ' ^ s := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

/-- Explicit positive constant `C_p` depending only on `p`, moments of `ξ₁`, and upper bounds
`B_τ`, `B_c` such that `Var(n^{-k} Tr(M^p)) ≤ (C_p / n)^k` for all `n ≥ 1` and `k ≥ 1`. -/
def varianceConst {Ω₀ : Type*} [MeasurableSpace Ω₀] (ξ₁ : Ω₀ → ℂ) (P₀ : Measure Ω₀)
    (B_τ B_c : ℝ) (p : ℕ) : ℝ :=
  2 * (((∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card : ℕ) : ℝ) *
      (momentBound ξ₁ P₀ (4 * p) + momentBound ξ₁ P₀ (2 * p) ^ 2)) *
    (1 + ∑ s ∈ Finset.Icc 1 (2 * p),
      ((canonicalSeqs s (2 * p)).card : ℝ) * (max 0 B_c * max 0 B_τ) ^ s)

/-- Unfolded formula for `varianceConst`. -/
theorem varianceConst_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (ξ₁ : Ω₀ → ℂ) (P₀ : Measure Ω₀)
    (B_τ B_c : ℝ) (p : ℕ) :
    varianceConst ξ₁ P₀ B_τ B_c p =
      2 * (((∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card : ℕ) : ℝ) *
          (momentBound ξ₁ P₀ (4 * p) + momentBound ξ₁ P₀ (2 * p) ^ 2)) *
        (1 + ∑ s ∈ Finset.Icc 1 (2 * p),
          ((canonicalSeqs s (2 * p)).card : ℝ) * (max 0 B_c * max 0 B_τ) ^ s) := by rfl

/-- For `1 ≤ p`, `varianceConst ξ₁ P₀ B_τ B_c p` is strictly positive. -/
theorem varianceConst_pos {Ω₀ : Type*} [MeasurableSpace Ω₀] (ξ₁ : Ω₀ → ℂ) (P₀ : Measure Ω₀)
    (B_τ B_c : ℝ) {p : ℕ} (hp : 1 ≤ p) : 0 < varianceConst ξ₁ P₀ B_τ B_c p := by
  rw [varianceConst_def]
  have h1_mem : (fun _ : Fin (2 * p) ↦ (0 : Fin 1)) ∈ canonicalSeqs 1 (2 * p) := by
    rw [mem_canonicalSeqs_iff]
    exact ⟨fun x ↦ ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩, fun _ ↦ rfl, fun _ _ ↦ Nat.zero_le _⟩
  have hcard_pos : 1 ≤ ∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card :=
    (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, h1_mem⟩)).trans
      (Finset.single_le_sum (f := fun r ↦ (canonicalSeqs r (2 * p)).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hcard_cast :
      (0 : ℝ) < ((∑ r ∈ Finset.Icc 1 (2 * p), (canonicalSeqs r (2 * p)).card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have hmom_pos : 0 < momentBound ξ₁ P₀ (4 * p) + momentBound ξ₁ P₀ (2 * p) ^ 2 := by
    linarith [one_le_momentBound ξ₁ P₀ (4 * p), sq_nonneg (momentBound ξ₁ P₀ (2 * p))]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 (2 * p),
      ((canonicalSeqs s (2 * p)).card : ℝ) * (max 0 B_c * max 0 B_τ) ^ s :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (le_max_left 0 B_c) (le_max_left 0 B_τ)) s)
  positivity

/-- Quantitative dimension-free upper bound on the variance of the normalized trace moment:
for `1 ≤ p`, `1 ≤ k`, and `1 ≤ n`, if `ξ₁` is centered with finite moments of all orders,
`(m : ℝ)⁻¹ * ∑ j : Fin m, |τ j| ^ q ≤ B_τ` for `1 ≤ q ≤ 2 * p`, and `m / n^k ≤ B_c`, then
`Var(n^{-k} Tr(M^p)) ≤ (varianceConst ξ₁ P₀ B_τ B_c p / n)^k`. -/
theorem variance_normalizedTrace_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIndep : iIndepFun ξ P)
    (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) {τ : ℕ → ℝ} {B_τ B_c : ℝ}
    (hB_τ : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * p → (m : ℝ)⁻¹ * ∑ j : Fin m, |τ j.val| ^ q ≤ B_τ)
    (hB_c : (m : ℝ) / ((n : ℝ) ^ k) ≤ B_c) :
    ProbabilityTheory.variance (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) P ≤
      (varianceConst ξ₁ P₀ B_τ B_c p / (n : ℝ)) ^ k := by
  let e₀ : Fin m × Fin n ↪ Fin m × Fin k × Fin n := ⟨fun ai ↦ (ai.1, ⟨0, hk⟩, ai.2),
    fun _ _ h ↦ by simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
  let η : Fin m × Fin n → Ω → ℂ := fun ai ω ↦ ξ (e₀ ai) ω
  have hIndep' : iIndepFun η P := hIndep.precomp e₀.injective
  have hIdent' : ∀ ai, IdentDistrib (η ai) ξ₁ P P₀ := fun ai ↦ hIdent (e₀ ai)
  rw [variance_normalizedTrace_eq_sum_nonDisjoint hp hIndep hIdent hMom hIndep' hIdent' τ]
  have hCin_nn : 0 ≤ innerFactorConst ξ₁ P₀ p := innerFactorConst_nonneg ξ₁ P₀ p
  let term : (Fin p → Fin m) × (Fin p → Fin m) → ℝ := fun αβ ↦
    (∏ t : Fin p, (|τ (αβ.1 t).val| * |τ (αβ.2 t).val|)) * ‖innerPowerDiff P η k αβ.1 αβ.2‖
  have hre_le :
      ((n : ℝ) ^ (2 * k))⁻¹ *
        (∑ αβ ∈ Finset.univ.filter
            (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ ¬ seqsDisjoint αβ.1 αβ.2),
          (∏ t : Fin p, (τ (αβ.1 t).val * τ (αβ.2 t).val : ℂ)) *
            innerPowerDiff P η k αβ.1 αβ.2).re ≤
        ((n : ℝ) ^ (2 * k))⁻¹ *
          ∑ αβ ∈ Finset.univ.filter
              (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ ¬ seqsDisjoint αβ.1 αβ.2),
            term αβ := by
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
      (by positivity)
    refine Finset.sum_le_sum fun αβ _ ↦ ?_
    rw [norm_mul, norm_prod]; refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
    exact Finset.prod_congr rfl fun t _ ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine hre_le.trans ?_
  have hpart :
      (∑ αβ ∈ Finset.univ.filter
          (fun αβ : (Fin p → Fin m) × (Fin p → Fin m) ↦ ¬ seqsDisjoint αβ.1 αβ.2), term αβ) =
      ∑ s ∈ Finset.Icc 1 (2 * p), ∑ γ₀ ∈ canonicalSeqs s (2 * p), ∑ φ : Fin s ↪ Fin m,
        (if ¬ seqsDisjoint (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀)) then
          term (relabelSeq φ (splitLeft γ₀), relabelSeq φ (splitRight γ₀)) else 0) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp (concatSeqEquiv p (Fin m)).symm]
    change (∑ γ ∈ (Finset.univ : Finset (Fin (2 * p) → Fin m)),
      if ¬ seqsDisjoint (splitLeft γ) (splitRight γ) then term (splitLeft γ, splitRight γ)
      else 0) = _
    rw [univ_eq_biUnion_sSequences (by omega : 1 ≤ 2 * p) m,
      Finset.sum_biUnion ((pairwiseDisjoint_sSequences (2 * p) m).subset (Set.subset_univ _))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_sSequences_eq]
    refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [splitLeft_relabelSeq, splitRight_relabelSeq]
  rw [hpart, Finset.mul_sum]
  let B_τ' := max 0 B_τ; let B_c' := max 0 B_c
  let S_out : ℝ := ∑ s ∈ Finset.Icc 1 (2 * p),
    ((canonicalSeqs s (2 * p)).card : ℝ) * (B_c' * B_τ') ^ s
  have hsum_s_le :
      (∑ s ∈ Finset.Icc 1 (2 * p), ((n : ℝ) ^ (2 * k))⁻¹ *
        ∑ γ₀ ∈ canonicalSeqs s (2 * p), ∑ φ : Fin s ↪ Fin m,
          (if ¬ seqsDisjoint (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀)) then
            term (relabelSeq φ (splitLeft γ₀), relabelSeq φ (splitRight γ₀)) else 0)) ≤
        ((n : ℝ) ^ k)⁻¹ * (2 * innerFactorConst ξ₁ P₀ p) ^ k * S_out := by
    dsimp only [S_out]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs_mem ↦ ?_
    have hs : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
    have hγ₀_bound (γ₀ : Fin (2 * p) → Fin s) (hγ₀ : γ₀ ∈ canonicalSeqs s (2 * p)) :
        (∑ φ : Fin s ↪ Fin m,
          (if ¬ seqsDisjoint (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀)) then
            term (relabelSeq φ (splitLeft γ₀), relabelSeq φ (splitRight γ₀)) else 0)) ≤
          ((m : ℝ) ^ s * B_τ' ^ s) *
            ((2 * innerFactorConst ξ₁ P₀ p) ^ k * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹) := by
      refine (Finset.sum_le_sum
        (g := fun φ : Fin s ↪ Fin m ↦ (∏ t : Fin s, |τ (φ t).val| ^ seqDeg γ₀ t) *
          ((2 * innerFactorConst ξ₁ P₀ p) ^ k * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹))
        fun φ _ ↦ ?_).trans ?_
      · split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (pow_nonneg (by positivity) k) (by positivity))
        · rename_i hnd
          have hwt : (∏ t : Fin p, (|τ (relabelSeq φ (splitLeft γ₀) t).val| *
              |τ (relabelSeq φ (splitRight γ₀) t).val|)) =
              ∏ t : Fin s, |τ (φ t).val| ^ (seqDeg γ₀ t) := by
            rw [← prod_concatSeq_eq (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀))
              (fun a ↦ |τ a.val|), ← splitLeft_relabelSeq, ← splitRight_relabelSeq,
              concatSeq_splitLeft_splitRight]
            exact prod_relabelSeq_eq_prod_pow_seqDeg φ γ₀ (fun a ↦ |τ a.val|)
          have hs_eq : seqDistinctCount
              (concatSeq (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀))) = s := by
            rw [← splitLeft_relabelSeq, ← splitRight_relabelSeq, concatSeq_splitLeft_splitRight,
              seqDistinctCount_apply]
            exact mem_sSequences_iff.mp (relabelSeq_mem_sSequences hγ₀ φ)
          change (∏ t : Fin p, (|τ (relabelSeq φ (splitLeft γ₀) t).val| *
              |τ (relabelSeq φ (splitRight γ₀) t).val|)) * _ ≤ _; rw [hwt]
          exact mul_le_mul_of_nonneg_left
            (norm_innerPowerDiff_le hp hk hn hs hIndep' hIdent' hMean hMom hnd hs_eq)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_embedding_tau_pow_le hB_τ hγ₀) (by positivity)
    have hpow_id : ((n : ℝ) ^ (2 * k))⁻¹ * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹ * (m : ℝ) ^ s =
        ((n : ℝ) ^ k)⁻¹ * ((m : ℝ) / ((n : ℝ) ^ k)) ^ s := by
      have hexp_eq : 2 * k + (s - 1) * k = k + k * s := by
        rw [← add_mul, show 2 + (s - 1) = 1 + s by omega]; ring
      rw [← pow_mul, ← mul_inv, ← pow_add, hexp_eq, pow_add, mul_inv, pow_mul, div_pow,
        div_eq_mul_inv]; ring
    have hratio_le : ((m : ℝ) / ((n : ℝ) ^ k)) ^ s ≤ B_c' ^ s :=
      pow_le_pow_left₀ (by positivity) (hB_c.trans (le_max_right 0 B_c)) s
    calc
      (((n : ℝ) ^ (2 * k))⁻¹ *
          ∑ γ₀ ∈ canonicalSeqs s (2 * p), ∑ φ : Fin s ↪ Fin m,
            (if ¬ seqsDisjoint (relabelSeq φ (splitLeft γ₀)) (relabelSeq φ (splitRight γ₀)) then
              term (relabelSeq φ (splitLeft γ₀), relabelSeq φ (splitRight γ₀)) else 0))
        ≤ ((n : ℝ) ^ (2 * k))⁻¹ *
            ∑ _γ₀ ∈ canonicalSeqs s (2 * p), ((m : ℝ) ^ s * B_τ' ^ s) *
              ((2 * innerFactorConst ξ₁ P₀ p) ^ k * (((n : ℝ) ^ (s - 1)) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hγ₀_bound) (by positivity)
      _ = ((n : ℝ) ^ k)⁻¹ * (2 * innerFactorConst ξ₁ P₀ p) ^ k *
            (((canonicalSeqs s (2 * p)).card : ℝ) *
              (((m : ℝ) / ((n : ℝ) ^ k)) ^ s * B_τ' ^ s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; linear_combination
            (((canonicalSeqs s (2 * p)).card : ℝ) * (2 * innerFactorConst ξ₁ P₀ p) ^ k *
              B_τ' ^ s) * hpow_id
      _ ≤ ((n : ℝ) ^ k)⁻¹ * (2 * innerFactorConst ξ₁ P₀ p) ^ k *
            (((canonicalSeqs s (2 * p)).card : ℝ) * (B_c' * B_τ') ^ s) := by
          rw [mul_pow B_c' B_τ']
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hratio_le (pow_nonneg (le_max_left 0 B_τ) s))
            (Nat.cast_nonneg _)) (by positivity)
  refine hsum_s_le.trans ?_
  have hSout_nn : 0 ≤ S_out := Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (mul_nonneg (le_max_left 0 B_c) (le_max_left 0 B_τ)) s)
  have hSout_le : S_out ≤ (1 + S_out) ^ k :=
    (by linarith : S_out ≤ 1 + S_out).trans (le_self_pow₀ (by linarith) (by omega))
  calc
    ((n : ℝ) ^ k)⁻¹ * (2 * innerFactorConst ξ₁ P₀ p) ^ k * S_out
      ≤ ((n : ℝ) ^ k)⁻¹ * (2 * innerFactorConst ξ₁ P₀ p) ^ k * (1 + S_out) ^ k :=
        mul_le_mul_of_nonneg_left hSout_le (by positivity)
    _ = ((2 * innerFactorConst ξ₁ P₀ p * (1 + S_out)) / (n : ℝ)) ^ k := by
        rw [← inv_pow, ← mul_pow, ← mul_pow, div_eq_mul_inv]; congr 1; ring
    _ = (varianceConst ξ₁ P₀ B_τ B_c p / (n : ℝ)) ^ k := by
        rw [varianceConst_def, innerFactorConst]

/-! ### Variance series summability for $k \ge 2$ and $k / n \to d > 0$ -/

/-- Unified variance series summability across a sequence of probability spaces `(Ω n, P n)`
sharing a centered base marginal `(Ω₀, P₀, ξ₁)` with finite moments of all orders: whenever the
empirical `τ`-moments converge, `m n / n ^ (k n) → c`, and eventually `2 ≤ k n`, the variance
series `∑ n, Var(n^{-k_n} Tr(M_{n,k_n,m_n}^p))` is summable (`1 ≤ p`). -/
theorem summable_variance_normalizedTrace {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k m : ℕ → ℕ} {ξ₁ : Ω₀ → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω n → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) (P n))
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ (P n) P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    Summable (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) (P n)) := by
  let B_q : ℕ → ℝ := fun q ↦
    if hq : 1 ≤ q then (bounded_abs_tau_power_mean hτ hq).choose else 0
  have hBq_nn (q : ℕ) : 0 ≤ B_q q := by
    dsimp [B_q]; split_ifs with hq
    · exact (bounded_abs_tau_power_mean hτ hq).choose_spec.1
    · exact le_rfl
  let B_τ : ℝ := ∑ q ∈ Finset.Icc 1 (2 * p), B_q q
  have hB_τ (M : ℕ) : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * p →
      (M : ℝ)⁻¹ * ∑ j : Fin M, |τ j.val| ^ q ≤ B_τ := fun q hq1 hq2 ↦ by
    have hle : (M : ℝ)⁻¹ * ∑ j : Fin M, |τ j.val| ^ q ≤ B_q q := by
      dsimp [B_q]; split_ifs; exact (bounded_abs_tau_power_mean hτ hq1).choose_spec.2 M
    exact hle.trans (Finset.single_le_sum (fun r _ ↦ hBq_nn r) (Finset.mem_Icc.mpr ⟨hq1, hq2⟩))
  let B_c : ℝ := |c| + 1
  let C_p : ℝ := varianceConst ξ₁ P₀ B_τ B_c p
  have hCp_pos : 0 < C_p := varianceConst_pos ξ₁ P₀ B_τ B_c hp
  have hm_ev : ∀ᶠ n in atTop, (m n : ℝ) / ((n : ℝ) ^ (k n)) ≤ B_c :=
    (hm.eventually (Iio_mem_nhds (by dsimp [B_c]; linarith [le_abs_self c]))).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hk.and (hm_ev.and (eventually_ge_atTop (max 1 (⌈C_p⌉₊ + 1)))))
  rw [← _root_.summable_nat_add_iff N₀]
  have hdom : Summable (fun j : ℕ ↦ C_p ^ 2 * ((((j + N₀ : ℕ) : ℝ) ^ 2)⁻¹)) :=
    ((_root_.summable_nat_add_iff N₀).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
      (C_p ^ 2)
  refine Summable.of_nonneg_of_le (fun j ↦ ProbabilityTheory.variance_nonneg _ _) (fun j ↦ ?_) hdom
  obtain ⟨hk_j, hm_j, hn_j⟩ := hN₀ (j + N₀) (Nat.le_add_left N₀ j)
  have hn1 : 1 ≤ j + N₀ := (le_max_left _ _).trans hn_j
  have hCp_le : C_p ≤ ((j + N₀ : ℕ) : ℝ) :=
    (Nat.le_ceil C_p).trans <|
      by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn_j)
  have hn_pos : (0 : ℝ) < ((j + N₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
  calc
    ProbabilityTheory.variance
        (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ (j + N₀)) τ ω) p) (P (j + N₀))
      ≤ (C_p / ((j + N₀ : ℕ) : ℝ)) ^ (k (j + N₀)) :=
        variance_normalizedTrace_le hp (by omega) hn1 (hIndep _) (hIdent _) hMean hMom
          (hB_τ (m (j + N₀))) hm_j
    _ ≤ (C_p / ((j + N₀ : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_of_le_one (div_nonneg hCp_pos.le hn_pos.le)
          ((div_le_one hn_pos).mpr hCp_le) hk_j
    _ = C_p ^ 2 * ((((j + N₀ : ℕ) : ℝ) ^ 2)⁻¹) := by rw [div_pow, div_eq_mul_inv]

/-- Single-space specialization of `summable_variance_normalizedTrace` when all matrices live on a
common probability space `(Ω, P)`. -/
theorem summable_variance_normalizedTrace_single {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    Summable (fun n : ℕ ↦
      ProbabilityTheory.variance (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) P) :=
  summable_variance_normalizedTrace hp hIndep hIdent hMean hMom hτ hm hk

/-- In the linear-growth tensor regime `k n / n → d` with `0 < d`, one has `2 ≤ k n` for all
sufficiently large `n`. -/
theorem eventually_two_le_of_tendsto_div_pos {k : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    ∀ᶠ n in atTop, 2 ≤ k n := by
  refine ((hkd.eventually (Ioi_mem_nhds (half_lt_self hd))).and
    (eventually_ge_atTop (max 1 ⌈4 / d⌉₊))).mono fun n ⟨hdiv, hn⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
  have h4d : 4 / d ≤ (n : ℝ) :=
    (Nat.le_ceil (4 / d)).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hk_gt : (2 : ℝ) < (k n : ℝ) := by
    have hmul : (d / 2) * (n : ℝ) < (k n : ℝ) := (lt_div_iff₀ hn_pos).mp hdiv
    have hd_ne : d ≠ 0 := hd.ne'
    have htwo : (2 : ℝ) ≤ (d / 2) * (n : ℝ) :=
      (show (2 : ℝ) = (d / 2) * (4 / d) by field_simp; norm_num).trans_le
        (mul_le_mul_of_nonneg_left h4d (half_pos hd).le)
    linarith
  have hlt : 2 < k n := by exact_mod_cast hk_gt
  omega

/-- Variance series summability in the linear-growth regime `k n / n → d > 0`, where `2 ≤ k n`
holds automatically for large `n`. -/
theorem summable_variance_normalizedTrace_of_d_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k m : ℕ → ℕ} {ξ₁ : Ω₀ → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω n → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) (P n))
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ (P n) P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    Summable (fun n : ℕ ↦ ProbabilityTheory.variance
      (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) (P n)) :=
  summable_variance_normalizedTrace hp hIndep hIdent hMean hMom hτ hm
    (eventually_two_le_of_tendsto_div_pos hd hkd)

/-- Single-space specialization of `summable_variance_normalizedTrace_of_d_pos` in the linear-growth
regime `k n / n → d > 0`. -/
theorem summable_variance_normalizedTrace_single_of_d_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    Summable (fun n : ℕ ↦
      ProbabilityTheory.variance (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) P) :=
  summable_variance_normalizedTrace_of_d_pos hp hd hIndep hIdent hMean hMom hτ hm hkd

end Papers.arxiv_2112_05995
end
