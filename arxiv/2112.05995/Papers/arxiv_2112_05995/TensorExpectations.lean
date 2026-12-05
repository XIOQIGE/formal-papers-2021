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
import Mathlib.Probability.Independence.Integration

/-!
# Tensor Trace Power Expansions and Single-Factor Graph Expectations

Trace-power moment expansions, $k$-fold tensor-product expectation factorization, cyclic-shift
equivalence between raw trace and $\Delta$-graph expectations, directed-edge monomial
factorization, exact evaluations and uniform bounds across $\Delta_1$--$\Delta_5$, errata
counterexamples, and asymptotic injective $\tau$-moment factorization under standard Lean axioms.

## Source correspondence & errata

* `LSD-1211.tex`, lines 325--374 (`\label{eq-moment-0.2}`--`\label{eq-sum Delta_5}`) and
  525--530 (`arXiv:2112.05995`); errata documented in `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset
open scoped NNReal ENNReal

/-! ### Single-factor slices, canonical graph expectation, and moment bounds -/

/-- Scaled single-factor random vector family `y_{α, i}(ω) = n^{-1/2} η_{(α, i)}(ω)`. -/
def singleFactorY {Ω : Type*} {n m : ℕ} (η : Fin m × Fin n → Ω → ℂ) (α : Fin m) (i : Fin n)
    (ω : Ω) : ℂ := scaledBaseVec (fun j ↦ η (α, j) ω) i

/-- Function-level unfolding of `singleFactorY`. -/
theorem singleFactorY_def {Ω : Type*} {n m : ℕ} (η : Fin m × Fin n → Ω → ℂ) :
    singleFactorY η = fun α i ω ↦ scaledBaseVec (fun j ↦ η (α, j) ω) i := by rfl

/-- Coordinate evaluation of `singleFactorY`. -/
@[simp] theorem singleFactorY_apply {Ω : Type*} {n m : ℕ} (η : Fin m × Fin n → Ω → ℂ) (α : Fin m)
    (i : Fin n) (ω : Ω) : singleFactorY η α i ω = (((n : ℝ).sqrt : ℂ)⁻¹) * η (α, i) ω := by
  simp [singleFactorY]

/-- First tensor-factor slice `y_α^{(1)}` of a `k`-fold entry array `ξ` when `1 ≤ k`. -/
def firstFactorSlice {Ω : Type*} {n k m : ℕ} (hk : 1 ≤ k) (ξ : Fin m × Fin k × Fin n → Ω → ℂ)
    (α : Fin m) (i : Fin n) (ω : Ω) : ℂ := scaledBaseVec (fun j ↦ ξ (α, ⟨0, hk⟩, j) ω) i

/-- Function-level unfolding of `firstFactorSlice`. -/
theorem firstFactorSlice_def {Ω : Type*} {n k m : ℕ} (hk : 1 ≤ k)
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) :
    firstFactorSlice hk ξ = fun α i ω ↦ scaledBaseVec (fun j ↦ ξ (α, ⟨0, hk⟩, j) ω) i := by rfl

/-- Coordinate evaluation of `firstFactorSlice`. -/
@[simp] theorem firstFactorSlice_apply {Ω : Type*} {n k m : ℕ} (hk : 1 ≤ k)
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (α : Fin m) (i : Fin n) (ω : Ω) :
    firstFactorSlice hk ξ α i ω = (((n : ℝ).sqrt : ℂ)⁻¹) * ξ (α, ⟨0, hk⟩, i) ω := by
  simp [firstFactorSlice]

/-- Canonical relabeling-invariant single-factor graph expectation of `g(w, α)`. -/
def canonicalGraphExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ₁ : Ω → ℂ)
    {p s r : ℕ} (n : ℕ) (α : Fin p → Fin s) (w : Fin p → Fin r) : ℂ :=
  ((n : ℝ)⁻¹ ^ p : ℂ) * ∏ a : Fin s, ∏ b : Fin r,
    ∫ ω, (star (ξ₁ ω)) ^ (downEdgeMult α w a b) * (ξ₁ ω) ^ (upEdgeMult α w a b) ∂P

/-- Unfolded formula for `canonicalGraphExpectation`. -/
theorem canonicalGraphExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ₁ : Ω → ℂ)
    {p s r : ℕ} (n : ℕ) (α : Fin p → Fin s) (w : Fin p → Fin r) :
    canonicalGraphExpectation P ξ₁ n α w = ((n : ℝ)⁻¹ ^ p : ℂ) * ∏ a : Fin s, ∏ b : Fin r,
      ∫ ω, (star (ξ₁ ω)) ^ (downEdgeMult α w a b) * (ξ₁ ω) ^ (upEdgeMult α w a b) ∂P := by rfl

/-- Dimension-free upper bound `(1 + E[‖ξ₁‖^N])^N` controlling raw absolute moment products. -/
def momentBound {Ω : Type*} [MeasurableSpace Ω] (ξ₁ : Ω → ℂ) (P : Measure Ω) (N : ℕ) : ℝ :=
  (1 + rawAbsMoment ξ₁ P N) ^ N

/-- Unfolded formula for `momentBound`. -/
theorem momentBound_def {Ω : Type*} [MeasurableSpace Ω] (ξ₁ : Ω → ℂ) (P : Measure Ω) (N : ℕ) :
    momentBound ξ₁ P N = (1 + rawAbsMoment ξ₁ P N) ^ N := by rfl

/-- The moment bound `(1 + E[‖ξ₁‖^N])^N` is always at least `1`. -/
theorem one_le_momentBound {Ω : Type*} [MeasurableSpace Ω] (ξ₁ : Ω → ℂ) (P : Measure Ω) (N : ℕ) :
    1 ≤ momentBound ξ₁ P N := by
  rw [momentBound_def, rawAbsMoment_def]
  have hnn : 0 ≤ ∫ ω, ‖ξ₁ ω‖ ^ N ∂P :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (ξ₁ ω)) N)
  exact one_le_pow₀ (by linarith)

/-! ### Deterministic matrix trace expansion and Hermitian real-trace identities -/

private lemma matrix_pow_succ_apply_eq_sum_snoc {I R : Type*} [Fintype I] [DecidableEq I]
    [CommSemiring R] (M : Matrix I I R) :
    ∀ (q : ℕ) (a b : I), (M ^ (q + 1)) a b = ∑ v : Fin q → I, ∏ i : Fin (q + 1),
      M (Fin.cons (α := fun _ ↦ I) a v i) (Fin.snoc (α := fun _ ↦ I) v b i)
  | 0, a, b => by rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]; simp [Fin.cons, Fin.snoc]
  | q + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]; simp_rw [matrix_pow_succ_apply_eq_sum_snoc M q a, sum_mul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (M := R) (Fin.snocEquiv fun _ : Fin (q + 1) ↦ I) _ _ fun ⟨c, u⟩ ↦ ?_
    simp only [Fin.snocEquiv_apply]; symm; rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ congr_arg₂ M
        (Fin.cases rfl (fun _ ↦ by simp [Fin.snoc]) i) (Fin.snoc_castSucc _ _ _)
    · exact congr_arg₂ M ((Fin.cons_last _ _).trans (Fin.snoc_last _ _)) (Fin.snoc_last _ _)

private lemma trace_pow_eq_sum_finRotate {I R : Type*} [Fintype I] [DecidableEq I]
    [CommSemiring R] (M : Matrix I I R) {p : ℕ} (hp : 1 ≤ p) :
    (M ^ p).trace = ∑ idx : Fin p → I, ∏ t : Fin p, M (idx t) (idx (finRotate p t)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr hp
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, matrix_pow_succ_apply_eq_sum_snoc]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := R) (Fin.consEquiv fun _ : Fin (q + 1) ↦ I) _ _ fun ⟨a, v⟩ ↦ ?_
  simp only [Fin.consEquiv_apply]
  exact Finset.prod_congr rfl fun t _ ↦
    congr_arg (M (Fin.cons (α := fun _ ↦ I) a v t)) (congr_fun (Fin.snoc_eq_cons_rotate v a) t)

/-- Deterministic expansion of `Tr((tensorSampleMatrix y τ)^p)` for `1 ≤ p`. -/
theorem trace_pow_tensorSampleMatrix {n k m p : ℕ} (hp : 1 ≤ p)
    (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    (tensorSampleMatrix y τ ^ p).trace =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) * ∏ l : Fin k, ∑ j : Fin p → Fin n,
        ∏ t : Fin p, y (α t) l (j t) * star (y (α t) l (j (finRotate p t))) := by
  rw [trace_pow_eq_sum_finRotate _ hp]; simp_rw [tensorSampleMatrix_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hinner (idx : Fin p → Fin k → Fin n) :
      (∏ t : Fin p, (τ (α t).val : ℂ) * ((∏ l : Fin k, y (α t) l (idx t l)) *
        star (∏ l : Fin k, y (α t) l (idx (finRotate p t) l)))) =
        (∏ t : Fin p, (τ (α t).val : ℂ)) * ∏ l : Fin k, ∏ t : Fin p,
          y (α t) l (idx t l) * star (y (α t) l (idx (finRotate p t) l)) := by
    rw [Finset.prod_mul_distrib]; congr 1
    simp_rw [star_prod, ← Finset.prod_mul_distrib]; exact Finset.prod_comm
  simp_rw [hinner, ← Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ ↦ rfl

/-- For every realization `ω` and power `p`, the trace of `(randomTensorMatrix ξ τ ω)^p` is real. -/
theorem ofReal_re_trace_pow_randomTensorMatrix {Ω : Type*} {n k m : ℕ}
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (p : ℕ) (ω : Ω) :
    (((randomTensorMatrix ξ τ ω ^ p).trace).re : ℂ) = (randomTensorMatrix ξ τ ω ^ p).trace :=
  Complex.conj_eq_iff_re.mp (by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose,
      ((isHermitian_randomTensorMatrix ξ τ ω).pow p).eq])

/-! ### Integrability, block-independence expectation factorization, and 1st moment -/

/-- Integrability of any finite product bounded in norm by entries of an i.i.d.-marginal array
with finite moments of all orders. -/
theorem integrable_prod_of_norm_le_entry {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₁ : Ω → ℂ} {ξ : ι → Ω → ℂ}
    (hIdent : ∀ i, IdentDistrib (ξ i) ξ₁ P P) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (S : Finset κ) (idx : κ → ι) {f : κ → Ω → ℂ}
    (hf_meas : ∀ u ∈ S, AEStronglyMeasurable (f u) P)
    (hf_le : ∀ u ∈ S, ∀ ω, ‖f u ω‖ ≤ ‖ξ (idx u) ω‖) : Integrable (fun ω ↦ ∏ u ∈ S, f u ω) P := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.prod_empty]; exact integrable_const 1
  · refine (integrable_finsetSum S fun u _ ↦
      (((hIdent (idx u)).norm).pow).integrable_iff.mpr (hMom S.card)).mono'
      (Finset.aestronglyMeasurable_fun_prod S hf_meas) (Filter.Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨u₀, hu₀, hM⟩ := S.exists_mem_eq_sup' hS (fun u ↦ ‖ξ (idx u) ω‖)
    rw [norm_prod]
    refine (show ∏ u ∈ S, ‖f u ω‖ ≤ ∏ _u ∈ S, S.sup' hS (fun u ↦ ‖ξ (idx u) ω‖) by
      gcongr with u hu
      exact (hf_le u hu ω).trans (Finset.le_sup' (fun v ↦ ‖ξ (idx v) ω‖) hu)).trans ?_
    rw [Finset.prod_const, hM]
    exact Finset.single_le_sum (f := fun u ↦ ‖ξ (idx u) ω‖ ^ S.card) (fun _ _ ↦ by positivity) hu₀

/-- Expectation of a product over pairwise-disjoint finite coordinate blocks of an `iIndepFun`
family factors as the product of expectations. -/
theorem integral_prod_of_disjoint_blocks {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ι → Ω → ℂ} (hIndep : iIndepFun ξ P) (hMeas : ∀ i, AEMeasurable (ξ i) P)
    (S : Finset κ) (B : κ → Finset ι) (hDisj : (S : Set κ).PairwiseDisjoint B)
    (G : (l : κ) → (B l → ℂ) → ℂ) (hG : ∀ l ∈ S, Measurable (G l)) :
    ∫ ω, (∏ l ∈ S, G l (fun j ↦ ξ j.val ω)) ∂P = ∏ l ∈ S, ∫ ω, G l (fun j ↦ ξ j.val ω) ∂P := by
  classical
  induction S using Finset.induction with
  | empty => have := hIndep.isProbabilityMeasure; simp
  | @insert l₀ T hl₀ ih =>
    have hGT : ∀ l ∈ T, Measurable (G l) := fun l hl ↦ hG l (Finset.mem_insert_of_mem hl)
    have hGl₀ : Measurable (G l₀) := hG l₀ (Finset.mem_insert_self l₀ T)
    let U : Finset ι := T.biUnion B
    have hBU : Disjoint (B l₀) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun l hl ↦ hDisj (Finset.mem_insert_self l₀ T) (Finset.mem_insert_of_mem hl)
        (fun h ↦ hl₀ (h ▸ hl))
    let H : (U → ℂ) → ℂ := fun x ↦ ∏ l ∈ T.attach, G l.val (fun j : B l.val ↦
      x ⟨j.val, Finset.mem_biUnion.mpr ⟨l.val, l.prop, j.prop⟩⟩)
    have hH : Measurable H := Finset.measurable_prod T.attach fun l _ ↦
      (hGT l.val l.prop).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hind := (hIndep.indepFun_finset₀ (B l₀) U hBU hMeas).comp hGl₀ hH
    have hprodT (ω : Ω) : H (fun j ↦ ξ j.val ω) = ∏ l ∈ T, G l (fun j ↦ ξ j.val ω) :=
      Finset.prod_attach T fun l ↦ G l (fun j ↦ ξ j.val ω)
    simp_rw [Finset.prod_insert hl₀, ← hprodT]
    have hmul : ∫ ω, G l₀ (fun j ↦ ξ j.val ω) * H (fun j ↦ ξ j.val ω) ∂P =
        (∫ ω, G l₀ (fun j ↦ ξ j.val ω) ∂P) * ∫ ω, H (fun j ↦ ξ j.val ω) ∂P := by
      simpa only [Function.comp_apply] using hind.integral_fun_mul_eq_mul_integral
        (hGl₀.aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hMeas j.val))
        (hH.aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hMeas j.val))
    rw [hmul]
    simp_rw [hprodT]; exact congr_arg _ (ih (hDisj.subset (Finset.subset_insert l₀ T)) hGT)

/-- Two i.i.d. complex arrays sharing base marginal `(P₀, ξ₁)` have identical expectations along
any pair of finite coordinate embeddings. -/
theorem integral_comp_embedding_eq {Ω₀ Ω₁ Ω₂ ι₁ ι₂ κ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite κ]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {ξ₁ : Ω₀ → ℂ}
    {ξ : ι₁ → Ω₁ → ℂ} {η : ι₂ → Ω₂ → ℂ}
    (hIndep₁ : iIndepFun ξ P₁) (hIdent₁ : ∀ i, IdentDistrib (ξ i) ξ₁ P₁ P₀)
    (hIndep₂ : iIndepFun η P₂) (hIdent₂ : ∀ j, IdentDistrib (η j) ξ₁ P₂ P₀)
    (e₁ : κ ↪ ι₁) (e₂ : κ ↪ ι₂) {G : (κ → ℂ) → ℂ} (hG : Measurable G) :
    ∫ ω, G (fun a ↦ ξ (e₁ a) ω) ∂P₁ = ∫ ω, G (fun a ↦ η (e₂ a) ω) ∂P₂ := by
  cases nonempty_fintype κ
  have hm1 : ∀ a, AEMeasurable (ξ (e₁ a)) P₁ := fun a ↦ (hIdent₁ (e₁ a)).aemeasurable_fst
  have hm2 : ∀ a, AEMeasurable (η (e₂ a)) P₂ := fun a ↦ (hIdent₂ (e₂ a)).aemeasurable_fst
  refine (IdentDistrib.comp ⟨AEMeasurable.of_eval hm1, AEMeasurable.of_eval hm2, ?_⟩ hG).integral_eq
  rw [(hIndep₁.precomp e₁.injective).map_fun_eq_pi_map hm1,
    (hIndep₂.precomp e₂.injective).map_fun_eq_pi_map hm2]
  congr 1; ext a; rw [(hIdent₁ (e₁ a)).map_eq, (hIdent₂ (e₂ a)).map_eq]

private lemma scaled_pair_mul_star (n : ℕ) (z w : ℂ) :
    (((n : ℝ).sqrt : ℂ)⁻¹ * z) * star (((n : ℝ).sqrt : ℂ)⁻¹ * w) =
      ((n : ℝ)⁻¹ : ℂ) * (z * star w) := by
  have hsq : (((n : ℝ).sqrt : ℂ)⁻¹) * (((n : ℝ).sqrt : ℂ)⁻¹) = ((n : ℝ)⁻¹ : ℂ) := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [show (((n : ℝ).sqrt : ℂ)⁻¹ * z) * (((n : ℝ).sqrt : ℂ)⁻¹ * (starRingEnd ℂ) w) =
    ((((n : ℝ).sqrt : ℂ)⁻¹) * (((n : ℝ).sqrt : ℂ)⁻¹)) * (z * (starRingEnd ℂ) w) by ring, hsq]

private lemma integrable_scaled_prod_pair {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₁ : Ω → ℂ} {ξ : ι → Ω → ℂ}
    (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P) (n : ℕ) (u₁ u₂ : κ → ι) :
    Integrable (fun ω ↦ ∏ u : κ, (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₁ u) ω) *
      star (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₂ u) ω)) P := by
  have hrew (ω : Ω) : (∏ u : κ, (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₁ u) ω) *
      star (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (u₂ u) ω)) = (((n : ℝ)⁻¹ : ℂ) ^ Fintype.card κ) *
        ∏ v : κ ⊕ κ, Sum.elim (fun u ↦ ξ (u₁ u) ω) (fun u ↦ star (ξ (u₂ u) ω)) v := by
    simp only [scaled_pair_mul_star, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib]
  simp_rw [hrew]; refine Integrable.const_mul (integrable_prod_of_norm_le_entry hIdent hMom
    Finset.univ (Sum.elim u₁ u₂) ?_ fun v _ _ ↦ by cases v <;> simp) _
  rintro (u | u) _; exacts [(hIdent (u₁ u)).aestronglyMeasurable_fst,
    (hIdent (u₂ u)).aestronglyMeasurable_fst.star]

/-- Integrability of `(randomTensorMatrix ξ τ ω ^ p).trace` for any power `p : ℕ`. -/
theorem integrable_trace_pow_randomTensorMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₁ : Ω → ℂ} {n k m : ℕ}
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P) (τ : ℕ → ℝ) (p : ℕ) :
    Integrable (fun ω ↦ (randomTensorMatrix ξ τ ω ^ p).trace) P := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero]; exact integrable_const _
  · have hexp (ω : Ω) : (randomTensorMatrix ξ τ ω ^ p).trace =
        ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
          ∑ j : Fin k → Fin p → Fin n, ∏ lt : Fin k × Fin p,
            (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (α lt.2, lt.1, j lt.1 lt.2) ω) *
              star (((n : ℝ).sqrt : ℂ)⁻¹ * ξ (α lt.2, lt.1, j lt.1 (finRotate p lt.2)) ω) := by
      rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.prod_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Fintype.prod_prod_type']; simp
    simp_rw [hexp]; refine integrable_finsetSum _ fun α _ ↦ Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun j _ ↦ integrable_scaled_prod_pair hIdent hMom n
      (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, j lt.1 lt.2))
      (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, j lt.1 (finRotate p lt.2)))

/-- Integrability of `normalizedTrace (randomTensorMatrix ξ τ ω) p`. -/
theorem integrable_normalizedTrace_randomTensorMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₁ : Ω → ℂ} {n k m : ℕ}
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P) (τ : ℕ → ℝ) (p : ℕ) :
    Integrable (fun ω ↦ normalizedTrace (randomTensorMatrix ξ τ ω) p) P := by
  simp_rw [normalizedTrace_def]
  exact (Complex.reCLM.integrable_comp
    (integrable_trace_pow_randomTensorMatrix hIdent hMom τ p)).const_mul _

/-! ### Cyclic-shift equivalence between trace and graph expectations -/

/-- Reindexing `j = w ∘ (finRotate p).symm` converts `traceFactorExpectation` into
`graphFactorExpectation`. -/
theorem traceFactorExpectation_comp_finRotate_symm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ) (w : Fin p → Fin n) (α : Fin p → Fin m) :
    traceFactorExpectation P y₁ (w ∘ (finRotate p).symm) α = graphFactorExpectation P y₁ w α := by
  rw [traceFactorExpectation_def, graphFactorExpectation_def]; congr 1; ext ω
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp (finRotate p)
    (fun t ↦ y₁ (α t) (w ((finRotate p).symm t)) ω)]
  simp only [Equiv.symm_apply_apply]; rw [mul_comm, ← Finset.prod_mul_distrib]

/-- Unshifted `traceFactorExpectation P y₁ j α` equals `graphFactorExpectation` on
`j ∘ finRotate p`. -/
theorem traceFactorExpectation_eq_graphFactorExpectation_comp_finRotate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (j : Fin p → Fin n) (α : Fin p → Fin m) :
    traceFactorExpectation P y₁ j α = graphFactorExpectation P y₁ (j ∘ finRotate p) α := by
  rw [← traceFactorExpectation_comp_finRotate_symm]; congr 1; funext t
  dsimp [Function.comp]; exact congr_arg j ((finRotate p).apply_symm_apply t).symm

/-- Summing `traceFactorExpectation` over all `j` agrees with summing `graphFactorExpectation`. -/
theorem sum_traceFactorExpectation_eq_sum_graphFactorExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ) (α : Fin p → Fin m) :
    (∑ j : Fin p → Fin n, traceFactorExpectation P y₁ j α) =
      ∑ w : Fin p → Fin n, graphFactorExpectation P y₁ w α :=
  (Fintype.sum_equiv (Equiv.arrowCongr (finRotate p) (.refl (Fin n))) _ _ fun w ↦ by
    rw [← traceFactorExpectation_comp_finRotate_symm P y₁ w α]; rfl).symm

/-- Summing `traceFactorExpectation` over `sSequences r p n` agrees with summing
`graphFactorExpectation`. -/
theorem sum_sSequences_traceFactorExpectation_eq_sum_graphFactorExpectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (α : Fin p → Fin m) (r : ℕ) :
    (∑ j ∈ sSequences r p n, traceFactorExpectation P y₁ j α) =
      ∑ w ∈ sSequences r p n, graphFactorExpectation P y₁ w α := by
  have himg (e : Fin p ≃ Fin p) (f : Fin p → Fin n) : univ.image (f ∘ e) = univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by rwa [e.apply_symm_apply]⟩⟩
  refine Finset.sum_bij (fun j _ ↦ j ∘ finRotate p)
    (fun j hj ↦ by rw [mem_sSequences_iff] at hj ⊢; rw [himg, hj])
    (fun j₁ _ j₂ _ h ↦ funext fun t ↦ by
      have ht := congr_fun h ((finRotate p).symm t)
      dsimp only [Function.comp_apply] at ht
      rwa [(finRotate p).apply_symm_apply] at ht)
    (fun w hw ↦ ⟨w ∘ (finRotate p).symm, by rw [mem_sSequences_iff] at hw ⊢; rw [himg, hw],
      funext fun t ↦ congr_arg w ((finRotate p).symm_apply_apply t)⟩)
    fun j _ ↦ traceFactorExpectation_eq_graphFactorExpectation_comp_finRotate P y₁ j α

/-! ### First-moment `k`-fold tensor factorization -/

/-- Exact `k`-fold factorization of `∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace ∂P` (`1 ≤ p`). -/
theorem integral_trace_pow_randomTensorMatrix {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P) (τ : ℕ → ℝ) :
    ∫ ω, (randomTensorMatrix ξ τ ω ^ p).trace ∂P =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
        (∑ w : Fin p → Fin n, graphFactorExpectation P' (singleFactorY η) w α) ^ k := by
  have hexp : ∀ ω, (randomTensorMatrix ξ τ ω ^ p).trace =
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
        ∏ l : Fin k, ∑ j : Fin p → Fin n, ∏ t : Fin p,
          scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (j t) *
            star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (j (finRotate p t))) := fun ω ↦ by
    rw [randomTensorMatrix_def, trace_pow_tensorSampleMatrix hp]
  simp_rw [hexp]; rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul]; congr 1
    let B : Fin k → Finset (Fin m × Fin k × Fin n) := fun l ↦
      Finset.univ.image fun ai : Fin m × Fin n ↦ (ai.1, l, ai.2)
    have hDisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := by
      intro l₁ _ l₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
      exact hne (by simpa using congr_arg (fun z ↦ z.2.1) (h1.trans h2.symm))
    let G₀ : (Fin m × Fin n → ℂ) → ℂ := fun z ↦ ∑ j : Fin p → Fin n, ∏ t : Fin p,
      (((n : ℝ).sqrt : ℂ)⁻¹ * z (α t, j t)) *
        star (((n : ℝ).sqrt : ℂ)⁻¹ * z (α t, j (finRotate p t)))
    have hG₀ : Measurable G₀ := Finset.measurable_sum Finset.univ fun _ _ ↦
      Finset.measurable_prod Finset.univ fun _ _ ↦ by fun_prop
    let G : (l : Fin k) → (B l → ℂ) → ℂ := fun l x ↦
      G₀ (fun ai ↦ x ⟨(ai.1, l, ai.2), Finset.mem_image_of_mem _ (mem_univ ai)⟩)
    have hprod_eq : ∀ ω, (∏ l : Fin k, ∑ j : Fin p → Fin n, ∏ t : Fin p,
        scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (j t) *
          star (scaledBaseVec (fun i ↦ ξ (α t, l, i) ω) (j (finRotate p t)))) =
        ∏ l ∈ Finset.univ, G l (fun u ↦ ξ u.val ω) := fun _ ↦
      Finset.prod_congr rfl fun _ _ ↦ by simp [G, G₀]
    have hG : ∀ l ∈ (Finset.univ : Finset (Fin k)), Measurable (G l) := fun l _ ↦
      Measurable.comp (g := G₀) (f := fun (x : B l → ℂ) (ai : Fin m × Fin n) ↦
        x ⟨(ai.1, l, ai.2), Finset.mem_image_of_mem _ (mem_univ ai)⟩) hG₀
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    simp_rw [hprod_eq]
    rw [integral_prod_of_disjoint_blocks hIndep (fun idx ↦ (hIdent idx).aemeasurable_fst)
      Finset.univ B hDisj G hG]
    have hslice : ∀ l : Fin k, ∫ ω, G l (fun u ↦ ξ u.val ω) ∂P =
        ∑ w : Fin p → Fin n, graphFactorExpectation P' (singleFactorY η) w α := fun l ↦ by
      let e_l : Fin m × Fin n ↪ Fin m × Fin k × Fin n :=
        ⟨fun ai ↦ (ai.1, l, ai.2), fun _ _ h ↦ by
          simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
      rw [show (fun ω ↦ G l (fun u ↦ ξ u.val ω)) = fun ω ↦ G₀ (fun a ↦ ξ (e_l a) ω) from rfl,
        integral_comp_embedding_eq hIndep hIdent hIndep' hIdent' e_l (.refl _) hG₀]
      simp only [G₀, Function.Embedding.refl_apply]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : IsEmpty (Fin p → Fin 0) := ⟨fun j ↦ Fin.elim0 (j ⟨0, hp⟩)⟩; simp
      · let idx₀ : Fin m × Fin n := (α ⟨0, hp⟩, ⟨0, hn⟩)
        have hId₀ : ∀ idx, IdentDistrib (η idx) (η idx₀) P' P' :=
          fun idx ↦ (hIdent' idx).trans (hIdent' idx₀).symm
        have hMom₀ : ∀ q : ℕ, Integrable (fun ω ↦ ‖η idx₀ ω‖ ^ q) P' :=
          fun q ↦ (((hIdent' idx₀).norm).pow).integrable_iff.mpr (hMom q)
        rw [integral_finsetSum _ fun j _ ↦ integrable_scaled_prod_pair hId₀ hMom₀ n
          (fun t ↦ (α t, j t)) (fun t ↦ (α t, j (finRotate p t)))]
        simp_rw [← singleFactorY_apply, ← traceFactorExpectation_def]
        exact sum_traceFactorExpectation_eq_sum_graphFactorExpectation P' (singleFactorY η) α
    simp [hslice]
  · intro α _; refine Integrable.const_mul ?_ _
    simp_rw [Fintype.prod_sum, ← Fintype.prod_prod_type', scaledBaseVec_apply]
    exact integrable_finsetSum _ fun j _ ↦ integrable_scaled_prod_pair hIdent hMom n
      (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, j lt.1 lt.2))
      (fun lt : Fin k × Fin p ↦ (α lt.2, lt.1, j lt.1 (finRotate p lt.2)))

/-- Exact `k`-fold factorization of `∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P`
for `1 ≤ p`. -/
theorem integral_normalizedTrace_randomTensorMatrix {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ₁ : Ω → ℂ} {n k m p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} {η : Fin m × Fin n → Ω' → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hIndep' : iIndepFun η P') (hIdent' : ∀ idx, IdentDistrib (η idx) ξ₁ P' P) (τ : ℕ → ℝ) :
    ∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P =
      ((n : ℝ) ^ k)⁻¹ * (∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
        (∑ w : Fin p → Fin n, graphFactorExpectation P' (singleFactorY η) w α) ^ k).re := by
  simp_rw [normalizedTrace_def]; rw [integral_const_mul]; congr 1
  change ∫ ω, Complex.reCLM ((randomTensorMatrix ξ τ ω ^ p).trace) ∂P = _
  rw [Complex.reCLM.integral_comp_comm (integrable_trace_pow_randomTensorMatrix hIdent hMom τ p),
    integral_trace_pow_randomTensorMatrix hp hIndep hIdent hMom hIndep' hIdent' τ]; rfl

/-- Specialization of `integral_normalizedTrace_randomTensorMatrix` to `firstFactorSlice hk ξ`. -/
theorem integral_normalizedTrace_randomTensorMatrix_firstFactorSlice {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ : Ω → ℂ} {n k m p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {ξ : Fin m × Fin k × Fin n → Ω → ℂ}
    (hIndep : iIndepFun ξ P) (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P) (τ : ℕ → ℝ) :
    ∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P =
      ((n : ℝ) ^ k)⁻¹ * (∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t).val : ℂ)) *
        (∑ w : Fin p → Fin n, graphFactorExpectation P (firstFactorSlice hk ξ) w α) ^ k).re := by
  let e₀ : Fin m × Fin n ↪ Fin m × Fin k × Fin n := ⟨fun ai ↦ (ai.1, ⟨0, hk⟩, ai.2),
    fun _ _ h ↦ by simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
  exact integral_normalizedTrace_randomTensorMatrix hp hIndep hIdent hMom
    (hIndep.precomp e₀.injective) (fun ai ↦ hIdent (e₀ ai)) τ

/-! ### Directed-edge monomial factorization and relabeling invariance -/

private lemma prod_fiberwise_pair {p s r : ℕ} (c : Fin p → Fin s) (d : Fin p → Fin r)
    (f : Fin s → Fin r → ℂ) : (∏ u : Fin p, f (c u) (d u)) = ∏ ab : Fin s × Fin r,
      (f ab.1 ab.2) ^ (Finset.univ.filter fun u : Fin p ↦ c u = ab.1 ∧ d u = ab.2).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : Fin p ↦ (c u, d u)) (fun _ _ ↦ mem_univ _)]
  refine Finset.prod_congr rfl fun ab _ ↦ ?_
  have hc : ∀ u ∈ Finset.univ.filter (fun u : Fin p ↦ (c u, d u) = ab),
      f (c u) (d u) = f ab.1 ab.2 :=
    fun u hu ↦ by rcases Prod.mk.inj ((Finset.mem_filter.mp hu).2) with ⟨h1, h2⟩; rw [h1, h2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const]; congr 1

/-- Relabeling invariance and directed-edge monomial factorization of `graphFactorExpectation`. -/
theorem graphFactorExpectation_relabelSeq_eq_canonicalGraphExpectation
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    {ξ₁ : Ω₀ → ℂ} {n m p s r : ℕ} {η : Fin m × Fin n → Ω → ℂ}
    (hIndep : iIndepFun η P) (hIdent : ∀ idx, IdentDistrib (η idx) ξ₁ P P₀)
    (α : Fin p → Fin s) (w : Fin p → Fin r) (φ : Fin s ↪ Fin m) (ψ : Fin r ↪ Fin n) :
    graphFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) =
      canonicalGraphExpectation P₀ ξ₁ n α w := by
  rw [graphFactorExpectation_def, canonicalGraphExpectation_def]
  have hpoint : ∀ ω : Ω, (∏ u : Fin p,
      star (singleFactorY η (relabelSeq φ α u) (relabelSeq ψ w u) ω) *
        singleFactorY η (relabelSeq φ α (finRotate p u)) (relabelSeq ψ w u) ω) =
      ((n : ℝ)⁻¹ ^ p : ℂ) * ∏ ab : Fin s × Fin r,
        (star (η (φ ab.1, ψ ab.2) ω)) ^ (downEdgeMult α w ab.1 ab.2) *
          (η (φ ab.1, ψ ab.2) ω) ^ (upEdgeMult α w ab.1 ab.2) := fun ω ↦ by
    have hstep : ∀ u : Fin p,
        star (singleFactorY η (relabelSeq φ α u) (relabelSeq ψ w u) ω) *
          singleFactorY η (relabelSeq φ α (finRotate p u)) (relabelSeq ψ w u) ω =
          ((n : ℝ)⁻¹ : ℂ) *
            (star (η (φ (α u), ψ (w u)) ω) * η (φ (α (finRotate p u)), ψ (w u)) ω) := fun u ↦ by
      rw [mul_comm, relabelSeq_apply, relabelSeq_apply, relabelSeq_apply, singleFactorY_apply,
        singleFactorY_apply, scaled_pair_mul_star]; ring
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (((n : ℝ)⁻¹ : ℂ) ^ p) = ((n : ℝ)⁻¹ ^ p : ℂ) by norm_cast]; congr 1
    rw [Finset.prod_mul_distrib, prod_fiberwise_pair α w (fun a b ↦ star (η (φ a, ψ b) ω)),
      prod_fiberwise_pair (fun u ↦ α (finRotate p u)) w (fun a b ↦ η (φ a, ψ b) ω),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ab _ ↦ ?_
    rw [← downEdgeMult_def, show (Finset.univ.filter fun u : Fin p ↦
      α (finRotate p u) = ab.1 ∧ w u = ab.2).card = upEdgeMult α w ab.1 ab.2 by
        rw [upEdgeMult_def]; congr 1; ext u; simp [and_comm]]
  simp_rw [hpoint]; rw [integral_const_mul]; congr 1
  let e : Fin s × Fin r ↪ Fin m × Fin n := ⟨fun ab ↦ (φ ab.1, ψ ab.2),
    fun _ _ h ↦ Prod.ext (φ.injective (Prod.mk.inj h).1) (ψ.injective (Prod.mk.inj h).2)⟩
  let g : Fin s × Fin r → ℂ → ℂ := fun ab z ↦
    (star z) ^ (downEdgeMult α w ab.1 ab.2) * z ^ (upEdgeMult α w ab.1 ab.2)
  have hg : ∀ ab, Measurable (g ab) := fun ab ↦ by dsimp [g]; fun_prop
  have hDisj : (↑(Finset.univ : Finset (Fin s × Fin r)) : Set (Fin s × Fin r)).PairwiseDisjoint
      (fun ab ↦ ({ab} : Finset (Fin s × Fin r))) := fun _ _ _ _ hne ↦
    Finset.disjoint_singleton.mpr hne
  have hblock := integral_prod_of_disjoint_blocks (hIndep.precomp e.injective)
    (fun ab ↦ (hIdent (e ab)).aemeasurable_fst) Finset.univ (fun ab ↦ {ab}) hDisj
    (fun ab x ↦ g ab (x ⟨ab, Finset.mem_singleton_self ab⟩))
    (fun ab _ ↦ (hg ab).comp (measurable_pi_apply _))
  simp only [g, e] at hblock; rw [← Fintype.prod_prod_type']
  exact hblock.trans (Finset.prod_congr rfl fun ab _ ↦
    ((hIdent (φ ab.1, ψ ab.2)).comp (hg ab)).integral_eq)

/-! ### Edge-multiplicity identities and $\Delta_1$--$\Delta_5$ expectation bounds -/

private lemma sum_pair_filter_card {p s r : ℕ} (c : Fin p → Fin s) (d : Fin p → Fin r) :
    (∑ a : Fin s, ∑ b : Fin r,
      (Finset.univ.filter fun u : Fin p ↦ c u = a ∧ d u = b).card) = p := by
  rw [← Fintype.sum_prod_type']
  have h : ∀ ab : Fin s × Fin r,
      (Finset.univ.filter fun u : Fin p ↦ c u = ab.1 ∧ d u = ab.2).card =
      (Finset.univ.filter fun u : Fin p ↦ (c u, d u) = ab).card := fun _ ↦ by congr 1
  simp_rw [h]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun u : Fin p ↦ (c u, d u)) (fun _ _ ↦ mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- The directed down-edge multiplicities of `g(w, α)` sum over all vertex pairs to `p`. -/
theorem sum_downEdgeMult_all {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    (∑ a : Fin s, ∑ b : Fin r, downEdgeMult α w a b) = p := by
  simp_rw [downEdgeMult_def]; exact sum_pair_filter_card α w

/-- The directed up-edge multiplicities of `g(w, α)` sum over all vertex pairs to `p`. -/
theorem sum_upEdgeMult_all {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    (∑ a : Fin s, ∑ b : Fin r, upEdgeMult α w a b) = p := by
  have h : ∀ a b, upEdgeMult α w a b =
      (Finset.univ.filter fun u : Fin p ↦ α (finRotate p u) = a ∧ w u = b).card := fun a b ↦ by
    rw [upEdgeMult_def]; congr 1; ext u; simp [and_comm]
  simp_rw [h]; exact sum_pair_filter_card (fun u ↦ α (finRotate p u)) w

private lemma integral_star_pow_mul_pow_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (ξ₁ : Ω₀ → ℂ) (q : ℕ) :
    (∫ ω, (star (ξ₁ ω)) ^ q * (ξ₁ ω) ^ q ∂P₀) = (rawAbsMoment ξ₁ P₀ (2 * q) : ℂ) := by
  have hpt : ∀ z : ℂ, (star z) ^ q * z ^ q = Complex.ofRealLI (‖z‖ ^ (2 * q)) := fun z ↦ by
    rw [← mul_pow, mul_comm (star z) z,
      show z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) by simpa [Complex.normSq_eq_norm_sq] using z.mul_conj]
    change (((‖z‖ ^ 2 : ℝ) : ℂ) ^ q) = ((‖z‖ ^ (2 * q) : ℝ) : ℂ); norm_cast; rw [← pow_mul]
  simp_rw [hpt]; rw [Complex.ofRealLI.integral_comp_comm, ← rawAbsMoment_def]; rfl

private lemma integral_paired_le_one_eq_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    {d u : ℕ} (hdu : d = u ∧ d ≤ 1) : (∫ ω, (star (ξ₁ ω)) ^ d * (ξ₁ ω) ^ u ∂P₀) = 1 := by
  rcases hdu with ⟨rfl, hd⟩; interval_cases d
  · simp
  · rw [integral_star_pow_mul_pow_eq, mul_one, hVar, Complex.ofReal_one]

private lemma norm_integral_star_pow_mul_pow_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (ξ₁ : Ω₀ → ℂ) (d u : ℕ) :
    ‖∫ ω, (star (ξ₁ ω)) ^ d * (ξ₁ ω) ^ u ∂P₀‖ ≤ ∫ ω, ‖ξ₁ ω‖ ^ (d + u) ∂P₀ :=
  (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <|
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [norm_mul, norm_pow, norm_star, norm_pow, ← pow_add]

/-- When every directed down edge pairs with a single up edge (`d = u ≤ 1`),
`canonicalGraphExpectation P₀ ξ₁ n α w` equals `n⁻ᵖ`. -/
theorem canonicalGraphExpectation_of_paired_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    {p s r : ℕ} (n : ℕ) {α : Fin p → Fin s} {w : Fin p → Fin r}
    (hpair : ∀ a b, downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1) :
    canonicalGraphExpectation P₀ ξ₁ n α w = ((n : ℝ)⁻¹ ^ p : ℂ) := by
  rw [canonicalGraphExpectation_def]
  simp_rw [fun a b ↦ integral_paired_le_one_eq_one hVar (hpair a b)]; simp

/-- For every `g(w, α) ∈ Δ₁`, `canonicalGraphExpectation P₀ ξ₁ n α w = n⁻ᵖ`. -/
theorem canonicalGraphExpectation_of_inDelta1 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    {p s r : ℕ} (n : ℕ) {α : Fin p → Fin s} {w : Fin p → Fin r} (h : InDelta1 α w) :
    canonicalGraphExpectation P₀ ξ₁ n α w = ((n : ℝ)⁻¹ ^ p : ℂ) :=
  canonicalGraphExpectation_of_paired_le_one hVar n (inDelta1_iff.mp h).1

/-- For every `g(w, α) ∈ Δ₂`, centering `∫ ξ₁ ∂P₀ = 0` forces `canonicalGraphExpectation = 0`. -/
theorem canonicalGraphExpectation_of_inDelta2 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {ξ₁ : Ω₀ → ℂ} (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) {p s r : ℕ} (n : ℕ)
    {α : Fin p → Fin s} {w : Fin p → Fin r} (h : InDelta2 α w) :
    canonicalGraphExpectation P₀ ξ₁ n α w = 0 := by
  obtain ⟨a₀, b₀, hab⟩ := inDelta2_iff.mp h
  rw [canonicalGraphExpectation_def, mul_eq_zero]; right
  refine Finset.prod_eq_zero (mem_univ a₀) (Finset.prod_eq_zero (mem_univ b₀) ?_)
  rcases (by omega : (downEdgeMult α w a₀ b₀ = 1 ∧ upEdgeMult α w a₀ b₀ = 0) ∨
      (downEdgeMult α w a₀ b₀ = 0 ∧ upEdgeMult α w a₀ b₀ = 1)) with ⟨hd, hu⟩ | ⟨hd, hu⟩
  · rw [hd, hu]; simp only [pow_one, pow_zero, mul_one]
    change ∫ ω, (starRingEnd ℂ) (ξ₁ ω) ∂P₀ = 0; rw [integral_conj, hMean, map_zero]
  · rw [hd, hu]; simpa using hMean

/-- For every `g(w, α) ∈ Δ₃`, `‖canonicalGraphExpectation P₀ ξ₁ n α w‖ ≤ n⁻ᵖ`. -/
theorem norm_canonicalGraphExpectation_le_of_inDelta3 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    {p s r : ℕ} (n : ℕ) {α : Fin p → Fin s} {w : Fin p → Fin r} (h : InDelta3 α w) :
    ‖canonicalGraphExpectation P₀ ξ₁ n α w‖ ≤ (n : ℝ)⁻¹ ^ p := by
  obtain ⟨hmult, -⟩ := inDelta3_iff.mp h
  rw [canonicalGraphExpectation_def, ← Fintype.prod_prod_type', norm_mul, norm_prod,
    ← Complex.ofReal_pow, Complex.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc
    (∏ ab : Fin s × Fin r, ‖∫ ω, (star (ξ₁ ω)) ^ (downEdgeMult α w ab.1 ab.2) *
        (ξ₁ ω) ^ (upEdgeMult α w ab.1 ab.2) ∂P₀‖) ≤ ∏ _ab : Fin s × Fin r, (1 : ℝ) := by
      gcongr with ab
      rcases hmult ab.1 ab.2 with h0 | h2
      · rw [(by omega : downEdgeMult α w ab.1 ab.2 = 0),
          (by omega : upEdgeMult α w ab.1 ab.2 = 0)]; simp
      · exact (norm_integral_star_pow_mul_pow_le P₀ ξ₁ _ _).trans_eq
          (by rw [h2, ← rawAbsMoment_def, hVar])
    _ = 1 := by simp

/-- For every `g(w, α) ∈ Δ₄`, `canonicalGraphExpectation P₀ ξ₁ n α w = n⁻ᵖ E[‖ξ₁‖⁴]`. -/
theorem canonicalGraphExpectation_of_inDelta4 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    {p s r : ℕ} (n : ℕ) {α : Fin p → Fin s} {w : Fin p → Fin r} (h : InDelta4 α w) :
    canonicalGraphExpectation P₀ ξ₁ n α w = ((n : ℝ)⁻¹ ^ p * rawAbsMoment ξ₁ P₀ 4 : ℂ) := by
  obtain ⟨⟨ab₀, hab₀, huniq⟩, hcases, -⟩ := inDelta4_iff.mp h
  rw [canonicalGraphExpectation_def, ← Fintype.prod_prod_type']; congr 1
  rw [Finset.prod_eq_single ab₀]
  · rw [hab₀.1, hab₀.2]; exact integral_star_pow_mul_pow_eq P₀ ξ₁ 2
  · intro ab _ hne
    exact (hcases ab.1 ab.2).elim (fun h22 ↦ False.elim (hne (huniq ab h22)))
      (integral_paired_le_one_eq_one hVar)
  · intro habs; exact False.elim (habs (mem_univ ab₀))

/-- Uniform dimension-`n⁻ᵖ` upper bound on `‖canonicalGraphExpectation P₀ ξ₁ n α w‖` for arbitrary
`(α, w)` (including `Δ₅`), controlled by `momentBound ξ₁ P₀ (2 * p)`. -/
theorem norm_canonicalGraphExpectation_le_momentBound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ}
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    {p s r : ℕ} (n : ℕ) (α : Fin p → Fin s) (w : Fin p → Fin r) :
    ‖canonicalGraphExpectation P₀ ξ₁ n α w‖ ≤ (n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p) := by
  rw [canonicalGraphExpectation_def, ← Fintype.prod_prod_type', norm_mul, norm_prod,
    ← Complex.ofReal_pow, Complex.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let F : Fin s × Fin r → ℝ := fun ab ↦
    ‖∫ ω, (star (ξ₁ ω)) ^ (downEdgeMult α w ab.1 ab.2) * (ξ₁ ω) ^ (upEdgeMult α w ab.1 ab.2) ∂P₀‖
  let S_act : Finset (Fin s × Fin r) := Finset.univ.filter fun ab ↦ 1 ≤ edgeMult α w ab.1 ab.2
  have hsub : (∏ ab : Fin s × Fin r, F ab) = ∏ ab ∈ S_act, F ab := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun ab _ hnot ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff,
      edgeMult_apply] at hnot
    dsimp [F]; rw [(by omega : downEdgeMult α w ab.1 ab.2 = 0),
      (by omega : upEdgeMult α w ab.1 ab.2 = 0)]; simp
  change (∏ ab : Fin s × Fin r, F ab) ≤ _; rw [hsub]
  have hsum_all : (∑ ab : Fin s × Fin r, edgeMult α w ab.1 ab.2) = 2 * p := by
    rw [Fintype.sum_prod_type']; simp_rw [edgeMult_apply, Finset.sum_add_distrib]
    rw [sum_downEdgeMult_all, sum_upEdgeMult_all, two_mul]
  have hcard : S_act.card ≤ 2 * p := (by simp : S_act.card = ∑ _ab ∈ S_act, 1).trans_le <|
    (Finset.sum_le_sum fun _ hab ↦ (Finset.mem_filter.mp hab).2).trans <|
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hsum_all
  have hbase_ge : 1 ≤ 1 + rawAbsMoment ξ₁ P₀ (2 * p) := by
    rw [rawAbsMoment_def]
    have : 0 ≤ ∫ ω, ‖ξ₁ ω‖ ^ (2 * p) ∂P₀ := integral_nonneg fun _ ↦ by positivity
    linarith
  calc
    (∏ ab ∈ S_act, F ab) ≤ ∏ _ab ∈ S_act, (1 + rawAbsMoment ξ₁ P₀ (2 * p)) := by
      gcongr with ab
      let q := downEdgeMult α w ab.1 ab.2 + upEdgeMult α w ab.1 ab.2
      have hq : q ≤ 2 * p := by
        dsimp only [q]; rw [← edgeMult_apply, ← hsum_all]
        exact Finset.single_le_sum (f := fun ab : Fin s × Fin r ↦ edgeMult α w ab.1 ab.2)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ ab)
      have hint_rhs : Integrable (fun ω ↦ 1 + ‖ξ₁ ω‖ ^ (2 * p)) P₀ :=
        (integrable_const (1 : ℝ)).add (hMom (2 * p))
      refine (norm_integral_star_pow_mul_pow_le P₀ ξ₁ _ _).trans
        ((integral_mono (hMom q) hint_rhs fun ω ↦ ?_).trans_eq ?_)
      · dsimp only
        rcases le_or_gt ‖ξ₁ ω‖ 1 with hle | hgt
        · have h1 : ‖ξ₁ ω‖ ^ q ≤ (1 : ℝ) ^ q := pow_le_pow_left₀ (norm_nonneg _) hle q
          rw [one_pow] at h1; linarith [show 0 ≤ ‖ξ₁ ω‖ ^ (2 * p) by positivity]
        · linarith [pow_le_pow_right₀ hgt.le hq]
      · rw [integral_add (integrable_const 1) (hMom (2 * p)), integral_const, probReal_univ,
          one_smul, rawAbsMoment_def]
    _ = (1 + rawAbsMoment ξ₁ P₀ (2 * p)) ^ S_act.card := Finset.prod_const _
    _ ≤ (1 + rawAbsMoment ξ₁ P₀ (2 * p)) ^ (2 * p) := pow_le_pow_right₀ hbase_ge hcard
    _ = momentBound ξ₁ P₀ (2 * p) := (momentBound_def _ _ _).symm

/-! ### Genuine-carrier errata counterexamples -/

@[instance_reducible]
private def decRelGluedGraph {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    DecidableRel (gluedGraph α w).Adj := fun x y ↦
  match x, y with
  | Sum.inl a, Sum.inl a' => isFalse (not_gluedGraph_adj_inl_inl α w a a')
  | Sum.inl a, Sum.inr b =>
    decidable_of_iff' (0 < (Finset.univ.filter fun u : Fin p ↦ α u = a ∧ w u = b).card +
      (Finset.univ.filter fun u : Fin p ↦ w u = b ∧ α (finRotate p u) = a).card)
      (by rw [gluedGraph_adj_inl_inr, downEdgeMult_def, upEdgeMult_def])
  | Sum.inr b, Sum.inl a =>
    decidable_of_iff' (0 < (Finset.univ.filter fun u : Fin p ↦ α u = a ∧ w u = b).card +
      (Finset.univ.filter fun u : Fin p ↦ w u = b ∧ α (finRotate p u) = a).card)
      (by rw [gluedGraph_adj_inr_inl, downEdgeMult_def, upEdgeMult_def])
  | Sum.inr b, Sum.inr b' => isFalse (not_gluedGraph_adj_inr_inr α w b b')

private lemma connected_fin2_of_edges {p : ℕ} (α w : Fin p → Fin 2)
    (h00 : (gluedGraph α w).Adj (Sum.inl 0) (Sum.inr 0))
    (h01 : (gluedGraph α w).Adj (Sum.inl 0) (Sum.inr 1))
    (h11 : (gluedGraph α w).Adj (Sum.inr 1) (Sum.inl 1)) : (gluedGraph α w).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable (gluedGraph α w)).mpr ⟨Sum.inl 0, fun v ↦ by
    rcases v with a | a <;> fin_cases a <;> first
      | exact SimpleGraph.Reachable.refl _
      | exact h00.reachable
      | exact h01.reachable
      | exact h01.reachable.trans h11.reachable⟩

private lemma zero_ne_inv_pow_of_two_le {n q : ℕ} (hn : 2 ≤ n) :
    (0 : ℂ) ≠ ((n : ℝ)⁻¹ ^ q : ℂ) := by
  intro h; exact (by positivity : (0 : ℝ) < (n : ℝ)⁻¹ ^ q).ne (by exact_mod_cast h)

/-- Concrete tree counterexample (`p = 3, s = 2, r = 2`, `α = ![0, 0, 1]`, `w = ![0, 1, 1]`)
where `graphFactorExpectation` equals `n⁻³` while `traceFactorExpectation` vanishes. -/
theorem erratum_unshifted_traceFactorExpectation_delta1
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {η : Fin m × Fin n → Ω → ℂ} (hIndep : iIndepFun η P)
    (hIdent : ∀ idx, IdentDistrib (η idx) ξ₁ P P₀)
    (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) :
    let α : Fin 3 → Fin 2 := ![0, 0, 1]; let w : Fin 3 → Fin 2 := ![0, 1, 1]
    let φ : Fin 2 ↪ Fin m := Fin.castLEEmb hm; let ψ : Fin 2 ↪ Fin n := Fin.castLEEmb hn
    α ∈ canonicalSeqs 2 3 ∧ w ∈ canonicalSeqs 2 3 ∧ InDelta1 α w ∧
      graphFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) =
        ((n : ℝ)⁻¹ ^ 3 : ℂ) ∧
      traceFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) = 0 ∧
      traceFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) ≠
        ((n : ℝ)⁻¹ ^ 3 : ℂ) := by
  intro α w φ ψ
  have hΔ1 : InDelta1 α w := by
    rw [inDelta1_iff]; refine ⟨by simp only [downEdgeMult_def, upEdgeMult_def]; decide, ?_⟩
    let _ : DecidableRel (gluedGraph α w).Adj := decRelGluedGraph α w
    let _ : Fintype (gluedGraph α w).edgeSet := SimpleGraph.fintypeEdgeSet (gluedGraph α w)
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    refine ⟨connected_fin2_of_edges α w ?_ ?_ ?_, by decide⟩ <;> first
      | (rw [gluedGraph_adj_inl_inr, downEdgeMult_def, upEdgeMult_def]; decide)
      | (rw [gluedGraph_adj_inr_inl, downEdgeMult_def, upEdgeMult_def]; decide)
  have htr : traceFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) = 0 := by
    have hrel : relabelSeq ψ w ∘ finRotate 3 = relabelSeq ψ (w ∘ finRotate 3) := by funext u; simp
    rw [traceFactorExpectation_eq_graphFactorExpectation_comp_finRotate, hrel,
      graphFactorExpectation_relabelSeq_eq_canonicalGraphExpectation hIndep hIdent α
        (w ∘ finRotate 3) φ ψ]
    refine canonicalGraphExpectation_of_inDelta2 hMean n (inDelta2_iff.mpr ⟨0, 0, ?_⟩)
    rw [downEdgeMult_def, upEdgeMult_def]; decide
  exact ⟨by rw [mem_canonicalSeqs_iff]; decide, by rw [mem_canonicalSeqs_iff]; decide, hΔ1,
    by rw [graphFactorExpectation_relabelSeq_eq_canonicalGraphExpectation hIndep hIdent α w φ ψ,
      canonicalGraphExpectation_of_inDelta1 hVar n hΔ1], htr, htr ▸ zero_ne_inv_pow_of_two_le hn⟩

/-- Four-phase complex random variable `![1, -1, i, -i]` on `Fin 4`. -/
def fourPhaseVar : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem fourPhaseVar_def : fourPhaseVar = ![1, -1, Complex.I, -Complex.I] := by rfl

/-- Uniform probability measure `(1 / 4) • Measure.count` on `Fin 4`. -/
def fourPhaseMeasure : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count

theorem fourPhaseMeasure_def : fourPhaseMeasure = (4 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `fourPhaseMeasure` is a probability measure on `Fin 4`. -/
instance isProbabilityMeasure_fourPhaseMeasure : IsProbabilityMeasure fourPhaseMeasure := ⟨by
  rw [fourPhaseMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- `fourPhaseVar` under `fourPhaseMeasure` is centered, unit-variance, and has all moments. -/
theorem fourPhaseVar_centered_unit_variance :
    (∫ ω, fourPhaseVar ω ∂fourPhaseMeasure = 0) ∧ rawAbsMoment fourPhaseVar fourPhaseMeasure 2 = 1 ∧
      ∀ q : ℕ, Integrable (fun ω ↦ ‖fourPhaseVar ω‖ ^ q) fourPhaseMeasure := by
  refine ⟨?_, ?_, fun _ ↦ Integrable.of_finite⟩
  · rw [fourPhaseMeasure_def, integral_smul_measure, integral_count, Fin.sum_univ_four,
      fourPhaseVar_def]; simp
  · rw [rawAbsMoment_def, fourPhaseMeasure_def, integral_smul_measure, integral_count,
      Fin.sum_univ_four, fourPhaseVar_def]; simp [ENNReal.toReal_inv]; norm_num

/-- Concrete four-phase unicyclic counterexample (`p = 4, s = 2, r = 2`, `α = w = ![0, 1, 0, 1]`)
showing that `g(w, α) ∈ Δ₃` can have vanishing `canonicalGraphExpectation`. -/
theorem erratum_delta3_non_tree_expectation {n : ℕ} (hn : 2 ≤ n) :
    let α : Fin 4 → Fin 2 := ![0, 1, 0, 1]; let w : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    α ∈ canonicalSeqs 2 4 ∧ w ∈ canonicalSeqs 2 4 ∧ InDelta3 α w ∧
      canonicalGraphExpectation fourPhaseMeasure fourPhaseVar n α w = 0 ∧
      canonicalGraphExpectation fourPhaseMeasure fourPhaseVar n α w ≠ ((n : ℝ)⁻¹ ^ 4 : ℂ) := by
  intro α w
  have hα : α ∈ canonicalSeqs 2 4 := by rw [mem_canonicalSeqs_iff]; decide
  have hconn : (gluedGraph α w).Connected := by
    refine connected_fin2_of_edges α w ?_ ?_ ?_ <;> first
      | (rw [gluedGraph_adj_inl_inr, downEdgeMult_def, upEdgeMult_def]; decide)
      | (rw [gluedGraph_adj_inr_inl, downEdgeMult_def, upEdgeMult_def]; decide)
  have hΔ3 : InDelta3 α w := by
    rw [inDelta3_iff]
    refine ⟨by simp only [downEdgeMult_def, upEdgeMult_def]; decide, hconn, fun hacyc ↦ ?_, rfl⟩
    let _ : DecidableRel (gluedGraph α w).Adj := decRelGluedGraph α w
    let _ : Fintype (gluedGraph α w).edgeSet := SimpleGraph.fintypeEdgeSet (gluedGraph α w)
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp
      ((SimpleGraph.isTree_iff (gluedGraph α w)).mpr ⟨hconn, hacyc⟩)).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact absurd hcard (by decide)
  have hexp : canonicalGraphExpectation fourPhaseMeasure fourPhaseVar n α w = 0 := by
    rw [canonicalGraphExpectation_def, mul_eq_zero]; right
    refine Finset.prod_eq_zero (mem_univ (0 : Fin 2))
      (Finset.prod_eq_zero (mem_univ (0 : Fin 2)) ?_)
    rw [(by rw [downEdgeMult_def]; decide : downEdgeMult α w 0 0 = 2),
      (by rw [upEdgeMult_def]; decide : upEdgeMult α w 0 0 = 0),
      fourPhaseMeasure_def, integral_smul_measure, integral_count, Fin.sum_univ_four,
      fourPhaseVar_def]; simp [sq]
  exact ⟨hα, hα, hΔ3, hexp, hexp ▸ zero_ne_inv_pow_of_two_le hn⟩

/-! ### Asymptotic injective $\tau$-moment factorization -/

/-- Empirical absolute power means `(m : ℝ)⁻¹ * ∑ j : Fin m, |τ j| ^ r` (`1 ≤ r`) are uniformly
bounded over `m : ℕ` whenever all positive integer raw power means of `τ` converge. -/
theorem bounded_abs_tau_power_mean {τ m_τ : ℕ → ℝ}
    (hτ : ∀ q : ℕ, 1 ≤ q → Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ q) Filter.atTop (nhds (m_τ q)))
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, (m : ℝ)⁻¹ * ∑ j : Fin m, |τ j.val| ^ r ≤ B := by
  obtain ⟨M, hM⟩ := (hτ (2 * r) (by omega)).bddAbove_range
  refine ⟨max 0 (1 + M), le_max_left _ _, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · refine le_trans ?_ (le_max_right 0 (1 + M))
    have hpt : ∀ j : Fin m, |τ j.val| ^ r ≤ 1 + (τ j.val) ^ (2 * r) := fun j ↦ by
      have hsq : (|τ j.val| ^ r) ^ 2 = (τ j.val) ^ (2 * r) := by
        rw [← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]
      nlinarith [sq_nonneg (|τ j.val| ^ r - 1)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc
      (m : ℝ)⁻¹ * ∑ j : Fin m, |τ j.val| ^ r ≤
          (m : ℝ)⁻¹ * ∑ j : Fin m, (1 + (τ j.val) ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = 1 + (m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ (2 * r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hm_pos.ne']
      _ ≤ 1 + M := add_le_add_right (hM ⟨m, rfl⟩) 1

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a t))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a t)).trans (hfg a (mem_insert_self a t)))

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : α → Finset β) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ S.biUnion T, g x) ≤ ∑ a ∈ S, ∑ x ∈ T a, g x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a Q ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := T a) (s₂ := Q.biUnion T) (f := g)
    have hinter : 0 ≤ ∑ x ∈ T a ∩ Q.biUnion T, g x := Finset.sum_nonneg fun x _ ↦ hg x
    linarith

private lemma tendsto_pair_collision_tau_zero {τ m_τ : ℕ → ℝ}
    (hτ : ∀ q : ℕ, 1 ≤ q → Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ q) Filter.atTop (nhds (m_τ q)))
    {s : ℕ} (d : Fin s → ℕ) (hd : ∀ t, 1 ≤ d t) {t₁ t₂ : Fin s} (hne : t₁ ≠ t₂) :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ s)⁻¹ *
      ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ f t₁ = f t₂),
        ∏ t : Fin s, |τ (f t).val| ^ (d t)) Filter.atTop (nhds 0) := by
  let T : Finset (Fin s) := Finset.univ.erase t₂
  have ht₁ : t₁ ∈ T := Finset.mem_erase.mpr ⟨hne, mem_univ t₁⟩
  let d' : T → ℕ := fun u ↦ if u.val = t₁ then d t₁ + d t₂ else d u.val
  choose B _ hB using fun u : T ↦ bounded_abs_tau_power_mean hτ (r := d' u)
    (by dsimp [d']; split_ifs; exacts [Nat.le_add_right_of_le (hd t₁), hd _])
  refine squeeze_zero (fun m ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)) (fun m ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (∏ u : T, B u))
  have hsum : (∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ f t₁ = f t₂),
      ∏ t : Fin s, |τ (f t).val| ^ (d t)) = ∏ u : T, ∑ j : Fin m, |τ j.val| ^ (d' u) := by
    refine (Finset.sum_bij (fun f _ (u : T) ↦ f u.val) (fun _ _ ↦ mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun g _ ↦ ?_) (fun f hf ↦ ?_)).trans (Fintype.prod_sum _).symm
    · funext t; by_cases ht : t = t₂
      · subst ht; rw [← (mem_filter.mp hf₁).2, ← (mem_filter.mp hf₂).2]
        exact congr_fun heq ⟨t₁, ht₁⟩
      · exact congr_fun heq ⟨t, Finset.mem_erase.mpr ⟨ht, mem_univ t⟩⟩
    · exact ⟨fun t ↦ if ht : t ∈ T then g ⟨t, ht⟩ else g ⟨t₁, ht₁⟩, by simp [T],
        funext fun u ↦ by simp [u.prop]⟩
    · have hft : f t₁ = f t₂ := (mem_filter.mp hf).2
      rw [← Finset.insert_erase (mem_univ t₂), Finset.prod_insert (Finset.notMem_erase t₂ _)]
      change |τ (f t₂).val| ^ d t₂ * ∏ t ∈ T, |τ (f t).val| ^ d t = _
      conv_lhs =>
        rw [← Finset.insert_erase ht₁, Finset.prod_insert (Finset.notMem_erase t₁ T), ← hft,
          ← mul_assoc, mul_comm (|τ (f t₁).val| ^ d t₂), ← pow_add]
      conv_rhs =>
        rw [← Finset.insert_erase (mem_univ (⟨t₁, ht₁⟩ : T)),
          Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only [d', ↓reduceIte]; congr 1
      refine Finset.prod_bij (fun x hx ↦ ⟨x, Finset.mem_of_mem_erase hx⟩) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (congr_arg Subtype.val h),
          mem_univ _⟩
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro u hu
        refine ⟨u.val, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
          u.prop⟩, rfl⟩
      · intro x hx; simp [(Finset.mem_erase.mp hx).1]
  have hpow : ((m : ℝ) ^ s)⁻¹ = (m : ℝ)⁻¹ * ∏ _u : T, (m : ℝ)⁻¹ := by
    have hcard : T.card + 1 = s := by
      dsimp [T]; rw [Finset.card_erase_add_one (mem_univ t₂), Finset.card_univ, Fintype.card_fin]
    generalize hk : T.card = k at hcard; subst hcard
    rw [pow_succ, mul_inv, mul_comm, ← inv_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hk]
  rw [hsum, hpow, mul_assoc, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (finset_prod_le_prod Finset.univ
    (fun _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    fun u _ ↦ hB u m) (by positivity)

/-- Asymptotic factorization of normalized injective `τ`-moment sums
`m⁻ˢ ∑_{φ : Fin s ↪ Fin m} ∏_{t : Fin s} τ_{φ(t)}^{d(t)} → ∏_{t : Fin s} m_τ(d(t))` as `m → ∞`. -/
theorem tendsto_injective_tau_moment_prod {τ m_τ : ℕ → ℝ}
    (hτ : ∀ q : ℕ, 1 ≤ q → Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ q) Filter.atTop (nhds (m_τ q)))
    {s : ℕ} (d : Fin s → ℕ) (hd : ∀ t, 1 ≤ d t) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) ^ s)⁻¹ * ∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, (τ (φ t).val) ^ (d t))
      Filter.atTop (nhds (∏ t : Fin s, m_τ (d t))) := by
  classical
  let err : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ s)⁻¹ *
    ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ ¬ Function.Injective f),
      ∏ t : Fin s, (τ (f t).val) ^ (d t)
  have hfull : Filter.Tendsto
      (fun m : ℕ ↦ ∏ t : Fin s, ((m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ (d t)))
      Filter.atTop (nhds (∏ t : Fin s, m_τ (d t))) :=
    tendsto_finsetProd Finset.univ fun t _ ↦ hτ (d t) (hd t)
  have hinj_eq : ∀ m : ℕ,
      ((m : ℝ) ^ s)⁻¹ * (∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, (τ (φ t).val) ^ (d t)) =
      (∏ t : Fin s, ((m : ℝ)⁻¹ * ∑ j : Fin m, (τ j.val) ^ (d t))) - err m := fun m ↦ by
    have hbij : (∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, (τ (φ t).val) ^ (d t)) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ Function.Injective f),
          ∏ t : Fin s, (τ (f t).val) ^ (d t) :=
      Finset.sum_bij (fun (φ : Fin s ↪ Fin m) _ ↦ (φ : Fin s → Fin m))
        (fun φ _ ↦ mem_filter.mpr ⟨mem_univ _, φ.injective⟩)
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
        (fun f hf ↦ ⟨⟨f, (mem_filter.mp hf).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Fintype.prod_sum, hbij]; dsimp only [err]; rw [← mul_sub]; congr 1; rw [eq_sub_iff_add_eq]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin s → Fin m ↦ Function.Injective f) _
  simp_rw [hinj_eq]
  suffices herr : Filter.Tendsto err Filter.atTop (nhds 0) by simpa using hfull.sub herr
  let P_set : Finset {ab : Fin s × Fin s // ab.1 ≠ ab.2} := Finset.univ
  have hlim0 : Filter.Tendsto
      (fun m : ℕ ↦ ∑ p ∈ P_set, ((m : ℝ) ^ s)⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ f p.val.1 = f p.val.2),
          ∏ t : Fin s, |τ (f t).val| ^ (d t)) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum P_set fun p _ ↦ tendsto_pair_collision_tau_zero hτ d hd p.prop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim0
  have hsub : Finset.univ.filter (fun f : Fin s → Fin m ↦ ¬ Function.Injective f) ⊆
      P_set.biUnion (fun p ↦ Finset.univ.filter fun f : Fin s → Fin m ↦ f p.val.1 = f p.val.2) := by
    intro f hf
    have hnot : ¬ Function.Injective f := (mem_filter.mp hf).2
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨⟨(t₁, t₂), hne⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
  calc
    ‖err m‖ = ((m : ℝ) ^ s)⁻¹ *
        |∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ ¬ Function.Injective f),
          ∏ t : Fin s, (τ (f t).val) ^ (d t)| := by
      rw [Real.norm_eq_abs]; dsimp only [err]; rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((m : ℝ) ^ s)⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ ¬ Function.Injective f),
          ∏ t : Fin s, |τ (f t).val| ^ (d t) := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by positivity)
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun t _ ↦ abs_pow _ _
    _ ≤ ((m : ℝ) ^ s)⁻¹ * ∑ f ∈ P_set.biUnion
          (fun p ↦ Finset.univ.filter fun f : Fin s → Fin m ↦ f p.val.1 = f p.val.2),
          ∏ t : Fin s, |τ (f t).val| ^ (d t) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ ≤ ∑ p ∈ P_set, ((m : ℝ) ^ s)⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin m ↦ f p.val.1 = f p.val.2),
          ∏ t : Fin s, |τ (f t).val| ^ (d t) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_biUnion_le_of_nonneg P_set _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        (by positivity)

end Papers.arxiv_2112_05995
end
