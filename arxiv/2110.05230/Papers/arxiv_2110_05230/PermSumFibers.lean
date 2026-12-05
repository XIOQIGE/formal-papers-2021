module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Perm

/-!
# Random Permutation Sum Fiber Conditioning Claims

This module formalizes the permutation-sum probability model and column-conditioning claims of
Section 7 of *Packing list-colourings* (`listpack.tex:1127-1289`), using standard Lean axioms only:
- `permMatrix`, `sumPermMatrix`, `uniformPermTupleMeasure`: uniform distribution on `n`-tuples of
  `k × k` permutation matrices;
- `clm_relationProbabilities`: conditional probability bound `P(Q | A ∩ T) ≤ P(Q | A) + 2 P(Tᶜ | A)`
  (and the sharper bound without the factor of `2`);
- `clm_probQiconditionally`: conditional negative correlation and upper bound on all-nonzero column
  events;
- `clm_probTiconditionally`: conditional Chernoff concentration for column sums;
- `prob_compl_colSumEvent_le`: unconditional Chernoff concentration for column sums.
-/

public section

namespace Papers.arxiv_2110_05230

open Finset MeasureTheory ProbabilityTheory Filter

section ModelDefs

/-- The `k × k` permutation matrix associated to `σ : Equiv.Perm (Fin k)`, placing its unique `1`
in column `j` at row `σ j`. -/
def permMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) ℕ :=
  fun i j ↦ if σ j = i then 1 else 0

theorem permMatrix_def {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permMatrix σ = fun i j ↦ if σ j = i then 1 else 0 := by rfl

@[simp]
theorem permMatrix_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    permMatrix σ i j = if σ j = i then 1 else 0 := by rfl

theorem permMatrix_inv_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    permMatrix σ⁻¹ i j = permMatrix σ j i := by
  simp only [permMatrix_apply, Equiv.Perm.inv_def]
  exact if_congr (by rw [Equiv.symm_apply_eq, eq_comm]) rfl rfl

/-- The sum of `n` permutation matrices `P^1, ..., P^n` of size `k × k`. -/
def sumPermMatrix (k n : ℕ) (π : Fin n → Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) ℕ :=
  fun i j ↦ ∑ r : Fin n, permMatrix (π r) i j

theorem sumPermMatrix_def (k n : ℕ) (π : Fin n → Equiv.Perm (Fin k)) :
    sumPermMatrix k n π = fun i j ↦ ∑ r : Fin n, permMatrix (π r) i j := by rfl

@[simp]
theorem sumPermMatrix_apply (k n : ℕ) (π : Fin n → Equiv.Perm (Fin k)) (i j : Fin k) :
    sumPermMatrix k n π i j = ∑ r : Fin n, permMatrix (π r) i j := by rfl

theorem sumPermMatrix_inv_apply (k n : ℕ) (π : Fin n → Equiv.Perm (Fin k)) (i j : Fin k) :
    sumPermMatrix k n (fun r ↦ (π r)⁻¹) i j = sumPermMatrix k n π j i := by
  simp only [sumPermMatrix_apply, permMatrix_inv_apply]

/-- The uniform probability measure on `n`-tuples of `k × k` permutations, equipped with the
discrete measurable space `⊤`. -/
noncomputable def uniformPermTupleMeasure (k n : ℕ) :
    @Measure (Fin n → Equiv.Perm (Fin k)) ⊤ :=
  let _ : MeasurableSpace (Fin n → Equiv.Perm (Fin k)) := ⊤
  Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k)))

theorem uniformPermTupleMeasure_def (k n : ℕ) :
    uniformPermTupleMeasure k n =
      @Measure.uniformOfFinset (Fin n → Equiv.Perm (Fin k)) ⊤
        (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))) := by rfl

private lemma uniformOfFinset_isProbabilityMeasure {α : Type*} (Ω : Finset α) (hΩ : Ω.Nonempty) :
    @IsProbabilityMeasure α ⊤ (@Measure.uniformOfFinset α ⊤ Ω) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hne : (Ω.card : ENNReal) ≠ 0 := by exact_mod_cast hΩ.card_pos.ne'
  have hcard : (Ω.filter fun x ↦ x ∈ Set.univ).card = Ω.card := by
    congr 1; ext x; simp
  simpa [hcard] using ENNReal.div_self hne (ENNReal.natCast_ne_top _)

theorem uniformPermTupleMeasure_isProbabilityMeasure (k n : ℕ) :
    @IsProbabilityMeasure (Fin n → Equiv.Perm (Fin k)) ⊤ (uniformPermTupleMeasure k n) :=
  uniformOfFinset_isProbabilityMeasure Finset.univ Finset.univ_nonempty

private lemma uniformOfFinset_real_filter {α : Type*} (Ω : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (@Measure.uniformOfFinset α ⊤ Ω).real {x | p x} =
      ((Ω.filter p).card : ℝ) / (Ω.card : ℝ) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [Measure.real, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  congr 3; ext x; simp

theorem uniformPermTupleMeasure_real_eq (k n : ℕ) (p : (Fin n → Equiv.Perm (Fin k)) → Prop)
    [DecidablePred p] :
    (uniformPermTupleMeasure k n).real {π | p π} =
      ((Finset.univ.filter p).card : ℝ) / ((k.factorial : ℝ) ^ n) := by
  rw [uniformPermTupleMeasure_def, uniformOfFinset_real_filter]
  have hcard : (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).card = (k.factorial) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]

theorem uniformPermTupleMeasure_real_preimage_equiv (k n : ℕ)
    (e : Equiv.Perm (Fin n → Equiv.Perm (Fin k))) (S : Set (Fin n → Equiv.Perm (Fin k))) :
    (uniformPermTupleMeasure k n).real (e ⁻¹' S) = (uniformPermTupleMeasure k n).real S := by
  classical
  change (uniformPermTupleMeasure k n).real {π | e π ∈ S} =
    (uniformPermTupleMeasure k n).real {π | π ∈ S}
  rw [uniformPermTupleMeasure_real_eq, uniformPermTupleMeasure_real_eq]
  congr 1; norm_cast
  refine Finset.card_bij (fun π _ ↦ e π)
    (fun π hπ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun π hπ ↦ ⟨e.symm π, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simpa using hπ, e.apply_symm_apply π⟩)

end ModelDefs

section RelationProbabilities

/-- Sharp form of Claim `clm:relationProbabilities`: for measurable `T` with `0 < P.real (A ∩ T)`,
`P(Q | A ∩ T) ≤ P(Q | A) + P(Tᶜ | A)`. -/
theorem clm_relationProbabilities_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q A T : Set Ω} (hT : MeasurableSet T)
    (hAT : 0 < P.real (A ∩ T)) :
    P.real (Q ∩ (A ∩ T)) / P.real (A ∩ T) ≤
      P.real (Q ∩ A) / P.real A + P.real (Tᶜ ∩ A) / P.real A := by
  have hA_pos : 0 < P.real A := lt_of_lt_of_le hAT (measureReal_mono Set.inter_subset_left)
  have hsplit : P.real (A ∩ T) + P.real (Tᶜ ∩ A) = P.real A := by
    rw [show Tᶜ ∩ A = A \ T by ext x; simp [and_comm]]
    exact measureReal_inter_add_sdiff hT
  set p := P.real (Q ∩ A) / P.real A
  set x := P.real (Tᶜ ∩ A) / P.real A
  have hx_nonneg : 0 ≤ x := div_nonneg measureReal_nonneg hA_pos.le
  have h1mx : 1 - x = P.real (A ∩ T) / P.real A := by
    dsimp only [x]; rw [one_sub_div hA_pos.ne']; congr 1; linarith
  have h1mx_pos : 0 < 1 - x := by rw [h1mx]; exact div_pos hAT hA_pos
  by_cases hpx : 1 ≤ p + x
  · exact ((div_le_one hAT).mpr (measureReal_mono Set.inter_subset_right)).trans hpx
  · push Not at hpx
    have hmul : P.real (Q ∩ (A ∩ T)) / P.real A ≤ p :=
      div_le_div_of_nonneg_right
        (measureReal_mono (Set.inter_subset_inter_right Q Set.inter_subset_left)) hA_pos.le
    rw [show P.real (Q ∩ (A ∩ T)) / P.real (A ∩ T) =
        (P.real (Q ∩ (A ∩ T)) / P.real A) / (1 - x) by
      rw [h1mx, div_div_div_cancel_right₀ hA_pos.ne'], div_le_iff₀ h1mx_pos]
    have : 0 ≤ x * (1 - x - p) := mul_nonneg hx_nonneg (by linarith)
    nlinarith

/-- **Claim `clm:relationProbabilities`** (`listpack.tex:1279-1289`):
for events `Q, A, T` with `T` measurable and `0 < P.real (A ∩ T)`,
`P(Q | A ∩ T) ≤ P(Q | A) + 2 P(Tᶜ | A)`. -/
theorem clm_relationProbabilities {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q A T : Set Ω} (hT : MeasurableSet T)
    (hAT : 0 < P.real (A ∩ T)) :
    P.real (Q ∩ (A ∩ T)) / P.real (A ∩ T) ≤
      P.real (Q ∩ A) / P.real A + 2 * (P.real (Tᶜ ∩ A) / P.real A) := by
  have hsharp := clm_relationProbabilities_sharp (Q := Q) (A := A) hT hAT
  have hnonneg : 0 ≤ P.real (Tᶜ ∩ A) / P.real A :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  linarith

end RelationProbabilities

section ProductFinsetProb

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  let : DecidableEq α := Classical.decEq α
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma integral_uniformOfFinset_indicator {α : Type*} (Ω : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (@Measure.uniformOfFinset α ⊤ Ω)[fun x ↦ if p x then (1 : ℝ) else 0] =
      ((Ω.filter p).card : ℝ) / (Ω.card : ℝ) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hfun : (fun x : α ↦ if p x then (1 : ℝ) else 0) =
      Set.indicator {x : α | p x} (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : p x <;> simp [Set.indicator, hx]
  have hmeas : MeasurableSet {x : α | p x} := trivial
  rw [hfun, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  exact uniformOfFinset_real_filter Ω p

private lemma card_piFinset_filter {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset α) (S : Finset ι) (p : ι → α → Prop) [∀ r, DecidablePred (p r)] :
    ((Fintype.piFinset U).filter (fun x ↦ ∀ r ∈ S, p r (x r))).card =
      ∏ r : ι, (if r ∈ S then ((U r).filter (p r)).card else (U r).card) := by
  have heq : (Fintype.piFinset U).filter (fun x ↦ ∀ r ∈ S, p r (x r)) =
      Fintype.piFinset (fun r ↦ if r ∈ S then (U r).filter (p r) else U r) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hp⟩ r
      split_ifs with hr
      · exact Finset.mem_filter.mpr ⟨hx r, hp r hr⟩
      · exact hx r
    · intro hx
      refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
      · specialize hx r; split_ifs at hx with hr
        · exact (Finset.mem_filter.mp hx).1
        · exact hx
      · specialize hx r; simp only [hr, ↓reduceIte, Finset.mem_filter] at hx; exact hx.2
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  split_ifs <;> rfl

private lemma piFinset_real_forall {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset α) (hU : ∀ r, (U r).Nonempty) (S : Finset ι)
    (q : ι → α → Prop) [∀ r, DecidablePred (q r)] :
    (@Measure.uniformOfFinset (ι → α) ⊤ (Fintype.piFinset U)).real
        {x | ∀ r ∈ S, q r (x r)} =
      ∏ r ∈ S, (((U r).filter (q r)).card : ℝ) / ((U r).card : ℝ) := by
  rw [uniformOfFinset_real_filter, card_piFinset_filter, Fintype.card_piFinset]
  have hpos : ∀ r : ι, ((U r).card : ℝ) ≠ 0 := fun r ↦ by exact_mod_cast (hU r).card_pos.ne'
  push_cast
  rw [← Finset.prod_div_distrib]
  calc ∏ r : ι, (if r ∈ S then (((U r).filter (q r)).card : ℝ) else ((U r).card : ℝ)) /
          ((U r).card : ℝ)
      = ∏ r : ι, if r ∈ S then (((U r).filter (q r)).card : ℝ) / ((U r).card : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        split_ifs with hr
        · rfl
        · exact div_self (hpos r)
    _ = ∏ r ∈ S, (((U r).filter (q r)).card : ℝ) / ((U r).card : ℝ) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma integral_piFinset_coord_indicator {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset α) (hU : ∀ r, (U r).Nonempty)
    (r : ι) (p : α → Prop) [DecidablePred p] :
    let μ := @Measure.uniformOfFinset (ι → α) ⊤ (Fintype.piFinset U)
    μ[fun x ↦ if p (x r) then (1 : ℝ) else 0] =
      (((U r).filter p).card : ℝ) / ((U r).card : ℝ) := by
  intro μ
  dsimp only [μ]
  rw [integral_uniformOfFinset_indicator, ← uniformOfFinset_real_filter]
  have hsing : {x : ι → α | p (x r)} = {x : ι → α | ∀ r' ∈ ({r} : Finset ι), p (x r')} := by
    ext x; simp
  rw [hsing, piFinset_real_forall U hU {r} (fun _ ↦ p), Finset.prod_singleton]

private lemma isNegativelyCorrelatedBool_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Finset α) (hU : ∀ r, (U r).Nonempty)
    (p : ι → α → Prop) [∀ r, DecidablePred (p r)] :
    @IsNegativelyCorrelatedBool (ι → α) ι ⊤
      (@Measure.uniformOfFinset (ι → α) ⊤ (Fintype.piFinset U))
      (fun r x ↦ if p r (x r) then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace (ι → α) := ⊤
  rw [isNegativelyCorrelatedBool_iff]
  intro S b
  set q : ι → α → Prop := fun r y ↦ if b then p r y else ¬ p r y
  have hiff : ∀ (r : ι) (x : ι → α),
      ((if p r (x r) then (1 : ℝ) else 0) = if b then 1 else 0) ↔ q r (x r) := by
    intro r x; cases b <;> by_cases h : p r (x r) <;> simp [q, h]
  have hS : {x : ι → α | ∀ r ∈ S, (if p r (x r) then (1 : ℝ) else 0) = if b then 1 else 0} =
      {x : ι → α | ∀ r ∈ S, q r (x r)} := by ext x; simp only [Set.mem_ofPred_eq, hiff]
  have h1 : ∀ r : ι,
      {x : ι → α | (if p r (x r) then (1 : ℝ) else 0) = if b then 1 else 0} =
      {x : ι → α | ∀ r' ∈ ({r} : Finset ι), q r' (x r')} := by
    intro r; ext x; simp only [Set.mem_ofPred_eq, hiff, Finset.mem_singleton, forall_eq]
  rw [hS, piFinset_real_forall U hU S q]
  simp_rw [h1, piFinset_real_forall U hU _ q, Finset.prod_singleton]
  exact le_rfl

end ProductFinsetProb

section PermFiberCounting

private lemma card_perm_extending {k : ℕ} (S : Finset (Fin k)) (f : S → Fin k)
    (hf : Function.Injective f) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ c : S, σ c.1 = f c).card =
      (k - S.card).factorial := by
  classical
  let T : Finset (Fin k) := Finset.univ.image f
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  let e₁ : {c : Fin k // c ∈ S} ≃ {i : Fin k // i ∈ T} :=
    Equiv.ofBijective (fun c ↦ ⟨f c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨c, rfl⟩⟩
  let φ : {σ : Equiv.Perm (Fin k) // ∀ c : S, σ c.1 = f c} ≃
      ({c : Fin k // c ∉ S} ≃ {i : Fin k // i ∉ T}) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun ⟨c, hc⟩ ↦ ⟨σ c, fun hmem ↦ by
            obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
            exact hc (σ.injective ((hσ c').trans hc').symm ▸ c'.2)⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, fun hmem ↦ by
            have hEq : i = f ⟨σ.symm i, hmem⟩ := by simpa using hσ ⟨σ.symm i, hmem⟩
            exact hi (Finset.mem_image.mpr ⟨⟨σ.symm i, hmem⟩, Finset.mem_univ _, hEq.symm⟩)⟩
          left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (σ.symm_apply_apply c)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.apply_symm_apply i) }
      invFun := fun e ↦
        ⟨(Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e).trans (Equiv.sumCompl (· ∈ T))),
          fun c ↦ by
            simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos c.2,
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
            rfl⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext; apply Equiv.ext; intro c
        by_cases hc : c ∈ S
        · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hc,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
          exact (hσ ⟨c, hc⟩).symm
        · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hc,
            Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
          rfl
      right_inv := fun e ↦ by
        apply Equiv.ext; rintro ⟨c, hc⟩; apply Subtype.ext
        change ((Equiv.sumCompl (· ∈ S)).symm.trans
          ((Equiv.sumCongr e₁ e).trans (Equiv.sumCompl (· ∈ T)))) c = (e ⟨c, hc⟩).1
        simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hc,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr] }
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ c : S, σ c.1 = f c).card =
      Fintype.card {σ : Equiv.Perm (Fin k) // ∀ c : S, σ c.1 = f c} from
      (Fintype.card_subtype _).symm, Fintype.card_congr φ]
  have hc1 : Fintype.card {c : Fin k // c ∉ S} = k - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hc2 : Fintype.card {i : Fin k // i ∉ T} = k - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hTcard]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc1)
      (Fintype.equivFinOfCardEq hc2)), Fintype.card_perm, Fintype.card_fin]

private lemma card_perm_eval_eq {k : ℕ} (j i : Fin k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card = (k - 1).factorial := by
  have h := card_perm_extending ({j} : Finset (Fin k)) (fun _ ↦ i)
    (fun a b _ ↦ Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm))
  simp only [Finset.card_singleton] at h
  convert h using 2
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
    Finset.mem_singleton, forall_eq]

private lemma card_extendPermFiber {k : ℕ} {cols : Finset (Fin k)} {j : Fin k} (hj : j ∈ cols)
    (w₁ : (cols.erase j) → Fin k) (hw₁ : Function.Injective w₁)
    {y : Fin k} (hy : y ∈ Finset.univ \ Finset.univ.image w₁) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
      (∀ c : cols.erase j, σ c.1 = w₁ c) ∧ σ j = y).card = (k - cols.card).factorial := by
  classical
  let f : cols → Fin k := fun c ↦
    if h : c.1 = j then y else w₁ ⟨c.1, Finset.mem_erase.mpr ⟨h, c.2⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hy_not : y ∉ Finset.univ.image w₁ := (Finset.mem_sdiff.mp hy).2
    split_ifs at hab with ha hb hb
    · exact Subtype.ext (ha.trans hb.symm)
    · exact (hy_not (Finset.mem_image.mpr
        ⟨⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩, Finset.mem_univ _, hab.symm⟩)).elim
    · exact (hy_not (Finset.mem_image.mpr
        ⟨⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩, Finset.mem_univ _, hab⟩)).elim
    · exact Subtype.ext (congrArg (Subtype.val : cols.erase j → Fin k) (hw₁ hab))
  convert card_perm_extending cols f hf using 2
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hw, hjy⟩ c
    dsimp only [f]; split_ifs with hcj
    · rw [hcj, hjy]
    · exact hw ⟨c.1, Finset.mem_erase.mpr ⟨hcj, c.2⟩⟩
  · intro h
    refine ⟨fun c ↦ ?_, by simpa [f] using h ⟨j, hj⟩⟩
    have hc := h ⟨c.1, Finset.mem_of_mem_erase c.2⟩
    simpa [f, (Finset.mem_erase.mp c.2).1] using hc

private def unusedRows {k n : ℕ} {J' : Finset (Fin k)} (w : Fin n → (J' → Fin k)) (r : Fin n) :
    Finset (Fin k) :=
  Finset.univ \ Finset.univ.image (w r)

private lemma card_unusedRows {k n : ℕ} {J' : Finset (Fin k)} (w : Fin n → (J' → Fin k))
    (hw : ∀ r, Function.Injective (w r)) (r : Fin n) :
    (unusedRows w r).card = k - J'.card := by
  classical
  rw [unusedRows, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (hw r), Finset.card_univ, Fintype.card_coe]

private lemma cond_prob_le_of_fiber_le {k n : ℕ} {cols : Finset (Fin k)} {j : Fin k} (hj : j ∈ cols)
    {A E : Set (Fin n → Equiv.Perm (Fin k))} {P : (Fin n → Fin k) → Prop} {B : ℝ}
    (hA_dep : ∀ π₁ π₂ : Fin n → Equiv.Perm (Fin k),
      (∀ r (c : cols.erase j), π₁ r c.1 = π₂ r c.1) → (π₁ ∈ A ↔ π₂ ∈ A))
    (hE_eq : ∀ π : Fin n → Equiv.Perm (Fin k), π ∈ E ↔ P (fun r ↦ π r j))
    (hfiber : ∀ π₀ ∈ A,
      (@Measure.uniformOfFinset (Fin n → Fin k) ⊤
        (Fintype.piFinset (unusedRows (fun r (c : cols.erase j) ↦ π₀ r c.1)))).real {x | P x} ≤ B) :
    (uniformPermTupleMeasure k n).real (E ∩ A) ≤
      B * (uniformPermTupleMeasure k n).real A := by
  classical
  let γ : (Fin n → Equiv.Perm (Fin k)) → (Fin n → (cols.erase j → Fin k)) := fun π r c ↦ π r c.1
  change (uniformPermTupleMeasure k n).real {π | π ∈ E ∩ A} ≤
    B * (uniformPermTupleMeasure k n).real {π | π ∈ A}
  rw [uniformPermTupleMeasure_real_eq, uniformPermTupleMeasure_real_eq, mul_div_assoc',
    div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ n)]
  let SA := Finset.univ.filter (· ∈ A)
  let SEA := Finset.univ.filter (· ∈ E ∩ A)
  let W := SA.image γ
  rw [Finset.card_eq_sum_card_fiberwise (f := γ) (t := W) (fun π hπ ↦ Finset.mem_image_of_mem γ hπ),
    Finset.card_eq_sum_card_fiberwise (f := γ) (t := W) (fun π hπ ↦ Finset.mem_image_of_mem γ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.2⟩)),
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  obtain ⟨π₀, hπ₀SA, hγ₀⟩ := Finset.mem_image.mp hw
  have hπ₀A : π₀ ∈ A := (Finset.mem_filter.mp hπ₀SA).2
  have hw_inj : ∀ r, Function.Injective (w r) := fun r a b hab ↦
    Subtype.ext ((π₀ r).injective (by rwa [← hγ₀] at hab))
  have hA_of_γ : ∀ π, γ π = w → π ∈ A := fun π hγπ ↦
    (hA_dep π₀ π fun r c ↦ congrFun (congrFun (hγ₀.trans hγπ.symm) r) c).mp hπ₀A
  have hfib_A : SA.filter (fun π ↦ γ π = w) = Finset.univ.filter (fun π ↦ γ π = w) := by
    ext π; simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact hA_of_γ π
  have hfib_EA : SEA.filter (fun π ↦ γ π = w) =
      Finset.univ.filter (fun π ↦ γ π = w ∧ P (fun r ↦ π r j)) := by
    ext π
    simp only [SEA, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, hE_eq]
    exact ⟨fun ⟨⟨hP, _⟩, hγ⟩ ↦ ⟨hγ, hP⟩, fun ⟨hγ, hP⟩ ↦ ⟨⟨hP, hA_of_γ π hγ⟩, hγ⟩⟩
  rw [hfib_A, hfib_EA]
  let Ωw : Finset (Fin n → Fin k) := Fintype.piFinset (unusedRows w)
  have hcol_mem : ∀ π, γ π = w → (fun r ↦ π r j) ∈ Ωw := fun π hγπ ↦ by
    rw [Fintype.mem_piFinset]; intro r; rw [unusedRows, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp c.2).1 ((π r).injective ((congrFun (congrFun hγπ r) c).trans hc))
  have hcard_x : ∀ x ∈ Ωw, (Finset.univ.filter fun π : Fin n → Equiv.Perm (Fin k) ↦
      γ π = w ∧ (fun r ↦ π r j) = x).card = ((k - cols.card).factorial) ^ n := by
    intro x hx
    have hpi : (Finset.univ.filter fun π : Fin n → Equiv.Perm (Fin k) ↦
        γ π = w ∧ (fun r ↦ π r j) = x) =
        Fintype.piFinset (fun r : Fin n ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
          (∀ c : cols.erase j, σ c.1 = w r c) ∧ σ j = x r) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff, γ]
      exact ⟨fun ⟨h1, h2⟩ r ↦ ⟨fun c ↦ h1 r c, h2 r⟩,
        fun h ↦ ⟨fun r c ↦ (h r).1 c, fun r ↦ (h r).2⟩⟩
    rw [hpi, Fintype.card_piFinset]
    simp_rw [fun r ↦ card_extendPermFiber hj (w r) (hw_inj r) (Fintype.mem_piFinset.mp hx r),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcount_all : (Finset.univ.filter (fun π ↦ γ π = w)).card =
      Ωw.card * ((k - cols.card).factorial) ^ n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π r ↦ π r j) (t := Ωw)
      (fun π hπ ↦ hcol_mem π (Finset.mem_filter.mp hπ).2)]
    have hsum_eq : ∑ x ∈ Ωw, ((Finset.univ.filter (fun π ↦ γ π = w)).filter
        (fun π ↦ (fun r ↦ π r j) = x)).card =
        ∑ _x ∈ Ωw, ((k - cols.card).factorial) ^ n := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.filter_filter]; exact hcard_x x hx
    rw [hsum_eq, Finset.sum_const, smul_eq_mul]
  have hcount_P : (Finset.univ.filter (fun π ↦ γ π = w ∧ P (fun r ↦ π r j))).card =
      (Ωw.filter P).card * ((k - cols.card).factorial) ^ n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π r ↦ π r j) (t := Ωw.filter P)
      (fun π hπ ↦ Finset.mem_filter.mpr
        ⟨hcol_mem π (Finset.mem_filter.mp hπ).2.1, (Finset.mem_filter.mp hπ).2.2⟩)]
    have hsum_eq : ∑ x ∈ Ωw.filter P,
        ((Finset.univ.filter (fun π ↦ γ π = w ∧ P (fun r ↦ π r j))).filter
          (fun π ↦ (fun r ↦ π r j) = x)).card =
        ∑ _x ∈ Ωw.filter P, ((k - cols.card).factorial) ^ n := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.filter_filter]
      convert hcard_x x (Finset.mem_filter.mp hx).1 using 2
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ (Finset.mem_filter.mp hx).2⟩, h2⟩⟩
    rw [hsum_eq, Finset.sum_const, smul_eq_mul]
  rw [hcount_P, hcount_all]; push_cast
  have hB : ((Ωw.filter P).card : ℝ) / (Ωw.card : ℝ) ≤ B := by
    have hb := hfiber π₀ hπ₀A
    rw [uniformOfFinset_real_filter] at hb
    dsimp only [Ωw]; rw [← hγ₀]; exact hb
  have hΩpos : (0 : ℝ) < (Ωw.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨fun r ↦ π₀ r j, hcol_mem π₀ hγ₀⟩
  have hP_le : ((Ωw.filter P).card : ℝ) ≤ B * (Ωw.card : ℝ) := (div_le_iff₀ hΩpos).mp hB
  nlinarith [show (0 : ℝ) ≤ ((k - cols.card).factorial : ℝ) ^ n by positivity]

end PermFiberCounting

section ColumnEventsAndClaims

/-- Event `T_j`: the sum of entries in rows `rows` and column `j` lies within `(1 ± δ)` of
its expectation `rows.card * n / k`. -/
def colSumEvent (k n : ℕ) (rows : Finset (Fin k)) (j : Fin k) (δ : ℝ) :
    Set (Fin n → Equiv.Perm (Fin k)) :=
  {π | (1 - δ) * ((rows.card : ℝ) * n / k) ≤ (∑ i ∈ rows, sumPermMatrix k n π i j : ℝ) ∧
    (∑ i ∈ rows, sumPermMatrix k n π i j : ℝ) ≤ (1 + δ) * ((rows.card : ℝ) * n / k)}

theorem colSumEvent_def (k n : ℕ) (rows : Finset (Fin k)) (j : Fin k) (δ : ℝ) :
    colSumEvent k n rows j δ =
      {π | (1 - δ) * ((rows.card : ℝ) * n / k) ≤ (∑ i ∈ rows, sumPermMatrix k n π i j : ℝ) ∧
        (∑ i ∈ rows, sumPermMatrix k n π i j : ℝ) ≤ (1 + δ) * ((rows.card : ℝ) * n / k)} := by rfl

/-- Event `Q_j`: every entry of `sumPermMatrix k n π` in rows `rows` and column `j` is nonzero. -/
def colNonzeroEvent (k n : ℕ) (rows : Finset (Fin k)) (j : Fin k) :
    Set (Fin n → Equiv.Perm (Fin k)) :=
  {π | ∀ i ∈ rows, sumPermMatrix k n π i j ≠ 0}

theorem colNonzeroEvent_def (k n : ℕ) (rows : Finset (Fin k)) (j : Fin k) :
    colNonzeroEvent k n rows j = {π | ∀ i ∈ rows, sumPermMatrix k n π i j ≠ 0} := by rfl

private lemma col_event_dep {k n : ℕ} {rows cols pref : Finset (Fin k)} {j : Fin k} {δ : ℝ}
    (hpref : pref ⊆ cols.erase j) (π₁ π₂ : Fin n → Equiv.Perm (Fin k))
    (hEq : ∀ r (c : cols.erase j), π₁ r c.1 = π₂ r c.1) :
    (π₁ ∈ (⋂ c ∈ cols.erase j, colSumEvent k n rows c δ) ∩
        (⋂ c ∈ pref, colNonzeroEvent k n rows c) ↔
      π₂ ∈ (⋂ c ∈ cols.erase j, colSumEvent k n rows c δ) ∩
        (⋂ c ∈ pref, colNonzeroEvent k n rows c)) := by
  have hcol : ∀ c ∈ cols.erase j, ∀ i : Fin k,
      sumPermMatrix k n π₁ i c = sumPermMatrix k n π₂ i c := fun c hc i ↦ by
    simp only [sumPermMatrix_apply, permMatrix_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hEq r ⟨c, hc⟩]
  simp only [Set.mem_inter_iff, Set.mem_iInter, colSumEvent_def, colNonzeroEvent_def,
    Set.mem_ofPred_eq]
  have hsum : ∀ c ∈ cols.erase j, (∑ i ∈ rows, sumPermMatrix k n π₁ i c : ℝ) =
      (∑ i ∈ rows, sumPermMatrix k n π₂ i c : ℝ) := fun c hc ↦ by
    norm_cast; exact Finset.sum_congr rfl fun i _ ↦ hcol c hc i
  constructor <;> rintro ⟨hT, hQ⟩
  · exact ⟨fun c hc ↦ hsum c hc ▸ hT c hc, fun c hc i hi ↦ hcol c (hpref hc) i ▸ hQ c hc i hi⟩
  · exact ⟨fun c hc ↦ (hsum c hc).symm ▸ hT c hc,
      fun c hc i hi ↦ (hcol c (hpref hc) i).symm ▸ hQ c hc i hi⟩

private lemma sum_rows_sumPermMatrix_eq {k n : ℕ} (rows : Finset (Fin k))
    (π : Fin n → Equiv.Perm (Fin k)) (j : Fin k) :
    (∑ i ∈ rows, sumPermMatrix k n π i j : ℝ) =
      ∑ r : Fin n, if π r j ∈ rows then (1 : ℝ) else 0 := by
  simp only [sumPermMatrix_apply, permMatrix_apply, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : π r j ∈ rows
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single (π r j) (fun i _ hne ↦ by simp [hne.symm]) (fun h ↦ (h hr).elim)]
    simp
  · simp only [hr, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [show π r j ≠ i from fun h ↦ hr (h ▸ hi)]

private lemma sumPermMatrix_ne_zero_iff {k n : ℕ} (π : Fin n → Equiv.Perm (Fin k))
    (i j : Fin k) :
    sumPermMatrix k n π i j ≠ 0 ↔ ∃ r : Fin n, π r j = i := by
  simp only [sumPermMatrix_apply, permMatrix_apply, ne_eq, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies]
  push Not
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by by_contra hne; exact hr (by simp [hne])⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, by simp [hr]⟩⟩

/-- Conditional negative correlation (`ineq:negativecorrelation`, `listpack.tex:1177-1213`) on
the product space `Fintype.piFinset U` where every `U r` has cardinality `m ≥ 2`. -/
private lemma neg_corr_hits_piFinset {k n m : ℕ} (hm : 2 ≤ m)
    (U : Fin n → Finset (Fin k)) (hU : ∀ r, (U r).card = m) (I : Finset (Fin k)) :
    (@Measure.uniformOfFinset (Fin n → Fin k) ⊤ (Fintype.piFinset U)).real
        {x | ∀ i ∈ I, ∃ r : Fin n, x r = i} ≤
      ∏ i ∈ I, (@Measure.uniformOfFinset (Fin n → Fin k) ⊤ (Fintype.piFinset U)).real
        {x | ∃ r : Fin n, x r = i} := by
  classical
  let Ω : Finset (Fin n → Fin k) := Fintype.piFinset U
  have hΩ_ne : Ω.Nonempty :=
    Fintype.piFinset_nonempty.mpr fun r ↦ Finset.card_pos.mp (by rw [hU r]; omega)
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_ne.card_pos
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, uniformOfFinset_real_filter]
    have hfilt : (Ω.filter fun x ↦ ∀ i ∈ (∅ : Finset (Fin k)), ∃ r : Fin n, x r = i) = Ω := by
      ext x; simp
    rw [hfilt, div_self hΩ_pos.ne']
  | insert i' I hi' ih =>
    rw [Finset.prod_insert hi']
    let R : Finset (Fin n) := Finset.univ.filter fun r ↦ i' ∈ U r
    let hitSet : (Fin n → Fin k) → Finset (Fin n) := fun x ↦ Finset.univ.filter fun r ↦ x r = i'
    let Ωpart : Finset (Fin n) → Finset (Fin n → Fin k) := fun R₁ ↦ Ω.filter fun x ↦ hitSet x = R₁
    let Good : Finset (Fin n) → Finset (Fin n → Fin k) :=
      fun R₁ ↦ (Ωpart R₁).filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i
    have hstep_nat : ∀ R₁ ∈ R.powerset,
        (Good R₁).card * (Ωpart ∅).card ≤ (Good ∅).card * (Ωpart R₁).card := by
      intro R₁ hR₁
      have hR₁_sub : R₁ ⊆ R := Finset.mem_powerset.mp hR₁
      let φ : (Fin n → Fin k) → (Fin n → Fin k) := fun x r ↦ if r ∈ R₁ then i' else x r
      have hφ_mem : ∀ x ∈ Ωpart ∅, φ x ∈ Ωpart R₁ := fun x hx ↦ by
        have hxΩ := (Finset.mem_filter.mp hx).1
        have hxhit := (Finset.mem_filter.mp hx).2
        have hxne : ∀ r, x r ≠ i' := fun r h ↦
          Finset.notMem_empty r (hxhit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ ?_, ?_⟩
        · dsimp only [φ]; split_ifs with hr
          · exact (Finset.mem_filter.mp (hR₁_sub hr)).2
          · exact Fintype.mem_piFinset.mp hxΩ r
        · ext r; simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, φ]
          split_ifs with hr <;> simp [hr, hxne r]
      have hfiber_card : ∀ y ∈ Ωpart R₁,
          ((Ωpart ∅).filter fun x ↦ φ x = y).card = (m - 1) ^ R₁.card := fun y hy ↦ by
        have hyΩ := (Finset.mem_filter.mp hy).1
        have hyhit := (Finset.mem_filter.mp hy).2
        have hfilt_eq : (Ωpart ∅).filter (fun x ↦ φ x = y) =
            Fintype.piFinset (fun r : Fin n ↦ if r ∈ R₁ then (U r).erase i' else {y r}) := by
          ext x
          simp only [Ωpart, Finset.mem_filter, Fintype.mem_piFinset, funext_iff, φ]
          constructor
          · rintro ⟨⟨hxΩ, hxhit⟩, hxy⟩ r
            split_ifs with hr
            · refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Fintype.mem_piFinset.mp hxΩ r⟩
              exact Finset.notMem_empty r (hxhit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
            · have := hxy r; simp only [hr, ↓reduceIte] at this; exact Finset.mem_singleton.mpr this
          · intro hx
            refine ⟨⟨Fintype.mem_piFinset.mpr fun r ↦ ?_, ?_⟩, fun r ↦ ?_⟩
            · specialize hx r; split_ifs at hx with hr
              · exact Finset.mem_of_mem_erase hx
              · rw [Finset.mem_singleton.mp hx]; exact Fintype.mem_piFinset.mp hyΩ r
            · ext r
              simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              specialize hx r; split_ifs at hx with hr
              · exact (Finset.mem_erase.mp hx).1
              · rw [Finset.mem_singleton.mp hx]
                exact fun hEq ↦ hr (hyhit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
            · specialize hx r; split_ifs with hr
              · exact (Finset.mem_filter.mp (hyhit.symm ▸ hr)).2.symm
              · simp only [hr, ↓reduceIte] at hx; exact Finset.mem_singleton.mp hx
        rw [hfilt_eq, Fintype.card_piFinset]
        calc ∏ r : Fin n, (if r ∈ R₁ then (U r).erase i' else {y r}).card
            = ∏ r : Fin n, if r ∈ R₁ then m - 1 else 1 := Finset.prod_congr rfl fun r _ ↦ by
                split_ifs with hr
                · rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hR₁_sub hr)).2, hU r]
                · exact Finset.card_singleton (y r)
          _ = (m - 1) ^ R₁.card := by
                rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      have hcard_Ω0 : (Ωpart ∅).card = (Ωpart R₁).card * (m - 1) ^ R₁.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := Ωpart R₁) hφ_mem,
          Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
      have hcard_G0 : (Good R₁).card * (m - 1) ^ R₁.card ≤ (Good ∅).card := by
        have hsub : ((Ωpart ∅).filter fun x ↦ φ x ∈ Good R₁) ⊆ Good ∅ := fun x hx ↦ by
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, fun i hi ↦ ?_⟩
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2 i hi
          dsimp only [φ] at hr; split_ifs at hr with hr1
          · exact (hi' (hr ▸ hi)).elim
          · exact ⟨r, hr⟩
        have hfib_sum : ((Ωpart ∅).filter fun x ↦ φ x ∈ Good R₁).card =
            (Good R₁).card * (m - 1) ^ R₁.card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := φ)
            (s := (Ωpart ∅).filter fun x ↦ φ x ∈ Good R₁) (t := Good R₁)
            (fun x hx ↦ (Finset.mem_filter.mp hx).2)]
          have hsum_eq : ∑ y ∈ Good R₁,
              (((Ωpart ∅).filter fun x ↦ φ x ∈ Good R₁).filter fun x ↦ φ x = y).card =
              ∑ _y ∈ Good R₁, (m - 1) ^ R₁.card := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [Finset.filter_filter]
            convert hfiber_card y (Finset.mem_filter.mp hy).1 using 2
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h3 ▸ hy, h3⟩⟩
          rw [hsum_eq, Finset.sum_const, smul_eq_mul]
        exact hfib_sum ▸ Finset.card_le_card hsub
      have hmul : (Good R₁).card * (Ωpart ∅).card =
          ((Good R₁).card * (m - 1) ^ R₁.card) * (Ωpart R₁).card := by rw [hcard_Ω0]; ring
      exact hmul ▸ Nat.mul_le_mul_right _ hcard_G0
    have hhit_sub : ∀ x ∈ Ω, hitSet x ∈ R.powerset := fun x hx ↦
      Finset.mem_powerset.mpr fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hr).2 ▸ Fintype.mem_piFinset.mp hx r⟩
    have hsum_Ω : ∑ R₁ ∈ R.powerset, (Ωpart R₁).card = Ω.card :=
      (Finset.card_eq_sum_card_fiberwise (f := hitSet) (t := R.powerset) hhit_sub).symm
    have hsum_G : ∑ R₁ ∈ R.powerset, (Good R₁).card =
        (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := hitSet) (t := R.powerset)
        (fun x hx ↦ hhit_sub x (Finset.mem_filter.mp hx).1)]
      refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
      congr 1; ext x; simp only [Good, Ωpart, Finset.mem_filter]; tauto
    have hsum_ineq : (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card * (Ωpart ∅).card ≤
        (Good ∅).card * Ω.card := by
      calc (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card * (Ωpart ∅).card
          = ∑ R₁ ∈ R.powerset, (Good R₁).card * (Ωpart ∅).card := by
            rw [← hsum_G, Finset.sum_mul]
        _ ≤ ∑ R₁ ∈ R.powerset, (Good ∅).card * (Ωpart R₁).card := Finset.sum_le_sum hstep_nat
        _ = (Good ∅).card * Ω.card := by rw [← Finset.mul_sum, hsum_Ω]
    have hΩ0_eq : (Ωpart ∅).card = (Ω.filter fun x ↦ ¬ ∃ r : Fin n, x r = i').card := by
      congr 1; ext x
      simp only [Ωpart, hitSet, Finset.mem_filter, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_univ, true_and, not_exists]
    have hG0_eq : (Good ∅).card =
        (Ω.filter fun x ↦ (∀ i ∈ I, ∃ r : Fin n, x r = i) ∧ ¬ ∃ r : Fin n, x r = i').card := by
      congr 1; ext x
      simp only [Good, Ωpart, hitSet, Finset.mem_filter, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_univ, true_and, not_exists]; tauto
    have hsplit_all : (Ω.filter fun x ↦ ∃ r : Fin n, x r = i').card +
        (Ω.filter fun x ↦ ¬ ∃ r : Fin n, x r = i').card = Ω.card := card_filter_add_not Ω _
    have hsplit_I : (Ω.filter fun x ↦ ∀ i ∈ insert i' I, ∃ r : Fin n, x r = i).card +
        (Ω.filter fun x ↦ (∀ i ∈ I, ∃ r : Fin n, x r = i) ∧ ¬ ∃ r : Fin n, x r = i').card =
        (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card := by
      have h1 : (Ω.filter fun x ↦ ∀ i ∈ insert i' I, ∃ r : Fin n, x r = i) =
          (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).filter
            fun x ↦ ∃ r : Fin n, x r = i' := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
      have h2 : (Ω.filter fun x ↦ (∀ i ∈ I, ∃ r : Fin n, x r = i) ∧ ¬ ∃ r : Fin n, x r = i') =
          (Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).filter
            fun x ↦ ¬ ∃ r : Fin n, x r = i' := by
        ext x; simp only [Finset.mem_filter]; tauto
      rw [h1, h2]; exact card_filter_add_not _ _
    have hreal_ineq :
        ((Ω.filter fun x ↦ ∀ i ∈ insert i' I, ∃ r : Fin n, x r = i).card : ℝ) / (Ω.card : ℝ) ≤
        (((Ω.filter fun x ↦ ∃ r : Fin n, x r = i').card : ℝ) / (Ω.card : ℝ)) *
        (((Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card : ℝ) / (Ω.card : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hΩ_pos (mul_pos hΩ_pos hΩ_pos)]
      rw [hΩ0_eq, hG0_eq] at hsum_ineq
      have hcast : (((Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card : ℝ) *
          ((Ω.filter fun x ↦ ¬ ∃ r : Fin n, x r = i').card : ℝ)) ≤
          ((Ω.filter fun x ↦ (∀ i ∈ I, ∃ r : Fin n, x r = i) ∧ ¬ ∃ r : Fin n, x r = i').card : ℝ) *
          (Ω.card : ℝ) := by exact_mod_cast hsum_ineq
      have hs1 : ((Ω.filter fun x ↦ ∃ r : Fin n, x r = i').card : ℝ) +
          ((Ω.filter fun x ↦ ¬ ∃ r : Fin n, x r = i').card : ℝ) = (Ω.card : ℝ) := by
        exact_mod_cast hsplit_all
      have hs2 : ((Ω.filter fun x ↦ ∀ i ∈ insert i' I, ∃ r : Fin n, x r = i).card : ℝ) +
          ((Ω.filter fun x ↦ (∀ i ∈ I, ∃ r : Fin n, x r = i) ∧ ¬ ∃ r : Fin n, x r = i').card : ℝ) =
          ((Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card : ℝ) := by
        exact_mod_cast hsplit_I
      have hmul : ((Ω.filter fun x ↦ ∀ i ∈ insert i' I, ∃ r : Fin n, x r = i).card : ℝ) *
          (Ω.card : ℝ) ≤
          ((Ω.filter fun x ↦ ∃ r : Fin n, x r = i').card : ℝ) *
          ((Ω.filter fun x ↦ ∀ i ∈ I, ∃ r : Fin n, x r = i).card : ℝ) := by nlinarith
      nlinarith
    rw [uniformOfFinset_real_filter, uniformOfFinset_real_filter]
    rw [uniformOfFinset_real_filter] at ih
    exact hreal_ineq.trans (mul_le_mul_of_nonneg_left ih (div_nonneg (Nat.cast_nonneg _) hΩ_pos.le))

private lemma convexOn_rpow_base {b : ℝ} (hb : 0 < b) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ b ^ x) := by
  have heq : (fun x : ℝ ↦ b ^ x) = fun x : ℝ ↦ Real.exp (Real.log b * x) := by
    ext x; rw [Real.rpow_def_of_pos hb]
  rw [heq]
  exact convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log b))

/-- **Claim `clm:probQiconditionally`** (`listpack.tex:1160-1241`):
conditioned on `A = (T \ T_j) ∩ (⋂ c ∈ pref, Q_c)` (with `pref ⊆ cols.erase j`), the probability
that column `j` has all nonzero entries in `rows` is at most
`exp(-s * exp(-(1 + ε/3) * (1 + δ) * n / k))`. -/
theorem clm_probQiconditionally {k n : ℕ} {rows cols pref : Finset (Fin k)} {j : Fin k}
    {δ ε : ℝ} (hj : j ∈ cols) (hpref : pref ⊆ cols.erase j)
    (hs : 1 ≤ rows.card) (ht : cols.card ≤ k / 4) (hδ0 : 0 ≤ δ)
    (hpow : Real.exp (-(1 + ε / 3)) ≤
      (1 - 1 / ((k - (cols.card - 1) : ℕ) : ℝ)) ^ (k - (cols.card - 1))) :
    let A := (⋂ c ∈ cols.erase j, colSumEvent k n rows c δ) ∩
      (⋂ c ∈ pref, colNonzeroEvent k n rows c)
    (uniformPermTupleMeasure k n).real (colNonzeroEvent k n rows j ∩ A) ≤
      Real.exp (-(rows.card : ℝ) *
        Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k)) *
      (uniformPermTupleMeasure k n).real A := by
  classical
  have ht1 : 1 ≤ cols.card := Finset.one_le_card.mpr ⟨j, hj⟩
  have hk4 : 4 ≤ k := by omega
  let m : ℕ := k - (cols.card - 1)
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs_pos : (0 : ℝ) < (rows.card : ℝ) := by exact_mod_cast (by omega : 0 < rows.card)
  refine cond_prob_le_of_fiber_le hj
    (P := fun x : Fin n → Fin k ↦ ∀ i ∈ rows, ∃ r : Fin n, x r = i)
    (col_event_dep hpref)
    (fun π ↦ by simp only [colNonzeroEvent_def, Set.mem_ofPred_eq, sumPermMatrix_ne_zero_iff])
    fun π₀ hπ₀ ↦ ?_
  let w : Fin n → (cols.erase j → Fin k) := fun r c ↦ π₀ r c.1
  let U : Fin n → Finset (Fin k) := unusedRows w
  have hw_inj : ∀ r, Function.Injective (w r) := fun r _ _ hab ↦ Subtype.ext ((π₀ r).injective hab)
  have hUcard : ∀ r, (U r).card = m := fun r ↦ by
    rw [card_unusedRows w hw_inj r, Finset.card_erase_of_mem hj]
  let b : ℝ := 1 - 1 / (m : ℝ)
  have hb_pos : 0 < b := by
    dsimp only [b]; rw [sub_pos, div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
  have hb_le1 : b ≤ 1 := by dsimp only [b]; linarith [div_nonneg zero_le_one hm_pos.le]
  let a : Fin k → ℕ := fun i ↦ (Finset.univ.filter fun r : Fin n ↦ i ∉ U r).card
  have ha_le : ∀ i, a i ≤ n := fun i ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun r : Fin n ↦ i ∉ U r)
  have hsingle : ∀ i : Fin k,
      (@Measure.uniformOfFinset (Fin n → Fin k) ⊤ (Fintype.piFinset U)).real
          {x | ∃ r : Fin n, x r = i} = 1 - b ^ (n - a i) := by
    intro i
    let Ω := Fintype.piFinset U
    have hΩcard : (Ω.card : ℝ) = (m : ℝ) ^ n := by
      rw [Fintype.card_piFinset]
      simp_rw [hUcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩcard]; positivity
    have hcomp : (Ω.filter fun x ↦ ∃ r : Fin n, x r = i).card +
        (Ω.filter fun x ↦ ∀ r : Fin n, x r ≠ i).card = Ω.card := by
      have hnot : (Ω.filter fun x ↦ ∀ r : Fin n, x r ≠ i) =
          Ω.filter fun x ↦ ¬ ∃ r : Fin n, x r = i := by ext x; simp
      rw [hnot]; exact card_filter_add_not Ω _
    have hnohit : ((Ω.filter fun x ↦ ∀ r : Fin n, x r ≠ i).card : ℝ) / (Ω.card : ℝ) =
        b ^ (n - a i) := by
      have hfilt_pi : (Ω.filter fun x ↦ ∀ r : Fin n, x r ≠ i) =
          Fintype.piFinset (fun r ↦ (U r).erase i) := by
        ext x; simp only [Ω, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ r ↦ ⟨h2 r, h1 r⟩, fun h ↦ ⟨fun r ↦ (h r).2, fun r ↦ (h r).1⟩⟩
      rw [hfilt_pi, Fintype.card_piFinset, hΩcard]
      have hprod : ((∏ r : Fin n, ((U r).erase i).card : ℕ) : ℝ) / (m : ℝ) ^ n =
          ∏ r : Fin n, if i ∈ U r then b else 1 := by
        rw [Nat.cast_prod, show (m : ℝ) ^ n = ∏ _r : Fin n, (m : ℝ) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hir : i ∈ U r
        · simp only [hir, ↓reduceIte]
          rw [Finset.card_erase_of_mem hir, hUcard r, Nat.cast_sub (by omega : 1 ≤ m),
            Nat.cast_one, sub_div, div_self hm_pos.ne']
        · simp only [hir, ↓reduceIte]
          rw [Finset.erase_eq_of_notMem hir, hUcard r, div_self hm_pos.ne']
      rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have htot : (Finset.univ.filter fun r : Fin n ↦ i ∈ U r).card + a i = n := by
        simpa [a, Fintype.card_fin] using
          card_filter_add_not (Finset.univ : Finset (Fin n)) (fun r ↦ i ∈ U r)
      omega
    rw [uniformOfFinset_real_filter, ← hnohit, one_sub_div hΩpos.ne']
    congr 1
    have hcast : ((Ω.filter fun x ↦ ∃ r : Fin n, x r = i).card : ℝ) +
        ((Ω.filter fun x ↦ ∀ r : Fin n, x r ≠ i).card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hcomp
    linarith
  have hstep1 : (@Measure.uniformOfFinset (Fin n → Fin k) ⊤ (Fintype.piFinset U)).real
      {x | ∀ i ∈ rows, ∃ r : Fin n, x r = i} ≤ ∏ i ∈ rows, (1 - b ^ (n - a i)) := by
    simpa only [hsingle] using neg_corr_hits_piFinset hm2 U hUcard rows
  have hstep2 : ∏ i ∈ rows, (1 - b ^ (n - a i)) ≤ Real.exp (-∑ i ∈ rows, b ^ (n - a i)) := by
    calc ∏ i ∈ rows, (1 - b ^ (n - a i))
        ≤ ∏ i ∈ rows, Real.exp (-(b ^ (n - a i))) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by linarith [pow_le_one₀ hb_pos.le hb_le1 (n := n - a i)])
            (fun i _ ↦ by linarith [Real.add_one_le_exp (-(b ^ (n - a i)))])
      _ = Real.exp (-∑ i ∈ rows, b ^ (n - a i)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
  let ā : ℝ := (∑ i ∈ rows, (a i : ℝ)) / (rows.card : ℝ)
  have hstep3 : (rows.card : ℝ) * b ^ ((n : ℝ) - ā) ≤ ∑ i ∈ rows, b ^ (n - a i) := by
    have hjensen := (convexOn_rpow_base hb_pos).map_sum_le
      (t := rows) (w := fun _ ↦ (rows.card : ℝ)⁻¹) (p := fun i ↦ ((n - a i : ℕ) : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hs_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']) (fun _ _ ↦ trivial)
    simp only [smul_eq_mul] at hjensen
    have hsum_arg : ∑ i ∈ rows, (rows.card : ℝ)⁻¹ * ((n - a i : ℕ) : ℝ) = (n : ℝ) - ā := by
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (ha_le i),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hs_pos.ne', inv_mul_eq_div]
    have hrhs : ∑ i ∈ rows, (rows.card : ℝ)⁻¹ * b ^ ((n - a i : ℕ) : ℝ) =
        (rows.card : ℝ)⁻¹ * ∑ i ∈ rows, b ^ (n - a i) := by
      rw [← Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast b _)
    rw [hsum_arg, hrhs] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hs_pos.le
    rwa [mul_inv_cancel_left₀ hs_pos.ne'] at hmul
  have ha_sum_eq : ∑ i ∈ rows, (a i : ℝ) =
      ∑ c ∈ cols.erase j, (∑ i ∈ rows, sumPermMatrix k n π₀ i c : ℝ) := by
    norm_cast
    have hcard_a : ∀ i : Fin k, a i = ∑ c ∈ cols.erase j, sumPermMatrix k n π₀ i c := fun i ↦ by
      have hr_eq : ∀ r : Fin n,
          (if i ∉ U r then 1 else 0) = ∑ c ∈ cols.erase j, permMatrix (π₀ r) i c := fun r ↦ by
        have hmem : i ∉ U r ↔ ∃ c ∈ cols.erase j, π₀ r c = i := by
          simp only [U, unusedRows, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
            Finset.mem_image, Subtype.exists, w]; tauto
        by_cases h : i ∉ U r
        · simp only [h]
          obtain ⟨c₀, hc₀, hπc₀⟩ := hmem.mp h
          rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ by
              simp [permMatrix_apply, show π₀ r c ≠ i from
                fun hEq ↦ hne ((π₀ r).injective (hEq.trans hπc₀.symm))])
            (fun hnot ↦ (hnot hc₀).elim)]
          simp [permMatrix_apply, hπc₀]
        · simp only [h, ↓reduceIte]
          exact (Finset.sum_eq_zero fun c hc ↦ by
            simp [permMatrix_apply, show π₀ r c ≠ i from fun hEq ↦ h (hmem.mpr ⟨c, hc, hEq⟩)]).symm
      calc a i = ∑ r : Fin n, if i ∉ U r then 1 else 0 := Finset.card_filter _ _
        _ = ∑ r : Fin n, ∑ c ∈ cols.erase j, permMatrix (π₀ r) i c :=
            Finset.sum_congr rfl fun r _ ↦ hr_eq r
        _ = ∑ c ∈ cols.erase j, sumPermMatrix k n π₀ i c := by rw [Finset.sum_comm]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hcard_a i, Finset.sum_comm]
  have hā_ge : ((cols.card - 1 : ℕ) : ℝ) * (1 - δ) * (n : ℝ) / k ≤ ā := by
    have hsum_ge : ((cols.card - 1 : ℕ) : ℝ) * ((1 - δ) * ((rows.card : ℝ) * n / k)) ≤
        ∑ i ∈ rows, (a i : ℝ) := by
      rw [ha_sum_eq, ← nsmul_eq_mul, ← Finset.card_erase_of_mem hj, ← Finset.sum_const]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hπ₀.1 c) hc
      rw [colSumEvent_def] at hmem; exact hmem.1
    dsimp only [ā]; rw [le_div_iff₀ hs_pos]
    have heq : ((cols.card - 1 : ℕ) : ℝ) * (1 - δ) * (n : ℝ) / k * (rows.card : ℝ) =
        ((cols.card - 1 : ℕ) : ℝ) * ((1 - δ) * ((rows.card : ℝ) * n / k)) := by ring
    linarith
  have hexp_le : (n : ℝ) - ā ≤ (1 + δ) * ((m : ℝ) / (k : ℝ)) * (n : ℝ) := by
    have hm_cast : (m : ℝ) = (k : ℝ) - ((cols.card - 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
    have h2t : 2 * ((cols.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 * (cols.card - 1) ≤ k)
    have hdiff : (1 + δ) * ((m : ℝ) / (k : ℝ)) * (n : ℝ) -
        ((n : ℝ) - ((cols.card - 1 : ℕ) : ℝ) * (1 - δ) * (n : ℝ) / (k : ℝ)) =
        δ * ((k : ℝ) - 2 * ((cols.card - 1 : ℕ) : ℝ)) * ((n : ℝ) / (k : ℝ)) := by
      rw [hm_cast]; field_simp; ring
    have hnonneg : 0 ≤ δ * ((k : ℝ) - 2 * ((cols.card - 1 : ℕ) : ℝ)) * ((n : ℝ) / (k : ℝ)) :=
      mul_nonneg (mul_nonneg hδ0 (by linarith)) (div_nonneg (Nat.cast_nonneg n) hk_pos.le)
    linarith
  have hstep4 : Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k) ≤ b ^ ((n : ℝ) - ā) := by
    have h1 : b ^ ((1 + δ) * ((m : ℝ) / (k : ℝ)) * (n : ℝ)) ≤ b ^ ((n : ℝ) - ā) :=
      Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 hexp_le
    have hpow_r : Real.exp (-(1 + ε / 3)) ≤ b ^ (m : ℝ) := by rw [Real.rpow_natCast]; exact hpow
    have h3 := Real.rpow_le_rpow (Real.exp_pos _).le hpow_r
      (by positivity : 0 ≤ (1 + δ) * (n : ℝ) / (k : ℝ))
    rw [← Real.exp_mul, ← Real.rpow_mul hb_pos.le] at h3
    exact (by convert h3 using 2 <;> ring :
      Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k) ≤
        b ^ ((1 + δ) * ((m : ℝ) / (k : ℝ)) * (n : ℝ))).trans h1
  calc (@Measure.uniformOfFinset (Fin n → Fin k) ⊤ (Fintype.piFinset U)).real
          {x | ∀ i ∈ rows, ∃ r : Fin n, x r = i}
      ≤ Real.exp (-∑ i ∈ rows, b ^ (n - a i)) := hstep1.trans hstep2
    _ ≤ Real.exp (-((rows.card : ℝ) * b ^ ((n : ℝ) - ā))) := Real.exp_le_exp.mpr (neg_le_neg hstep3)
    _ ≤ Real.exp (-(rows.card : ℝ) * Real.exp (-(1 + ε / 3) * (1 + δ) * (n : ℝ) / k)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hstep4 hs_pos.le])

/-- **Claim `clm:probTiconditionally`** (`listpack.tex:1245-1274`):
conditioned on `A = (T \ T_j) ∩ (⋂ c ∈ pref, Q_c)` (with `pref ⊆ cols.erase j`), the probability
that column `j` fails `T_j` is at most
`2 * exp(-(δ^2 / 12) * (1 - δ / 3) * rows.card * n / k)`. -/
theorem clm_probTiconditionally {k n : ℕ} {rows cols pref : Finset (Fin k)} {j : Fin k}
    {δ : ℝ} (hj : j ∈ cols) (hpref : pref ⊆ cols.erase j)
    (ht : cols.card ≤ k / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let A := (⋂ c ∈ cols.erase j, colSumEvent k n rows c δ) ∩
      (⋂ c ∈ pref, colNonzeroEvent k n rows c)
    (uniformPermTupleMeasure k n).real ((colSumEvent k n rows j δ)ᶜ ∩ A) ≤
      2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * ((rows.card : ℝ) * n / k)) *
        (uniformPermTupleMeasure k n).real A := by
  classical
  have ht1 : 1 ≤ cols.card := Finset.one_le_card.mpr ⟨j, hj⟩
  have hk4 : 4 ≤ k := by omega
  let m : ℕ := k - (cols.card - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let μ₀ : ℝ := (rows.card : ℝ) * n / k
  have hμ₀_nonneg : 0 ≤ μ₀ := by positivity
  refine cond_prob_le_of_fiber_le hj
    (P := fun x : Fin n → Fin k ↦
      ¬ ((1 - δ) * μ₀ ≤ (∑ r : Fin n, if x r ∈ rows then (1 : ℝ) else 0) ∧
         (∑ r : Fin n, if x r ∈ rows then (1 : ℝ) else 0) ≤ (1 + δ) * μ₀))
    (col_event_dep hpref)
    (fun π ↦ by simp only [Set.mem_compl_iff, colSumEvent_def, Set.mem_ofPred_eq,
      sum_rows_sumPermMatrix_eq, μ₀])
    fun π₀ hπ₀ ↦ ?_
  let w : Fin n → (cols.erase j → Fin k) := fun r c ↦ π₀ r c.1
  let U : Fin n → Finset (Fin k) := unusedRows w
  have hw_inj : ∀ r, Function.Injective (w r) := fun r _ _ hab ↦ Subtype.ext ((π₀ r).injective hab)
  have hUcard : ∀ r, (U r).card = m := fun r ↦ by
    rw [card_unusedRows w hw_inj r, Finset.card_erase_of_mem hj]
  have hUne : ∀ r, (U r).Nonempty := fun r ↦ Finset.card_pos.mp (by rw [hUcard r]; omega)
  let _ : MeasurableSpace (Fin n → Fin k) := ⊤
  have _ : MeasurableSingletonClass (Fin n → Fin k) := ⟨fun _ ↦ trivial⟩
  let PU : Measure (Fin n → Fin k) := Measure.uniformOfFinset (Fintype.piFinset U)
  have _ : IsProbabilityMeasure PU :=
    uniformOfFinset_isProbabilityMeasure (Fintype.piFinset U) (Fintype.piFinset_nonempty.mpr hUne)
  let X : Fin n → (Fin n → Fin k) → ℝ := fun r x ↦ if x r ∈ rows then 1 else 0
  have hnc : IsNegativelyCorrelatedBool PU X :=
    isNegativelyCorrelatedBool_piFinset U hUne (fun _ y ↦ y ∈ rows)
  have hXmeas : ∀ r ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X r) PU :=
    fun _ _ ↦ (measurable_of_countable _).aemeasurable
  have hX01 : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ x, X r x = 0 ∨ X r x = 1 :=
    fun r _ x ↦ by dsimp only [X]; split_ifs <;> simp
  let f : Fin n → ℕ := fun r ↦ (Finset.univ.filter fun c : cols.erase j ↦ w r c ∈ rows).card
  have hf_inter : ∀ r, f r = (rows ∩ Finset.univ.image (w r)).card := fun r ↦
    Finset.card_bij (fun c _ ↦ w r c)
      (fun c hc ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2,
        Finset.mem_image_of_mem (w r) (Finset.mem_univ c)⟩)
      (fun _ _ _ _ h ↦ hw_inj r h)
      (fun i hi ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).2
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩, rfl⟩)
  have hf_le : ∀ r, f r ≤ rows.card :=
    fun r ↦ hf_inter r ▸ Finset.card_le_card Finset.inter_subset_left
  have hUr_rows : ∀ r, ((U r).filter (· ∈ rows)).card = rows.card - f r := fun r ↦ by
    have hsub : (U r).filter (· ∈ rows) = rows \ Finset.univ.image (w r) := by
      ext i; simp only [U, unusedRows, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    rw [hsub, hf_inter r]
    have := Finset.card_sdiff_add_card_inter rows (Finset.univ.image (w r))
    omega
  let μw : ℝ := ∑ r : Fin n, PU[X r]
  have hμw_eq : μw = ((rows.card : ℝ) * n - ∑ r : Fin n, (f r : ℝ)) / (m : ℝ) := by
    have hint : ∀ r : Fin n, PU[X r] = ((rows.card : ℝ) - (f r : ℝ)) / (m : ℝ) := fun r ↦ by
      have h := integral_piFinset_coord_indicator U hUne r (· ∈ rows)
      change PU[X r] = (((U r).filter (· ∈ rows)).card : ℝ) / ((U r).card : ℝ) at h
      rw [h, hUr_rows r, hUcard r, Nat.cast_sub (hf_le r)]
    dsimp only [μw]
    simp_rw [hint, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hsum_f : ∑ r : Fin n, (f r : ℝ) =
      ∑ c ∈ cols.erase j, (∑ i ∈ rows, sumPermMatrix k n π₀ i c : ℝ) := by
    have hf_eq : ∀ r : Fin n, (f r : ℝ) =
        ∑ c ∈ cols.erase j, if π₀ r c ∈ rows then (1 : ℝ) else 0 := fun r ↦ by
      have h1 : f r = ((cols.erase j).filter fun c ↦ π₀ r c ∈ rows).card :=
        Finset.card_bij (fun c _ ↦ c.1)
          (fun c hc ↦ Finset.mem_filter.mpr ⟨c.2, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
      rw [h1, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun r _ ↦ hf_eq r, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ (sum_rows_sumPermMatrix_eq rows π₀ c).symm
  have hcol_bounds : ∀ c ∈ cols.erase j,
      (1 - δ) * μ₀ ≤ (∑ i ∈ rows, sumPermMatrix k n π₀ i c : ℝ) ∧
      (∑ i ∈ rows, sumPermMatrix k n π₀ i c : ℝ) ≤ (1 + δ) * μ₀ := fun c hc ↦ by
    have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hπ₀.1 c) hc
    rw [colSumEvent_def] at hmem; exact hmem
  have hf_lo : ((cols.card - 1 : ℕ) : ℝ) * ((1 - δ) * μ₀) ≤ ∑ r : Fin n, (f r : ℝ) := by
    rw [hsum_f, ← nsmul_eq_mul, ← Finset.card_erase_of_mem hj, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c hc ↦ (hcol_bounds c hc).1
  have hf_hi : ∑ r : Fin n, (f r : ℝ) ≤ ((cols.card - 1 : ℕ) : ℝ) * ((1 + δ) * μ₀) := by
    rw [hsum_f, ← nsmul_eq_mul, ← Finset.card_erase_of_mem hj, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c hc ↦ (hcol_bounds c hc).2
  have hm_cast : (m : ℝ) = (k : ℝ) - ((cols.card - 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
  have h3t : 3 * ((cols.card - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by omega : 3 * (cols.card - 1) ≤ m)
  have hsn : (rows.card : ℝ) * n = (k : ℝ) * μ₀ := by dsimp only [μ₀]; field_simp
  have hμw_lo : (1 - δ / 3) * μ₀ ≤ μw := by
    rw [hμw_eq, le_div_iff₀ hm_pos, hsn, hm_cast]
    nlinarith [mul_nonneg hδ0 hμ₀_nonneg]
  have hμw_hi : μw ≤ (1 + δ / 3) * μ₀ := by
    rw [hμw_eq, div_le_iff₀ hm_pos, hsn, hm_cast]
    nlinarith [mul_nonneg hδ0 hμ₀_nonneg]
  have hlow := hnc.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ) hXmeas hX01
    (δ := δ / 2) (by linarith)
  have hhigh := hnc.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ) hXmeas hX01
    (δ := δ / 2) (by linarith)
  have hsub : {x : Fin n → Fin k |
      ¬ ((1 - δ) * μ₀ ≤ (∑ r : Fin n, X r x) ∧ (∑ r : Fin n, X r x) ≤ (1 + δ) * μ₀)} ⊆
      {x | ∑ r : Fin n, X r x ≤ (1 - δ / 2) * μw} ∪
      {x | (1 + δ / 2) * μw ≤ ∑ r : Fin n, X r x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · left
      have h1 : (1 - δ) * μ₀ ≤ (1 - δ / 2) * ((1 - δ / 3) * μ₀) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hμw_lo (by linarith : 0 ≤ 1 - δ / 2)
      exact le_of_lt (lt_of_lt_of_le hlt (h1.trans h2))
    · right
      have h1 : (1 + δ / 2) * ((1 + δ / 3) * μ₀) ≤ (1 + δ) * μ₀ := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hμw_hi (by linarith : 0 ≤ 1 + δ / 2)
      exact le_of_lt (lt_of_le_of_lt (h2.trans h1) hgt)
  have hlow_exp : Real.exp (-μw * (δ / 2) ^ 2 / 2) ≤
      Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * μ₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hμw_nonneg : 0 ≤ μw := le_trans (mul_nonneg (by linarith) hμ₀_nonneg) hμw_lo
    nlinarith [sq_nonneg δ]
  have hhigh_exp : Real.exp (-μw * (δ / 2) ^ 2 / (2 + δ / 2)) ≤
      Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * μ₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hrate : δ ^ 2 / 12 ≤ (δ / 2) ^ 2 / (2 + δ / 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < 2 + δ / 2)]; nlinarith [sq_nonneg δ]
    have h1 := mul_le_mul hrate hμw_lo (mul_nonneg (by linarith) hμ₀_nonneg) (by positivity)
    have h2 : -μw * (δ / 2) ^ 2 / (2 + δ / 2) = -(((δ / 2) ^ 2 / (2 + δ / 2)) * μw) := by ring
    linarith
  calc PU.real {x : Fin n → Fin k |
          ¬ ((1 - δ) * μ₀ ≤ (∑ r : Fin n, X r x) ∧ (∑ r : Fin n, X r x) ≤ (1 + δ) * μ₀)}
      ≤ PU.real ({x | ∑ r : Fin n, X r x ≤ (1 - δ / 2) * μw} ∪
          {x | (1 + δ / 2) * μw ≤ ∑ r : Fin n, X r x}) := measureReal_mono hsub
    _ ≤ PU.real {x | ∑ r : Fin n, X r x ≤ (1 - δ / 2) * μw} +
          PU.real {x | (1 + δ / 2) * μw ≤ ∑ r : Fin n, X r x} := measureReal_union_le _ _
    _ ≤ Real.exp (-μw * (δ / 2) ^ 2 / 2) + Real.exp (-μw * (δ / 2) ^ 2 / (2 + δ / 2)) :=
        add_le_add hlow hhigh
    _ ≤ 2 * Real.exp (-(δ ^ 2 / 12) * (1 - δ / 3) * μ₀) := by linarith

/-- Unconditional Chernoff tail bound for the column sum event `colSumEvent`. -/
theorem prob_compl_colSumEvent_le {k n : ℕ} (hk : 1 ≤ k) (rows : Finset (Fin k))
    (j : Fin k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformPermTupleMeasure k n).real (colSumEvent k n rows j δ)ᶜ ≤
      2 * Real.exp (-(δ ^ 2 / 3) * ((rows.card : ℝ) * n / k)) := by
  classical
  let _ : MeasurableSpace (Fin n → Equiv.Perm (Fin k)) := ⊤
  have _ : MeasurableSingletonClass (Fin n → Equiv.Perm (Fin k)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (uniformPermTupleMeasure k n) :=
    uniformPermTupleMeasure_isProbabilityMeasure k n
  let U : Fin n → Finset (Equiv.Perm (Fin k)) := fun _ ↦ Finset.univ
  have hUne : ∀ r, (U r).Nonempty := fun _ ↦ Finset.univ_nonempty
  have hmeas_eq : uniformPermTupleMeasure k n =
      @Measure.uniformOfFinset (Fin n → Equiv.Perm (Fin k)) ⊤ (Fintype.piFinset U) := by
    rw [uniformPermTupleMeasure_def]
    congr 1
  let X : Fin n → (Fin n → Equiv.Perm (Fin k)) → ℝ := fun r π ↦ if π r j ∈ rows then 1 else 0
  have hnc : IsNegativelyCorrelatedBool (uniformPermTupleMeasure k n) X := by
    rw [hmeas_eq]; exact isNegativelyCorrelatedBool_piFinset U hUne (fun _ σ ↦ σ j ∈ rows)
  have hXmeas : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (X r) (uniformPermTupleMeasure k n) :=
    fun _ _ ↦ (measurable_of_countable _).aemeasurable
  have hX01 : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ π, X r π = 0 ∨ X r π = 1 :=
    fun r _ π ↦ by dsimp only [X]; split_ifs <;> simp
  have hint_r : ∀ r : Fin n, (uniformPermTupleMeasure k n)[X r] = (rows.card : ℝ) / (k : ℝ) := by
    intro r; rw [hmeas_eq]
    have h := integral_piFinset_coord_indicator U hUne r (fun σ : Equiv.Perm (Fin k) ↦ σ j ∈ rows)
    change (@Measure.uniformOfFinset (Fin n → Equiv.Perm (Fin k)) ⊤ (Fintype.piFinset U))[X r] =
      (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun σ ↦ σ j ∈ rows).card : ℝ) /
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) at h
    rw [h]
    have hnum : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun σ ↦ σ j ∈ rows).card =
        rows.card * (k - 1).factorial := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun σ ↦ σ j ∈ rows)
        (f := fun σ : Equiv.Perm (Fin k) ↦ σ j) (t := rows)
        (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)]
      have hsum_eq : ∑ i ∈ rows,
          (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter fun σ ↦ σ j ∈ rows).filter
            fun σ ↦ σ j = i).card = ∑ _i ∈ rows, (k - 1).factorial := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.filter_filter]
        convert card_perm_eval_eq j i using 2
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ hi, h2⟩⟩
      rw [hsum_eq, Finset.sum_const, smul_eq_mul]
    have hden : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k * (k - 1).factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact (Nat.mul_factorial_pred (by omega)).symm
    rw [hnum, hden]; push_cast
    exact mul_div_mul_right _ _ (by positivity : ((k - 1).factorial : ℝ) ≠ 0)
  have hμ_eq : ∑ r : Fin n, (uniformPermTupleMeasure k n)[X r] = (rows.card : ℝ) * n / k := by
    simp_rw [hint_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlow := hnc.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ) hXmeas hX01 hδ0
  have hhigh := hnc.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ) hXmeas hX01 hδ0
  rw [hμ_eq] at hlow hhigh
  set μ := (rows.card : ℝ) * n / k
  have hμ_nonneg : 0 ≤ μ := by positivity
  have hsub : (colSumEvent k n rows j δ)ᶜ ⊆
      {π | ∑ r : Fin n, X r π ≤ (1 - δ) * μ} ∪ {π | (1 + δ) * μ ≤ ∑ r : Fin n, X r π} := by
    intro π hπ
    simp only [Set.mem_compl_iff, colSumEvent_def, Set.mem_ofPred_eq, sum_rows_sumPermMatrix_eq,
      not_and_or, not_le] at hπ
    exact hπ.imp le_of_lt le_of_lt
  have hlow_exp : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (-(δ ^ 2 / 3) * μ) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  have hhigh_exp : Real.exp (-μ * δ ^ 2 / (2 + δ)) ≤ Real.exp (-(δ ^ 2 / 3) * μ) := by
    refine Real.exp_le_exp.mpr ?_
    have hrate : δ ^ 2 / 3 ≤ δ ^ 2 / (2 + δ) :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hrate hμ_nonneg
    have h2 : -μ * δ ^ 2 / (2 + δ) = -(μ * (δ ^ 2 / (2 + δ))) := by ring
    linarith
  calc (uniformPermTupleMeasure k n).real (colSumEvent k n rows j δ)ᶜ
      ≤ (uniformPermTupleMeasure k n).real
          ({π | ∑ r : Fin n, X r π ≤ (1 - δ) * μ} ∪ {π | (1 + δ) * μ ≤ ∑ r : Fin n, X r π}) :=
        measureReal_mono hsub
    _ ≤ (uniformPermTupleMeasure k n).real {π | ∑ r : Fin n, X r π ≤ (1 - δ) * μ} +
        (uniformPermTupleMeasure k n).real {π | (1 + δ) * μ ≤ ∑ r : Fin n, X r π} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-μ * δ ^ 2 / 2) + Real.exp (-μ * δ ^ 2 / (2 + δ)) := add_le_add hlow hhigh
    _ ≤ 2 * Real.exp (-(δ ^ 2 / 3) * μ) := by linarith


end ColumnEventsAndClaims

end Papers.arxiv_2110_05230

end
