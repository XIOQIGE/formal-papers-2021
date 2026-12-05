module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.Deterministic
public import Papers.arxiv_2112_04244.MultiDimFFT
import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color Coding, Balls-into-Bins Concentration, and Algorithms 4 & 8

Formalizes Section 3.2.1 (`Small cardinality solutions`, Algorithm 4 `ColorCoding` at
`main.tex` L416–435, Lemma at L437–439), the balls-into-bins Chernoff bound used in
Section 3.2.2 (`main.tex` L489, citing Bringmann 2017 Claim 3.3), and Algorithm 8
(`CardColorCoding`, `main.tex` L677–703) of Antonopoulos, Pagourtzis, Petsalakis, and
Vasilakis, *Faster Algorithms for $k$-Subset Sum and Variations* (`arXiv:2112.04244`,
`main.tex`).

## Formalization Note (Discrepancy 1)

Algorithm 4 (`main.tex` L426) partitions `Z` into `c^2` buckets and lifts each bucket `Z_i`
into `Z'_i = (Z_i × {0}^{k-1}) ∪ ... ∪ ({0}^{k-1} × Z_i)`, choosing at most one element per
bucket across all `k` coordinates simultaneously. Consequently, splitting each `Y_j` individually
is insufficient; the *union* `Y_1 ∪ ... ∪ Y_k` (of size up to `k * c`) must be split. When
`1 ≤ c < k` (e.g. `k = 2, c = 1`), any tuple returned by literal `c^2`-bucket `ColorCoding`
uses at most `c^2 < k * c` elements, so `colorCodingOrig` fails with probability `1`
(`colorCodingOrig_prob_zero_of_lt`, `colorCodingOrig_fails_counterexample`).

The sharp repair partitions `Z` into `(k * c)^2` buckets (still `O_k(c^2)` for fixed `k`),
guaranteeing union-splitting probability `≥ 1/2` per trial and achieving the exact stated
`O(c^2 log(1/δ) t^k log t)` (and `O(c^{k+2} log(1/δ) t^k log t)` for `CardColorCoding`)
complexity with probability `≥ 1 - δ` (`lemma_colorCoding`, `lemma_cardColorCoding`).

## Main definitions

* `uniformHashPMF`, `repeatedHashPMF`: independent uniform random bucket assignments.
* `bucket`, `Splits`: bucket partition and union-splitting predicate.
* `colorCodingTrial`, `colorCodingRun`, `colorCoding`, `colorCodingOrig`: repaired and
  literal Algorithm 4 programs in `FreeM (ArithQuery ℂ)`.
* `cardColorCodingTrial`, `cardColorCodingRun`, `cardColorCoding`: repaired Algorithm 8
  programs in `FreeM (ArithQuery ℂ)`.

## Main results

* `prob_splits_ge_half`: union-splitting probability `≥ 1/2` when `|U|^2 ≤ B`.
* `prob_bucket_card_ge_le`, `prob_bucket_card_ge_le_pow_five`: Chernoff balls-into-bins
  load bound (`main.tex` L489, Bringmann Claim 3.3) proved via
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
* `colorCodingOrig_prob_zero_of_lt`, `colorCodingOrig_fails_counterexample`: standard-axiom
  counterexamples to literal `c^2`-bucket `ColorCoding`.
* `lemma_colorCoding`, `lemma_cardColorCoding`: soundness, `≥ 1 - δ` success probability,
  and exact `O(c^2 log(1/δ) t^k log t)` / `O(c^{k+2} log(1/δ) t^k log t)` query bounds.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Probability.PMF
open scoped ENNReal

/-! ### Uniform random partitions and buckets -/

/-- Independent uniform random assignment `h : Z → Fin B` (`main.tex` L388, L473). -/
noncomputable def uniformHashPMF (Z : Finset ℕ) (B : ℕ) [NeZero B] : PMF (Z → Fin B) :=
  Cslib.Probability.PMF.pi fun _ : Z ↦ uniformOfFintype (Fin B)

/-- `r` independent repetitions of `uniformHashPMF Z B`. -/
noncomputable def repeatedHashPMF (Z : Finset ℕ) (B r : ℕ) [NeZero B] :
    PMF (Fin r → Z → Fin B) :=
  Cslib.Probability.PMF.pi fun _ : Fin r ↦ uniformHashPMF Z B

/-- `uniformHashPMF Z B` coincides with `uniformOfFintype (Z → Fin B)`. -/
theorem uniformHashPMF_eq_uniformOfFintype (Z : Finset ℕ) (B : ℕ) [NeZero B] :
    uniformHashPMF Z B = uniformOfFintype (Z → Fin B) := by
  ext h
  simp only [uniformHashPMF, Cslib.Probability.PMF.pi_apply, uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, ENNReal.inv_pow]

/-- The `b`-th bucket `{z ∈ Z | h z = b}` of a partition `h : Z → Fin B`. -/
def bucket (Z : Finset ℕ) {B : ℕ} (h : Z → Fin B) (b : Fin B) : Finset ℕ :=
  (Z.attach.filter fun z ↦ h z = b).image Subtype.val

/-- Membership characterization for `bucket`. -/
theorem mem_bucket {Z : Finset ℕ} {B : ℕ} {h : Z → Fin B} {b : Fin B} {x : ℕ} :
    x ∈ bucket Z h b ↔ ∃ hx : x ∈ Z, h ⟨x, hx⟩ = b := by
  simp only [bucket, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, hfa, hax⟩ ↦ ⟨hax ▸ ha, by subst hax; exact hfa⟩,
    fun ⟨hx, hfx⟩ ↦ ⟨x, hx, hfx, rfl⟩⟩

/-- Every bucket is a subset of `Z`. -/
theorem bucket_subset (Z : Finset ℕ) {B : ℕ} (h : Z → Fin B) (b : Fin B) :
    bucket Z h b ⊆ Z :=
  fun _ hx ↦ (mem_bucket.mp hx).1

/-- Distinct buckets are pairwise disjoint. -/
theorem disjoint_bucket (Z : Finset ℕ) {B : ℕ} (h : Z → Fin B) {b₁ b₂ : Fin B}
    (hne : b₁ ≠ b₂) : Disjoint (bucket Z h b₁) (bucket Z h b₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hx, h1⟩ := mem_bucket.mp hx₁
  obtain ⟨_, h2⟩ := mem_bucket.mp hx₂
  exact hne (h1.symm.trans h2)

/-- The union of all buckets recovers `Z`. -/
theorem biUnion_bucket (Z : Finset ℕ) {B : ℕ} (h : Z → Fin B) :
    Finset.univ.biUnion (bucket Z h) = Z := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_bucket]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨h ⟨x, hx⟩, hx, rfl⟩⟩

/-- A partition `h : Z → Fin B` *splits* a subset `U ⊆ Z` if no two distinct elements of `U`
land in the same bucket (`main.tex` L389). -/
def Splits (Z : Finset ℕ) {B : ℕ} (h : Z → Fin B) (U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ (hx : x ∈ Z) (hy : y ∈ Z), h ⟨x, hx⟩ = h ⟨y, hy⟩ → x = y

/-- Pairwise collision probability for two distinct elements `u ≠ v` in `Z` is `1 / B`. -/
theorem prob_pair_collision_eq (Z : Finset ℕ) {B : ℕ} [NeZero B] {u v : Z} (huv : u ≠ v) :
    ((uniformHashPMF Z B).toOuterMeasure {h : Z → Fin B | h u = h v}).toReal = 1 / (B : ℝ) := by
  classical
  let e : Fin 2 ↪ Z := ⟨fun i ↦ if i.val = 0 then u else v, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact absurd hij huv
    · exact absurd hij.symm huv⟩
  let pull : (Z → Fin B) → (Fin 2 → Fin B) := fun h i ↦ h (e i)
  have hmap : (uniformHashPMF Z B).map pull = uniformOfFintype (Fin 2 → Fin B) := by
    rw [uniformHashPMF_eq_uniformOfFintype]
    exact uniformOfFintype_pi_map_comp_embedding e
  have hevent : {h : Z → Fin B | h u = h v} = pull ⁻¹' {f : Fin 2 → Fin B | f 0 = f 1} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pull, e]
    rfl
  rw [hevent, ← PMF.toOuterMeasure_map_apply, hmap, toOuterMeasure_uniformOfFintype_toReal]
  have hcard_filter : (Finset.univ.filter fun f : Fin 2 → Fin B ↦ f 0 = f 1).card = B := by
    refine Finset.card_bij (fun f _ ↦ f 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans
      (by simp only [Finset.card_univ, Fintype.card_fin])
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [mem_filter] at hf₁ hf₂
      funext i
      fin_cases i
      · exact heq
      · exact hf₁.2.symm.trans (heq.trans hf₂.2)
    · intro b _
      refine ⟨fun _ ↦ b, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hfilt_eq : (Finset.univ.filter fun x : Fin 2 → Fin B ↦
      x ∈ {f : Fin 2 → Fin B | f 0 = f 1}) =
      Finset.univ.filter fun f : Fin 2 → Fin B ↦ f 0 = f 1 := by
    ext f; simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hfilt_eq, hcard_filter, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    sq]
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  field_simp

/-- Number of strictly ordered pairs in `U` equals `U.card * (U.card - 1) / 2` (doubled form). -/
private theorem two_mul_card_lt_pairs (U : Finset ℕ) :
    2 * (U.offDiag.filter fun p ↦ p.1 < p.2).card = U.card * (U.card - 1) := by
  have hgt : (U.offDiag.filter fun p ↦ p.2 < p.1).card =
      (U.offDiag.filter fun p ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_offDiag] at hp
      exact ⟨(b, a), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, rfl⟩
  have hdisj : Disjoint (U.offDiag.filter fun p ↦ p.1 < p.2)
      (U.offDiag.filter fun p ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_filter] at h1 h2
    omega
  have hunion : (U.offDiag.filter fun p ↦ p.1 < p.2) ∪ (U.offDiag.filter fun p ↦ p.2 < p.1) =
      U.offDiag := by
    ext ⟨a, b⟩
    simp only [mem_union, mem_filter, mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb, hne⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb, hne⟩, h⟩
  have hoff_card : U.offDiag.card = U.card * U.card - U.card := by
    have hdiag_disj : Disjoint U.diag U.offDiag := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [mem_diag] at h1; rw [mem_offDiag] at h2
      exact h2.2.2 h1.2
    have hdiag_union : U.diag ∪ U.offDiag = U ×ˢ U := by
      ext ⟨a, b⟩
      simp only [mem_union, mem_diag, mem_offDiag, mem_product]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨ha, hb, _⟩)
        · exact ⟨ha, ha⟩
        · exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩
        by_cases h : a = b
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, hb, h⟩
    have hdiag_card : U.diag.card = U.card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_diag.mp hp).1) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((mem_diag.mp hp₁).2.symm.trans (heq.trans (mem_diag.mp hp₂).2))
      · intro a ha; exact ⟨(a, a), mem_diag.mpr ⟨ha, rfl⟩, rfl⟩
    have hcard_u := Finset.card_union_of_disjoint hdiag_disj
    rw [hdiag_union, Finset.card_product, hdiag_card] at hcard_u
    omega
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hgt, hoff_card] at htot
  have hsq : U.card * U.card - U.card = U.card * (U.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ`. -/
theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  have h1 : p.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p.toOuterMeasure (E i) :=
    MeasureTheory.measure_biUnion_finset_le s E
  have hfin : ∑ i ∈ s, p.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top p (E i)
  calc (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal
      ≤ (∑ i ∈ s, p.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hfin h1
    _ = ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top p (E i)

/-- Union bound for splitting failure: `Pr[¬ Splits Z h U] ≤ |U|(|U|-1) / (2 B)`. -/
theorem prob_not_splits_le (Z : Finset ℕ) {B : ℕ} [NeZero B] {U : Finset ℕ} (hUZ : U ⊆ Z) :
    ((uniformHashPMF Z B).toOuterMeasure {h : Z → Fin B | ¬ Splits Z h U}).toReal ≤
      (U.card * (U.card - 1) : ℝ) / (2 * (B : ℝ)) := by
  classical
  let pairs := U.offDiag.filter fun p ↦ p.1 < p.2
  have hcov : {h : Z → Fin B | ¬ Splits Z h U} ⊆
      ⋃ p ∈ pairs, {h : Z → Fin B |
        ∃ (h1 : p.1 ∈ Z) (h2 : p.2 ∈ Z), h ⟨p.1, h1⟩ = h ⟨p.2, h2⟩} := by
    intro h hh
    simp only [Set.mem_ofPred_eq, Splits] at hh
    push Not at hh
    obtain ⟨x, hxU, y, hyU, hxZ, hyZ, heq, hne⟩ := hh
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxU, hyU, hne⟩, hlt⟩, hxZ, hyZ, heq⟩
    · exact ⟨(y, x), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hyU, hxU, hne.symm⟩, hgt⟩,
        hyZ, hxZ, heq.symm⟩
  have hmono : ((uniformHashPMF Z B).toOuterMeasure {h : Z → Fin B | ¬ Splits Z h U}).toReal ≤
      ((uniformHashPMF Z B).toOuterMeasure (⋃ p ∈ pairs,
        {h : Z → Fin B | ∃ (h1 : p.1 ∈ Z) (h2 : p.2 ∈ Z), h ⟨p.1, h1⟩ = h ⟨p.2, h2⟩})).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hcov)
  refine hmono.trans ((toOuterMeasure_biUnion_toReal_le _ _ _).trans ?_)
  have hterm : ∀ p ∈ pairs,
      ((uniformHashPMF Z B).toOuterMeasure
        {h : Z → Fin B | ∃ (h1 : p.1 ∈ Z) (h2 : p.2 ∈ Z), h ⟨p.1, h1⟩ = h ⟨p.2, h2⟩}).toReal =
        1 / (B : ℝ) := by
    intro p hp
    have hp' := mem_offDiag.mp (mem_filter.mp hp).1
    have h1Z : p.1 ∈ Z := hUZ hp'.1
    have h2Z : p.2 ∈ Z := hUZ hp'.2.1
    have hne : (⟨p.1, h1Z⟩ : Z) ≠ ⟨p.2, h2Z⟩ := fun h ↦ hp'.2.2 (congr_arg Subtype.val h)
    have hset : {h : Z → Fin B | ∃ (h1 : p.1 ∈ Z) (h2 : p.2 ∈ Z), h ⟨p.1, h1⟩ = h ⟨p.2, h2⟩} =
        {h : Z → Fin B | h ⟨p.1, h1Z⟩ = h ⟨p.2, h2Z⟩} := by
      ext h; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, he⟩ ↦ he, fun he ↦ ⟨h1Z, h2Z, he⟩⟩
    rw [hset]
    exact prob_pair_collision_eq Z hne
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcards : (2 : ℝ) * (pairs.card : ℝ) = (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_lt_pairs U
  have hB : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hsub : ((U.card - 1 : ℕ) : ℝ) ≤ (U.card : ℝ) - 1 ∨ U.card = 0 := by
    rcases eq_or_ne U.card 0 with h0 | hne
    · exact Or.inr h0
    · left; rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one]
  rcases hsub with hle | h0
  · have hpair_eq : (pairs.card : ℝ) = (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) / 2 := by linarith
    rw [hpair_eq]
    have hnum : (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    calc (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) / 2 * (1 / (B : ℝ))
        = (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) / (2 * (B : ℝ)) := by ring
      _ ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) / (2 * (B : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  · have hp0 : pairs.card = 0 := by
      have h2 := two_mul_card_lt_pairs U
      change 2 * pairs.card = U.card * (U.card - 1) at h2
      rw [h0] at h2
      omega
    simp only [hp0, h0, Nat.cast_zero, zero_mul, zero_div, le_refl]

/-- Whenever `|U|^2 ≤ B` (`1 ≤ B`), a uniform random partition splits `U` with probability
at least `1 / 2`. -/
theorem prob_splits_ge_half (Z : Finset ℕ) {B : ℕ} [NeZero B] {U : Finset ℕ}
    (hUZ : U ⊆ Z) (hB : U.card ^ 2 ≤ B) :
    (1 : ℝ) / 2 ≤ ((uniformHashPMF Z B).toOuterMeasure {h : Z → Fin B | Splits Z h U}).toReal := by
  have hcompl := toOuterMeasure_toReal_add_compl (uniformHashPMF Z B)
    {h : Z → Fin B | Splits Z h U}
  have hfail := prob_not_splits_le Z (B := B) hUZ
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hle_half : (U.card * (U.card - 1) : ℝ) / (2 * (B : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (U.card : ℝ) ^ 2 ≤ (B : ℝ) := by exact_mod_cast hB
    have h0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hset : ({h : Z → Fin B | Splits Z h U}ᶜ : Set (Z → Fin B)) =
      {h : Z → Fin B | ¬ Splits Z h U} := rfl
  rw [hset] at hcompl
  linarith

/-! ### Independent repetition amplification -/

/-- Exact failure probability of `r` independent trials of an event under
`Cslib.Probability.PMF.pi`. -/
theorem prob_pi_forall_not_eq_pow {α : Type*} [Finite α] (p : PMF α) (E : Set α) (r : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin r ↦ p)).toOuterMeasure
      {xs : Fin r → α | ∀ j, xs j ∉ E}).toReal = ((p.toOuterMeasure Eᶜ).toReal) ^ r := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  refine (Finset.sum_congr
      (g := fun xs : Fin r → α ↦ ∏ j : Fin r, if xs j ∈ Eᶜ then (p (xs j)).toReal else 0)
      rfl fun xs _ ↦ ?_).trans ?_
  · by_cases hxs : ∀ j : Fin r, xs j ∉ E
    · have hmem : xs ∈ {ys : Fin r → α | ∀ j, ys j ∉ E} := hxs
      simp only [hmem, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : xs j ∈ Eᶜ := hxs j
      simp only [hj, ↓reduceIte]
    · have hnot : xs ∉ {ys : Fin r → α | ∀ j, ys j ∉ E} := hxs
      simp only [hnot, ↓reduceIte]
      push Not at hxs
      obtain ⟨j₀, hj₀⟩ := hxs
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hj : xs j₀ ∉ Eᶜ := fun h ↦ h hj₀
      simp only [hj, ↓reduceIte]
  · rw [← Fintype.prod_sum (fun (_ : Fin r) (a : α) ↦ if a ∈ Eᶜ then (p a).toReal else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : a ∈ Eᶜ <;> simp [h]

/-- Number of repetitions `r = max 1 ⌈log₂(1 / δ)⌉` for `ColorCoding` amplification. -/
noncomputable def colorCodingReps (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / δ) / Real.log 2))

/-- `(1 / 2)^r ≤ δ` for `r = colorCodingReps δ` and `0 < δ`. -/
theorem half_pow_colorCodingReps_le {δ : ℝ} (hδ : 0 < δ) :
    ((1 : ℝ) / 2) ^ colorCodingReps δ ≤ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : Real.log (1 / δ) / Real.log 2 ≤ (colorCodingReps δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hmul : Real.log (1 / δ) ≤ (colorCodingReps δ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hr
  have hexp : 1 / δ ≤ (2 : ℝ) ^ colorCodingReps δ := by
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((colorCodingReps δ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (2 : ℝ) ^ (colorCodingReps δ : ℝ) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ = (2 : ℝ) ^ colorCodingReps δ := Real.rpow_natCast 2 _
  rw [one_div, inv_pow, ← one_div]
  rw [div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ hδ).mp hexp
  linarith

/-- Upper bound `colorCodingReps δ ≤ Real.log (1 / δ) / Real.log 2 + 2` for `0 < δ ≤ 1`. -/
theorem colorCodingReps_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (colorCodingReps δ : ℝ) ≤ Real.log (1 / δ) / Real.log 2 + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hdiv_nonneg : 0 ≤ Real.log (1 / δ) / Real.log 2 := div_nonneg hlog_nonneg hlog2.le
  rw [colorCodingReps, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  exact (Nat.ceil_lt_add_one hdiv_nonneg).le.trans (by linarith)

/-! ### Chernoff balls-into-bins load bound (`main.tex` L489, Bringmann Claim 3.3) -/

/-- **Balls-into-bins Chernoff bound (`main.tex` L489, Bringmann 2017 Claim 3.3)**:
If `Y ⊆ Z` is partitioned uniformly into `m ≥ 1` buckets and `(Y.card : ℝ) / m ≤ μ`, then
for any fixed bucket `b : Fin m`, `Pr[6 * μ ≤ |Y ∩ Z_b|] ≤ exp(-(25 / 7 * μ))`.
Proved directly from `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`. -/
theorem prob_bucket_card_ge_le (Z : Finset ℕ) {m : ℕ} [NeZero m] {Y : Finset ℕ} (hYZ : Y ⊆ Z)
    (b : Fin m) {μ : ℝ} (hμ : (Y.card : ℝ) / (m : ℝ) ≤ μ) :
    ((uniformHashPMF Z m).toOuterMeasure
      {h : Z → Fin m | 6 * μ ≤ ((Y ∩ bucket Z h b).card : ℝ)}).toReal ≤
      Real.exp (-(25 / 7 * μ)) := by
  classical
  let score : Z → Fin m → ℝ := fun z x ↦ if z.1 ∈ Y ∧ x = b then 1 else 0
  have hscore : ∀ z x, x ∈ (uniformOfFintype (Fin m)).support → score z x ∈ Set.Icc 0 1 := by
    intro z x _
    simp only [score, Set.mem_Icc]
    split_ifs <;> norm_num
  have hmean : ∑ z : Z, ∑ x : Fin m, ((uniformOfFintype (Fin m)) x).toReal * score z x ≤ μ := by
    have hinner : ∀ z : Z,
        ∑ x : Fin m, ((uniformOfFintype (Fin m)) x).toReal * score z x =
          if z.1 ∈ Y then (1 : ℝ) / (m : ℝ) else 0 := by
      intro z
      by_cases hz : z.1 ∈ Y
      · simp only [hz, true_and, score, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, mul_one, uniformOfFintype_apply, Fintype.card_fin,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        · intro x _ hxb; simp only [hxb, ↓reduceIte, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · simp only [hz, false_and, score, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hinner]
    have hsum : ∑ z : Z, (if z.1 ∈ Y then (1 : ℝ) / (m : ℝ) else 0) =
        (Y.card : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      have hcard : (Finset.univ.filter fun z : Z ↦ z.1 ∈ Y).card = Y.card := by
        refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ (mem_filter.mp hz).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, hYZ hy⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩)
      exact_mod_cast hcard
    rw [hsum]
    exact hμ
  have hcard_eq : ∀ h : Z → Fin m,
      ((Y ∩ bucket Z h b).card : ℝ) = ∑ z : Z, score z (h z) := by
    intro h
    simp only [score]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun y hy ↦ ⟨y, hYZ (mem_inter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      rw [mem_inter, mem_bucket] at hy
      obtain ⟨hyY, _, hb_eq⟩ := hy
      exact mem_filter.mpr ⟨mem_univ _, hyY, hb_eq⟩
    · intro _ _ _ _ heq; exact congr_arg Subtype.val heq
    · intro z hz
      rw [mem_filter] at hz
      exact ⟨z.1, mem_inter.mpr ⟨hz.2.1, mem_bucket.mpr ⟨z.2, hz.2.2⟩⟩, rfl⟩
  have hset : {h : Z → Fin m | 6 * μ ≤ ((Y ∩ bucket Z h b).card : ℝ)} =
      {h : Z → Fin m | (1 + 5) * μ ≤ ∑ z : Z, score z (h z)} := by
    ext h; simp only [Set.mem_ofPred_eq, hcard_eq h]; norm_num
  rw [hset]
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Z ↦ uniformOfFintype (Fin m)) score hscore hmean (by norm_num : (0 : ℝ) ≤ 5)
  simpa only [uniformHashPMF, show (5 : ℝ) ^ 2 * μ / (2 + 5) = 25 / 7 * μ by ring] using hch

/-- Because `25 / 7 > 5 * log 2`, for `1 ≤ R` we have
`exp(-(25 / 7 * (log R / log 2))) ≤ R⁻¹ ^ 5`. -/
theorem exp_neg_25_div_7_le_inv_pow_five {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (-(25 / 7 * (Real.log R / Real.log 2))) ≤ R⁻¹ ^ 5 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h5log2 : 5 * Real.log 2 ≤ 25 / 7 := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hexp_le : -(25 / 7 * (Real.log R / Real.log 2)) ≤ -(5 * Real.log R) := by
    have h1 : 5 * Real.log R ≤ 25 / 7 * (Real.log R / Real.log 2) := by
      have : 5 * Real.log R = (5 * Real.log 2) * (Real.log R / Real.log 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h5log2 (div_nonneg hlogR hlog2_pos.le)
    linarith
  calc Real.exp (-(25 / 7 * (Real.log R / Real.log 2)))
      ≤ Real.exp (-(5 * Real.log R)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log (R⁻¹ ^ 5)) := by
        congr 1
        rw [Real.log_pow, Real.log_inv]
        ring
    _ = R⁻¹ ^ 5 := Real.exp_log (by positivity)

/-! ### Algorithm 4 (`ColorCoding`) — repaired and literal (`main.tex` L416–453) -/

/-- Fold combining buckets `0, ..., m - 1` of a partition `h : Z → Fin B` via `mdFftSumset`
(`main.tex` Algorithm 4, L427–430). -/
noncomputable def colorCodingTrialFold (k : ℕ) (Z : Finset ℕ) (t B : ℕ) (h : Z → Fin B) :
    ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))
  | 0 => pure {0}
  | j + 1 =>
    if hj : j < B then do
      let acc ← colorCodingTrialFold k Z t B h j
      mdFftSumset (fun _ : Fin k ↦ t) acc (setLift k (bucket Z h ⟨j, hj⟩))
    else
      colorCodingTrialFold k Z t B h j

/-- One repetition of `ColorCoding` for a given bucket assignment `h : Z → Fin B`. -/
noncomputable def colorCodingTrial (k : ℕ) (Z : Finset ℕ) (t B : ℕ) (h : Z → Fin B) :
    FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) :=
  colorCodingTrialFold k Z t B h B

/-- Union of `r` trials `hs : Fin r → Z → Fin B` in `FreeM (ArithQuery ℂ)`. -/
noncomputable def colorCodingRun (k : ℕ) (Z : Finset ℕ) (t B : ℕ) :
    (r : ℕ) → (Fin r → Z → Fin B) → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))
  | 0, _ => pure ∅
  | r + 1, hs => do
    let sRest ← colorCodingRun k Z t B r (hs ∘ Fin.succ)
    let s0 ← colorCodingTrial k Z t B (hs 0)
    pure (s0 ∪ sRest)

/-- Number of buckets `(k * c)^2` in repaired `ColorCoding` (at least `1`). -/
def colorCodingBuckets (k c : ℕ) : ℕ := max 1 ((k * c) ^ 2)

/-- `NeZero` instance for `colorCodingBuckets k c`. -/
instance instNeZeroColorCodingBuckets (k c : ℕ) : NeZero (colorCodingBuckets k c) :=
  ⟨by simp only [colorCodingBuckets]; omega⟩

/-- **Repaired Algorithm 4 (`ColorCoding`, `main.tex` L416–435)**: uses `(k * c)^2` buckets
and `r = colorCodingReps δ` repetitions so the *union* `Y_1 ∪ ... ∪ Y_k` is split with
probability `≥ 1/2` per trial and `≥ 1 - δ` overall. -/
noncomputable def colorCoding (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c)) :
    FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) :=
  colorCodingRun k Z t (colorCodingBuckets k c) (colorCodingReps δ) hs

/-- Output distribution of repaired `colorCoding` evaluated under the honest oracle. -/
noncomputable def colorCodingLaw (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    PMF (Finset (Fin k → ℕ)) :=
  (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).map
    fun hs ↦ (colorCoding k Z t c δ hs).eval honest

/-- Unfolding identity for `colorCodingLaw`. -/
theorem colorCodingLaw_eq (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    colorCodingLaw k Z t c δ =
      (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).map
        fun hs ↦ (colorCoding k Z t c δ hs).eval honest := by
  rfl

/-- Soundness + total-element-count invariant for `colorCodingTrialFold`:
every produced tuple `v` comes from `k` pairwise disjoint subsets of the first `m` buckets
with at most `m` elements in total across all `k` subsets combined. -/
theorem colorCodingTrialFold_sound (k : ℕ) (Z : Finset ℕ) (t B : ℕ) (h : Z → Fin B) :
    ∀ m : ℕ, ∀ v ∈ (colorCodingTrialFold k Z t B h m).eval honest,
      (∃ Y : Fin k → Finset ℕ,
        (∀ i, Y i ⊆ (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)) ∧
        Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
        (∀ i, (Y i).sum id = v i) ∧
        (∑ i : Fin k, (Y i).card) ≤ m) ∧
      ∀ i, v i ≤ t
  | 0, v, hv => by
    simp only [colorCodingTrialFold, FreeM.eval_pure, mem_singleton] at hv
    subst hv
    refine ⟨⟨fun _ ↦ ∅, fun _ ↦ empty_subset _, fun _ _ _ ↦ disjoint_empty_left _,
      fun _ ↦ sum_empty, by simp only [card_empty, Finset.sum_const_zero, le_refl]⟩,
      fun _ ↦ Nat.zero_le t⟩
  | m + 1, v, hv => by
    classical
    rw [colorCodingTrialFold] at hv
    split_ifs at hv with hm
    · simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset] at hv
      obtain ⟨⟨x, hx, y, hy, rfl⟩, hle⟩ := hv
      have hU_sub : (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h) ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun b hb ↦ by
          rw [mem_filter] at hb ⊢; exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩)
      have hB_sub : bucket Z h ⟨m, hm⟩ ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self m⟩)
      have hdisj : Disjoint
          ((Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h))
          (bucket Z h ⟨m, hm⟩) := by
        rw [Finset.disjoint_biUnion_left]
        intro b hb
        rw [mem_filter] at hb
        exact disjoint_bucket Z h (fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp only at this; omega)
      have hx' : ∃ Y : Fin k → Finset ℕ,
          (∀ i, Y i ⊆ (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)) ∧
          Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
          (∀ i, (Y i).sum id = x i) ∧ (∑ i : Fin k, (Y i).card) ≤ m := by
        rcases mem_insert.mp hx with rfl | hx_mem
        · exact ⟨fun _ ↦ ∅, fun _ ↦ empty_subset _, fun _ _ _ ↦ disjoint_empty_left _,
            fun _ ↦ sum_empty, by simp only [card_empty, Finset.sum_const_zero, Nat.zero_le]⟩
        · exact (colorCodingTrialFold_sound k Z t B h m x hx_mem).1
      have hy' : ∃ W : Fin k → Finset ℕ,
          (∀ i, W i ⊆ bucket Z h ⟨m, hm⟩) ∧
          Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
          (∀ i, (W i).sum id = y i) ∧ (∑ i : Fin k, (W i).card) ≤ 1 := by
        rw [insert_eq_of_mem (zero_mem_setLift k _)] at hy
        rcases mem_setLift_iff.mp hy with rfl | ⟨s, hs, i₀, rfl⟩
        · exact ⟨fun _ ↦ ∅, fun _ ↦ empty_subset _, fun _ _ _ ↦ disjoint_empty_left _,
            fun _ ↦ sum_empty, by simp only [card_empty, Finset.sum_const_zero, Nat.zero_le]⟩
        · refine ⟨fun i ↦ if i = i₀ then {s} else ∅, fun i ↦ ?_, fun i j hij ↦ ?_,
            fun i ↦ ?_, ?_⟩
          · dsimp only; split_ifs <;> simp [hs]
          · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
            · exact absurd (hi.trans hj.symm) hij
            · simp [hi, hj]
            · simp [hi, hj]
            · simp [hi, hj]
          · simp only [Pi.single_apply]; split_ifs <;> simp
          · rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, card_singleton, le_refl]
            · intro i _ hi; simp only [hi, ↓reduceIte, card_empty]
            · intro h; exact absurd (mem_univ i₀) h
      obtain ⟨Y, hYsub, hYdisj, hYsum, hYcard⟩ := hx'
      obtain ⟨W, hWsub, hWdisj, hWsum, hWcard⟩ := hy'
      refine ⟨⟨fun i ↦ Y i ∪ W i, fun i ↦ union_subset ((hYsub i).trans hU_sub)
        ((hWsub i).trans hB_sub), ?_, fun i ↦ ?_, ?_⟩, hle⟩
      · intro i j hij
        rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
        exact ⟨⟨hYdisj hij, hdisj.mono (hYsub i) (hWsub j)⟩,
          ⟨hdisj.symm.mono (hWsub i) (hYsub j), hWdisj hij⟩⟩
      · rw [sum_union (hdisj.mono (hYsub i) (hWsub i)), hYsum i, hWsum i, Pi.add_apply]
      · calc ∑ i : Fin k, (Y i ∪ W i).card
            = ∑ i : Fin k, ((Y i).card + (W i).card) :=
              Finset.sum_congr rfl fun i _ ↦ card_union_of_disjoint (hdisj.mono (hYsub i) (hWsub i))
          _ = (∑ i : Fin k, (Y i).card) + ∑ i : Fin k, (W i).card := Finset.sum_add_distrib
          _ ≤ m + 1 := Nat.add_le_add hYcard hWcard
    · obtain ⟨⟨Y, hYsub, hYdisj, hYsum, hYcard⟩, hle⟩ :=
        colorCodingTrialFold_sound k Z t B h m v hv
      have hU_sub : (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h) ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun b hb ↦ by
          rw [mem_filter] at hb ⊢; exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩)
      exact ⟨⟨Y, fun i ↦ (hYsub i).trans hU_sub, hYdisj, hYsum, hYcard.trans (Nat.le_succ m)⟩, hle⟩

/-- One-sided soundness of `colorCodingTrial`: every output tuple corresponds to `k` disjoint
subsets of `Z` of total cardinality `≤ B` and sums `≤ t`. -/
theorem colorCodingTrial_sound (k : ℕ) (Z : Finset ℕ) (t B : ℕ) (h : Z → Fin B)
    {v : Fin k → ℕ} (hv : v ∈ (colorCodingTrial k Z t B h).eval honest) :
    (∃ Y : Fin k → Finset ℕ,
      (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, (Y i).sum id = v i) ∧ (∑ i : Fin k, (Y i).card) ≤ B) ∧
    ∀ i, v i ≤ t := by
  obtain ⟨⟨Y, hYsub, hYdisj, hYsum, hYcard⟩, hle⟩ :=
    colorCodingTrialFold_sound k Z t B h B v hv
  refine ⟨⟨Y, fun i ↦ (hYsub i).trans ?_, hYdisj, hYsum, hYcard⟩, hle⟩
  exact Finset.biUnion_subset.mpr fun b _ ↦ bucket_subset Z h b

/-- Completeness of `colorCodingTrial`: whenever `h` splits the union `⋃_i Y_i`,
the target tuple `(Σ(Y_0), ..., Σ(Y_{k-1}))` belongs to the output of `colorCodingTrial`. -/
theorem colorCodingTrial_complete {k : ℕ} {Z : Finset ℕ} {t B : ℕ} {h : Z → Fin B}
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hsum : ∀ i, (Y i).sum id ≤ t)
    (hsplit : Splits Z h (Finset.univ.biUnion Y)) :
    (fun i ↦ (Y i).sum id) ∈ (colorCodingTrial k Z t B h).eval honest := by
  classical
  have hfold : ∀ m ≤ B,
      (fun i ↦ (Y i ∩ (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion
        (bucket Z h)).sum id) ∈ (colorCodingTrialFold k Z t B h m).eval honest := by
    intro m hm
    induction m with
    | zero =>
      simp only [colorCodingTrialFold, FreeM.eval_pure, mem_singleton, Nat.not_lt_zero,
        filter_false, biUnion_empty, inter_empty, sum_empty]
      rfl
    | succ m ih =>
      have hmB : m < B := hm
      have ih' := ih (Nat.le_of_lt hmB)
      rw [colorCodingTrialFold]
      simp only [hmB, ↓reduceDIte, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset]
      let pref := (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)
      let curr := bucket Z h ⟨m, hmB⟩
      have hunion : (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) =
          pref ∪ curr := by
        ext x
        simp only [pref, curr, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, hxb⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
          · exact Or.inl ⟨b, hlt, hxb⟩
          · right; have hb_eq : b = ⟨m, hmB⟩ := Fin.ext heq; rwa [← hb_eq]
        · rintro (⟨b, hb, hxb⟩ | hxc)
          · exact ⟨b, Nat.lt_succ_of_lt hb, hxb⟩
          · exact ⟨⟨m, hmB⟩, Nat.lt_succ_self m, hxc⟩
      have hdisj_pc : Disjoint pref curr := by
        rw [Finset.disjoint_biUnion_left]
        intro b hb
        rw [mem_filter] at hb
        exact disjoint_bucket Z h (fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp only at this; omega)
      have hadd : (fun i ↦ (Y i ∩ (pref ∪ curr)).sum id) =
          (fun i ↦ (Y i ∩ pref).sum id) + (fun i ↦ (Y i ∩ curr).sum id) := by
        ext i
        simp only [Pi.add_apply, inter_union_distrib_left]
        exact sum_union (hdisj_pc.mono inter_subset_right inter_subset_right)
      rw [hunion, hadd]
      have hcurr_mem : (fun i ↦ (Y i ∩ curr).sum id) ∈ setLift k curr := by
        by_cases hempty : ∀ i, Y i ∩ curr = ∅
        · have h0 : (fun i ↦ (Y i ∩ curr).sum id) = 0 := by ext i; rw [hempty i]; simp
          rw [h0]; exact zero_mem_setLift k curr
        · push Not at hempty
          obtain ⟨i₀, hi₀⟩ := hempty
          obtain ⟨z₀, hz₀⟩ := hi₀
          rw [mem_inter] at hz₀
          have huniq_elem : ∀ i, ∀ z ∈ Y i ∩ curr, z = z₀ ∧ i = i₀ := by
            intro i z hz
            rw [mem_inter] at hz
            have hzU : z ∈ Finset.univ.biUnion Y := mem_biUnion.mpr ⟨i, mem_univ i, hz.1⟩
            have hz₀U : z₀ ∈ Finset.univ.biUnion Y := mem_biUnion.mpr ⟨i₀, mem_univ i₀, hz₀.1⟩
            obtain ⟨hzZ, hhz⟩ := mem_bucket.mp hz.2
            obtain ⟨hz₀Z, hhz₀⟩ := mem_bucket.mp hz₀.2
            have heq_z : z = z₀ := hsplit z hzU z₀ hz₀U hzZ hz₀Z (hhz.trans hhz₀.symm)
            refine ⟨heq_z, ?_⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hz.1 (heq_z ▸ hz₀.1)
          have heq_vec : (fun i ↦ (Y i ∩ curr).sum id) = Pi.single i₀ z₀ := by
            ext i
            rw [Pi.single_apply]
            by_cases hi : i = i₀
            · subst hi
              have hset : Y i ∩ curr = {z₀} := by
                ext z; simp only [mem_singleton]
                exact ⟨fun hz ↦ (huniq_elem i z hz).1, fun h ↦ h ▸ mem_inter.mpr hz₀⟩
              simp [hset]
            · have hset : Y i ∩ curr = ∅ := by
                ext z; simp only [notMem_empty, iff_false]
                intro hz; exact hi (huniq_elem i z hz).2
              simp [hi, hset]
          rw [heq_vec]
          exact single_mem_setLift hz₀.2 i₀
      refine ⟨add_mem_sumset ih' hcurr_mem, fun i ↦ ?_⟩
      exact (Finset.sum_le_sum_of_subset (inter_subset_left : Y i ∩ (pref ∪ curr) ⊆ Y i)).trans
        (hsum i)
  have hall := hfold B le_rfl
  have hbiU : (Finset.univ.filter fun b : Fin B ↦ b.val < B).biUnion (bucket Z h) = Z := by
    have hf : (Finset.univ.filter fun b : Fin B ↦ b.val < B) = Finset.univ := by
      ext b; simp only [mem_filter, mem_univ, b.isLt, and_self]
    rw [hf, biUnion_bucket]
  rw [hbiU] at hall
  have hinter : (fun i ↦ (Y i ∩ Z).sum id) = (fun i ↦ (Y i).sum id) := by
    ext i; rw [inter_eq_left.mpr (hsub i)]
  rwa [hinter] at hall

/-- Exact arithmetic query bound for `colorCodingTrial`. -/
theorem countQueries_colorCodingTrial_le {k : ℕ} (hk : 1 ≤ k) (Z : Finset ℕ) (t B : ℕ)
    (h : Z → Fin B) :
    (colorCodingTrial k Z t B h).countQueries honest ≤
      B * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by
  have hfold : ∀ m, (colorCodingTrialFold k Z t B h m).countQueries honest ≤
      m * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by
    intro m
    induction m with
    | zero => simp only [colorCodingTrialFold, FreeM.countQueries_pure, zero_mul, le_refl]
    | succ m ih =>
      rw [colorCodingTrialFold]
      split_ifs with hm
      · simp only [FreeM.countQueries_bind]
        have hfft := countQueries_mdFftSumset_uniform_le hk t
          ((colorCodingTrialFold k Z t B h m).eval honest) (setLift k (bucket Z h ⟨m, hm⟩))
        have hmul : (m + 1) * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) =
            m * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) +
              9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2) := by ring
        omega
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
  exact hfold B

/-- Evaluation of `colorCodingRun` is the union of its `r` trials. -/
theorem mem_eval_colorCodingRun_iff (k : ℕ) (Z : Finset ℕ) (t B : ℕ) :
    ∀ (r : ℕ) (hs : Fin r → Z → Fin B) (v : Fin k → ℕ),
      v ∈ (colorCodingRun k Z t B r hs).eval honest ↔
        ∃ j : Fin r, v ∈ (colorCodingTrial k Z t B (hs j)).eval honest
  | 0, _, v => by
    simp only [colorCodingRun, FreeM.eval_pure, notMem_empty, IsEmpty.exists_iff]
  | r + 1, hs, v => by
    simp only [colorCodingRun, FreeM.eval_bind, FreeM.eval_pure, mem_union,
      mem_eval_colorCodingRun_iff k Z t B r (hs ∘ Fin.succ) v, Function.comp_apply]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩),
      fun ⟨j, hj⟩ ↦ Fin.cases Or.inl (fun i hi ↦ Or.inr ⟨i, hi⟩) j hj⟩

/-- Arithmetic query bound for `colorCodingRun`. -/
theorem countQueries_colorCodingRun_le {k : ℕ} (hk : 1 ≤ k) (Z : Finset ℕ) (t B : ℕ) :
    ∀ (r : ℕ) (hs : Fin r → Z → Fin B),
      (colorCodingRun k Z t B r hs).countQueries honest ≤
        r * B * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2))
  | 0, _ => by simp only [colorCodingRun, FreeM.countQueries_pure, zero_mul, le_refl]
  | r + 1, hs => by
    simp only [colorCodingRun, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have ih := countQueries_colorCodingRun_le hk Z t B r (hs ∘ Fin.succ)
    have h0 := countQueries_colorCodingTrial_le hk Z t B (hs 0)
    have hmul : (r + 1) * B * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) =
        r * B * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) +
          B * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by ring
    omega

/-- One-sided soundness of repaired `colorCoding` for every coin realization `hs`. -/
theorem colorCoding_sound (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c))
    {v : Fin k → ℕ} (hv : v ∈ (colorCoding k Z t c δ hs).eval honest) :
    HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t := by
  obtain ⟨j, hj⟩ := (mem_eval_colorCodingRun_iff k Z t _ _ hs v).mp hv
  obtain ⟨⟨Y, hsub, hdisj, hsum, _⟩, hle⟩ := colorCodingTrial_sound k Z t _ (hs j) hj
  exact ⟨hasKSubsetSum_iff.mpr ⟨Y, hsub, hdisj, hsum⟩, hle⟩

/-- One-sided soundness of `colorCodingLaw`: every set in its support contains only valid
disjoint `k`-subset sums `≤ t`. -/
theorem colorCodingLaw_sound (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    {S : Finset (Fin k → ℕ)} (hS : S ∈ (colorCodingLaw k Z t c δ).support)
    {v : Fin k → ℕ} (hv : v ∈ S) : HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t := by
  simp only [colorCodingLaw, PMF.mem_support_map_iff] at hS
  obtain ⟨hs, _, rfl⟩ := hS
  exact colorCoding_sound k Z t c δ hs hv

/-- **Success probability of repaired `ColorCoding` (`main.tex` Lemma L437–439)**:
for any `k` pairwise disjoint subsets `Y_1, ..., Y_k ⊆ Z` with `Σ(Y_i) ≤ t` and `|Y_i| ≤ c`,
the probability that `(Σ(Y_1), ..., Σ(Y_k))` is returned is at least `1 - δ`. -/
theorem colorCoding_prob_ge {k : ℕ} (Z : Finset ℕ) (t c : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hsum : ∀ i, (Y i).sum id ≤ t) (hcard : ∀ i, (Y i).card ≤ c) :
    1 - δ ≤ ((colorCodingLaw k Z t c δ).toOuterMeasure
      {S : Finset (Fin k → ℕ) | (fun i ↦ (Y i).sum id) ∈ S}).toReal := by
  let U := Finset.univ.biUnion Y
  have hUZ : U ⊆ Z := Finset.biUnion_subset.mpr fun i _ ↦ hsub i
  have hUcard : U.card ≤ k * c := by
    calc U.card ≤ ∑ i : Fin k, (Y i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, c := Finset.sum_le_sum fun i _ ↦ hcard i
      _ = k * c := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hB : U.card ^ 2 ≤ colorCodingBuckets k c :=
    (Nat.pow_le_pow_left hUcard 2).trans (le_max_right 1 _)
  have hhalf : (1 : ℝ) / 2 ≤ ((uniformHashPMF Z (colorCodingBuckets k c)).toOuterMeasure
      {h | Splits Z h U}).toReal := prob_splits_ge_half Z hUZ hB
  have hfail_single : ((uniformHashPMF Z (colorCodingBuckets k c)).toOuterMeasure
      {h | Splits Z h U}ᶜ).toReal ≤ 1 / 2 := by
    have := toOuterMeasure_toReal_add_compl (uniformHashPMF Z (colorCodingBuckets k c))
      {h | Splits Z h U}
    linarith
  have hfail_all : ((repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).toOuterMeasure
      {hs | ∀ j, hs j ∉ {h | Splits Z h U}}).toReal ≤ δ := by
    rw [repeatedHashPMF, prob_pi_forall_not_eq_pow]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hfail_single _).trans
      (half_pow_colorCodingReps_le hδ)
  have hcov : {hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c) |
      ∃ j, Splits Z (hs j) U} ⊆
      {hs | (fun i ↦ (Y i).sum id) ∈ (colorCoding k Z t c δ hs).eval honest} := by
    rintro hs ⟨j, hj⟩
    exact (mem_eval_colorCodingRun_iff k Z t _ _ hs _).mpr
      ⟨j, colorCodingTrial_complete hsub hdisj hsum hj⟩
  have hcompl := toOuterMeasure_toReal_add_compl
    (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ))
    {hs | ∃ j, Splits Z (hs j) U}
  have hcompl_eq : ({hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c) |
      ∃ j, Splits Z (hs j) U}ᶜ : Set _) = {hs | ∀ j, hs j ∉ {h | Splits Z h U}} := by
    ext hs; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
  rw [hcompl_eq] at hcompl
  have hgood_ge : 1 - δ ≤ ((repeatedHashPMF Z (colorCodingBuckets k c)
      (colorCodingReps δ)).toOuterMeasure {hs | ∃ j, Splits Z (hs j) U}).toReal := by linarith
  have hmap_eq : (colorCodingLaw k Z t c δ).toOuterMeasure
      {S : Finset (Fin k → ℕ) | (fun i ↦ (Y i).sum id) ∈ S} =
      (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).toOuterMeasure
        {hs | (fun i ↦ (Y i).sum id) ∈ (colorCoding k Z t c δ hs).eval honest} := by
    rw [colorCodingLaw, PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap_eq]
  exact hgood_ge.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hcov))

/-- **Section 3.2.1 Lemma (Repaired, `main.tex` L437–439)**:
For fixed `k ≥ 1`, repaired `ColorCoding` (`(k * c)^2` buckets) is one-sided sound,
captures any disjoint `Y_1, ..., Y_k ⊆ Z` with `Σ(Y_i) ≤ t` and `|Y_i| ≤ c` with
probability `≥ 1 - δ`, and executes `O_k(c^2 (log(1/δ) + 1) t^k (log t + 1))` arithmetic
queries on every coin realization. -/
theorem lemma_colorCoding {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t c : ℕ) (δ : ℝ),
      1 ≤ t → 1 ≤ c → 0 < δ → δ ≤ 1 →
        (∀ S ∈ (colorCodingLaw k Z t c δ).support, ∀ v ∈ S,
          HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t) ∧
        (∀ Y : Fin k → Finset ℕ, (∀ i, Y i ⊆ Z) →
          Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) →
          (∀ i, (Y i).sum id ≤ t) → (∀ i, (Y i).card ≤ c) →
          1 - δ ≤ ((colorCodingLaw k Z t c δ).toOuterMeasure
            {S | (fun i ↦ (Y i).sum id) ∈ S}).toReal) ∧
        (∀ hs, ((colorCoding k Z t c δ hs).countQueries honest : ℝ) ≤
          C * (c : ℝ) ^ 2 * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Klog : ℝ := 2 / Real.log 2 + 6
  set Krep : ℝ := 1 / Real.log 2 + 2
  set C₀ : ℝ := (k : ℝ) ^ 2 * Krep * 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog
  refine ⟨C₀, by positivity, fun Z t c δ ht hc hδ hδ1 ↦ ?_⟩
  refine ⟨fun S hS v hv ↦ colorCodingLaw_sound k Z t c δ hS hv,
    fun Y hsub hdisj hsum hcard ↦ colorCoding_prob_ge Z t c hδ hsub hdisj hsum hcard, fun hs ↦ ?_⟩
  have hq : ((colorCoding k Z t c δ hs).countQueries honest : ℝ) ≤
      (colorCodingReps δ : ℝ) * (colorCodingBuckets k c : ℝ) *
        (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2)) := by
    exact_mod_cast countQueries_colorCodingRun_le hk Z t (colorCodingBuckets k c)
      (colorCodingReps δ) hs
  have hB : (colorCodingBuckets k c : ℝ) = (k : ℝ) ^ 2 * (c : ℝ) ^ 2 := by
    have h1 : 1 ≤ (k * c) ^ 2 := one_le_pow₀ (Nat.mul_pos hk hc)
    have hEq : colorCodingBuckets k c = (k * c) ^ 2 := max_eq_right h1
    rw [hEq, mul_pow]
    push_cast
    rfl
  have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hrep : (colorCodingReps δ : ℝ) ≤ Krep * (Real.log (1 / δ) + 1) := by
    have h1 := colorCodingReps_le hδ hδ1
    have h2 : Real.log (1 / δ) / Real.log 2 = (1 / Real.log 2) * Real.log (1 / δ) := by ring
    simp only [Krep]
    nlinarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2]
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlogt : (Nat.log 2 (t + 1) : ℝ) + 2 ≤ Klog * (Real.log (t : ℝ) + 1) :=
    natLog_succ_add_two_le ht
  calc ((colorCoding k Z t c δ hs).countQueries honest : ℝ)
      ≤ (Krep * (Real.log (1 / δ) + 1)) * ((k : ℝ) ^ 2 * (c : ℝ) ^ 2) *
          (9 * (k : ℝ) * 4 ^ k * (2 ^ k * (t : ℝ) ^ k) * (Klog * (Real.log (t : ℝ) + 1))) := by
        refine hq.trans ?_
        rw [← hB]
        gcongr
    _ = C₀ * (c : ℝ) ^ 2 * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by
        simp only [C₀]; ring

/-! ### Discrepancy 1: Counterexample to literal `c^2`-bucket `ColorCoding` (`main.tex` L416–439) -/

/-- Bucket count `max 1 (c ^ 2)` in literal Algorithm 4 (`main.tex` L426). -/
def colorCodingOrigBuckets (c : ℕ) : ℕ := max 1 (c ^ 2)

/-- `NeZero` instance for `colorCodingOrigBuckets c`. -/
instance instNeZeroColorCodingOrigBuckets (c : ℕ) : NeZero (colorCodingOrigBuckets c) :=
  ⟨by simp only [colorCodingOrigBuckets]; omega⟩

/-- Literal `c^2`-bucket version of Algorithm 4 (`main.tex` L416–435) with `r` repetitions. -/
noncomputable def colorCodingOrig (k : ℕ) (Z : Finset ℕ) (t c r : ℕ)
    (hs : Fin r → Z → Fin (colorCodingOrigBuckets c)) :
    FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) :=
  colorCodingRun k Z t (colorCodingOrigBuckets c) r hs

/-- Output distribution of literal `c^2`-bucket `ColorCoding` (`main.tex` Algorithm 4). -/
noncomputable def colorCodingOrigLaw (k : ℕ) (Z : Finset ℕ) (t c r : ℕ) :
    PMF (Finset (Fin k → ℕ)) :=
  (repeatedHashPMF Z (colorCodingOrigBuckets c) r).map
    fun hs ↦ (colorCodingOrig k Z t c r hs).eval honest

/-- **Discrepancy 1 General Impossibility Theorem**: for ANY `k ≥ 2`, ANY `1 ≤ c < k`,
ANY `r : ℕ`, and ANY partition `Y_0, ..., Y_{k-1}` of a positive integer set `Z` of size
`k * c` into `k` subsets of size `c`, literal `c^2`-bucket `ColorCoding` (`main.tex` Algorithm 4,
L416–435) fails to return `(Σ(Y_0), ..., Σ(Y_{k-1}))` on EVERY random partition, so its success
probability is identically `0` (refuting the literal `≥ 1 - δ` guarantee of Lemma L437–439). -/
theorem colorCodingOrig_prob_zero_of_lt {k c : ℕ} (hc1 : 1 ≤ c) (hck : c < k)
    (Z : Finset ℕ) (hpos : ∀ z ∈ Z, 0 < z) (Y : Fin k → Finset ℕ)
    (hpart : Finset.univ.biUnion Y = Z) (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hcard : ∀ i, (Y i).card = c) (t r : ℕ) :
    ((colorCodingOrigLaw k Z t c r).toOuterMeasure
      {S | (fun i ↦ (Y i).sum id) ∈ S}).toReal = 0 := by
  classical
  have hB_eq : colorCodingOrigBuckets c = c ^ 2 := max_eq_right (one_le_pow₀ hc1)
  have hB_lt : colorCodingOrigBuckets c < k * c := by
    rw [hB_eq, sq]; exact Nat.mul_lt_mul_of_pos_right hck (by omega)
  have hZcard : Z.card = k * c := by
    rw [← hpart, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumZ : ∑ i : Fin k, (Y i).sum id = Z.sum id := by
    rw [← hpart, Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  have hnever : ∀ hs, (fun i ↦ (Y i).sum id) ∉ (colorCodingOrig k Z t c r hs).eval honest := by
    intro hs hmem
    obtain ⟨j, hj⟩ := (mem_eval_colorCodingRun_iff k Z t _ r hs _).mp hmem
    obtain ⟨⟨W, hWsub, hWdisj, hWsum, hWcard⟩, _⟩ := colorCodingTrial_sound k Z t _ (hs j) hj
    let U := Finset.univ.biUnion W
    have hUZ : U ⊆ Z := Finset.biUnion_subset.mpr fun i _ ↦ hWsub i
    have hUcard : U.card < Z.card := by
      rw [hZcard, Finset.card_biUnion (fun i _ j _ hij ↦ hWdisj hij)]
      exact lt_of_le_of_lt hWcard hB_lt
    have hUssub : U ⊂ Z := Finset.ssubset_iff_subset_ne.mpr
      ⟨hUZ, fun h ↦ by rw [h] at hUcard; exact Nat.lt_irrefl _ hUcard⟩
    obtain ⟨z₀, hz₀Z, hz₀U⟩ := Finset.exists_of_ssubset hUssub
    have hUsum_lt : U.sum id < Z.sum id := by
      have hsub_ins : insert z₀ U ⊆ Z := Finset.insert_subset hz₀Z hUZ
      have h1 : (insert z₀ U).sum id ≤ Z.sum id := Finset.sum_le_sum_of_subset hsub_ins
      rw [Finset.sum_insert hz₀U] at h1
      change z₀ + U.sum id ≤ Z.sum id at h1
      have hpos0 : 0 < z₀ := hpos z₀ hz₀Z
      omega
    have hUsum_eq : U.sum id = Z.sum id := by
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hWdisj hij), ← hsumZ]
      exact Finset.sum_congr rfl fun i _ ↦ hWsum i
    omega
  rw [colorCodingOrigLaw, PMF.toOuterMeasure_map_apply]
  have hempty : (fun hs ↦ (colorCodingOrig k Z t c r hs).eval honest) ⁻¹'
      {S | (fun i ↦ (Y i).sum id) ∈ S} = ∅ := by
    ext hs; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hnever hs
  rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]

/-- **Concrete Discrepancy 1 Witness**: for `k = 2, c = 1, Z = {1, 2}, t = 2, δ = 1/2`,
disjoint subsets `Y 0 = {1}` and `Y 1 = {2}` satisfy all hypotheses of Algorithm 4 and
Lemma L437–439 (`main.tex`), yet literal `c^2`-bucket `colorCodingOrig` returns `![1, 2]`
with probability `0 < 1 - 1/2` for EVERY repetition count `r : ℕ`. -/
theorem colorCodingOrig_fails_counterexample (r : ℕ) :
    let Z : Finset ℕ := {1, 2}
    let Y : Fin 2 → Finset ℕ := ![{1}, {2}]
    (∀ z ∈ Z, 0 < z) ∧ (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
    (∀ i, (Y i).sum id ≤ 2) ∧ (∀ i, (Y i).card ≤ 1) ∧
    ((colorCodingOrigLaw 2 Z 2 1 r).toOuterMeasure
      {S | (fun i ↦ (Y i).sum id) ∈ S}).toReal = 0 := by
  have hpart : Finset.univ.biUnion (![{1}, {2}] : Fin 2 → Finset ℕ) = ({1, 2} : Finset ℕ) := by
    decide
  have hdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint ((![{1}, {2}] : Fin 2 → Finset ℕ) i)
      ((![{1}, {2}] : Fin 2 → Finset ℕ) j)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide, hdisj,
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide, ?_⟩
  exact colorCodingOrig_prob_zero_of_lt (by omega) (by omega) {1, 2}
    (by decide) ![{1}, {2}] hpart hdisj (fun i ↦ by fin_cases i <;> decide) 2 r

/-! ### Algorithm 8 (`CardColorCoding`, repaired, `main.tex` L677–703) -/

/-- Fold combining buckets `0, ..., m - 1` of `h : Z → Fin B` with `2k`-dimensional
cardinality-tracked FFT (`main.tex` Algorithm 8, L688–691). -/
noncomputable def cardColorCodingTrialFold (k : ℕ) (Z : Finset ℕ) (t c B : ℕ) (h : Z → Fin B) :
    ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | 0 => pure {0}
  | j + 1 =>
    if hj : j < B then do
      let acc ← cardColorCodingTrialFold k Z t c B h j
      mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c))
        acc (setLiftCard k (bucket Z h ⟨j, hj⟩))
    else
      cardColorCodingTrialFold k Z t c B h j

/-- One trial of `CardColorCoding`. -/
noncomputable def cardColorCodingTrial (k : ℕ) (Z : Finset ℕ) (t c B : ℕ) (h : Z → Fin B) :
    FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) :=
  cardColorCodingTrialFold k Z t c B h B

/-- Union of `r` trials of `CardColorCoding`. -/
noncomputable def cardColorCodingRun (k : ℕ) (Z : Finset ℕ) (t c B : ℕ) :
    (r : ℕ) → (Fin r → Z → Fin B) → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | 0, _ => pure ∅
  | r + 1, hs => do
    let sRest ← cardColorCodingRun k Z t c B r (hs ∘ Fin.succ)
    let s0 ← cardColorCodingTrial k Z t c B (hs 0)
    pure (s0 ∪ sRest)

/-- **Repaired Algorithm 8 (`CardColorCoding`, `main.tex` L677–696)**: uses `(k * c)^2`
buckets and `2k`-dimensional FFT tracking sums `≤ t` and cardinalities `≤ c`. -/
noncomputable def cardColorCoding (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c)) :
    FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) :=
  cardColorCodingRun k Z t c (colorCodingBuckets k c) (colorCodingReps δ) hs

/-- Output distribution of repaired `cardColorCoding`. -/
noncomputable def cardColorCodingLaw (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    PMF (Finset (Fin (2 * k) → ℕ)) :=
  (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).map
    fun hs ↦ (cardColorCoding k Z t c δ hs).eval honest

/-- Unfolding identity for `cardColorCodingLaw`. -/
theorem cardColorCodingLaw_eq (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) :
    cardColorCodingLaw k Z t c δ =
      (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).map
        fun hs ↦ (cardColorCoding k Z t c δ hs).eval honest := by
  rfl

/-- Soundness invariant for `cardColorCodingTrialFold`. -/
private theorem cardColorCodingTrialFold_sound (k : ℕ) (Z : Finset ℕ) (t c B : ℕ) (h : Z → Fin B) :
    ∀ m : ℕ, ∀ v ∈ (cardColorCodingTrialFold k Z t c B h m).eval honest,
      HasKSubsetSumCard k ((Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h))
        (unpackFst v) (unpackSnd v) ∧
      (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c)
  | 0, v, hv => by
    simp only [cardColorCodingTrialFold, FreeM.eval_pure, mem_singleton] at hv
    subst hv
    exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _,
      fun _ ↦ Nat.zero_le t, fun _ ↦ Nat.zero_le c⟩
  | m + 1, v, hv => by
    classical
    rw [cardColorCodingTrialFold] at hv
    split_ifs at hv with hm
    · simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset] at hv
      obtain ⟨⟨x, hx, y, hy, rfl⟩, hle⟩ := hv
      have hU_sub : (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h) ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun b hb ↦ by
          rw [mem_filter] at hb ⊢; exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩)
      have hB_sub : bucket Z h ⟨m, hm⟩ ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self m⟩)
      have hdisj : Disjoint
          ((Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h))
          (bucket Z h ⟨m, hm⟩) := by
        rw [Finset.disjoint_biUnion_left]
        intro b hb
        rw [mem_filter] at hb
        exact disjoint_bucket Z h (fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp only at this; omega)
      have hxK : HasKSubsetSumCard k
          ((Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h))
          (unpackFst x) (unpackSnd x) := by
        rcases mem_insert.mp hx with rfl | hx_mem
        · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _
        · exact (cardColorCodingTrialFold_sound k Z t c B h m x hx_mem).1
      have hyK : HasKSubsetSumCard k (bucket Z h ⟨m, hm⟩) (unpackFst y) (unpackSnd y) := by
        rw [insert_eq_of_mem (zero_mem_setLiftCard k _)] at hy
        exact hasKSubsetSumCard_of_mem_setLiftCard hy
      have hcomb := (hxK.of_disjoint_union hdisj hyK).mono (union_subset hU_sub hB_sub)
      have hle_pack : ∀ i, packPair (unpackFst (x + y)) (unpackSnd (x + y)) i ≤
          packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c) i := fun i ↦ by
        rw [packPair_unpack]; exact hle i
      have hle' := packPair_le_iff.mp hle_pack
      exact ⟨hcomb, hle'.1, hle'.2⟩
    · obtain ⟨hK, hs, hc⟩ := cardColorCodingTrialFold_sound k Z t c B h m v hv
      have hU_sub : (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h) ⊆
          (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) :=
        Finset.biUnion_subset_biUnion_of_subset_left _ (fun b hb ↦ by
          rw [mem_filter] at hb ⊢; exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩)
      exact ⟨hK.mono hU_sub, hs, hc⟩

/-- Completeness of `cardColorCodingTrial` when `h` splits `⋃_i Y_i`. -/
theorem cardColorCodingTrial_complete {k : ℕ} {Z : Finset ℕ} {t c B : ℕ} {h : Z → Fin B}
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hsum : ∀ i, (Y i).sum id ≤ t) (hcard : ∀ i, (Y i).card ≤ c)
    (hsplit : Splits Z h (Finset.univ.biUnion Y)) :
    packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈
      (cardColorCodingTrial k Z t c B h).eval honest := by
  classical
  have hfold : ∀ m ≤ B,
      packPair
        (fun i ↦ (Y i ∩ (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)).sum id)
        (fun i ↦ (Y i ∩ (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)).card) ∈
      (cardColorCodingTrialFold k Z t c B h m).eval honest := by
    intro m hm
    induction m with
    | zero =>
      simp only [cardColorCodingTrialFold, FreeM.eval_pure, mem_singleton, Nat.not_lt_zero,
        filter_false, biUnion_empty, inter_empty, sum_empty, card_empty]
      exact packPair_zero
    | succ m ih =>
      have hmB : m < B := hm
      have ih' := ih (Nat.le_of_lt hmB)
      rw [cardColorCodingTrialFold]
      simp only [hmB, ↓reduceDIte, FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset]
      let pref := (Finset.univ.filter fun b : Fin B ↦ b.val < m).biUnion (bucket Z h)
      let curr := bucket Z h ⟨m, hmB⟩
      have hunion : (Finset.univ.filter fun b : Fin B ↦ b.val < m + 1).biUnion (bucket Z h) =
          pref ∪ curr := by
        ext x
        simp only [pref, curr, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, hxb⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
          · exact Or.inl ⟨b, hlt, hxb⟩
          · right; have hb_eq : b = ⟨m, hmB⟩ := Fin.ext heq; rwa [← hb_eq]
        · rintro (⟨b, hb, hxb⟩ | hxc)
          · exact ⟨b, Nat.lt_succ_of_lt hb, hxb⟩
          · exact ⟨⟨m, hmB⟩, Nat.lt_succ_self m, hxc⟩
      have hdisj_pc : Disjoint pref curr := by
        rw [Finset.disjoint_biUnion_left]
        intro b hb
        rw [mem_filter] at hb
        exact disjoint_bucket Z h (fun heq ↦ by
          have := congr_arg Fin.val heq; dsimp only at this; omega)
      have hadd_s : (fun i ↦ (Y i ∩ (pref ∪ curr)).sum id) =
          (fun i ↦ (Y i ∩ pref).sum id) + (fun i ↦ (Y i ∩ curr).sum id) := by
        ext i; simp only [Pi.add_apply, inter_union_distrib_left]
        exact sum_union (hdisj_pc.mono inter_subset_right inter_subset_right)
      have hadd_c : (fun i ↦ (Y i ∩ (pref ∪ curr)).card) =
          (fun i ↦ (Y i ∩ pref).card) + (fun i ↦ (Y i ∩ curr).card) := by
        ext i; simp only [Pi.add_apply, inter_union_distrib_left]
        exact card_union_of_disjoint (hdisj_pc.mono inter_subset_right inter_subset_right)
      rw [hunion, hadd_s, hadd_c, ← packPair_add]
      have hcurr_mem : packPair (fun i ↦ (Y i ∩ curr).sum id) (fun i ↦ (Y i ∩ curr).card) ∈
          setLiftCard k curr := by
        by_cases hempty : ∀ i, Y i ∩ curr = ∅
        · have hs0 : (fun i ↦ (Y i ∩ curr).sum id) = 0 := by ext i; rw [hempty i]; simp
          have hc0 : (fun i ↦ (Y i ∩ curr).card) = 0 := by ext i; rw [hempty i]; simp
          rw [hs0, hc0, packPair_zero]; exact zero_mem_setLiftCard k curr
        · push Not at hempty
          obtain ⟨i₀, hi₀⟩ := hempty
          obtain ⟨z₀, hz₀⟩ := hi₀
          rw [mem_inter] at hz₀
          have huniq_elem : ∀ i, ∀ z ∈ Y i ∩ curr, z = z₀ ∧ i = i₀ := by
            intro i z hz
            rw [mem_inter] at hz
            have hzU : z ∈ Finset.univ.biUnion Y := mem_biUnion.mpr ⟨i, mem_univ i, hz.1⟩
            have hz₀U : z₀ ∈ Finset.univ.biUnion Y := mem_biUnion.mpr ⟨i₀, mem_univ i₀, hz₀.1⟩
            obtain ⟨hzZ, hhz⟩ := mem_bucket.mp hz.2
            obtain ⟨hz₀Z, hhz₀⟩ := mem_bucket.mp hz₀.2
            have heq_z : z = z₀ := hsplit z hzU z₀ hz₀U hzZ hz₀Z (hhz.trans hhz₀.symm)
            refine ⟨heq_z, ?_⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hz.1 (heq_z ▸ hz₀.1)
          have hs_eq : (fun i ↦ (Y i ∩ curr).sum id) = Pi.single i₀ z₀ := by
            ext i; rw [Pi.single_apply]
            by_cases hi : i = i₀
            · subst hi
              have hset : Y i ∩ curr = {z₀} := by
                ext z; simp only [mem_singleton]
                exact ⟨fun hz ↦ (huniq_elem i z hz).1, fun h ↦ h ▸ mem_inter.mpr hz₀⟩
              simp [hset]
            · have hset : Y i ∩ curr = ∅ := by
                ext z; simp only [notMem_empty, iff_false]
                intro hz; exact hi (huniq_elem i z hz).2
              simp [hi, hset]
          have hc_eq : (fun i ↦ (Y i ∩ curr).card) = Pi.single i₀ 1 := by
            ext i; rw [Pi.single_apply]
            by_cases hi : i = i₀
            · subst hi
              have hset : Y i ∩ curr = {z₀} := by
                ext z; simp only [mem_singleton]
                exact ⟨fun hz ↦ (huniq_elem i z hz).1, fun h ↦ h ▸ mem_inter.mpr hz₀⟩
              simp [hset]
            · have hset : Y i ∩ curr = ∅ := by
                ext z; simp only [notMem_empty, iff_false]
                intro hz; exact hi (huniq_elem i z hz).2
              simp [hi, hset]
          rw [hs_eq, hc_eq]
          exact single_mem_setLiftCard hz₀.2 i₀
      refine ⟨add_mem_sumset ih' hcurr_mem, ?_⟩
      rw [packPair_add, ← hadd_s, ← hadd_c, packPair_le_iff]
      exact ⟨fun i ↦ (Finset.sum_le_sum_of_subset inter_subset_left).trans (hsum i),
        fun i ↦ (Finset.card_le_card inter_subset_left).trans (hcard i)⟩
  have hall := hfold B le_rfl
  have hbiU : (Finset.univ.filter fun b : Fin B ↦ b.val < B).biUnion (bucket Z h) = Z := by
    have hf : (Finset.univ.filter fun b : Fin B ↦ b.val < B) = Finset.univ := by
      ext b; simp only [mem_filter, mem_univ, b.isLt, and_self]
    rw [hf, biUnion_bucket]
  rw [hbiU] at hall
  have hs : (fun i ↦ (Y i ∩ Z).sum id) = (fun i ↦ (Y i).sum id) := by
    ext i; rw [inter_eq_left.mpr (hsub i)]
  have hc' : (fun i ↦ (Y i ∩ Z).card) = (fun i ↦ (Y i).card) := by
    ext i; rw [inter_eq_left.mpr (hsub i)]
  rwa [hs, hc'] at hall

/-- Evaluation of `cardColorCodingRun` is the union of its `r` trials. -/
theorem mem_eval_cardColorCodingRun_iff (k : ℕ) (Z : Finset ℕ) (t c B : ℕ) :
    ∀ (r : ℕ) (hs : Fin r → Z → Fin B) (v : Fin (2 * k) → ℕ),
      v ∈ (cardColorCodingRun k Z t c B r hs).eval honest ↔
        ∃ j : Fin r, v ∈ (cardColorCodingTrial k Z t c B (hs j)).eval honest
  | 0, _, v => by
    simp only [cardColorCodingRun, FreeM.eval_pure, notMem_empty, IsEmpty.exists_iff]
  | r + 1, hs, v => by
    simp only [cardColorCodingRun, FreeM.eval_bind, FreeM.eval_pure, mem_union,
      mem_eval_cardColorCodingRun_iff k Z t c B r (hs ∘ Fin.succ) v, Function.comp_apply]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩),
      fun ⟨j, hj⟩ ↦ Fin.cases Or.inl (fun i hi ↦ Or.inr ⟨i, hi⟩) j hj⟩

/-- Arithmetic query bound for `cardColorCodingTrial`. -/
theorem countQueries_cardColorCodingTrial_le {k : ℕ} (hk : 1 ≤ k) (Z : Finset ℕ) (t c B : ℕ)
    (h : Z → Fin B) :
    (cardColorCodingTrial k Z t c B h).countQueries honest ≤
      B * (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c + 1) ^ k *
        (Nat.log 2 (t + 1) + Nat.log 2 (c + 1) + 4)) := by
  have hfold : ∀ m, (cardColorCodingTrialFold k Z t c B h m).countQueries honest ≤
      m * (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c + 1) ^ k *
        (Nat.log 2 (t + 1) + Nat.log 2 (c + 1) + 4)) := by
    intro m
    induction m with
    | zero => simp only [cardColorCodingTrialFold, FreeM.countQueries_pure, zero_mul, le_refl]
    | succ m ih =>
      rw [cardColorCodingTrialFold]
      split_ifs with hm
      · simp only [FreeM.countQueries_bind]
        have hfft := countQueries_mdFftSumset_pair_le hk t c
          ((cardColorCodingTrialFold k Z t c B h m).eval honest)
          (setLiftCard k (bucket Z h ⟨m, hm⟩))
        set K := 9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c + 1) ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (c + 1) + 4)
        have hmul : (m + 1) * K = m * K + K := by ring
        omega
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
  exact hfold B

/-- Arithmetic query bound for `cardColorCodingRun`. -/
theorem countQueries_cardColorCodingRun_le {k : ℕ} (hk : 1 ≤ k) (Z : Finset ℕ) (t c B : ℕ) :
    ∀ (r : ℕ) (hs : Fin r → Z → Fin B),
      (cardColorCodingRun k Z t c B r hs).countQueries honest ≤
        r * B * (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c + 1) ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (c + 1) + 4))
  | 0, _ => by simp only [cardColorCodingRun, FreeM.countQueries_pure, zero_mul, le_refl]
  | r + 1, hs => by
    simp only [cardColorCodingRun, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have ih := countQueries_cardColorCodingRun_le hk Z t c B r (hs ∘ Fin.succ)
    have h0 := countQueries_cardColorCodingTrial_le hk Z t c B (hs 0)
    set K := 9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c + 1) ^ k *
      (Nat.log 2 (t + 1) + Nat.log 2 (c + 1) + 4)
    have hmul : (r + 1) * B * K = r * B * K + B * K := by ring
    omega

/-- One-sided soundness of repaired `cardColorCoding`. -/
theorem cardColorCoding_sound (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    (hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c))
    {v : Fin (2 * k) → ℕ} (hv : v ∈ (cardColorCoding k Z t c δ hs).eval honest) :
    HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧
    (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c) := by
  obtain ⟨j, hj⟩ := (mem_eval_cardColorCodingRun_iff k Z t c _ _ hs v).mp hv
  obtain ⟨hK, hs_le, hc_le⟩ := cardColorCodingTrialFold_sound k Z t c _ (hs j) _ v hj
  exact ⟨hK.mono (Finset.biUnion_subset.mpr fun b _ ↦ bucket_subset Z (hs j) b), hs_le, hc_le⟩

/-- One-sided soundness of `cardColorCodingLaw`. -/
theorem cardColorCodingLaw_sound (k : ℕ) (Z : Finset ℕ) (t c : ℕ) (δ : ℝ)
    {S : Finset (Fin (2 * k) → ℕ)} (hS : S ∈ (cardColorCodingLaw k Z t c δ).support)
    {v : Fin (2 * k) → ℕ} (hv : v ∈ S) :
    HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧
    (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c) := by
  simp only [cardColorCodingLaw, PMF.mem_support_map_iff] at hS
  obtain ⟨hs, _, rfl⟩ := hS
  exact cardColorCoding_sound k Z t c δ hs hv

/-- Success probability of repaired `cardColorCoding` (`≥ 1 - δ`). -/
theorem cardColorCoding_prob_ge {k : ℕ} (Z : Finset ℕ) (t c : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {Y : Fin k → Finset ℕ} (hsub : ∀ i, Y i ⊆ Z)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Y i) (Y j)))
    (hsum : ∀ i, (Y i).sum id ≤ t) (hcard : ∀ i, (Y i).card ≤ c) :
    1 - δ ≤ ((cardColorCodingLaw k Z t c δ).toOuterMeasure
      {S : Finset (Fin (2 * k) → ℕ) |
        packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S}).toReal := by
  let U := Finset.univ.biUnion Y
  have hUZ : U ⊆ Z := Finset.biUnion_subset.mpr fun i _ ↦ hsub i
  have hUcard : U.card ≤ k * c := by
    calc U.card ≤ ∑ i : Fin k, (Y i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, c := Finset.sum_le_sum fun i _ ↦ hcard i
      _ = k * c := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hB : U.card ^ 2 ≤ colorCodingBuckets k c :=
    (Nat.pow_le_pow_left hUcard 2).trans (le_max_right 1 _)
  have hhalf := prob_splits_ge_half Z hUZ hB
  have hfail_single : ((uniformHashPMF Z (colorCodingBuckets k c)).toOuterMeasure
      {h | Splits Z h U}ᶜ).toReal ≤ 1 / 2 := by
    have := toOuterMeasure_toReal_add_compl (uniformHashPMF Z (colorCodingBuckets k c))
      {h | Splits Z h U}
    linarith
  have hfail_all : ((repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).toOuterMeasure
      {hs | ∀ j, hs j ∉ {h | Splits Z h U}}).toReal ≤ δ := by
    rw [repeatedHashPMF, prob_pi_forall_not_eq_pow]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hfail_single _).trans
      (half_pow_colorCodingReps_le hδ)
  have hcov : {hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c) |
      ∃ j, Splits Z (hs j) U} ⊆
      {hs | packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈
        (cardColorCoding k Z t c δ hs).eval honest} := by
    rintro hs ⟨j, hj⟩
    exact (mem_eval_cardColorCodingRun_iff k Z t c _ _ hs _).mpr
      ⟨j, cardColorCodingTrial_complete hsub hdisj hsum hcard hj⟩
  have hcompl := toOuterMeasure_toReal_add_compl
    (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ))
    {hs | ∃ j, Splits Z (hs j) U}
  have hcompl_eq : ({hs : Fin (colorCodingReps δ) → Z → Fin (colorCodingBuckets k c) |
      ∃ j, Splits Z (hs j) U}ᶜ : Set _) = {hs | ∀ j, hs j ∉ {h | Splits Z h U}} := by
    ext hs; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
  rw [hcompl_eq] at hcompl
  have hgood_ge : 1 - δ ≤ ((repeatedHashPMF Z (colorCodingBuckets k c)
      (colorCodingReps δ)).toOuterMeasure {hs | ∃ j, Splits Z (hs j) U}).toReal := by linarith
  have hmap_eq : (cardColorCodingLaw k Z t c δ).toOuterMeasure
      {S : Finset (Fin (2 * k) → ℕ) |
        packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S} =
      (repeatedHashPMF Z (colorCodingBuckets k c) (colorCodingReps δ)).toOuterMeasure
        {hs | packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈
          (cardColorCoding k Z t c δ hs).eval honest} := by
    rw [cardColorCodingLaw, PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap_eq]
  exact hgood_ge.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hcov))

/-- **Algorithm 8 (`CardColorCoding`, repaired, `main.tex` L677–703)**:
For fixed `k ≥ 1`, repaired `CardColorCoding` is one-sided sound, succeeds w.p. `≥ 1 - δ`,
and executes `O_k(c^{k+2} (log(1/δ) + 1) t^k (log(tc) + 1))` arithmetic queries. -/
theorem lemma_cardColorCoding {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t c : ℕ) (δ : ℝ),
      1 ≤ t → 1 ≤ c → 0 < δ → δ ≤ 1 →
        (∀ S ∈ (cardColorCodingLaw k Z t c δ).support, ∀ v ∈ S,
          HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧
            (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c)) ∧
        (∀ Y : Fin k → Finset ℕ, (∀ i, Y i ⊆ Z) →
          Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) →
          (∀ i, (Y i).sum id ≤ t) → (∀ i, (Y i).card ≤ c) →
          1 - δ ≤ ((cardColorCodingLaw k Z t c δ).toOuterMeasure
            {S | packPair (fun i ↦ (Y i).sum id) (fun i ↦ (Y i).card) ∈ S}).toReal) ∧
        (∀ hs, ((cardColorCoding k Z t c δ hs).countQueries honest : ℝ) ≤
          C * (c : ℝ) ^ (k + 2) * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k *
            (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Klog : ℝ := 4 / Real.log 2 + 12
  set Krep : ℝ := 1 / Real.log 2 + 2
  set C₀ : ℝ := (k : ℝ) ^ 2 * Krep * 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog
  refine ⟨C₀, by positivity, fun Z t c δ ht hc hδ hδ1 ↦ ?_⟩
  refine ⟨fun S hS v hv ↦ cardColorCodingLaw_sound k Z t c δ hS hv,
    fun Y hsub hdisj hsum hcard ↦ cardColorCoding_prob_ge Z t c hδ hsub hdisj hsum hcard,
    fun hs ↦ ?_⟩
  have hq : ((cardColorCoding k Z t c δ hs).countQueries honest : ℝ) ≤
      (colorCodingReps δ : ℝ) * (colorCodingBuckets k c : ℝ) *
        (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k * ((c : ℝ) + 1) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (c + 1) : ℝ) + 4)) := by
    exact_mod_cast countQueries_cardColorCodingRun_le hk Z t c (colorCodingBuckets k c)
      (colorCodingReps δ) hs
  have hB : (colorCodingBuckets k c : ℝ) = (k : ℝ) ^ 2 * (c : ℝ) ^ 2 := by
    have h1 : 1 ≤ (k * c) ^ 2 := one_le_pow₀ (Nat.mul_pos hk hc)
    rw [show colorCodingBuckets k c = (k * c) ^ 2 from max_eq_right h1, mul_pow]; push_cast; rfl
  have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hrep : (colorCodingReps δ : ℝ) ≤ Krep * (Real.log (1 / δ) + 1) := by
    have h1 := colorCodingReps_le hδ hδ1
    have h2 : Real.log (1 / δ) / Real.log 2 = (1 / Real.log 2) * Real.log (1 / δ) := by ring
    simp only [Krep]
    nlinarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2]
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hcp1 : ((c : ℝ) + 1) ^ k ≤ 2 ^ k * (c : ℝ) ^ k := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlogtc : (Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (c + 1) : ℝ) + 4 ≤
      Klog * (Real.log ((t * c : ℕ) : ℝ) + 1) := by
    have h1 := natLog_succ_add_two_le ht
    have h2 := natLog_succ_add_two_le hc
    have h3 : Real.log (t : ℝ) ≤ Real.log ((t * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast Nat.le_mul_of_pos_right t hc)
    have h4 : Real.log (c : ℝ) ≤ Real.log ((t * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast Nat.le_mul_of_pos_left c ht)
    have hK : 2 * (2 / Real.log 2 + 6) = Klog := by simp only [Klog]; ring
    have hposK : 0 ≤ 2 / Real.log 2 + 6 := by positivity
    have h1' : (Nat.log 2 (t + 1) : ℝ) + 2 ≤
        (2 / Real.log 2 + 6) * (Real.log ((t * c : ℕ) : ℝ) + 1) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hposK)
    have h2' : (Nat.log 2 (c + 1) : ℝ) + 2 ≤
        (2 / Real.log 2 + 6) * (Real.log ((t * c : ℕ) : ℝ) + 1) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hposK)
    rw [← hK]
    linarith
  have hpowc : (c : ℝ) ^ 2 * (c : ℝ) ^ k = (c : ℝ) ^ (k + 2) := by
    rw [← pow_add, add_comm]
  calc ((cardColorCoding k Z t c δ hs).countQueries honest : ℝ)
      ≤ (Krep * (Real.log (1 / δ) + 1)) * ((k : ℝ) ^ 2 * (c : ℝ) ^ 2) *
          (9 * (k : ℝ) * 4 ^ (2 * k) * (2 ^ k * (t : ℝ) ^ k) * (2 ^ k * (c : ℝ) ^ k) *
            (Klog * (Real.log ((t * c : ℕ) : ℝ) + 1))) := by
        refine hq.trans ?_
        rw [← hB]
        gcongr
    _ = C₀ * ((c : ℝ) ^ 2 * (c : ℝ) ^ k) * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k *
          (Real.log ((t * c : ℕ) : ℝ) + 1) := by simp only [C₀]; ring
    _ = C₀ * (c : ℝ) ^ (k + 2) * (Real.log (1 / δ) + 1) * (t : ℝ) ^ k *
          (Real.log ((t * c : ℕ) : ℝ) + 1) := by rw [hpowc]

end Papers.arxiv_2112_04244
