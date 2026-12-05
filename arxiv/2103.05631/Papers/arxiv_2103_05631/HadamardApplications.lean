module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_05631.PaleyHadamard
public import Papers.arxiv_2103_05631.VMatrixDecomp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort

/-!
# Dyadic Bucketing and Between-Squares Kronecker Rigidity Bounds

This module formalizes Lemmas 6.5 and 6.6 (`\label{sec:Hadamard}`) of Bohdan Kivva, *"Improved
upper bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under standard Lean
axioms. Theorem 6.1 / 1.8, Corollary 1.9, Theorem 6.2, Theorem 6.3 / 1.6, Remark 1.7, and
Conjecture 1.5 are formalized in `Papers.«arxiv-2103.05631».KroneckerClosureNonRigidity`.

## Main results

* `rowColumnRigidity_piKronecker_between_squares`: row–column rigidity bound for Kronecker products
  of matrices with factor sizes in `[b, b ^ 2]` (**Lemma 6.5**, `\label{lem:ten-betw-squares}`).
* `rowColumnRigidity_piKronecker_ge_bound`, `rowColumnRigidity_piKronecker_ge_bound_logb`:
  double-exponential dyadic bucketing bound for Kronecker products of matrices with factor sizes
  `d_i ≥ b` (**Lemma 6.6**, `\label{lem:general-ten-bound}`), in both exact bucket-count form and
  literal base-`2` iterated-logarithm form.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Combinatorial, rank, and Kronecker splitting helpers -/

section Helpers

private lemma rank_sum_le {m n F : Type*} [Fintype n] [Field F]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix m n F) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma maxRowColSupport_sum_le {m n R : Type*} [Fintype m] [Fintype n]
    [AddCommMonoid R] {ι : Type*} (s : Finset ι) (f : ι → Matrix m n R) :
    maxRowColSupport (∑ i ∈ s, f i) ≤ ∑ i ∈ s, maxRowColSupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (maxRowColSupport_add_le _ _).trans (Nat.add_le_add_left ih _)

private def tupleIndexSuccEquiv' {k : ℕ} (d : Fin (k + 1) → ℕ) :
    TupleIndex d ≃ Fin (d 0) × TupleIndex (fun j : Fin k ↦ d j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (by simp) (by ext j; simp)

private lemma maxRowColSupport_piKronecker_le {k : ℕ} {d : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    maxRowColSupport (piKronecker M) ≤ ∏ i : Fin k, maxRowColSupport (M i) := by
  induction k with
  | zero =>
      refine (maxRowColSupport_le_card _).trans ?_
      simp
  | succ k ih =>
      let e := tupleIndexSuccEquiv' d
      have hsub : Matrix.reindex e e (piKronecker M) =
          M 0 ⊗ₖ piKronecker (fun j : Fin k ↦ M j.succ) := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply,
          Matrix.kronecker_apply]
        have h0 : e.symm (a₀, a') 0 = a₀ := rfl
        have hb0 : e.symm (b₀, b') 0 = b₀ := rfl
        have hs : ∀ j : Fin k, e.symm (a₀, a') j.succ = a' j := fun _ ↦ rfl
        have hbs : ∀ j : Fin k, e.symm (b₀, b') j.succ = b' j := fun _ ↦ rfl
        rw [Fin.prod_univ_succ]
        simp only [h0, hb0, hs, hbs]
      rw [← maxRowColSupport_reindex e e (piKronecker M), hsub, Fin.prod_univ_succ]
      exact (maxRowColSupport_kronecker_le _ _).trans
        (Nat.mul_le_mul_left _ (ih fun j : Fin k ↦ M j.succ))

private lemma piKronecker_add {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommRing R]
    (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    piKronecker (fun i ↦ A i + E i) =
      ∑ S : Finset (Fin k), piKronecker (fun i ↦ if i ∈ S then A i else E i) := by
  ext x y
  simp only [piKronecker_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [hnot]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [hi]

private noncomputable def smallPrefix {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    Finset (Fin k) :=
  Finset.univ.map
    ⟨fun j : Fin t ↦ S.orderEmbOfFin rfl (Fin.castLE ht j),
      fun _ _ h ↦ Fin.castLE_injective ht ((S.orderEmbOfFin rfl).injective h)⟩

private lemma smallPrefix_card {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    (smallPrefix S ht).card = t := by
  simp [smallPrefix]

private lemma smallPrefix_subset {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    smallPrefix S ht ⊆ S := by
  intro i hi
  dsimp only [smallPrefix] at hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.orderEmbOfFin_mem S rfl _

private lemma smallPrefix_downward {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card)
    (ht1 : 1 ≤ t) {i : Fin k} (hi : i ∈ S)
    (hS₀ : (smallPrefix S ht).Nonempty := Finset.card_pos.mp (by rw [smallPrefix_card]; omega)) :
    i ≤ (smallPrefix S ht).max' hS₀ → i ∈ smallPrefix S ht := by
  intro himax
  have hmax_mem : (smallPrefix S ht).max' hS₀ ∈ smallPrefix S ht := Finset.max'_mem _ hS₀
  dsimp only [smallPrefix] at hmax_mem
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_map.mp hmax_mem
  change (S.orderEmbOfFin rfl) (Fin.castLE ht j₀) = (smallPrefix S ht).max' hS₀ at hj₀
  have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨r, hr⟩ := hrange
  have hle_emb : S.orderEmbOfFin rfl r ≤ S.orderEmbOfFin rfl (Fin.castLE ht j₀) := by
    rw [hr, hj₀]
    exact himax
  have hle_fin : r ≤ Fin.castLE ht j₀ := (S.orderEmbOfFin rfl).le_iff_le.mp hle_emb
  have hr_lt : r.val < t := lt_of_le_of_lt hle_fin j₀.isLt
  dsimp only [smallPrefix]
  refine Finset.mem_map.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, ?_⟩
  exact hr

private lemma smallPrefix_union_eq {k t : ℕ} (S₀ : Finset (Fin k))
    (hcard : S₀.card = t) (ht1 : 1 ≤ t) (R : Finset (Fin k))
    (hR : ∀ j ∈ R, S₀.max' (Finset.card_pos.mp (by omega)) < j) :
    ∃ ht : t ≤ (S₀ ∪ R).card, smallPrefix (S₀ ∪ R) ht = S₀ := by
  have hsub_le := Finset.card_le_card (Finset.subset_union_left (s₁ := S₀) (s₂ := R))
  have ht : t ≤ (S₀ ∪ R).card := by omega
  refine ⟨ht, ?_⟩
  set S₁ := smallPrefix (S₀ ∪ R) ht
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁ : S₁.Nonempty := Finset.card_pos.mp (by rw [smallPrefix_card]; omega)
  set m₀ := S₀.max' hS₀
  set m₁ := S₁.max' hS₁
  rcases le_total m₀ m₁ with h01 | h10
  · refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [smallPrefix_card, hcard])).symm
    have hxm : x ≤ m₁ := (Finset.le_max' S₀ x hx).trans h01
    exact smallPrefix_downward (S₀ ∪ R) ht ht1 (Finset.mem_union_left R hx) hS₁ hxm
  · refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [smallPrefix_card, hcard])
    have hx_mem : x ∈ S₀ ∪ R := smallPrefix_subset (S₀ ∪ R) ht hx
    have hxm : x ≤ m₀ := (Finset.le_max' S₁ x hx).trans h10
    rcases Finset.mem_union.mp hx_mem with hx0 | hxR
    · exact hx0
    · exact absurd hxm (not_le.mpr (hR x hxR))

private lemma sum_filter_card_ge {k t : ℕ} (ht1 : 1 ≤ t) {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin k) → M) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ t ≤ S.card), f S =
      ∑ S₀ ∈ Finset.univ.powersetCard t,
        ∑ R ∈ (Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)).powerset,
          f (S₀ ∪ R) := by
  classical
  set Big := Finset.univ.filter (fun S : Finset (Fin k) ↦ t ≤ S.card)
  set P := (Finset.univ : Finset (Fin k)).powersetCard t
  let g : Finset (Fin k) → Finset (Fin k) := fun S ↦
    if h : t ≤ S.card then smallPrefix S h else ∅
  have hmaps : ∀ S ∈ Big, g S ∈ P := by
    intro S hS
    have ht : t ≤ S.card := (Finset.mem_filter.mp hS).2
    simp only [g, ht, ↓reduceDIte, P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact smallPrefix_card S ht
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun S₀ hS₀P ↦ ?_
  have hcard : S₀.card = t := (Finset.mem_powersetCard.mp hS₀P).2
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  set U := Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)
  have hU_eq : U = Finset.univ.filter (fun i : Fin k ↦ S₀.max' hS₀ < i) := by
    ext i
    simp [U, Finset.max'_lt_iff]
  have hfib : Big.filter (fun S ↦ g S = S₀) = U.powerset.image (fun R ↦ S₀ ∪ R) := by
    ext S
    simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset, hU_eq]
    constructor
    · rintro ⟨ht, hg⟩
      simp only [g, ht, ↓reduceDIte] at hg
      have hS₁ : (smallPrefix S ht).Nonempty := Finset.card_pos.mp (by rw [smallPrefix_card]; omega)
      refine ⟨S \ S₀, fun i hi ↦ ?_, ?_⟩
      · obtain ⟨hiS, hinot⟩ := Finset.mem_sdiff.mp hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, not_le.mp fun hle ↦ hinot ?_⟩
        rw [← hg]
        have hle' : i ≤ (smallPrefix S ht).max' hS₁ := by simpa [hg] using hle
        exact smallPrefix_downward S ht ht1 hiS hS₁ hle'
      · have hsub : S₀ ⊆ S := hg ▸ smallPrefix_subset S ht
        exact Finset.union_sdiff_of_subset hsub
    · rintro ⟨R, hRU, rfl⟩
      have hR : ∀ j ∈ R, S₀.max' hS₀ < j := fun j hj ↦ (Finset.mem_filter.mp (hRU hj)).2
      obtain ⟨ht, hpre⟩ := smallPrefix_union_eq S₀ hcard ht1 R hR
      exact ⟨ht, by simp only [g, ht, ↓reduceDIte, hpre]⟩
  rw [hfib, Finset.sum_image]
  intro R₁ hR₁ R₂ hR₂ heq
  dsimp only at heq
  rw [hU_eq] at hR₁ hR₂
  have hdisj1 : Disjoint S₀ R₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦
    not_lt.mpr (Finset.le_max' S₀ x hx0)
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hR₁) hx1)).2
  have hdisj2 : Disjoint S₀ R₂ := Finset.disjoint_left.mpr fun x hx0 hx2 ↦
    not_lt.mpr (Finset.le_max' S₀ x hx0)
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hR₂) hx2)).2
  calc
    R₁ = (S₀ ∪ R₁) \ S₀ := (Finset.union_sdiff_cancel_left hdisj1).symm
    _ = (S₀ ∪ R₂) \ S₀ := by rw [heq]
    _ = R₂ := Finset.union_sdiff_cancel_left hdisj2

private noncomputable def upperComplete {k : ℕ} {d : Fin k → ℕ} {R : Type*} [Add R]
    (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R)
    (S₀ : Finset (Fin k)) : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R :=
  fun i ↦ if hS₀ : S₀.Nonempty then
    if i ∈ S₀ then A i else if i ≤ S₀.max' hS₀ then E i else A i + E i
  else E i

private lemma sum_powerset_upper_piKronecker {k : ℕ} {d : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R)
    (S₀ : Finset (Fin k)) (hS₀ : S₀.Nonempty) :
    let U := Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)
    ∑ V ∈ U.powerset, piKronecker (fun i ↦ if i ∈ S₀ ∪ V then A i else E i) =
      piKronecker (upperComplete A E S₀) := by
  intro U
  set m₀ := S₀.max' hS₀
  have hU_eq : U = Finset.univ.filter (fun i : Fin k ↦ m₀ < i) := by
    ext i
    simp [U, m₀]
  ext x y
  simp only [Matrix.sum_apply, piKronecker_apply, upperComplete, hS₀, ↓reduceDIte]
  let I_le := Finset.univ.filter (fun i : Fin k ↦ i ≤ m₀)
  have huniv_split : (Finset.univ : Finset (Fin k)) = I_le ∪ U := by
    ext i
    simp only [I_le, hU_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact le_or_gt i m₀
  have hdisj_le_U : Disjoint I_le U := Finset.disjoint_left.mpr fun i h1 h2 ↦
    not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hU_eq ▸ h2)).2
  have hS₀_sub : S₀ ⊆ I_le := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' S₀ i hi⟩
  have hS₀_disj_diff : Disjoint S₀ (I_le \ S₀) := disjoint_sdiff_self_right
  have hI_le_split : I_le = S₀ ∪ (I_le \ S₀) := (Finset.union_sdiff_of_subset hS₀_sub).symm
  have hterm : ∀ V ∈ U.powerset,
      (∏ i : Fin k, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) =
      ((∏ i ∈ S₀, A i (x i) (y i)) * (∏ i ∈ I_le \ S₀, E i (x i) (y i))) *
        (∏ i ∈ U, if i ∈ V then A i (x i) (y i) else E i (x i) (y i)) := by
    intro V hVU
    have hVU' : V ⊆ U := Finset.mem_powerset.mp hVU
    have hsplit : (∏ i : Fin k, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) =
        ((∏ i ∈ S₀, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) *
          (∏ i ∈ I_le \ S₀, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i))) *
          (∏ i ∈ U, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) := by
      rw [← Finset.prod_union hS₀_disj_diff, ← hI_le_split, ← Finset.prod_union hdisj_le_U,
        ← huniv_split]
    rw [hsplit]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiU : i ∈ S₀ ∪ V := Finset.mem_union_left V hi
        simp [hiU]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨hi_le, hi_not0⟩ := Finset.mem_sdiff.mp hi
        have hi_notU : i ∉ U := fun hiU ↦
          not_lt.mpr (Finset.mem_filter.mp hi_le).2 (Finset.mem_filter.mp (hU_eq ▸ hiU)).2
        have hi_notV : i ∉ V := fun hiV ↦ hi_notU (hVU' hiV)
        have hi_not : i ∉ S₀ ∪ V := by simp [hi_not0, hi_notV]
        simp [hi_not]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_not0 : i ∉ S₀ := fun hi0 ↦
        not_lt.mpr (Finset.le_max' S₀ i hi0) (Finset.mem_filter.mp (hU_eq ▸ hi)).2
      by_cases hiV : i ∈ V
      · have hiU : i ∈ S₀ ∪ V := Finset.mem_union_right S₀ hiV
        simp [hiV, hiU]
      · have hi_not : i ∉ S₀ ∪ V := by simp [hi_not0, hiV]
        simp [hiV, hi_not]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprod_U : (∑ V ∈ U.powerset, ∏ i ∈ U, if i ∈ V then A i (x i) (y i) else E i (x i) (y i)) =
      ∏ i ∈ U, (A i (x i) (y i) + E i (x i) (y i)) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun V hVU ↦ ?_
    have hVU' : V ⊆ U := Finset.mem_powerset.mp hVU
    rw [← Finset.prod_sdiff hVU', mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ V := (Finset.mem_sdiff.mp hi).2
      simp [hnot]
  rw [hprod_U]
  let f : Fin k → R := fun i ↦
    (if i ∈ S₀ then A i else if i ≤ m₀ then E i else A i + E i) (x i) (y i)
  have hrhs_split : (∏ i : Fin k, f i) =
      ((∏ i ∈ S₀, f i) * (∏ i ∈ I_le \ S₀, f i)) * (∏ i ∈ U, f i) := by
    rw [← Finset.prod_union hS₀_disj_diff, ← hI_le_split, ← Finset.prod_union hdisj_le_U,
      ← huniv_split]
  rw [hrhs_split]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [f, hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      obtain ⟨hi_le, hi_not0⟩ := Finset.mem_sdiff.mp hi
      have hle : i ≤ m₀ := (Finset.mem_filter.mp hi_le).2
      simp [f, hi_not0, hle]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hgt : m₀ < i := (Finset.mem_filter.mp (hU_eq ▸ hi)).2
    have hi_not0 : i ∉ S₀ := fun hi0 ↦ not_lt.mpr (Finset.le_max' S₀ i hi0) hgt
    have hi_not_le : ¬ i ≤ m₀ := not_le.mpr hgt
    simp [f, hi_not0, hi_not_le]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    ∏ i ∈ s, (f i) ^ y = (∏ i ∈ s, f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_choose_lt_ceil_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let t := Nat.ceil (ε * (k : ℝ))
    ((Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < t)).card : ℝ) ≤
      (3 / ε) ^ (ε * (k : ℝ)) := by
  intro t
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hεk_pos : 0 < ε * (k : ℝ) := mul_pos hε0 hk_pos
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hεk_pos).ne'
  have ht_le_k : t ≤ k := Nat.ceil_le.mpr (by nlinarith)
  have h3ε_gt1 : 1 < 3 / ε := by
    rw [one_lt_div hε0]
    linarith
  have hcard_eq :
      (Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < t)).card =
        ∑ j ∈ Finset.range ((t - 1) + 1), Nat.choose k j := by
    have hsub : Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < t) =
        (Finset.range ((t - 1) + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Fin k)).powersetCard j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hlt
        exact ⟨S.card, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun S hSi hSj ↦
        hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
  rw [hcard_eq, Nat.cast_sum]
  set m : ℕ := t - 1
  have hm_le_k : m ≤ k := Nat.sub_le_of_le_add (by omega)
  have hm_lt_εk : (m : ℝ) < ε * (k : ℝ) := by
    have hlt : m < t := Nat.sub_lt ht1 zero_lt_one
    exact Nat.lt_ceil.mp hlt
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp only [hm0, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one]
    exact Real.one_le_rpow h3ε_gt1.le hεk_pos.le
  · have htail := sum_choose_le_exp_div_pow hm_le_k
    refine htail.trans ?_
    have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    set x : ℝ := ε * (k : ℝ) / (m : ℝ)
    have hx_gt1 : 1 < x := (one_lt_div hm_r).mpr hm_lt_εk
    have hx_eq : ε * (k : ℝ) = x * (m : ℝ) := (div_mul_cancel₀ _ hm_r.ne').symm
    have hbase : Real.exp 1 * (k : ℝ) / (m : ℝ) ≤ (3 / ε) ^ x := by
      have hid : Real.exp 1 * (k : ℝ) / (m : ℝ) = (Real.exp 1 * x) * (1 / ε) := by
        dsimp only [x]
        field_simp [hm_r.ne', hε0.ne']
      rw [hid, show (3 : ℝ) / ε = 3 * (1 / ε) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · calc
          Real.exp 1 * x = Real.exp 1 * ((x - 1) + 1) := by ring
          _ ≤ Real.exp 1 * Real.exp (x - 1) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - 1)])
                (Real.exp_nonneg _)
          _ = Real.exp (1 + (x - 1)) := (Real.exp_add _ _).symm
          _ = Real.exp x := by ring_nf
          _ = (Real.exp 1) ^ x := by rw [← Real.exp_mul, one_mul]
          _ ≤ (3 : ℝ) ^ x := Real.rpow_le_rpow (Real.exp_nonneg _) exp_one_le_three (by linarith)
      · have h1ε_gt1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
        simpa using Real.rpow_le_rpow_of_exponent_le h1ε_gt1 hx_gt1.le
    calc
      (Real.exp 1 * (k : ℝ) / (m : ℝ)) ^ m
        ≤ ((3 / ε) ^ x) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ = ((3 / ε) ^ x) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
      _ = (3 / ε) ^ (x * (m : ℝ)) := (Real.rpow_mul (by positivity) x (m : ℝ)).symm
      _ = (3 / ε) ^ (ε * (k : ℝ)) := by rw [hx_eq]

private lemma rowColumnRigidity_piKronecker_le {F : Type*} [Field F]
    {m : ℕ} (dim : Fin m → ℕ) (hdim : ∀ i : Fin m, 1 ≤ dim i)
    (A : ∀ i : Fin m, Matrix (Fin (dim i)) (Fin (dim i)) F)
    (r : Fin m → ℕ) :
    let N : ℕ := ∏ i : Fin m, dim i
    rowColumnRigidity (piKronecker A) (∑ i : Fin m, r i * (N / dim i)) ≤
      ∏ i : Fin m, rowColumnRigidity (A i) (r i) := by
  induction m with
  | zero =>
      intro N
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
      exact (rowColumnRigidity_le_card _ 0).trans (by simp)
  | succ m ih =>
      intro N
      let e := tupleIndexSuccEquiv' dim
      have hsub : Matrix.reindex e e (piKronecker A) =
          A 0 ⊗ₖ piKronecker (fun j : Fin m ↦ A j.succ) := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply,
          Matrix.kronecker_apply]
        have h0 : e.symm (a₀, a') 0 = a₀ := rfl
        have hb0 : e.symm (b₀, b') 0 = b₀ := rfl
        have hs : ∀ j : Fin m, e.symm (a₀, a') j.succ = a' j := fun _ ↦ rfl
        have hbs : ∀ j : Fin m, e.symm (b₀, b') j.succ = b' j := fun _ ↦ rfl
        rw [Fin.prod_univ_succ]
        simp only [h0, hb0, hs, hbs]
      set N' : ℕ := ∏ j : Fin m, dim j.succ
      have hN_eq : N = dim 0 * N' := Fin.prod_univ_succ dim
      have hdiv0 : N / dim 0 = N' := by
        rw [hN_eq]
        exact Nat.mul_div_right N' (hdim 0)
      have hdiv_succ : ∀ j : Fin m, N / dim j.succ = dim 0 * (N' / dim j.succ) := by
        intro j
        have hdvd : dim j.succ ∣ N' :=
          Finset.dvd_prod_of_mem (fun k ↦ dim k.succ) (Finset.mem_univ j)
        rw [hN_eq]
        exact Nat.mul_div_assoc (dim 0) hdvd
      have hr_eq : (∑ i : Fin (m + 1), r i * (N / dim i)) =
          r 0 * N' + (∑ j : Fin m, r j.succ * (N' / dim j.succ)) * dim 0 := by
        rw [Fin.sum_univ_succ, hdiv0]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hdiv_succ j]
        ring
      have hcard_s' : Fintype.card (TupleIndex (fun j : Fin m ↦ dim j.succ)) = N' := by
        simp [Fintype.card_pi, N']
      rw [Fin.prod_univ_succ, hr_eq, ← rowColumnRigidity_reindex e e, hsub, ← hcard_s']
      simpa using (rowColumnRigidity_kronecker_le
        (A 0) (piKronecker (fun j : Fin m ↦ A j.succ))
        (r 0) (∑ j : Fin m, r j.succ * (N' / dim j.succ))).trans
        (Nat.mul_le_mul_left _
          (ih (fun j ↦ dim j.succ) (fun j ↦ hdim j.succ) (fun j ↦ A j.succ) (fun j ↦ r j.succ)))

end Helpers

/-! ### 2. Kronecker products between `b` and `b ^ 2` (Lemma 6.5) -/

section BetweenSquares

/-- **Lemma 6.5** (`\label{lem:ten-betw-squares}`): If `2 ≤ b ≤ d i ≤ b ^ 2` for all `i`,
`0 < ε < 1`, `γ * log b ≥ 2 * log (3 / ε)`, `b ≥ 3 / ε`, and each `M i` satisfies
`R_F^{rc}(M i, ⌊d i ^ (1 - γ)⌋₊) ≤ d i ^ ε`, then for `n = ∏ i, d i`,
`R_F^{rc}(⨂ i, M i, ⌊n ^ (1 - ε * γ / 4)⌋₊) ≤ n ^ (4 * ε)`. -/
theorem rowColumnRigidity_piKronecker_between_squares {F : Type*} [Field F]
    {b k : ℕ} (hb : 2 ≤ b) {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ)
    (hγb : 2 * Real.log (3 / ε) ≤ γ * Real.log b) (hbε : 3 / ε ≤ (b : ℝ))
    {d : Fin k → ℕ} (hd : ∀ i : Fin k, b ≤ d i ∧ d i ≤ b ^ 2)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F)
    (hM : ∀ i : Fin k,
      (rowColumnRigidity (M i) ⌊(d i : ℝ) ^ (1 - γ)⌋₊ : ℝ) ≤ (d i : ℝ) ^ ε) :
    let n : ℝ := ∏ i : Fin k, (d i : ℝ)
    (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - ε * γ / 4)⌋₊ : ℝ) ≤ n ^ (4 * ε) := by
  intro n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hn1 : n = 1 := by simp [n]
    have hrk : (piKronecker M).rank ≤ ⌊n ^ (1 - ε * γ / 4)⌋₊ := by
      rw [hn1, Real.one_rpow, Nat.floor_one]
      exact (piKronecker M).rank_le_card_width.trans (by simp)
    rw [rowColumnRigidity_eq_zero_of_rank_le hrk, hn1, Real.one_rpow]
    simp
  · classical
    have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hb_pos : 0 < (b : ℝ) := by linarith
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have h3ε_pos : 0 < 3 / ε := by positivity
    have h3ε_gt1 : 1 < 3 / ε := by rw [one_lt_div hε0]; linarith
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hεk_pos : 0 < ε * (k : ℝ) := mul_pos hε0 hk_pos
    have hbk_le_n : (b : ℝ) ^ k ≤ n := by
      have hprod : (∏ _i : Fin k, (b : ℝ)) ≤ ∏ i : Fin k, (d i : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hb_pos.le) (fun i _ ↦ by exact_mod_cast (hd i).1)
      simpa [n] using hprod
    have hn_le_b2k : n ≤ (b : ℝ) ^ (2 * k) := by
      have hprod : (∏ i : Fin k, (d i : ℝ)) ≤ ∏ _i : Fin k, ((b : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ by
          have hdi : d i ≤ b ^ 2 := (hd i).2
          exact_mod_cast hdi)
      simpa [n, ← pow_mul] using hprod
    have hn_gt1 : 1 < n := by
      have h1 : (2 : ℝ) ≤ (b : ℝ) ^ k := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
          _ ≤ (b : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hb_r k
      linarith
    have hn_pos : 0 < n := by linarith
    -- Extract low-rank + sparse decomposition `M i = A i + E i`
    choose E hE_rank hE_supp using fun i : Fin k ↦
      exists_rowColumnRigidity_witness (M i) ⌊(d i : ℝ) ^ (1 - γ)⌋₊
    let A : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F := fun i ↦ M i - E i
    have hAE_eq : (fun i : Fin k ↦ A i + E i) = M := funext fun i ↦ sub_add_cancel (M i) (E i)
    have hA_rank : ∀ i : Fin k, ((A i).rank : ℝ) ≤ (d i : ℝ) * (b : ℝ) ^ (-γ) := by
      intro i
      have hdi_pos : 0 < (d i : ℝ) := Nat.cast_pos.mpr (by have := (hd i).1; omega)
      have hbi_le : (b : ℝ) ≤ (d i : ℝ) := by exact_mod_cast (hd i).1
      calc
        ((A i).rank : ℝ) ≤ (⌊(d i : ℝ) ^ (1 - γ)⌋₊ : ℝ) := Nat.cast_le.mpr (hE_rank i)
        _ ≤ (d i : ℝ) ^ (1 - γ) := Nat.floor_le (Real.rpow_nonneg hdi_pos.le _)
        _ = (d i : ℝ) * (d i : ℝ) ^ (-γ) := by
            rw [sub_eq_add_neg, Real.rpow_add hdi_pos, Real.rpow_one]
        _ ≤ (d i : ℝ) * (b : ℝ) ^ (-γ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hb_pos hbi_le (neg_nonpos.mpr hγ0.le)) hdi_pos.le
    have hE_supp_le : ∀ i : Fin k, (maxRowColSupport (E i) : ℝ) ≤ (d i : ℝ) ^ ε := fun i ↦
      (Nat.cast_le.mpr (hE_supp i)).trans (hM i)
    -- Split expansion of `piKronecker M` at `t = Nat.ceil (ε * k)`
    set t : ℕ := Nat.ceil (ε * (k : ℝ))
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hεk_pos).ne'
    have ht_le_k : t ≤ k := Nat.ceil_le.mpr (by nlinarith)
    have hεk_le_t : ε * (k : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    let T : Finset (Fin k) → Matrix (TupleIndex d) (TupleIndex d) F := fun S ↦
      piKronecker (fun i ↦ if i ∈ S then A i else E i)
    let Big := Finset.univ.filter (fun S : Finset (Fin k) ↦ t ≤ S.card)
    let Small := Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < t)
    let B_mat := ∑ S ∈ Big, T S
    let E_mat := ∑ S ∈ Small, T S
    have hdecomp : piKronecker M = B_mat + E_mat := by
      rw [← hAE_eq, piKronecker_add]
      have hpart :=
        Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin k))))
          (p := fun S : Finset (Fin k) ↦ t ≤ S.card) T
      simpa [Big, Small, B_mat, E_mat, not_le] using hpart.symm
    -- Step 1: Bound `B_mat.rank` by grouping by the `t` smallest elements
    have h3ε_le_bγ2 : 3 / ε ≤ (b : ℝ) ^ (γ / 2) := by
      rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_log h3ε_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hB_rank : (B_mat.rank : ℝ) ≤ n ^ (1 - ε * γ / 4) := by
      have hgroup : B_mat = ∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
          piKronecker (upperComplete A E S₀) := by
        dsimp only [B_mat]
        rw [sum_filter_card_ge ht1 T]
        refine Finset.sum_congr rfl fun S₀ hS₀P ↦ ?_
        have hcard : S₀.card = t := (Finset.mem_powersetCard.mp hS₀P).2
        have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
        have hsum := sum_powerset_upper_piKronecker A E S₀ hS₀
        simpa [T] using hsum
      have hterm_rank : ∀ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
          ((piKronecker (upperComplete A E S₀)).rank : ℝ) ≤ n * (b : ℝ) ^ (-γ * (t : ℝ)) := by
        intro S₀ hS₀P
        have hS₀_card : S₀.card = t := (Finset.mem_powersetCard.mp hS₀P).2
        have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
        rw [rank_piKronecker, Nat.cast_prod]
        have hfac : ∀ i : Fin k,
            ((upperComplete A E S₀ i).rank : ℝ) ≤
              (d i : ℝ) * (if i ∈ S₀ then (b : ℝ) ^ (-γ) else 1) := by
          intro i
          simp only [upperComplete, hS₀, ↓reduceDIte]
          by_cases hi : i ∈ S₀
          · simp only [hi, ↓reduceIte]
            exact hA_rank i
          · simp only [hi, ↓reduceIte, mul_one]
            split_ifs
            · exact_mod_cast (E i).rank_le_card_width.trans_eq (Fintype.card_fin (d i))
            · exact_mod_cast (A i + E i).rank_le_card_width.trans_eq (Fintype.card_fin (d i))
        calc
          ∏ i : Fin k, ((upperComplete A E S₀ i).rank : ℝ)
            ≤ ∏ i : Fin k, ((d i : ℝ) * (if i ∈ S₀ then (b : ℝ) ^ (-γ) else 1)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfac i)
          _ = (∏ i : Fin k, (d i : ℝ)) *
                (∏ i : Fin k, if i ∈ S₀ then (b : ℝ) ^ (-γ) else (1 : ℝ)) :=
              Finset.prod_mul_distrib
          _ = n * (∏ i ∈ S₀, (b : ℝ) ^ (-γ)) := by
              simp [n]
          _ = n * ((b : ℝ) ^ (-γ)) ^ t := by
              rw [Finset.prod_const, hS₀_card]
          _ = n * (b : ℝ) ^ (-γ * (t : ℝ)) := by
              rw [← Real.rpow_natCast ((b : ℝ) ^ (-γ)) t, ← Real.rpow_mul hb_pos.le]
      have hchoose_le : (Nat.choose k t : ℝ) ≤ (3 / ε) ^ t := by
        have h1 : (Nat.choose k t : ℝ) ≤
            ∑ i ∈ Finset.range (t + 1), (Nat.choose k i : ℝ) := by
          exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_self t))
        refine h1.trans ((sum_choose_le_exp_div_pow ht_le_k).trans ?_)
        refine pow_le_pow_left₀ (by positivity) ?_ t
        have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ ht_pos hε0]
        calc
          Real.exp 1 * (k : ℝ) * ε = Real.exp 1 * (ε * (k : ℝ)) := by ring
          _ ≤ 3 * (t : ℝ) := mul_le_mul exp_one_le_three hεk_le_t hεk_pos.le (by norm_num)
      calc
        (B_mat.rank : ℝ)
          ≤ ∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
              ((piKronecker (upperComplete A E S₀)).rank : ℝ) := by
              rw [hgroup, ← Nat.cast_sum]
              exact Nat.cast_le.mpr (rank_sum_le _ _)
        _ ≤ ∑ _S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
              (n * (b : ℝ) ^ (-γ * (t : ℝ))) :=
            Finset.sum_le_sum hterm_rank
        _ = (Nat.choose k t : ℝ) * (n * (b : ℝ) ^ (-γ * (t : ℝ))) := by
            simp [Finset.sum_const]
        _ ≤ (3 / ε) ^ t * (n * (b : ℝ) ^ (-γ * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ ≤ ((b : ℝ) ^ (γ / 2)) ^ t * (n * (b : ℝ) ^ (-γ * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ h3ε_pos.le h3ε_le_bγ2 t) (by positivity)
        _ = n * ((b : ℝ) ^ ((γ / 2) * (t : ℝ)) * (b : ℝ) ^ (-γ * (t : ℝ))) := by
            rw [← Real.rpow_natCast ((b : ℝ) ^ (γ / 2)) t, ← Real.rpow_mul hb_pos.le]
            ring
        _ = n * (b : ℝ) ^ (-(γ / 2) * (t : ℝ)) := by
            rw [← Real.rpow_add hb_pos]
            congr 2
            ring
        _ ≤ n * (b : ℝ) ^ (-(γ / 2) * (ε * (k : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            exact Real.rpow_le_rpow_of_exponent_le (by linarith)
              (mul_le_mul_of_nonpos_left hεk_le_t (by linarith))
        _ = n * ((b : ℝ) ^ (2 * k)) ^ (-ε * γ / 4) := by
            congr 1
            rw [← Real.rpow_natCast (b : ℝ) (2 * k), ← Real.rpow_mul hb_pos.le, Nat.cast_mul,
              Nat.cast_ofNat]
            congr 1
            ring
        _ ≤ n * n ^ (-ε * γ / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            have hneg_exp : -ε * γ / 4 ≤ 0 := by
              have : 0 ≤ ε * γ / 4 := by positivity
              linarith
            exact Real.rpow_le_rpow_of_nonpos hn_pos hn_le_b2k hneg_exp
        _ = n ^ (1 - ε * γ / 4) := by
            rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
            congr 2
            ring
    -- Step 2: Bound `maxRowColSupport E_mat`
    have hE_supp_total : (maxRowColSupport E_mat : ℝ) ≤ n ^ (4 * ε) := by
      have hterm_supp : ∀ S ∈ Small, (maxRowColSupport (T S) : ℝ) ≤ n ^ (3 * ε) := by
        intro S hS
        have hS_lt : S.card < t := (Finset.mem_filter.mp hS).2
        have hS_le_εk : (S.card : ℝ) ≤ ε * (k : ℝ) := (Nat.lt_ceil.mp hS_lt).le
        have hprod1 : (maxRowColSupport (T S) : ℝ) ≤
            ∏ i : Fin k, (maxRowColSupport (if i ∈ S then A i else E i) : ℝ) := by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (maxRowColSupport_piKronecker_le _)
        have hprod2 : (∏ i : Fin k, (maxRowColSupport (if i ∈ S then A i else E i) : ℝ)) ≤
            ((b : ℝ) ^ 2) ^ S.card * n ^ ε := by
          have hfac : ∀ i : Fin k,
              (maxRowColSupport (if i ∈ S then A i else E i) : ℝ) ≤
                (if i ∈ S then (b : ℝ) ^ 2 else 1) * (d i : ℝ) ^ ε := by
            intro i
            have hdi_ge1 : (1 : ℝ) ≤ (d i : ℝ) := by
              have : 2 ≤ d i := hb.trans (hd i).1
              exact_mod_cast (by omega : 1 ≤ d i)
            have hdi_rpow_ge1 : 1 ≤ (d i : ℝ) ^ ε := Real.one_le_rpow hdi_ge1 hε0.le
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              have hA_le_b2 : (maxRowColSupport (A i) : ℝ) ≤ (b : ℝ) ^ 2 := by
                have h1 : maxRowColSupport (A i) ≤ b ^ 2 :=
                  (maxRowColSupport_le_card (A i)).trans (by simpa using (hd i).2)
                exact_mod_cast h1
              calc
                (maxRowColSupport (A i) : ℝ) ≤ (b : ℝ) ^ 2 := hA_le_b2
                _ = (b : ℝ) ^ 2 * 1 := (mul_one _).symm
                _ ≤ (b : ℝ) ^ 2 * (d i : ℝ) ^ ε :=
                    mul_le_mul_of_nonneg_left hdi_rpow_ge1 (by positivity)
            · simp only [hi, ↓reduceIte, one_mul]
              exact hE_supp_le i
          calc
            ∏ i : Fin k, (maxRowColSupport (if i ∈ S then A i else E i) : ℝ)
              ≤ ∏ i : Fin k, ((if i ∈ S then (b : ℝ) ^ 2 else 1) * (d i : ℝ) ^ ε) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfac i)
            _ = (∏ i : Fin k, (if i ∈ S then (b : ℝ) ^ 2 else (1 : ℝ))) *
                  (∏ i : Fin k, (d i : ℝ) ^ ε) :=
                Finset.prod_mul_distrib
            _ = ((b : ℝ) ^ 2) ^ S.card * n ^ ε := by
                rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
                  finset_prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
        have hb2_le_n2ε : ((b : ℝ) ^ 2) ^ S.card ≤ n ^ (2 * ε) := by
          calc
            ((b : ℝ) ^ 2) ^ S.card = ((b : ℝ) ^ 2) ^ (S.card : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ ((b : ℝ) ^ 2) ^ (ε * (k : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by nlinarith) hS_le_εk
            _ = ((b : ℝ) ^ k) ^ (2 * ε) := by
                rw [← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_natCast (b : ℝ) k,
                  ← Real.rpow_mul hb_pos.le, ← Real.rpow_mul hb_pos.le]
                congr 1
                push_cast
                ring
            _ ≤ n ^ (2 * ε) :=
                Real.rpow_le_rpow (by positivity) hbk_le_n (by positivity)
        calc
          (maxRowColSupport (T S) : ℝ)
            ≤ ((b : ℝ) ^ 2) ^ S.card * n ^ ε := hprod1.trans hprod2
          _ ≤ n ^ (2 * ε) * n ^ ε :=
              mul_le_mul_of_nonneg_right hb2_le_n2ε (Real.rpow_nonneg hn_pos.le _)
          _ = n ^ (3 * ε) := by
              rw [← Real.rpow_add hn_pos]
              congr 1
              ring
      have hcard_small := sum_choose_lt_ceil_le hk hε0 hε1
      have h3ε_le_nε : (3 / ε) ^ (ε * (k : ℝ)) ≤ n ^ ε := by
        calc
          (3 / ε) ^ (ε * (k : ℝ)) ≤ (b : ℝ) ^ (ε * (k : ℝ)) :=
              Real.rpow_le_rpow h3ε_pos.le hbε hεk_pos.le
          _ = ((b : ℝ) ^ k) ^ ε := by
              rw [← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_mul hb_pos.le, mul_comm]
          _ ≤ n ^ ε := Real.rpow_le_rpow (by positivity) hbk_le_n hε0.le
      calc
        (maxRowColSupport E_mat : ℝ)
          ≤ ∑ S ∈ Small, (maxRowColSupport (T S) : ℝ) := by
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr (maxRowColSupport_sum_le _ _)
        _ ≤ ∑ _S ∈ Small, n ^ (3 * ε) := Finset.sum_le_sum hterm_supp
        _ = (Small.card : ℝ) * n ^ (3 * ε) := by simp [Finset.sum_const]
        _ ≤ (3 / ε) ^ (ε * (k : ℝ)) * n ^ (3 * ε) :=
            mul_le_mul_of_nonneg_right hcard_small (Real.rpow_nonneg hn_pos.le _)
        _ ≤ n ^ ε * n ^ (3 * ε) :=
            mul_le_mul_of_nonneg_right h3ε_le_nε (Real.rpow_nonneg hn_pos.le _)
        _ = n ^ (4 * ε) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
    have hrk_nat : (piKronecker M - E_mat).rank ≤ ⌊n ^ (1 - ε * γ / 4)⌋₊ := by
      have hsub : piKronecker M - E_mat = B_mat := by
        rw [hdecomp, add_sub_cancel_right]
      rw [hsub]
      exact Nat.le_floor hB_rank
    exact (Nat.cast_le.mpr (rowColumnRigidity_le_of_rank_le hrk_nat)).trans hE_supp_total

end BetweenSquares

/-! ### 3. Dyadic bucketing for general sizes `d i ≥ b` (Lemma 6.6) -/

section DyadicBucketing

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact h1
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma rowColumnRigidity_piKronecker_ge_bound_of_lt_pow {F : Type*} [Field F]
    {b k L : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hL_ge1 : 1 ≤ L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hbε : 3 / ε ≤ (b : ℝ))
    {d : Fin k → ℕ} (hd : ∀ i : Fin k, b ≤ d i)
    (hdmax_lt_b2L : Finset.univ.sup d < b ^ (2 ^ L))
    {γ : Fin k → ℝ} (hγ0 : ∀ i : Fin k, 0 < γ i)
    (hγd : ∀ i : Fin k, 4 * Real.log (3 / ε) ≤ γ i * Real.log (d i))
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F)
    (hM : ∀ i : Fin k,
      (rowColumnRigidity (M i) ⌊(d i : ℝ) ^ (1 - γ i)⌋₊ : ℝ) ≤ (d i : ℝ) ^ ε) :
    let γ_min : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ γ
    let n : ℝ := ∏ i : Fin k, (d i : ℝ)
    let ψ : ℝ := ε ^ 2 * γ_min / (4 * (L : ℝ)) - Real.log (L : ℝ) / Real.log n
    (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - ψ)⌋₊ : ℝ) ≤ n ^ (5 * ε) := by
  intro γ_min n ψ
  classical
  have hb_gt3 : (3 : ℝ) < (b : ℝ) := by
    have : 3 < 3 / ε := by rw [lt_div_iff₀ hε0]; linarith
    linarith
  have hi0 : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL_ge1
  have hγmin_pos : 0 < γ_min :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hγ0 i
  -- Partition `Finset.univ : Finset (Fin k)` into dyadic buckets `I t` for `t < L`
  let I : ℕ → Finset (Fin k) := fun t ↦
    Finset.univ.filter fun i : Fin k ↦ b ^ (2 ^ t) ≤ d i ∧ d i < b ^ (2 ^ (t + 1))
  have hI_disj : ∀ t₁ ∈ Finset.range L, ∀ t₂ ∈ Finset.range L,
      t₁ ≠ t₂ → Disjoint (I t₁) (I t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact (this t₂ ht₂ t₁ ht₁ hne.symm (by omega)).symm
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    have h1 : d i < b ^ (2 ^ (t₁ + 1)) := (Finset.mem_filter.mp hi1).2.2
    have h2 : b ^ (2 ^ t₂) ≤ d i := (Finset.mem_filter.mp hi2).2.1
    have hpow : b ^ (2 ^ (t₁ + 1)) ≤ b ^ (2 ^ t₂) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hI_cover : (Finset.range L).biUnion I = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
    let T := (Finset.range L).filter fun t : ℕ ↦ b ^ (2 ^ t) ≤ d i
    have hT0 : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_ge1, by simpa using hd i⟩
    have hT_ne : T.Nonempty := ⟨0, hT0⟩
    set t := T.max' hT_ne
    have ht_mem : t ∈ T := Finset.max'_mem T hT_ne
    obtain ⟨htL_mem, ht_le⟩ := Finset.mem_filter.mp ht_mem
    have htL : t < L := Finset.mem_range.mp htL_mem
    refine ⟨t, htL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_le, ?_⟩⟩
    by_cases htop : t + 1 = L
    · rw [htop]
      exact lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hdmax_lt_b2L
    · have ht1_lt : t + 1 < L := by omega
      by_contra hge
      push Not at hge
      have ht1_mem : t + 1 ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, hge⟩
      have := Finset.le_max' T (t + 1) ht1_mem
      omega
  -- Apply Lemma 6.5 to each bucket `t < L`
  let dim_b : ℕ → ℕ := fun t ↦ ∏ i ∈ I t, d i
  let eI : ∀ t : ℕ, Fin (I t).card ≃ ↥(I t) := fun t ↦ (I t).equivFin.symm
  let d_I : ∀ t : ℕ, Fin (I t).card → ℕ := fun t j ↦ d (eI t j).1
  have hcard_It : ∀ t : ℕ, Fintype.card (TupleIndex (d_I t)) = dim_b t := by
    intro t
    dsimp only [dim_b]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← Finset.prod_coe_sort (I t),
      ← Fintype.prod_equiv (eI t) (fun j ↦ d_I t j) (fun i : ↥(I t) ↦ d i.1) (fun _ ↦ rfl)]
  let A_t : ∀ t : ℕ, Matrix (Fin (dim_b t)) (Fin (dim_b t)) F := fun t ↦
    Matrix.reindex (Fintype.equivFinOfCardEq (hcard_It t)) (Fintype.equivFinOfCardEq (hcard_It t))
      (piKronecker (fun j : Fin (I t).card ↦ M (eI t j).1))
  have hdim_pos : ∀ t : ℕ, 1 ≤ dim_b t := by
    intro t
    dsimp only [dim_b]
    exact Finset.prod_pos (R := ℕ) fun i _ ↦ by have := hd i; omega
  have hbucket : ∀ t ∈ Finset.range L,
      let nt : ℝ := (dim_b t : ℝ)
      (rowColumnRigidity (A_t t) ⌊nt ^ (1 - ε * γ_min / 4)⌋₊ : ℝ) ≤ nt ^ (4 * ε) := by
    intro t _ nt
    dsimp only [A_t]
    rw [rowColumnRigidity_reindex]
    rcases (I t).eq_empty_or_nonempty with hemp | hne
    · have hdim1 : dim_b t = 1 := by simp [dim_b, hemp]
      have hnt1 : nt = 1 := by simp [nt, hdim1]
      have hcard : Fintype.card (TupleIndex (d_I t)) = 1 := by
        rw [hcard_It, hdim1]
      have hrk : (piKronecker (fun j : Fin (I t).card ↦ M (eI t j).1)).rank ≤
          ⌊nt ^ (1 - ε * γ_min / 4)⌋₊ := by
        rw [hnt1, Real.one_rpow, Nat.floor_one]
        exact (piKronecker _).rank_le_card_width.trans (by rw [← hcard])
      rw [rowColumnRigidity_eq_zero_of_rank_le hrk, hnt1, Real.one_rpow]
      simp
    · set bt : ℕ := b ^ (2 ^ t)
      have hbt_ge_b : b ≤ bt := Nat.le_self_pow (Nat.two_pow_pos t).ne' b
      have hbt2 : 2 ≤ bt := hb.trans hbt_ge_b
      have hbtε : 3 / ε ≤ (bt : ℝ) := hbε.trans (by exact_mod_cast hbt_ge_b)
      set γ_t : ℝ := (I t).inf' hne γ
      have hγt_pos : 0 < γ_t := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hγ0 i
      have hγmin_le_γt : γ_min ≤ γ_t := by
        rw [Finset.le_inf'_iff]
        exact fun i _ ↦ Finset.inf'_le γ (Finset.mem_univ i)
      obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne γ
      have hdi₀_bounds := (Finset.mem_filter.mp hi₀_mem).2
      have hdi₀_le_bt2 : (d i₀ : ℝ) ≤ (bt : ℝ) ^ 2 := by
        have : d i₀ ≤ bt ^ 2 := by
          dsimp only [bt]
          rw [← pow_mul, ← pow_succ]
          exact hdi₀_bounds.2.le
        exact_mod_cast this
      have hdi₀_pos : 0 < (d i₀ : ℝ) := Nat.cast_pos.mpr (by have := hd i₀; omega)
      have hbt_pos : 0 < (bt : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_di₀_le : Real.log (d i₀ : ℝ) ≤ 2 * Real.log (bt : ℝ) := by
        calc
          Real.log (d i₀ : ℝ) ≤ Real.log ((bt : ℝ) ^ 2) :=
              Real.log_le_log hdi₀_pos hdi₀_le_bt2
          _ = 2 * Real.log (bt : ℝ) := Real.log_pow (bt : ℝ) 2
      have hγt_logbt : 2 * Real.log (3 / ε) ≤ γ_t * Real.log (bt : ℝ) := by
        have h1 := hγd i₀
        rw [← hi₀_eq] at h1
        nlinarith
      have hM_t : ∀ j : Fin (I t).card,
          (rowColumnRigidity (M (eI t j).1) ⌊(d_I t j : ℝ) ^ (1 - γ_t)⌋₊ : ℝ) ≤
            (d_I t j : ℝ) ^ ε := by
        intro j
        have hdi_ge1 : (1 : ℝ) ≤ (d_I t j : ℝ) := by
          have : 2 ≤ d_I t j := hb.trans (hd (eI t j).1)
          exact_mod_cast (by omega : 1 ≤ d_I t j)
        have hγt_le_γi : γ_t ≤ γ (eI t j).1 := Finset.inf'_le γ (eI t j).2
        have hfl : ⌊(d_I t j : ℝ) ^ (1 - γ (eI t j).1)⌋₊ ≤ ⌊(d_I t j : ℝ) ^ (1 - γ_t)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hdi_ge1 (by linarith))
        exact (Nat.cast_le.mpr (rowColumnRigidity_anti (M (eI t j).1) hfl)).trans (hM (eI t j).1)
      have hd_t : ∀ j : Fin (I t).card, bt ≤ d_I t j ∧ d_I t j ≤ bt ^ 2 := by
        intro j
        have hbounds := (Finset.mem_filter.mp (eI t j).2).2
        refine ⟨hbounds.1, ?_⟩
        dsimp only [bt]
        rw [← pow_mul, ← pow_succ]
        exact hbounds.2.le
      have hlem55 := rowColumnRigidity_piKronecker_between_squares hbt2 hε0 hε1 hγt_pos
        hγt_logbt hbtε hd_t (fun j : Fin (I t).card ↦ M (eI t j).1) hM_t
      have hnt_eq : (∏ j : Fin (I t).card, (d_I t j : ℝ)) = nt := by
        rw [Fintype.prod_equiv (eI t) (fun j ↦ (d_I t j : ℝ))
          (fun i : ↥(I t) ↦ (d i.1 : ℝ)) (fun _ ↦ rfl),
          Finset.prod_coe_sort (I t) (fun i ↦ (d i : ℝ))]
        dsimp only [nt, dim_b]
        rw [Nat.cast_prod]
      rw [hnt_eq] at hlem55
      have hnt_ge1 : 1 ≤ nt := Nat.one_le_cast.mpr (hdim_pos t)
      have hfl_nt : ⌊nt ^ (1 - ε * γ_t / 4)⌋₊ ≤ ⌊nt ^ (1 - ε * γ_min / 4)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnt_ge1 (by nlinarith))
      exact (Nat.cast_le.mpr (rowColumnRigidity_anti _ hfl_nt)).trans hlem55
  -- Relate `piKronecker M` to `piKronecker A_t` over `t ∈ Finset.range L`
  have hn_nat_eq : (∏ t ∈ Finset.range L, dim_b t) = ∏ i : Fin k, d i := by
    dsimp only [dim_b]
    rw [← Finset.prod_biUnion hI_disj, hI_cover]
  have hn_eq : n = (∏ t ∈ Finset.range L, (dim_b t : ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hn_nat_eq
    simpa [n] using h.symm
  have hn_ge_b : (b : ℝ) ≤ n := by
    have hnat : b ≤ ∏ i : Fin k, d i :=
      (hd ⟨0, hk⟩).trans (Finset.single_le_prod (fun x _ ↦ by have := hd x; omega) hi0)
    have hcast : (b : ℝ) ≤ ((∏ i : Fin k, d i : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [n, Nat.cast_prod] using hcast
  have hn_gt1 : 1 < n := by linarith
  have hn_pos : 0 < n := by linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos hn_gt1
  -- Split buckets `Finset.range L` into `S = {t | n ^ (ε / L) ≤ dim_b t}` and `Sc`
  set S : Finset ℕ := (Finset.range L).filter fun t ↦ n ^ (ε / (L : ℝ)) ≤ (dim_b t : ℝ)
  set Sc : Finset ℕ := (Finset.range L) \ S
  have hS_sub : S ⊆ Finset.range L := Finset.filter_subset _ _
  have hSc_disj : Disjoint S Sc := disjoint_sdiff_self_right
  have hrange_split : Finset.range L = S ∪ Sc := (Finset.union_sdiff_of_subset hS_sub).symm
  let eS : Fin S.card ≃ ↥S := S.equivFin.symm
  let eSc : Fin Sc.card ≃ ↥Sc := Sc.equivFin.symm
  let d_S : Fin S.card → ℕ := fun u ↦ dim_b (eS u).1
  let d_Sc : Fin Sc.card → ℕ := fun v ↦ dim_b (eSc v).1
  let e_t : ∀ t : ℕ, TupleIndex (d_I t) ≃ Fin (dim_b t) := fun t ↦
    Fintype.equivFinOfCardEq (hcard_It t)
  let t_of : Fin k → ℕ := fun i ↦
    Classical.choose (Finset.mem_biUnion.mp (hI_cover ▸ Finset.mem_univ i))
  have ht_of : ∀ i : Fin k, t_of i ∈ Finset.range L ∧ i ∈ I (t_of i) := fun i ↦
    Classical.choose_spec (Finset.mem_biUnion.mp (hI_cover ▸ Finset.mem_univ i))
  have ht_of_I : ∀ t ∈ Finset.range L, ∀ i ∈ I t, t_of i = t := by
    intro t ht i hi
    by_contra hne
    exact Finset.disjoint_left.mp (hI_disj _ (ht_of i).1 _ ht hne) (ht_of i).2 hi
  let inv_all : TupleIndex d_S × TupleIndex d_Sc → TupleIndex d := fun p i ↦
    if hS : t_of i ∈ S then
      Fin.cast (by simp [d_I, eI])
        (((e_t (t_of i)).symm (Fin.cast (by simp [d_S, eS]) (p.1 (eS.symm ⟨t_of i, hS⟩))))
          ((eI (t_of i)).symm ⟨i, (ht_of i).2⟩))
    else
      Fin.cast (by simp [d_I, eI])
        (((e_t (t_of i)).symm
            (Fin.cast (by simp [d_Sc, eSc])
              (p.2 (eSc.symm ⟨t_of i, Finset.mem_sdiff.mpr ⟨(ht_of i).1, hS⟩⟩))))
          ((eI (t_of i)).symm ⟨i, (ht_of i).2⟩))
  have hinv_of_S : ∀ (p : TupleIndex d_S × TupleIndex d_Sc) (i : Fin k) (t : ℕ)
      (ht : t_of i = t) (hiI : i ∈ I t) (hS : t ∈ S),
      inv_all p i =
        Fin.cast (by simp [d_I, eI])
          (((e_t t).symm (Fin.cast (by simp [d_S, eS]) (p.1 (eS.symm ⟨t, hS⟩))))
            ((eI t).symm ⟨i, hiI⟩)) := by
    intro p i t ht hiI hS
    subst ht
    dsimp only [inv_all]
    simp only [hS, dite_true]
  have hinv_of_Sc : ∀ (p : TupleIndex d_S × TupleIndex d_Sc) (i : Fin k) (t : ℕ)
      (ht : t_of i = t) (htR : t ∈ Finset.range L) (hiI : i ∈ I t) (hS : t ∉ S),
      inv_all p i =
        Fin.cast (by simp [d_I, eI])
          (((e_t t).symm
              (Fin.cast (by simp [d_Sc, eSc])
                (p.2 (eSc.symm ⟨t, Finset.mem_sdiff.mpr ⟨htR, hS⟩⟩))))
            ((eI t).symm ⟨i, hiI⟩)) := by
    intro p i t ht htR hiI hS
    subst ht
    dsimp only [inv_all]
    simp only [hS, dite_false]
  have hinv_S : ∀ (p : TupleIndex d_S × TupleIndex d_Sc) (u : Fin S.card)
      (j : Fin (I (eS u).1).card),
      inv_all p (eI (eS u).1 j).1 =
        Fin.cast (by simp [d_I, eI]) ((e_t (eS u).1).symm (p.1 u) j) := by
    intro p u j
    rw [hinv_of_S p _ (eS u).1 (ht_of_I _ (hS_sub (eS u).2) _ (eI (eS u).1 j).2)
      (eI (eS u).1 j).2 (eS u).2]
    have hu : eS.symm ⟨(eS u).1, (eS u).2⟩ = u := eS.symm_apply_apply u
    have hp : Fin.cast (by simp [d_S, eS]) (p.1 (eS.symm ⟨(eS u).1, (eS u).2⟩)) = p.1 u :=
      Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun idx ↦ (p.1 idx).1) hu)
    have hj : (eI (eS u).1).symm ⟨(eI (eS u).1 j).1, (eI (eS u).1 j).2⟩ = j :=
      (eI (eS u).1).symm_apply_apply j
    rw [hp]
    refine Fin.ext ?_
    simp only [Fin.val_cast]
    exact congrArg (fun j' ↦ ((e_t (eS u).1).symm (p.1 u) j').1) hj
  have hinv_Sc : ∀ (p : TupleIndex d_S × TupleIndex d_Sc) (v : Fin Sc.card)
      (j : Fin (I (eSc v).1).card),
      inv_all p (eI (eSc v).1 j).1 =
        Fin.cast (by simp [d_I, eI]) ((e_t (eSc v).1).symm (p.2 v) j) := by
    intro p v j
    have ht_notS : (eSc v).1 ∉ S := (Finset.mem_sdiff.mp (eSc v).2).2
    have ht_in : (eSc v).1 ∈ Finset.range L := (Finset.mem_sdiff.mp (eSc v).2).1
    rw [hinv_of_Sc p _ (eSc v).1 (ht_of_I _ ht_in _ (eI (eSc v).1 j).2)
      ht_in (eI (eSc v).1 j).2 ht_notS]
    have hv : eSc.symm ⟨(eSc v).1, Finset.mem_sdiff.mpr ⟨ht_in, ht_notS⟩⟩ = v :=
      (congrArg eSc.symm (Subtype.ext rfl)).trans (eSc.symm_apply_apply v)
    have hp :
        Fin.cast (by simp [d_Sc, eSc])
          (p.2 (eSc.symm ⟨(eSc v).1, Finset.mem_sdiff.mpr ⟨ht_in, ht_notS⟩⟩)) = p.2 v :=
      Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun idx ↦ (p.2 idx).1) hv)
    have hj : (eI (eSc v).1).symm ⟨(eI (eSc v).1 j).1, (eI (eSc v).1 j).2⟩ = j :=
      (eI (eSc v).1).symm_apply_apply j
    rw [hp]
    refine Fin.ext ?_
    simp only [Fin.val_cast]
    exact congrArg (fun j' ↦ ((e_t (eSc v).1).symm (p.2 v) j').1) hj
  let e_all : TupleIndex d ≃ TupleIndex d_S × TupleIndex d_Sc :=
    { toFun := fun x ↦
        (fun u ↦ e_t (eS u).1 (fun j ↦ x (eI (eS u).1 j).1),
          fun v ↦ e_t (eSc v).1 (fun j ↦ x (eI (eSc v).1 j).1))
      invFun := inv_all
      left_inv := fun x ↦ by
        ext i
        by_cases hS : t_of i ∈ S
        · let u : Fin S.card := eS.symm ⟨t_of i, hS⟩
          have hu : (eS u).1 = t_of i := congrArg Subtype.val (eS.apply_symm_apply _)
          have hi_u : i ∈ I (eS u).1 := hu.symm ▸ (ht_of i).2
          let j : Fin (I (eS u).1).card := (eI (eS u).1).symm ⟨i, hi_u⟩
          have hj : (eI (eS u).1 j).1 = i :=
            congrArg Subtype.val ((eI (eS u).1).apply_symm_apply _)
          have hstep : (inv_all (fun u' ↦ e_t (eS u').1 (fun j' ↦ x (eI (eS u').1 j').1),
              fun v' ↦ e_t (eSc v').1 (fun j' ↦ x (eI (eSc v').1 j').1))
              (eI (eS u).1 j).1).1 = (x (eI (eS u).1 j).1).1 := by
            rw [hinv_S]
            simp only [Fin.val_cast, Equiv.symm_apply_apply]
          exact (congrArg (fun idx ↦ (inv_all _ idx).1) hj).symm.trans
            (hstep.trans (congrArg (fun idx ↦ (x idx).1) hj))
        · let v : Fin Sc.card := eSc.symm ⟨t_of i, Finset.mem_sdiff.mpr ⟨(ht_of i).1, hS⟩⟩
          have hv : (eSc v).1 = t_of i := congrArg Subtype.val (eSc.apply_symm_apply _)
          have hi_v : i ∈ I (eSc v).1 := hv.symm ▸ (ht_of i).2
          let j : Fin (I (eSc v).1).card := (eI (eSc v).1).symm ⟨i, hi_v⟩
          have hj : (eI (eSc v).1 j).1 = i :=
            congrArg Subtype.val ((eI (eSc v).1).apply_symm_apply _)
          have hstep : (inv_all (fun u' ↦ e_t (eS u').1 (fun j' ↦ x (eI (eS u').1 j').1),
              fun v' ↦ e_t (eSc v').1 (fun j' ↦ x (eI (eSc v').1 j').1))
              (eI (eSc v).1 j).1).1 = (x (eI (eSc v).1 j).1).1 := by
            rw [hinv_Sc]
            simp only [Fin.val_cast, Equiv.symm_apply_apply]
          exact (congrArg (fun idx ↦ (inv_all _ idx).1) hj).symm.trans
            (hstep.trans (congrArg (fun idx ↦ (x idx).1) hj))
      right_inv := fun p ↦ by
        ext u
        · have hfun : (fun j ↦ inv_all p (eI (eS u).1 j).1) = (e_t (eS u).1).symm (p.1 u) := by
            funext j
            exact Fin.ext (by simp [hinv_S])
          change ((e_t (eS u).1) (fun j ↦ inv_all p (eI (eS u).1 j).1)).1 = (p.1 u).1
          rw [hfun, Equiv.apply_symm_apply]
        · have hfun : (fun j ↦ inv_all p (eI (eSc u).1 j).1) = (e_t (eSc u).1).symm (p.2 u) := by
            funext j
            exact Fin.ext (by simp [hinv_Sc])
          change ((e_t (eSc u).1) (fun j ↦ inv_all p (eI (eSc u).1 j).1)).1 = (p.2 u).1
          rw [hfun, Equiv.apply_symm_apply] }
  have hreidx_all : Matrix.reindex e_all e_all (piKronecker M) =
      piKronecker (fun u : Fin S.card ↦ A_t (eS u).1) ⊗ₖ
        piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply,
      Matrix.kronecker_apply, A_t]
    have he_symm : ∀ p : TupleIndex d_S × TupleIndex d_Sc, e_all.symm p = inv_all p :=
      fun _ ↦ rfl
    rw [he_symm, he_symm, ← hI_cover, Finset.prod_biUnion hI_disj, hrange_split,
      Finset.prod_union hSc_disj, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sc,
      ← Fintype.prod_equiv eS
        (fun u : Fin S.card ↦
          piKronecker (fun j : Fin (I (eS u).1).card ↦ M (eI (eS u).1 j).1)
            ((e_t (eS u).1).symm (x₁ u)) ((e_t (eS u).1).symm (x₂ u)))
        (fun t : ↥S ↦ ∏ i ∈ I t.1, M i (inv_all (x₁, y₁) i) (inv_all (x₂, y₂) i))
        (fun u ↦ by
          simp only [piKronecker_apply]
          rw [← Finset.prod_coe_sort (I (eS u).1),
            ← Fintype.prod_equiv (eI (eS u).1)
              (fun j ↦ M (eI (eS u).1 j).1
                ((e_t (eS u).1).symm (x₁ u) j) ((e_t (eS u).1).symm (x₂ u) j))
              (fun i : ↥(I (eS u).1) ↦ M i.1 (inv_all (x₁, y₁) i.1) (inv_all (x₂, y₂) i.1))
              (fun j ↦ congrArg₂ (M (eI (eS u).1 j).1)
                (Fin.ext (by simp [hinv_S])) (Fin.ext (by simp [hinv_S])))]),
      ← Fintype.prod_equiv eSc
        (fun v : Fin Sc.card ↦
          piKronecker (fun j : Fin (I (eSc v).1).card ↦ M (eI (eSc v).1 j).1)
            ((e_t (eSc v).1).symm (y₁ v)) ((e_t (eSc v).1).symm (y₂ v)))
        (fun t : ↥Sc ↦ ∏ i ∈ I t.1, M i (inv_all (x₁, y₁) i) (inv_all (x₂, y₂) i))
        (fun v ↦ by
          simp only [piKronecker_apply]
          rw [← Finset.prod_coe_sort (I (eSc v).1),
            ← Fintype.prod_equiv (eI (eSc v).1)
              (fun j ↦ M (eI (eSc v).1 j).1
                ((e_t (eSc v).1).symm (y₁ v) j) ((e_t (eSc v).1).symm (y₂ v) j))
              (fun i : ↥(I (eSc v).1) ↦ M i.1 (inv_all (x₁, y₁) i.1) (inv_all (x₂, y₂) i.1))
              (fun j ↦ congrArg₂ (M (eI (eSc v).1 j).1)
                (Fin.ext (by simp [hinv_Sc])) (Fin.ext (by simp [hinv_Sc])))])]
    simp only [piKronecker_apply, e_t]
  -- Bound the `S`-part via `rowColumnRigidity_piKronecker_le`
  set N_S_nat : ℕ := ∏ t ∈ S, dim_b t
  set N_Sc_nat : ℕ := ∏ t ∈ Sc, dim_b t
  have hN_split : N_S_nat * N_Sc_nat = ∏ i : Fin k, d i := by
    rw [← hn_nat_eq, hrange_split, Finset.prod_union hSc_disj]
  have hN_real_split : (N_S_nat : ℝ) * (N_Sc_nat : ℝ) = n := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hN_split
    simpa [n] using h
  have hN_S_pos : 0 < (N_S_nat : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun t _ ↦ hdim_pos t)
  have hN_Sc_pos : 0 < (N_Sc_nat : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun t _ ↦ hdim_pos t)
  let r_t : ℕ → ℕ := fun t ↦ ⌊(dim_b t : ℝ) ^ (1 - ε * γ_min / 4)⌋₊
  set rank_S : ℕ := ∑ t ∈ S, r_t t * (N_S_nat / dim_b t)
  have hN_S_eq : (∏ u : Fin S.card, d_S u) = N_S_nat := by
    rw [Fintype.prod_equiv eS d_S (fun t : ↥S ↦ dim_b t.1) (fun _ ↦ rfl),
      Finset.prod_coe_sort S dim_b]
  have hrank_S_eq : (∑ u : Fin S.card, r_t (eS u).1 * (N_S_nat / d_S u)) = rank_S := by
    rw [Fintype.sum_equiv eS (fun u ↦ r_t (eS u).1 * (N_S_nat / d_S u))
      (fun t : ↥S ↦ r_t t.1 * (N_S_nat / dim_b t.1)) (fun _ ↦ rfl),
      Finset.sum_coe_sort S (fun t ↦ r_t t * (N_S_nat / dim_b t))]
  have hS_rig : (rowColumnRigidity (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1)) rank_S : ℝ) ≤
      (N_S_nat : ℝ) ^ (4 * ε) := by
    have h1 := rowColumnRigidity_piKronecker_le d_S (fun u ↦ hdim_pos (eS u).1)
      (fun u ↦ A_t (eS u).1) (fun u ↦ r_t (eS u).1)
    change rowColumnRigidity (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1))
      (∑ u : Fin S.card, r_t (eS u).1 * ((∏ u : Fin S.card, d_S u) / d_S u)) ≤
      ∏ u : Fin S.card, rowColumnRigidity (A_t (eS u).1) (r_t (eS u).1) at h1
    rw [hN_S_eq, hrank_S_eq] at h1
    calc
      (rowColumnRigidity (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1)) rank_S : ℝ)
        ≤ ∏ u : Fin S.card, (rowColumnRigidity (A_t (eS u).1) (r_t (eS u).1) : ℝ) := by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr h1
      _ = ∏ t ∈ S, (rowColumnRigidity (A_t t) (r_t t) : ℝ) := by
          rw [Fintype.prod_equiv eS
            (fun u ↦ (rowColumnRigidity (A_t (eS u).1) (r_t (eS u).1) : ℝ))
            (fun t : ↥S ↦ (rowColumnRigidity (A_t t.1) (r_t t.1) : ℝ)) (fun _ ↦ rfl),
            Finset.prod_coe_sort S (fun t ↦ (rowColumnRigidity (A_t t) (r_t t) : ℝ))]
      _ ≤ ∏ t ∈ S, (dim_b t : ℝ) ^ (4 * ε) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun t ht ↦ hbucket t (hS_sub ht))
      _ = (N_S_nat : ℝ) ^ (4 * ε) := by
          rw [finset_prod_rpow_nonneg _ _ (fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_prod]
  -- Bound the `Sc`-part trivially by `N_Sc ≤ n ^ ε`
  have hSc_le_nε : (N_Sc_nat : ℝ) ≤ n ^ ε := by
    have hSc_card_le : (Sc.card : ℝ) ≤ (L : ℝ) := by
      have : Sc.card ≤ L := by
        calc Sc.card ≤ (Finset.range L).card := Finset.card_le_card Finset.sdiff_subset
          _ = L := Finset.card_range L
      exact_mod_cast this
    calc
      (N_Sc_nat : ℝ) = ∏ t ∈ Sc, (dim_b t : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _t ∈ Sc, n ^ (ε / (L : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun t ht ↦ ?_
          have hnotS : t ∉ S := (Finset.mem_sdiff.mp ht).2
          have htin : t ∈ Finset.range L := (Finset.mem_sdiff.mp ht).1
          simp only [S, Finset.mem_filter, htin, true_and, not_le] at hnotS
          exact hnotS.le
      _ = (n ^ (ε / (L : ℝ))) ^ Sc.card := by simp [Finset.prod_const]
      _ = (n ^ (ε / (L : ℝ))) ^ (Sc.card : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (n ^ (ε / (L : ℝ))) ^ (L : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn_gt1.le (by positivity)) hSc_card_le
      _ = n ^ ε := by
          rw [← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hL_pos.ne']
  have hcard_Sc : Fintype.card (TupleIndex d_Sc) = N_Sc_nat := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fintype.prod_equiv eSc d_Sc (fun t : ↥Sc ↦ dim_b t.1) (fun _ ↦ rfl),
      Finset.prod_coe_sort Sc dim_b]
  have hSc_rig :
      (rowColumnRigidity (piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1)) 0 : ℝ) ≤ n ^ ε := by
    have hle : rowColumnRigidity (piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1)) 0 ≤
        N_Sc_nat := by
      refine (rowColumnRigidity_le_card _ 0).trans ?_
      rw [max_self]
      change Fintype.card (TupleIndex d_Sc) ≤ N_Sc_nat
      exact hcard_Sc.le
    exact (Nat.cast_le.mpr hle).trans hSc_le_nε
  -- Combine `S` and `Sc` via `rowColumnRigidity_kronecker_le`
  have hrank_total : (rank_S * N_Sc_nat : ℝ) ≤ n ^ (1 - ψ) := by
    have hterm_le : ∀ t ∈ S,
        ((r_t t * (N_S_nat / dim_b t) : ℕ) : ℝ) ≤
          (N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by
      intro t ht
      have hdt_pos : 0 < (dim_b t : ℝ) := Nat.cast_pos.mpr (hdim_pos t)
      have hnt_ge : n ^ (ε / (L : ℝ)) ≤ (dim_b t : ℝ) := (Finset.mem_filter.mp ht).2
      have hdiv_le : ((N_S_nat / dim_b t : ℕ) : ℝ) ≤ (N_S_nat : ℝ) / (dim_b t : ℝ) :=
        Nat.cast_div_le
      have hneg_exp : -ε * γ_min / 4 ≤ 0 := by
        have : 0 ≤ ε * γ_min / 4 := by positivity
        linarith
      calc
        ((r_t t * (N_S_nat / dim_b t) : ℕ) : ℝ)
          = (r_t t : ℝ) * ((N_S_nat / dim_b t : ℕ) : ℝ) := Nat.cast_mul _ _
        _ ≤ (dim_b t : ℝ) ^ (1 - ε * γ_min / 4) * ((N_S_nat : ℝ) / (dim_b t : ℝ)) :=
            mul_le_mul (Nat.floor_le (Real.rpow_nonneg hdt_pos.le _)) hdiv_le
              (Nat.cast_nonneg _) (Real.rpow_nonneg hdt_pos.le _)
        _ = (N_S_nat : ℝ) * ((dim_b t : ℝ) ^ (1 - ε * γ_min / 4) / (dim_b t : ℝ)) := by ring
        _ = (N_S_nat : ℝ) * (dim_b t : ℝ) ^ (-ε * γ_min / 4) := by
            congr 1
            rw [sub_eq_add_neg, Real.rpow_add hdt_pos, Real.rpow_one,
              mul_div_cancel_left₀ _ hdt_pos.ne']
            congr 1
            ring
        _ ≤ (N_S_nat : ℝ) * (n ^ (ε / (L : ℝ))) ^ (-ε * γ_min / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnt_ge hneg_exp)
              hN_S_pos.le
        _ = (N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by
            congr 1
            rw [← Real.rpow_mul hn_pos.le]
            congr 1
            ring
    have hS_card_le : (S.card : ℝ) ≤ (L : ℝ) := by
      have : S.card ≤ L := by
        calc S.card ≤ (Finset.range L).card := Finset.card_le_card hS_sub
          _ = L := Finset.card_range L
      exact_mod_cast this
    have hrank_S_le : (rank_S : ℝ) ≤
        (L : ℝ) * (N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by
      calc
        (rank_S : ℝ) = ∑ t ∈ S, ((r_t t * (N_S_nat / dim_b t) : ℕ) : ℝ) := by
          simp [rank_S]
        _ ≤ ∑ _t ∈ S, ((N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ)))) :=
            Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * ((N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ)))) := by
            simp [Finset.sum_const]
        _ ≤ (L : ℝ) * ((N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ)))) :=
            mul_le_mul_of_nonneg_right hS_card_le (by positivity)
        _ = (L : ℝ) * (N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by ring
    calc
      (rank_S * N_Sc_nat : ℝ)
        ≤ ((L : ℝ) * (N_S_nat : ℝ) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ)))) * (N_Sc_nat : ℝ) :=
          mul_le_mul_of_nonneg_right hrank_S_le hN_Sc_pos.le
      _ = (L : ℝ) * ((N_S_nat : ℝ) * (N_Sc_nat : ℝ)) * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by
          ring
      _ = (L : ℝ) * n * n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by rw [hN_real_split]
      _ = n ^ (Real.log (L : ℝ) / Real.log n) * n ^ (1 : ℝ) *
            n ^ (-ε ^ 2 * γ_min / (4 * (L : ℝ))) := by
          conv_rhs =>
            rw [Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlogn_pos.ne',
              Real.exp_log hL_pos, Real.rpow_one]
      _ = n ^ (1 - ψ) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1
          dsimp only [ψ]
          ring
  have hrank_nat : rank_S * N_Sc_nat + 0 * N_S_nat ≤ ⌊n ^ (1 - ψ)⌋₊ := by
    rw [zero_mul, add_zero]
    exact Nat.le_floor (by rw [Nat.cast_mul]; exact hrank_total)
  have hcard_S : Fintype.card (TupleIndex d_S) = N_S_nat := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact hN_S_eq
  have hcomb : (rowColumnRigidity (piKronecker M) (rank_S * N_Sc_nat + 0 * N_S_nat) : ℝ) ≤
      n ^ (5 * ε) := by
    rw [← rowColumnRigidity_reindex e_all e_all, hreidx_all, ← hcard_Sc, ← hcard_S]
    have hkron := rowColumnRigidity_kronecker_le
      (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1))
      (piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1)) rank_S 0
    have hN_S_le_n : (N_S_nat : ℝ) ≤ n := by
      calc (N_S_nat : ℝ) = (N_S_nat : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N_S_nat : ℝ) * (N_Sc_nat : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Nat.one_le_cast.mpr
                (Finset.prod_pos fun t _ ↦ Nat.pos_of_ne_zero (by have := hdim_pos t; omega)))
              hN_S_pos.le
        _ = n := hN_real_split
    calc
      (rowColumnRigidity
          (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1) ⊗ₖ
            piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1))
          (rank_S * Fintype.card _ + 0 * Fintype.card _) : ℝ)
        ≤ (rowColumnRigidity (piKronecker (fun u : Fin S.card ↦ A_t (eS u).1)) rank_S : ℝ) *
            (rowColumnRigidity (piKronecker (fun v : Fin Sc.card ↦ A_t (eSc v).1)) 0 : ℝ) := by
          rw [← Nat.cast_mul]
          exact Nat.cast_le.mpr hkron
      _ ≤ (N_S_nat : ℝ) ^ (4 * ε) * n ^ ε :=
          mul_le_mul hS_rig hSc_rig (Nat.cast_nonneg _) (Real.rpow_nonneg hN_S_pos.le _)
      _ ≤ n ^ (4 * ε) * n ^ ε :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hN_S_pos.le hN_S_le_n (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ = n ^ (5 * ε) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  exact (Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M) hrank_nat)).trans hcomb

/-- **Lemma 6.6** (`\label{lem:general-ten-bound}`, explicit bucket-count form): If `2 ≤ b ≤ d i`
for all `i`, `1 ≤ k`, `0 < ε < 1`, `b ≥ 3 / ε`, and `γ i * log (d i) ≥ 4 * log (3 / ε)` with
`R_F^{rc}(M i, ⌊d i ^ (1 - γ i)⌋₊) ≤ d i ^ ε`, then for `n = ∏ i, d i`,
`d_max = sup_i d i`, `L = ⌊log (log d_max) / log 2⌋ + 1`, `γ_min = min_i γ i`, and
`ψ = ε ^ 2 * γ_min / (4 * L) - log L / log n`, we have
`R_F^{rc}(⨂ i, M i, ⌊n ^ (1 - ψ)⌋₊) ≤ n ^ (5 * ε)`. -/
theorem rowColumnRigidity_piKronecker_ge_bound {F : Type*} [Field F]
    {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbε : 3 / ε ≤ (b : ℝ))
    {d : Fin k → ℕ} (hd : ∀ i : Fin k, b ≤ d i)
    {γ : Fin k → ℝ} (hγ0 : ∀ i : Fin k, 0 < γ i)
    (hγd : ∀ i : Fin k, 4 * Real.log (3 / ε) ≤ γ i * Real.log (d i))
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F)
    (hM : ∀ i : Fin k,
      (rowColumnRigidity (M i) ⌊(d i : ℝ) ^ (1 - γ i)⌋₊ : ℝ) ≤ (d i : ℝ) ^ ε) :
    let d_max : ℕ := Finset.univ.sup d
    let L : ℕ := Nat.floor (Real.log (Real.log d_max) / Real.log 2) + 1
    let γ_min : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ γ
    let n : ℝ := ∏ i : Fin k, (d i : ℝ)
    let ψ : ℝ := ε ^ 2 * γ_min / (4 * (L : ℝ)) - Real.log (L : ℝ) / Real.log n
    (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - ψ)⌋₊ : ℝ) ≤ n ^ (5 * ε) := by
  intro d_max L
  have hb_gt3 : (3 : ℝ) < (b : ℝ) := lt_of_lt_of_le ((lt_div_iff₀ hε0).mpr (by linarith)) hbε
  have hb4 : 4 ≤ b := by
    have : 3 < b := by exact_mod_cast hb_gt3
    omega
  have hd_max_ge4 : (4 : ℝ) ≤ (d_max : ℝ) := by
    exact_mod_cast hb4.trans ((hd ⟨0, hk⟩).trans
      (Finset.le_sup (f := d) (Finset.mem_univ (⟨0, hk⟩ : Fin k))))
  have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
  have hdmax_lt_b2L : d_max < b ^ (2 ^ L) := by
    have hlogb_gt1 : 1 < Real.log (b : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hloglog_lt_L : Real.log (Real.log (d_max : ℝ)) / Real.log 2 < (L : ℝ) := by
      dsimp only [L]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log (Real.log (d_max : ℝ)) < Real.log ((2 : ℝ) ^ L) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2_pos).mp hloglog_lt_L
    have hlogd_pos : 0 < Real.log (d_max : ℝ) := Real.log_pos (by linarith)
    have h2 : Real.log (d_max : ℝ) < (2 : ℝ) ^ L :=
      (Real.log_lt_log_iff hlogd_pos (by positivity)).mp h1
    have h3 : Real.log (d_max : ℝ) < Real.log ((b : ℝ) ^ (2 ^ L)) := by
      rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) L]
    exact_mod_cast (Real.log_lt_log_iff (by linarith) (by positivity)).mp h3
  exact rowColumnRigidity_piKronecker_ge_bound_of_lt_pow hb hk (Nat.le_add_left 1 _)
    hε0 hε1 hbε hd hdmax_lt_b2L hγ0 hγd M hM

/-- **Lemma 6.6** (`\label{lem:general-ten-bound}`, literal base-`2` iterated-logarithm form):
If `2 ≤ b ≤ d i` for all `i`, `1 ≤ k`, `0 < ε < 1`, `b ≥ 3 / ε`, and
`γ i * log (d i) ≥ 4 * log (3 / ε)` with `R_F^{rc}(M i, ⌊d i ^ (1 - γ i)⌋₊) ≤ d i ^ ε`, then for
`n = ∏ i, d i`, `d_max = sup_i d i`, `γ_min = min_i γ i`, and
`ψ = ε ^ 2 * γ_min / (4 * log₂ (log₂ d_max)) - log₂ (log₂ (log₂ d_max)) / log₂ n`,
we have `R_F^{rc}(⨂ i, M i, ⌊n ^ (1 - ψ)⌋₊) ≤ n ^ (5 * ε)`. -/
theorem rowColumnRigidity_piKronecker_ge_bound_logb {F : Type*} [Field F]
    {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbε : 3 / ε ≤ (b : ℝ))
    {d : Fin k → ℕ} (hd : ∀ i : Fin k, b ≤ d i)
    {γ : Fin k → ℝ} (hγ0 : ∀ i : Fin k, 0 < γ i)
    (hγd : ∀ i : Fin k, 4 * Real.log (3 / ε) ≤ γ i * Real.log (d i))
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F)
    (hM : ∀ i : Fin k,
      (rowColumnRigidity (M i) ⌊(d i : ℝ) ^ (1 - γ i)⌋₊ : ℝ) ≤ (d i : ℝ) ^ ε) :
    let d_max : ℕ := Finset.univ.sup d
    let γ_min : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ γ
    let n : ℝ := ∏ i : Fin k, (d i : ℝ)
    let ψ : ℝ :=
      ε ^ 2 * γ_min / (4 * Real.logb 2 (Real.logb 2 (d_max : ℝ))) -
        Real.logb 2 (Real.logb 2 (Real.logb 2 (d_max : ℝ))) / Real.logb 2 n
    (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - ψ)⌋₊ : ℝ) ≤ n ^ (5 * ε) := by
  intro d_max γ_min n ψ
  have hb_gt3 : (3 : ℝ) < (b : ℝ) := lt_of_lt_of_le ((lt_div_iff₀ hε0).mpr (by linarith)) hbε
  have hb4 : 4 ≤ b := by
    have : 3 < b := by exact_mod_cast hb_gt3
    omega
  have hb_r : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
  have hbd_max : (b : ℝ) ≤ (d_max : ℝ) := by
    exact_mod_cast (hd ⟨0, hk⟩).trans
      (Finset.le_sup (f := d) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hlogb4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlogb_b_ge2 : 2 ≤ Real.logb 2 (b : ℝ) :=
    hlogb4.ge.trans (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hb_r)
  have hlogb_b_le : Real.logb 2 (b : ℝ) ≤ Real.logb 2 (d_max : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hbd_max
  set q : ℝ := Real.logb 2 (d_max : ℝ) / Real.logb 2 (b : ℝ)
  have hq_ge1 : 1 ≤ q := (one_le_div (by linarith)).mpr hlogb_b_le
  have hq_le : q ≤ Real.logb 2 (d_max : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hlogb_b_ge2
  set L : ℕ := Nat.floor (Real.logb 2 q) + 1
  have hL_ge1 : 1 ≤ L := Nat.le_add_left 1 _
  have hL_r_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hL_le : (L : ℝ) ≤ Real.logb 2 (Real.logb 2 (d_max : ℝ)) := by
    have hlogq_nonneg : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq_ge1
    have hlogq_le : Real.logb 2 q ≤ Real.logb 2 (Real.logb 2 (d_max : ℝ)) - 1 := by
      calc Real.logb 2 q
          ≤ Real.logb 2 (Real.logb 2 (d_max : ℝ) / 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hq_le
        _ = Real.logb 2 (Real.logb 2 (d_max : ℝ)) - 1 := by
            rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    have hfl : (L : ℝ) ≤ Real.logb 2 q + 1 := by
      dsimp only [L]; push_cast; linarith [Nat.floor_le hlogq_nonneg]
    linarith
  have hdmax_lt_b2L : d_max < b ^ (2 ^ L) := by
    have hlt1 : Real.logb 2 q < Real.logb 2 ((2 : ℝ) ^ L) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      dsimp only [L]; push_cast; exact Nat.lt_floor_add_one _
    have hlt2 : q < (2 : ℝ) ^ L :=
      (Real.logb_lt_logb_iff (by norm_num) (by linarith) (by positivity)).mp hlt1
    have hlt3 : Real.logb 2 (d_max : ℝ) < Real.logb 2 ((b : ℝ) ^ (2 ^ L)) := by
      rw [Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact (div_lt_iff₀ (by linarith : 0 < Real.logb 2 (b : ℝ))).mp hlt2
    exact_mod_cast (Real.logb_lt_logb_iff (by norm_num) (by linarith) (by positivity)).mp hlt3
  have hmain := rowColumnRigidity_piKronecker_ge_bound_of_lt_pow hb hk hL_ge1
    hε0 hε1 hbε hd hdmax_lt_b2L hγ0 hγd M hM
  set ψ_L : ℝ := ε ^ 2 * γ_min / (4 * (L : ℝ)) - Real.log (L : ℝ) / Real.log n
  have hn_ge_b : (b : ℝ) ≤ n := by
    have hnat : b ≤ ∏ i : Fin k, d i :=
      (hd ⟨0, hk⟩).trans
        (Finset.single_le_prod (f := d) (fun x _ ↦ by have := hd x; omega)
          (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
    simpa [n, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hγmin_pos : 0 < γ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hγ0 i
  have h1 : ε ^ 2 * γ_min / (4 * Real.logb 2 (Real.logb 2 (d_max : ℝ))) ≤
      ε ^ 2 * γ_min / (4 * (L : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h2 : Real.log (L : ℝ) / Real.log n ≤
      Real.logb 2 (Real.logb 2 (Real.logb 2 (d_max : ℝ))) / Real.logb 2 n := by
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hratio : Real.log (L : ℝ) / Real.log n = Real.logb 2 (L : ℝ) / Real.logb 2 n := by
      simp only [Real.logb]
      exact (div_div_div_cancel_right₀ hlog2_ne (Real.log (L : ℝ)) (Real.log n)).symm
    have hlogb_n_pos : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by linarith)
    rw [hratio]
    exact div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le (by norm_num) (by linarith) hL_le) hlogb_n_pos.le
  have hfl_le : ⌊n ^ (1 - ψ_L)⌋₊ ≤ ⌊n ^ (1 - ψ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [ψ, ψ_L]; linarith))
  exact (Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M) hfl_le)).trans hmain

end DyadicBucketing

end Papers.arxiv_2103_05631
