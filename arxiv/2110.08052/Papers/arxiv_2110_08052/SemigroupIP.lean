module

/- Source paper attribution (adapted work):
   Title: Dynamical IP*-sets in weak rings
   Authors: Pintu Debnath, Sayan Goswami
   Source: arXiv:2110.08052v1 (2021-10-14 LaTeX source), https://arxiv.org/abs/2110.08052v1
   Copyright: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: Adapted from the source preprint as an AI-generated Lean 4 formalization.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import PaperLib.Combinatorics.Ramsey.RationalPartition
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Sort

import Mathlib.Topology.Algebra.Semigroup

/-!
# Semigroup Ordered Products, IP/IP*-Sets, Subsystems, and Weak-Ring Partition Regularity

This module develops non-commutative ordered finite products and sums, semigroup IP-sets and
IP*-sets, block subsystems, additive-to-multiplicative quotient stability, and the Hindman–Strauss
weak-ring finite-sum and all-product theorem:

1. **Ordered nonempty finite products and sums (`Papers.arxiv_2110_08052.orderedProd`,
   `Papers.arxiv_2110_08052.orderedSum`)**: Left-to-right folds over `F.sort (· ≤ ·)` for nonempty
   finsets in a linear order valued in an arbitrary semigroup, with singleton, left/right insertion,
   strictly ordered union, block-`biUnion`, `OrderEmbedding` transport, `Fin`-splitting,
   commutative-monoid `Finset.prod`/`Finset.sum` equivalence, and one-sided distributivity laws.
2. **FP/FS sets, IP/IP*-sets, block subsystems, and quotients**: Nonempty finite-product and
   finite-sum sets (`Papers.arxiv_2110_08052.fpSet`, `Papers.arxiv_2110_08052.fsSet`), equivalence
   with `Hindman.FP` / `Hindman.FS` and `Combinatorics.finSumSet`, IP-sets
   (`Papers.arxiv_2110_08052.IsIPSet`, `Papers.arxiv_2110_08052.IsAddIPSet`) and IP*-sets
   (`Papers.arxiv_2110_08052.IsIPStarSet`, `Papers.arxiv_2110_08052.IsAddIPStarSet`) with
   idempotent-ultrafilter membership and finite-intersection closure, block subsystems
   (`Papers.arxiv_2110_08052.IsProdSubsystem`, `Papers.arxiv_2110_08052.IsSumSubsystem`),
   Hindman's partition theorem on `ℕ+` (`Papers.arxiv_2110_08052.hindman_pnat_partition`), and left,
   right, and two-sided quotients preserving `IsAddIPStarSet`.
3. **All-products (`AP`) and the Hindman–Strauss weak-ring theorem**: Bounded and unbounded
   all-order injective products `Papers.arxiv_2110_08052.apFinSet` and
   `Papers.arxiv_2110_08052.apSet`, step decomposition
   `Papers.arxiv_2110_08052.apFinSet_succ_decomp`, the Hindman–Strauss weak-ring theorem
   `Papers.arxiv_2110_08052.weakRing_ipStarSet_fs_ap`, and
   `Papers.arxiv_2110_08052.bergelson_hindman_sum_prod`.
4. **Sharpness and non-vacuity witnesses**: Separation of `IsAddIPSet` and `IsAddIPStarSet` on `ℤ`
   via even, odd, and positive integers, plus the even-integer `IsAddIPStarSet` witness on `ℕ+`.

## Main declarations

- `Papers.arxiv_2110_08052.orderedProd`, `Papers.arxiv_2110_08052.orderedSum`,
  `Papers.arxiv_2110_08052.orderedProd_def`, `Papers.arxiv_2110_08052.orderedProd_singleton`,
  `Papers.arxiv_2110_08052.orderedProd_insert_of_lt`,
  `Papers.arxiv_2110_08052.orderedProd_insert_of_gt`,
  `Papers.arxiv_2110_08052.orderedProd_union_of_lt`,
  `Papers.arxiv_2110_08052.orderedProd_biUnion_blocks`, `Papers.arxiv_2110_08052.orderedProd_map`,
  `Papers.arxiv_2110_08052.orderedProd_univ_fin_succ_left`,
  `Papers.arxiv_2110_08052.orderedProd_univ_fin_succ_right`,
  `Papers.arxiv_2110_08052.orderedProd_univ_fin_split`,
  `Papers.arxiv_2110_08052.orderedProd_eq_finset_prod`,
  `Papers.arxiv_2110_08052.orderedSum_map_left_distrib`,
  `Papers.arxiv_2110_08052.orderedSum_map_right_distrib`.
- `Papers.arxiv_2110_08052.fpSet`, `Papers.arxiv_2110_08052.fsSet`,
  `Papers.arxiv_2110_08052.fsSet_eq_finSumSet`, `Papers.arxiv_2110_08052.fpSet_eq_hindman_FP`,
  `Papers.arxiv_2110_08052.IsIPSet`, `Papers.arxiv_2110_08052.IsAddIPSet`,
  `Papers.arxiv_2110_08052.IsIPStarSet`, `Papers.arxiv_2110_08052.IsAddIPStarSet`,
  `Papers.arxiv_2110_08052.isIPStarSet_iff_forall_fpSet`,
  `Papers.arxiv_2110_08052.IsIPStarSet.mem_of_idempotent`,
  `Papers.arxiv_2110_08052.IsIPStarSet.inter`.
- `Papers.arxiv_2110_08052.IsProdSubsystem`, `Papers.arxiv_2110_08052.IsSumSubsystem`,
  `Papers.arxiv_2110_08052.isProdSubsystem_iff_max'_lt_min'`,
  `Papers.arxiv_2110_08052.IsProdSubsystem.fpSet_subset`,
  `Papers.arxiv_2110_08052.IsProdSubsystem.refl`, `Papers.arxiv_2110_08052.IsProdSubsystem.trans`,
  `Papers.arxiv_2110_08052.hindman_pnat_partition`.
- `Papers.arxiv_2110_08052.leftQuotient`, `Papers.arxiv_2110_08052.rightQuotient`,
  `Papers.arxiv_2110_08052.twoSidedQuotient`,
  `Papers.arxiv_2110_08052.IsAddIPStarSet.leftQuotient`,
  `Papers.arxiv_2110_08052.IsAddIPStarSet.rightQuotient`,
  `Papers.arxiv_2110_08052.IsAddIPStarSet.twoSidedQuotient`.
- `Papers.arxiv_2110_08052.apFinSet`, `Papers.arxiv_2110_08052.apSet`,
  `Papers.arxiv_2110_08052.fpSet_subset_apSet`, `Papers.arxiv_2110_08052.apFinSet_finite`,
  `Papers.arxiv_2110_08052.apFinSet_succ_decomp`,
  `Papers.arxiv_2110_08052.weakRing_ipStarSet_fs_ap`,
  `Papers.arxiv_2110_08052.bergelson_hindman_sum_prod`.
- `Papers.arxiv_2110_08052.even_isAddIPStarSet_int`,
  `Papers.arxiv_2110_08052.odd_not_isAddIPSet_int`,
  `Papers.arxiv_2110_08052.pos_isAddIPSet_not_isAddIPStarSet_int`,
  `Papers.arxiv_2110_08052.even_isAddIPStarSet_pnat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.08052v1`, 2021-10-14):
- Sec. 1 (`main.tex:105-143`): `Papers.arxiv_2110_08052.orderedProd`,
  `Papers.arxiv_2110_08052.orderedSum`, `Papers.arxiv_2110_08052.fpSet`,
  `Papers.arxiv_2110_08052.fsSet`, `Papers.arxiv_2110_08052.IsIPSet`,
  `Papers.arxiv_2110_08052.IsAddIPSet`, `Papers.arxiv_2110_08052.IsIPStarSet`,
  `Papers.arxiv_2110_08052.IsAddIPStarSet`, `Papers.arxiv_2110_08052.IsProdSubsystem`,
  `Papers.arxiv_2110_08052.IsSumSubsystem`, `Papers.arxiv_2110_08052.hindman_pnat_partition`
  (Thm. 1.1), and `Papers.arxiv_2110_08052.bergelson_hindman_sum_prod` (Thm. 1.2).
- Sec. 2 (`main.tex:242-244, 322-350`): `Papers.arxiv_2110_08052.leftQuotient`,
  `Papers.arxiv_2110_08052.rightQuotient`, `Papers.arxiv_2110_08052.twoSidedQuotient`,
  `Papers.arxiv_2110_08052.apFinSet`, `Papers.arxiv_2110_08052.apSet` (Def. 2.4), and
  `Papers.arxiv_2110_08052.weakRing_ipStarSet_fs_ap` (Thm. 2.5 repaired).

## Formalization notes

See `README.md#formalization-notes` for the literal `x_n` vs `y_n` print typo in Theorem 2.5 at
`main.tex:349`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2110_08052

/-! ### 1. Ordered Nonempty Finite Products and Sums -/

section OrderedProd

private lemma sort_ne_nil {ι : Type*} [LinearOrder ι] {F : Finset ι} (hF : F.Nonempty) :
    F.sort (· ≤ ·) ≠ [] := by
  intro h; have hc := Finset.length_sort (· ≤ ·) (s := F)
  rw [h, List.length_nil] at hc; exact hF.ne_empty (Finset.card_eq_zero.mp hc.symm)

private lemma sort_eq_min'_cons_tail {ι : Type*} [LinearOrder ι] {F : Finset ι}
    (hF : F.Nonempty) : F.sort (· ≤ ·) = F.min' hF :: (F.sort (· ≤ ·)).tail := by
  have hne : F.sort (· ≤ ·) ≠ [] := sort_ne_nil hF
  have hhead : (F.sort (· ≤ ·)).head hne = F.min' hF := by
    rw [List.head_eq_getElem_zero, Finset.min'_eq_sorted_zero]
  exact hhead ▸ (List.cons_head_tail hne).symm

@[to_additive]
private lemma list_foldl_mul_left {S : Type*} [Semigroup S] (x y : S) (l : List S) :
    l.foldl (· * ·) (x * y) = x * l.foldl (· * ·) y := by
  induction l generalizing y with
  | nil => rfl
  | cons z l ih => simp only [List.foldl_cons, mul_assoc]; exact ih (y * z)

@[to_additive]
private lemma list_foldl_mul_tail_append {S : Type*} [Semigroup S] (a b : S) (l₁ l₂ : List S) :
    (l₁ ++ b :: l₂).foldl (· * ·) a = l₁.foldl (· * ·) a * l₂.foldl (· * ·) b := by
  rw [List.foldl_append, List.foldl_cons, list_foldl_mul_left]

/-- Ordered left-to-right product of `f` over a nonempty finite set `F` in a linear order,
valued in a semigroup without commutativity or an identity element. -/
@[to_additive
/-- Ordered left-to-right sum of `f` over a nonempty finite set `F` in a linear order,
valued in an additive semigroup without commutativity or a zero element. -/]
def orderedProd {ι S : Type*} [LinearOrder ι] [Semigroup S]
    (F : Finset ι) (hF : F.Nonempty) (f : ι → S) : S :=
  ((F.sort (· ≤ ·)).tail.map f).foldl (· * ·) (f (F.min' hF))

/-- Definitional expansion of `Combinatorics.orderedProd`. -/
@[to_additive /-- Definitional expansion of `Combinatorics.orderedSum`. -/]
theorem orderedProd_def {ι S : Type*} [LinearOrder ι] [Semigroup S]
    (F : Finset ι) (hF : F.Nonempty) (f : ι → S) :
    orderedProd F hF f = ((F.sort (· ≤ ·)).tail.map f).foldl (· * ·) (f (F.min' hF)) := rfl

@[to_additive]
private lemma orderedProd_eq_of_eq {ι S : Type*} [LinearOrder ι] [Semigroup S]
    {F₁ F₂ : Finset ι} (h : F₁ = F₂) (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty) (f : ι → S) :
    orderedProd F₁ h₁ f = orderedProd F₂ h₂ f := by subst h; rfl

@[to_additive]
private lemma orderedProd_eq_foldl_of_sort {ι S : Type*} [LinearOrder ι] [Semigroup S]
    {F : Finset ι} (hF : F.Nonempty) {a : ι} {t : List ι}
    (hs : F.sort (· ≤ ·) = a :: t) (f : ι → S) :
    orderedProd F hF f = (t.map f).foldl (· * ·) (f a) := by
  have ha : F.min' hF = a := by rw [Finset.min'_eq_sorted_zero]; simp [hs]
  rw [orderedProd_def, hs, ha, List.tail_cons]

/-- Congruence for `Combinatorics.orderedProd` on pointwise-equal functions over `F`. -/
@[to_additive
/-- Congruence for `Combinatorics.orderedSum` on pointwise-equal functions over `F`. -/]
theorem orderedProd_congr {ι S : Type*} [LinearOrder ι] [Semigroup S]
    {F : Finset ι} (hF : F.Nonempty) {f g : ι → S} (hfg : ∀ i ∈ F, f i = g i) :
    orderedProd F hF f = orderedProd F hF g := by
  rw [orderedProd_def, orderedProd_def, hfg _ (Finset.min'_mem F hF)]
  congr 1; refine List.map_congr_left fun i hi ↦ hfg i ?_
  rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_tail hi

/-- Ordered product over a singleton finset `{a}` equals `f a`. -/
@[to_additive (attr := simp) /-- Ordered sum over a singleton finset `{a}` equals `f a`. -/]
theorem orderedProd_singleton {ι S : Type*} [LinearOrder ι] [Semigroup S]
    (a : ι) (h : ({a} : Finset ι).Nonempty) (f : ι → S) : orderedProd {a} h f = f a := by
  rw [orderedProd_eq_foldl_of_sort h (Finset.sort_singleton (· ≤ ·) a)]; rfl

/-- Inserting an element strictly smaller than every element of `F` multiplies on the left. -/
@[to_additive
/-- Inserting an element strictly smaller than every element of `F` adds on the left. -/]
theorem orderedProd_insert_of_lt {ι S : Type*} [LinearOrder ι] [DecidableEq ι] [Semigroup S]
    {a : ι} {F : Finset ι} (hF : F.Nonempty) (ha : ∀ b ∈ F, a < b) (f : ι → S)
    {h' : (insert a F).Nonempty} :
    orderedProd (insert a F) h' f = f a * orderedProd F hF f := by
  have hs : (insert a F).sort (· ≤ ·) = a :: F.sort (· ≤ ·) :=
    Finset.sort_insert (· ≤ ·) (fun b hb ↦ le_of_lt (ha b hb)) (fun h ↦ lt_irrefl a (ha a h))
  rw [orderedProd_eq_foldl_of_sort h' hs, orderedProd_def]
  conv_lhs => rw [sort_eq_min'_cons_tail hF, List.map_cons, List.foldl_cons, list_foldl_mul_left]

/-- Inserting an element strictly larger than every element of `F` multiplies on the right. -/
@[to_additive
/-- Inserting an element strictly larger than every element of `F` adds on the right. -/]
theorem orderedProd_insert_of_gt {ι S : Type*} [LinearOrder ι] [DecidableEq ι] [Semigroup S]
    {a : ι} {F : Finset ι} (hF : F.Nonempty) (ha : ∀ b ∈ F, b < a) (f : ι → S)
    {h' : (insert a F).Nonempty} :
    orderedProd (insert a F) h' f = orderedProd F hF f * f a := by
  have ha_sort : a ∉ F.sort (· ≤ ·) := by
    rw [Finset.mem_sort]; exact fun h ↦ lt_irrefl a (ha a h)
  have hnodup : (F.sort (· ≤ ·) ++ [a]).Nodup :=
    List.nodup_append.mpr ⟨F.sort_nodup (· ≤ ·), List.nodup_singleton a,
      fun x hx y hy hxy ↦ by rw [List.mem_singleton] at hy; subst hy; exact ha_sort (hxy ▸ hx)⟩
  have hpair : (F.sort (· ≤ ·) ++ [a]).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨F.pairwise_sort (· ≤ ·), List.pairwise_singleton (· ≤ ·) a,
      fun b hb y hy ↦ by
        rw [List.mem_singleton] at hy; rw [Finset.mem_sort] at hb
        exact hy ▸ le_of_lt (ha b hb)⟩
  have htoFin : (F.sort (· ≤ ·) ++ [a]).toFinset = insert a F := by ext x; simp
  have hs : (insert a F).sort (· ≤ ·) = F.sort (· ≤ ·) ++ [a] :=
    htoFin ▸ (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  have hsort_F : (insert a F).sort (· ≤ ·) = F.min' hF :: ((F.sort (· ≤ ·)).tail ++ [a]) := by
    rw [hs]; conv_lhs => rw [sort_eq_min'_cons_tail hF, List.cons_append]
  rw [orderedProd_eq_foldl_of_sort h' hsort_F, List.map_append, List.map_singleton,
    List.foldl_append, List.foldl_cons, List.foldl_nil, orderedProd_def]

/-- Product over `F ∪ G` when every element of `F` is strictly below every element of `G`. -/
@[to_additive
/-- Sum over `F ∪ G` when every element of `F` is strictly below every element of `G`. -/]
theorem orderedProd_union_of_lt {ι S : Type*} [LinearOrder ι] [DecidableEq ι] [Semigroup S]
    {F G : Finset ι} (hF : F.Nonempty) (hG : G.Nonempty) (hlt : ∀ a ∈ F, ∀ b ∈ G, a < b)
    (f : ι → S) {hFG : (F ∪ G).Nonempty} :
    orderedProd (F ∪ G) hFG f = orderedProd F hF f * orderedProd G hG f := by
  have hnodup : (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)).Nodup :=
    List.nodup_append.mpr ⟨F.sort_nodup (· ≤ ·), G.sort_nodup (· ≤ ·),
      fun a ha b hb hab ↦ by rw [Finset.mem_sort] at ha hb; exact (hlt a ha b hb).ne hab⟩
  have hpair : (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨F.pairwise_sort (· ≤ ·), G.pairwise_sort (· ≤ ·),
      fun a ha b hb ↦ by rw [Finset.mem_sort] at ha hb; exact le_of_lt (hlt a ha b hb)⟩
  have htoFin : (F.sort (· ≤ ·) ++ G.sort (· ≤ ·)).toFinset = F ∪ G := by ext x; simp
  have hs : (F ∪ G).sort (· ≤ ·) = F.sort (· ≤ ·) ++ G.sort (· ≤ ·) :=
    htoFin ▸ (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  have hs' : (F ∪ G).sort (· ≤ ·) =
      F.min' hF :: ((F.sort (· ≤ ·)).tail ++ G.min' hG :: (G.sort (· ≤ ·)).tail) := by
    rw [hs]; conv_lhs => rw [sort_eq_min'_cons_tail hF, sort_eq_min'_cons_tail hG, List.cons_append]
  rw [orderedProd_eq_foldl_of_sort hFG hs', List.map_append, List.map_cons,
    list_foldl_mul_tail_append, orderedProd_def, orderedProd_def]

/-- Factorization of `Combinatorics.orderedProd` over an ordered `Finset.biUnion` of strictly
ordered nonempty blocks. -/
@[to_additive
/-- Factorization of `Combinatorics.orderedSum` over an ordered `Finset.biUnion` of strictly
ordered nonempty blocks. -/]
theorem orderedProd_biUnion_blocks {ι κ S : Type*} [LinearOrder ι] [DecidableEq ι]
    [LinearOrder κ] [Semigroup S] (K : Finset κ) (hK : K.Nonempty) (B : κ → Finset ι)
    (hB : ∀ k, (B k).Nonempty)
    (hlt : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ < k₂ → ∀ a ∈ B k₁, ∀ b ∈ B k₂, a < b) (f : ι → S)
    {hbi : (K.biUnion B).Nonempty} :
    orderedProd (K.biUnion B) hbi f = orderedProd K hK (fun k ↦ orderedProd (B k) (hB k) f) := by
  classical
  have hmain : ∀ n (K : Finset κ) (hK : K.Nonempty) (hbi : (K.biUnion B).Nonempty),
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ < k₂ → ∀ a ∈ B k₁, ∀ b ∈ B k₂, a < b) → K.card = n →
      orderedProd (K.biUnion B) hbi f =
        orderedProd K hK (fun k ↦ orderedProd (B k) (hB k) f) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hK hbi hlt hn
      let k₀ := K.min' hK; have hk₀ : k₀ ∈ K := Finset.min'_mem K hK; let K' := K.erase k₀
      rcases K'.eq_empty_or_nonempty with hemp | hK'
      · have hKeq : K = {k₀} := by
          ext k; simp only [Finset.mem_singleton]
          refine ⟨fun hk ↦ ?_, by rintro rfl; exact hk₀⟩
          by_contra hne; have hmem : k ∈ K' := Finset.mem_erase.mpr ⟨hne, hk⟩
          rw [hemp] at hmem; exact Finset.notMem_empty k hmem
        rw [orderedProd_eq_of_eq (by rw [hKeq, Finset.singleton_biUnion]) hbi (hB k₀),
          orderedProd_eq_of_eq hKeq hK (Finset.singleton_nonempty k₀), orderedProd_singleton]
      · have hK_ins : K = insert k₀ K' := (Finset.insert_erase hk₀).symm
        have hk₀_lt : ∀ k ∈ K', k₀ < k := fun k hk ↦
          lt_of_le_of_ne (Finset.min'_le K k (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk).symm
        have hbi_eq : K.biUnion B = B k₀ ∪ K'.biUnion B := by
          conv_lhs => rw [hK_ins, Finset.biUnion_insert]
        have hbi_ne : (K'.biUnion B).Nonempty := by
          obtain ⟨k₁, hk₁⟩ := hK'; exact (hB k₁).mono (Finset.subset_biUnion_of_mem B hk₁)
        have hblock_lt : ∀ a ∈ B k₀, ∀ b ∈ K'.biUnion B, a < b := fun a ha b hb ↦ by
          obtain ⟨k, hk, hbk⟩ := Finset.mem_biUnion.mp hb
          exact hlt k₀ hk₀ k (Finset.mem_of_mem_erase hk) (hk₀_lt k hk) a ha b hbk
        have hK'_lt : ∀ k₁ ∈ K', ∀ k₂ ∈ K', k₁ < k₂ → ∀ a ∈ B k₁, ∀ b ∈ B k₂, a < b :=
          fun k₁ hk₁ k₂ hk₂ ↦ hlt k₁ (Finset.mem_of_mem_erase hk₁) k₂ (Finset.mem_of_mem_erase hk₂)
        have hih := ih K'.card (hn ▸ Finset.card_erase_lt_of_mem hk₀) K' hK' hbi_ne hK'_lt rfl
        rw [orderedProd_eq_of_eq hbi_eq hbi ((hB k₀).mono Finset.subset_union_left),
          orderedProd_union_of_lt (hB k₀) hbi_ne hblock_lt f, hih,
          orderedProd_eq_of_eq hK_ins hK (Finset.insert_nonempty k₀ K'),
          orderedProd_insert_of_lt hK' hk₀_lt]
  exact hmain K.card K hK hbi hlt rfl

/-- Transport of `Combinatorics.orderedProd` along an `OrderEmbedding`. -/
@[to_additive /-- Transport of `Combinatorics.orderedSum` along an `OrderEmbedding`. -/]
theorem orderedProd_map {ι κ S : Type*} [LinearOrder ι] [LinearOrder κ] [Semigroup S]
    (F : Finset ι) (hF : F.Nonempty) (e : ι ↪o κ) (f : κ → S)
    {hmap : (F.map e.toEmbedding).Nonempty} :
    orderedProd (F.map e.toEmbedding) hmap f = orderedProd F hF (f ∘ e) := by
  have hmin : (F.map e.toEmbedding).min' hmap = e (F.min' hF) := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_map_of_mem _ (Finset.min'_mem F hF))
    · apply Finset.le_min'; intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy; exact e.monotone (Finset.min'_le F i hi)
  have hsort : (F.map e.toEmbedding).sort (· ≤ ·) = (F.sort (· ≤ ·)).map e :=
    (e.strictMono.strictMonoOn F).map_finsetSort.symm
  rw [orderedProd_def, orderedProd_def, hmin, hsort, ← List.map_tail, List.map_map]; rfl

/-- Ordered product over `Fin 1` equals `f 0`. -/
@[to_additive /-- Ordered sum over `Fin 1` equals `f 0`. -/]
theorem orderedProd_univ_fin_one {S : Type*} [Semigroup S] (f : Fin 1 → S)
    {h : (Finset.univ : Finset (Fin 1)).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin 1)) h f = f 0 := by
  rw [orderedProd_eq_of_eq Finset.univ_unique h (Finset.singleton_nonempty _),
    orderedProd_singleton, Subsingleton.elim (default : Fin 1) 0]

/-- Left-peeling of `Combinatorics.orderedProd` over `Fin (n + 2)`. -/
@[to_additive /-- Left-peeling of `Combinatorics.orderedSum` over `Fin (n + 2)`. -/]
theorem orderedProd_univ_fin_succ_left {S : Type*} [Semigroup S] (n : ℕ)
    (f : Fin (n + 2) → S) {h : (Finset.univ : Finset (Fin (n + 2))).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin (n + 2))) h f =
      f 0 * orderedProd (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
        (fun i ↦ f i.succ) := by
  let e : Fin (n + 1) ↪o Fin (n + 2) := ⟨Fin.succEmb (n + 1), fun {a b} ↦ Fin.succ_le_succ_iff⟩
  let S' : Finset (Fin (n + 2)) := Finset.univ.map e.toEmbedding
  have hS' : S'.Nonempty := Finset.univ_nonempty.map
  have h0 : ∀ b ∈ S', (0 : Fin (n + 2)) < b := by
    rintro b hb; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb; exact Fin.succ_pos i
  have huniv : (Finset.univ : Finset (Fin (n + 2))) = insert 0 S' :=
    (Fin.univ_succ (n + 1)).trans (Finset.cons_eq_insert _ _ _)
  rw [orderedProd_eq_of_eq huniv h (Finset.insert_nonempty 0 S'),
    orderedProd_insert_of_lt hS' h0, orderedProd_map Finset.univ Finset.univ_nonempty e f]; rfl

/-- Right-peeling of `Combinatorics.orderedProd` over `Fin (n + 2)`. -/
@[to_additive /-- Right-peeling of `Combinatorics.orderedSum` over `Fin (n + 2)`. -/]
theorem orderedProd_univ_fin_succ_right {S : Type*} [Semigroup S] (n : ℕ)
    (f : Fin (n + 2) → S) {h : (Finset.univ : Finset (Fin (n + 2))).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin (n + 2))) h f =
      orderedProd (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
        (fun i ↦ f i.castSucc) * f (Fin.last (n + 1)) := by
  let e : Fin (n + 1) ↪o Fin (n + 2) := ⟨Fin.castSuccEmb, fun {a b} ↦ Fin.castSucc_le_castSucc_iff⟩
  let S' : Finset (Fin (n + 2)) := Finset.univ.map e.toEmbedding
  have hS' : S'.Nonempty := Finset.univ_nonempty.map
  have hlast : ∀ b ∈ S', b < Fin.last (n + 1) := by
    rintro b hb; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb; exact Fin.castSucc_lt_last i
  have huniv : (Finset.univ : Finset (Fin (n + 2))) = insert (Fin.last (n + 1)) S' := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, S',
      e, Fin.coe_castSuccEmb]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  rw [orderedProd_eq_of_eq huniv h (Finset.insert_nonempty _ S'),
    orderedProd_insert_of_gt hS' hlast, orderedProd_map Finset.univ Finset.univ_nonempty e f]; rfl

/-- Splitting `Combinatorics.orderedProd` over `Fin r` at an interior index `m : Fin r`
(`0 < m.1` and `m.1 + 1 < r`) into prefix, middle factor `f m`, and suffix. -/
@[to_additive /-- Splitting `Combinatorics.orderedSum` over `Fin r` at an interior index `m : Fin r`
(`0 < m.1` and `m.1 + 1 < r`) into prefix, middle term `f m`, and suffix. -/]
theorem orderedProd_univ_fin_split {S : Type*} [Semigroup S] {r : ℕ} (f : Fin r → S)
    (m : Fin r) (hm0 : 0 < m.1) (hmr : m.1 + 1 < r)
    {hr : (Finset.univ : Finset (Fin r)).Nonempty} :
    orderedProd (Finset.univ : Finset (Fin r)) hr f =
      orderedProd (Finset.univ : Finset (Fin m.1))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm0))
        (fun j ↦ f ⟨j.1, lt_trans j.2 m.2⟩) * f m *
      orderedProd (Finset.univ : Finset (Fin (r - (m.1 + 1))))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hmr)))
        (fun j ↦ f ⟨m.1 + 1 + j.1, by omega⟩) := by
  let pre : Finset (Fin r) := Finset.univ.filter (· < m)
  let suf : Finset (Fin r) := Finset.univ.filter (m < ·)
  have hpre : pre.Nonempty :=
    ⟨⟨0, lt_trans hm0 m.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hsuf : suf.Nonempty :=
    ⟨⟨m.1 + 1, hmr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m.1⟩⟩
  have huniv : (Finset.univ : Finset (Fin r)) = insert m pre ∪ suf := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      true_and, pre, suf, true_iff]
    exact lt_trichotomy i m |>.elim (fun h ↦ Or.inl (Or.inr h))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr h))
  have hpre_lt : ∀ b ∈ pre, b < m := fun _ hb ↦ (Finset.mem_filter.mp hb).2
  have hsuf_lt : ∀ a ∈ insert m pre, ∀ b ∈ suf, a < b := fun a ha b hb ↦ by
    have hmb : m < b := (Finset.mem_filter.mp hb).2
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hmb
    · exact lt_trans (Finset.mem_filter.mp ha').2 hmb
  let e₁ : Fin m.1 ↪o Fin r :=
    ⟨⟨fun j ↦ ⟨j.1, lt_trans j.2 m.2⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩,
      Iff.rfl⟩
  let e₂ : Fin (r - (m.1 + 1)) ↪o Fin r :=
    ⟨⟨fun j ↦ ⟨m.1 + 1 + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv : (m.1 + 1 + a.1 : ℕ) = m.1 + 1 + b.1 := congrArg Fin.val h; omega)⟩,
      fun {a b} ↦ show (m.1 + 1 + a.1 : ℕ) ≤ m.1 + 1 + b.1 ↔ a ≤ b by
        rw [Fin.le_def]; omega⟩
  have he₁ : (Finset.univ : Finset (Fin m.1)).map e₁.toEmbedding = pre := by
    ext ⟨i, hi⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, pre, e₁]
    refine ⟨by rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; change j.1 = i at hv
               change i < m.1; exact hv ▸ j.2, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩
  have he₂ : (Finset.univ : Finset (Fin (r - (m.1 + 1)))).map e₂.toEmbedding = suf := by
    ext ⟨i, hi⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, suf, e₂]
    refine ⟨by rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; change m.1 + 1 + j.1 = i at hv
               change m.1 < i; omega,
      fun h ↦ ⟨⟨i - (m.1 + 1), by change m.1 < i at h; omega⟩,
        Fin.ext (by change m.1 + 1 + (i - (m.1 + 1)) = i; change m.1 < i at h; omega)⟩⟩
  have hne₁ : (Finset.univ : Finset (Fin m.1)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm0)
  have hne₂ : (Finset.univ : Finset (Fin (r - (m.1 + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hmr))
  rw [orderedProd_eq_of_eq huniv hr ((Finset.insert_nonempty m pre).mono Finset.subset_union_left),
    orderedProd_union_of_lt (Finset.insert_nonempty m pre) hsuf hsuf_lt,
    orderedProd_insert_of_gt hpre hpre_lt,
    orderedProd_eq_of_eq he₁.symm hpre hne₁.map, orderedProd_map Finset.univ hne₁ e₁ f,
    orderedProd_eq_of_eq he₂.symm hsuf hne₂.map, orderedProd_map Finset.univ hne₂ e₂ f]; rfl

@[to_additive]
private lemma list_foldl_mul_eq_prod {S : Type*} [Monoid S] (a : S) (l : List S) :
    l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih (a * b), List.prod_cons, mul_assoc]

/-- In a commutative monoid, `Combinatorics.orderedProd` agrees with `Finset.prod`. -/
@[to_additive
/-- In a commutative additive monoid, `Combinatorics.orderedSum` agrees with `Finset.sum`. -/]
theorem orderedProd_eq_finset_prod {ι S : Type*} [LinearOrder ι] [CommMonoid S]
    (F : Finset ι) (hF : F.Nonempty) (f : ι → S) :
    orderedProd F hF f = ∏ i ∈ F, f i := by
  rw [orderedProd_def, list_foldl_mul_eq_prod, ← List.prod_cons, ← List.map_cons,
    ← sort_eq_min'_cons_tail hF, Finset.prod_eq_multiset_prod, ← Finset.sort_eq F (· ≤ ·)]; rfl

private lemma list_foldl_add_left_distrib {S : Type*} [AddSemigroup S] [Mul S]
    [LeftDistribClass S] (a x : S) (l : List S) :
    a * l.foldl (· + ·) x = (l.map (a * ·)).foldl (· + ·) (a * x) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih (x + y), left_distrib]

/-- Left distributivity of multiplication over `Combinatorics.orderedSum`. -/
theorem orderedSum_map_left_distrib {ι S : Type*} [LinearOrder ι] [AddSemigroup S] [Mul S]
    [LeftDistribClass S] (a : S) (F : Finset ι) (hF : F.Nonempty) (f : ι → S) :
    a * orderedSum F hF f = orderedSum F hF (fun i ↦ a * f i) := by
  rw [orderedSum_def, orderedSum_def, list_foldl_add_left_distrib, List.map_map]; rfl

private lemma list_foldl_add_right_distrib {S : Type*} [AddSemigroup S] [Mul S]
    [RightDistribClass S] (x a : S) (l : List S) :
    l.foldl (· + ·) x * a = (l.map (· * a)).foldl (· + ·) (x * a) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih (x + y), right_distrib]

/-- Right distributivity of multiplication over `Combinatorics.orderedSum`. -/
theorem orderedSum_map_right_distrib {ι S : Type*} [LinearOrder ι] [AddSemigroup S] [Mul S]
    [RightDistribClass S] (F : Finset ι) (hF : F.Nonempty) (f : ι → S) (a : S) :
    orderedSum F hF f * a = orderedSum F hF (fun i ↦ f i * a) := by
  rw [orderedSum_def, orderedSum_def, list_foldl_add_right_distrib, List.map_map]; rfl

end OrderedProd

/-! ### 2. FP/FS Sets, IP/IP*-Sets, Subsystems, and Quotients -/

section IPAndSubsystems

/-- Nonempty ordered finite-product set `FP(x)` of a sequence `x : ℕ+ → S` in a semigroup. -/
@[to_additive fsSet
/-- Nonempty ordered finite-sum set `FS(x)` of a sequence `x : ℕ+ → S` in an additive
semigroup. -/]
def fpSet {S : Type*} [Semigroup S] (x : ℕ+ → S) : Set S :=
  {z | ∃ F : Finset ℕ+, ∃ hF : F.Nonempty, orderedProd F hF x = z}

/-- Definitional expansion of `Combinatorics.fpSet`. -/
@[to_additive fsSet_def /-- Definitional expansion of `Combinatorics.fsSet`. -/]
theorem fpSet_def {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    fpSet x = {z | ∃ F : Finset ℕ+, ∃ hF : F.Nonempty, orderedProd F hF x = z} := rfl

/-- Membership characterization for `Combinatorics.fpSet`. -/
@[to_additive (attr := simp, grind =) mem_fsSet_iff
/-- Membership characterization for `Combinatorics.fsSet`. -/]
theorem mem_fpSet_iff {S : Type*} [Semigroup S] {x : ℕ+ → S} {z : S} :
    z ∈ fpSet x ↔ ∃ F : Finset ℕ+, ∃ hF : F.Nonempty, orderedProd F hF x = z := Iff.rfl

/-- Every term `x n` belongs to `Combinatorics.fpSet x`. -/
@[to_additive apply_mem_fsSet /-- Every term `x n` belongs to `Combinatorics.fsSet x`. -/]
theorem apply_mem_fpSet {S : Type*} [Semigroup S] (x : ℕ+ → S) (n : ℕ+) : x n ∈ fpSet x :=
  ⟨{n}, Finset.singleton_nonempty n, orderedProd_singleton n _ x⟩

/-- Every nonempty ordered product over `x` belongs to `Combinatorics.fpSet x`. -/
@[to_additive orderedSum_mem_fsSet
/-- Every nonempty ordered sum over `x` belongs to `Combinatorics.fsSet x`. -/]
theorem orderedProd_mem_fpSet {S : Type*} [Semigroup S] (x : ℕ+ → S) {F : Finset ℕ+}
    (hF : F.Nonempty) : orderedProd F hF x ∈ fpSet x := ⟨F, hF, rfl⟩

/-- `Combinatorics.fpSet x` is always nonempty. -/
@[to_additive fsSet_nonempty /-- `Combinatorics.fsSet x` is always nonempty. -/]
theorem fpSet_nonempty {S : Type*} [Semigroup S] (x : ℕ+ → S) : (fpSet x).Nonempty :=
  ⟨x 1, apply_mem_fpSet x 1⟩

/-- In a commutative additive monoid, `Papers.arxiv_2110_08052.fsSet` agrees with
`Combinatorics.finSumSet`. -/
theorem fsSet_eq_finSumSet {S : Type*} [AddCommMonoid S] (x : ℕ+ → S) :
    fsSet x = Combinatorics.finSumSet x := by
  ext z; simp only [mem_fsSet_iff, Combinatorics.mem_finSumSet_iff]
  exact ⟨fun ⟨F, hF, hz⟩ ↦ ⟨F, hF, orderedSum_eq_finset_sum F hF x ▸ hz⟩,
    fun ⟨F, hF, hz⟩ ↦ ⟨F, hF, (orderedSum_eq_finset_sum F hF x).symm ▸ hz⟩⟩

private def pnatToStream {S : Type*} (x : ℕ+ → S) : Stream' S := fun n : ℕ ↦ x n.succPNat

private lemma succPNat_natPred (n : ℕ+) : n.natPred.succPNat = n :=
  PNat.eq n.natPred_add_one

@[to_additive]
private lemma orderedProd_mem_hindman_FP_drop {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (F : Finset ℕ+) (hF : F.Nonempty) :
    Hindman.FP ((pnatToStream x).drop (F.min' hF).natPred) (orderedProd F hF x) := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    let m := F.min' hF; let F' := F.erase m
    rcases F'.eq_empty_or_nonempty with hemp | hF'
    · have hFeq : F = {m} := by
        ext k; simp only [Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, by rintro rfl; exact Finset.min'_mem F hF⟩
        by_contra hne; have hmem : k ∈ F' := Finset.mem_erase.mpr ⟨hne, hk⟩
        rw [hemp] at hmem; exact Finset.notMem_empty k hmem
      rw [orderedProd_eq_of_eq hFeq hF (Finset.singleton_nonempty m), orderedProd_singleton]
      have hm_eq : x m = ((pnatToStream x).drop m.natPred).head := by
        rw [Stream'.head_drop]; change x m = x m.natPred.succPNat; rw [succPNat_natPred]
      rw [hm_eq]; exact Hindman.FP.head _
    · have hF_ins : F = insert m F' := (Finset.insert_erase (Finset.min'_mem F hF)).symm
      have hm_lt : ∀ b ∈ F', m < b := fun b hb ↦
        lt_of_le_of_ne (Finset.min'_le F b (Finset.mem_of_mem_erase hb))
          (Finset.ne_of_mem_erase hb).symm
      have hih := ih F'.card (hn ▸ Finset.card_erase_lt_of_mem (Finset.min'_mem F hF)) F' hF' rfl
      have hmin_lt : m.natPred + 1 ≤ (F'.min' hF').natPred :=
        Nat.succ_le_of_lt (PNat.natPred_lt_natPred.mpr (hm_lt _ (Finset.min'_mem F' hF')))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmin_lt
      have hdrop : Hindman.FP ((pnatToStream x).drop m.natPred).tail (orderedProd F' hF' x) := by
        rw [Stream'.tail_eq_drop, Stream'.drop_drop]
        rw [hd, ← Stream'.drop_drop] at hih
        exact Hindman.FP_drop_subset_FP _ d hih
      rw [orderedProd_eq_of_eq hF_ins hF (Finset.insert_nonempty m F'),
        orderedProd_insert_of_lt hF' hm_lt]
      have hm_eq : x m = ((pnatToStream x).drop m.natPred).head := by
        rw [Stream'.head_drop]; change x m = x m.natPred.succPNat; rw [succPNat_natPred]
      rw [hm_eq]; exact Hindman.FP.cons ((pnatToStream x).drop m.natPred) _ hdrop

@[to_additive orderedSum_of_hindman_FS_drop]
private lemma orderedProd_of_hindman_FP_drop {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    ∀ (b : Stream' S) (z : S), Hindman.FP b z → ∀ k : ℕ, b = (pnatToStream x).drop k →
      ∃ (F : Finset ℕ+) (hF : F.Nonempty), (∀ n ∈ F, k.succPNat ≤ n) ∧ orderedProd F hF x = z := by
  intro b z hz
  induction hz with
  | head b =>
    intro k hk
    refine ⟨{k.succPNat}, Finset.singleton_nonempty _, fun n hn ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hn; exact hn ▸ le_rfl
    · rw [orderedProd_singleton, hk, Stream'.head_drop]; simp [pnatToStream, Stream'.get]
  | of_tail b m _ ih =>
    intro k hk
    obtain ⟨F, hF, hge, rfl⟩ := ih (k + 1) (by rw [hk, Stream'.tail_eq_drop, Stream'.drop_drop])
    exact ⟨F, hF, fun n hn ↦ le_trans (Nat.succPNat_le_succPNat.mpr (Nat.le_succ k)) (hge n hn),
      rfl⟩
  | cons b m _ ih =>
    intro k hk
    obtain ⟨F, hF, hge, rfl⟩ := ih (k + 1) (by rw [hk, Stream'.tail_eq_drop, Stream'.drop_drop])
    have hlt : ∀ n ∈ F, k.succPNat < n := fun n hn ↦
      lt_of_lt_of_le (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self k)) (hge n hn)
    refine ⟨insert k.succPNat F, Finset.insert_nonempty _ F, fun n hn ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hn with rfl | hn'
      · exact le_rfl
      · exact le_of_lt (hlt n hn')
    · rw [orderedProd_insert_of_lt hF hlt x, hk, Stream'.head_drop]
      simp [pnatToStream, Stream'.get]

/-- Equivalence between `Combinatorics.fpSet x` and Mathlib's `Hindman.FP`. -/
@[to_additive fsSet_eq_hindman_FS
/-- Equivalence between `Combinatorics.fsSet x` and Mathlib's `Hindman.FS`. -/]
theorem fpSet_eq_hindman_FP {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    fpSet x = {z | Hindman.FP (fun n : ℕ ↦ x n.succPNat) z} := by
  ext z; rw [mem_fpSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨F, hF, hz⟩ ↦ hz ▸ Hindman.FP_drop_subset_FP _ (F.min' hF).natPred
    (orderedProd_mem_hindman_FP_drop x F hF), fun hz ↦ ?_⟩
  obtain ⟨F, hF, _, hz_eq⟩ := orderedProd_of_hindman_FP_drop x _ z hz 0 rfl
  exact ⟨F, hF, hz_eq⟩

/-- A subset `A ⊆ S` of a semigroup is an *IP-set* if it contains `Combinatorics.fpSet x` for some
sequence `x : ℕ+ → S`. -/
@[to_additive IsAddIPSet
/-- A subset `A ⊆ S` of an additive semigroup is an *additive IP-set* if it contains
`Combinatorics.fsSet x` for some sequence `x : ℕ+ → S`. -/]
def IsIPSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∃ x : ℕ+ → S, fpSet x ⊆ A

/-- Definitional expansion of `Combinatorics.IsIPSet`. -/
@[to_additive isAddIPSet_def /-- Definitional expansion of `Combinatorics.IsAddIPSet`. -/]
theorem isIPSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsIPSet A = (∃ x : ℕ+ → S, fpSet x ⊆ A) := rfl

/-- Characterization of `Combinatorics.IsIPSet`. -/
@[to_additive (attr := simp, grind =) isAddIPSet_iff
/-- Characterization of `Combinatorics.IsAddIPSet`. -/]
theorem isIPSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsIPSet A ↔ ∃ x : ℕ+ → S, fpSet x ⊆ A := Iff.rfl

/-- Upward monotonicity for `Combinatorics.IsIPSet`. -/
@[to_additive /-- Upward monotonicity for `Combinatorics.IsAddIPSet`. -/]
theorem IsIPSet.mono {S : Type*} [Semigroup S] {A B : Set S} (hAB : A ⊆ B)
    (hA : IsIPSet A) : IsIPSet B := hA.imp fun _ hx ↦ hx.trans hAB

/-- Every `Combinatorics.fpSet x` is an IP-set. -/
@[to_additive fsSet_isAddIPSet /-- Every `Combinatorics.fsSet x` is an additive IP-set. -/]
theorem fpSet_isIPSet {S : Type*} [Semigroup S] (x : ℕ+ → S) : IsIPSet (fpSet x) :=
  ⟨x, Subset.rfl⟩

/-- A subset `A ⊆ S` of a semigroup is an *IP*-set* if it intersects every IP-set in `S`. -/
@[to_additive IsAddIPStarSet
/-- A subset `A ⊆ S` of an additive semigroup is an *additive IP*-set* if it intersects every
additive IP-set in `S`. -/]
def IsIPStarSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∀ B : Set S, IsIPSet B → (A ∩ B).Nonempty

/-- Definitional expansion of `Combinatorics.IsIPStarSet`. -/
@[to_additive isAddIPStarSet_def /-- Definitional expansion of `Combinatorics.IsAddIPStarSet`. -/]
theorem isIPStarSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsIPStarSet A = (∀ B : Set S, IsIPSet B → (A ∩ B).Nonempty) := rfl

/-- Characterization of `Combinatorics.IsIPStarSet`. -/
@[to_additive (attr := simp, grind =) isAddIPStarSet_iff
/-- Characterization of `Combinatorics.IsAddIPStarSet`. -/]
theorem isIPStarSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsIPStarSet A ↔ ∀ B : Set S, IsIPSet B → (A ∩ B).Nonempty := Iff.rfl

/-- Upward monotonicity for `Combinatorics.IsIPStarSet`. -/
@[to_additive /-- Upward monotonicity for `Combinatorics.IsAddIPStarSet`. -/]
theorem IsIPStarSet.mono {S : Type*} [Semigroup S] {A B : Set S} (hAB : A ⊆ B)
    (hA : IsIPStarSet A) : IsIPStarSet B :=
  fun C hC ↦ (hA C hC).mono (Set.inter_subset_inter_left C hAB)

/-- An IP*-set is equivalently a set meeting `Combinatorics.fpSet x` for every `x : ℕ+ → S`. -/
@[to_additive isAddIPStarSet_iff_forall_fsSet
/-- An additive IP*-set is equivalently a set meeting `Combinatorics.fsSet x` for every
`x : ℕ+ → S`. -/]
theorem isIPStarSet_iff_forall_fpSet {S : Type*} [Semigroup S] {A : Set S} :
    IsIPStarSet A ↔ ∀ x : ℕ+ → S, (A ∩ fpSet x).Nonempty :=
  ⟨fun h x ↦ h (fpSet x) (fpSet_isIPSet x),
   fun h _ ⟨x, hx⟩ ↦ (h x).mono (Set.inter_subset_inter_right A hx)⟩

/-- `A` is an IP*-set if and only if its complement `Aᶜ` is not an IP-set. -/
@[to_additive isAddIPStarSet_iff_not_isAddIPSet_compl
/-- `A` is an additive IP*-set if and only if its complement `Aᶜ` is not an additive IP-set. -/]
theorem isIPStarSet_iff_not_isIPSet_compl {S : Type*} [Semigroup S] {A : Set S} :
    IsIPStarSet A ↔ ¬ IsIPSet Aᶜ := by
  constructor
  · rintro hA ⟨x, hx⟩; obtain ⟨z, hzA, hzB⟩ := hA (fpSet x) (fpSet_isIPSet x); exact hx hzB hzA
  · intro hAc _ ⟨x, hx⟩
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hAc ⟨x, hx.trans (Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp))⟩

section UltrafilterBridge

attribute [local instance] Ultrafilter.mul Ultrafilter.add
attribute [local instance] Ultrafilter.semigroup Ultrafilter.addSemigroup

/-- Every IP*-set in `S` belongs to every idempotent ultrafilter on `S`. -/
@[to_additive
/-- Every additive IP*-set in `S` belongs to every additively idempotent ultrafilter on `S`. -/]
theorem IsIPStarSet.mem_of_idempotent {S : Type*} [Semigroup S] {A : Set S}
    (hA : IsIPStarSet A) {U : Ultrafilter S} (hU : U * U = U) : A ∈ U := by
  by_contra hAn
  obtain ⟨a, ha⟩ := Hindman.exists_FP_of_large U hU Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hAn)
  let x : ℕ+ → S := fun n ↦ a.get n.natPred
  refine (isIPStarSet_iff_not_isIPSet_compl.mp hA) ⟨x, fun z hz ↦ ?_⟩
  rw [fpSet_eq_hindman_FP] at hz
  have ha_eq : (fun n : ℕ ↦ x n.succPNat) = a := funext fun n ↦ rfl
  exact ha z (ha_eq ▸ hz)

end UltrafilterBridge

/-- The intersection of two IP*-sets is an IP*-set. -/
@[to_additive /-- The intersection of two additive IP*-sets is an additive IP*-set. -/]
theorem IsIPStarSet.inter {S : Type*} [Semigroup S] {A B : Set S}
    (hA : IsIPStarSet A) (hB : IsIPStarSet B) : IsIPStarSet (A ∩ B) := by
  rw [isIPStarSet_iff_forall_fpSet]; intro x
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  let a : Stream' S := fun n : ℕ ↦ x n.succPNat
  have hcov : ∀ m, Hindman.FP a m → m ∈ ⋃₀ ({Aᶜ, Bᶜ} : Set (Set S)) := by
    intro m hm; have hm' : m ∈ fpSet x := by rw [fpSet_eq_hindman_FP]; exact hm
    by_contra hm_not
    simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_compl_iff,
      not_or, not_not] at hm_not
    have hmem : m ∈ (A ∩ B) ∩ fpSet x := ⟨hm_not, hm'⟩
    rw [hemp] at hmem; exact Set.notMem_empty m hmem
  obtain ⟨c, hc, b, hb⟩ := Hindman.FP_partition_regular a {Aᶜ, Bᶜ} (Set.toFinite _) hcov
  let y : ℕ+ → S := fun n ↦ b.get n.natPred
  have hy_sub : fpSet y ⊆ c := fun m hm ↦ by
    rw [fpSet_eq_hindman_FP] at hm
    have hb_eq : (fun n : ℕ ↦ y n.succPNat) = b := funext fun n ↦ rfl
    exact hb m (hb_eq ▸ hm)
  rcases hc with rfl | rfl
  · exact (isIPStarSet_iff_not_isIPSet_compl.mp hA) ⟨y, hy_sub⟩
  · exact (isIPStarSet_iff_not_isIPSet_compl.mp hB) ⟨y, hy_sub⟩

/-- A sequence `y : ℕ+ → S` is a *product subsystem* of `x : ℕ+ → S` if each `y n` is the ordered
product of `x` over a nonempty finite block `H n ⊆ ℕ+` with `H n < H (n + 1)` elementwise. -/
@[to_additive
/-- A sequence `y : ℕ+ → S` is a *sum subsystem* of `x : ℕ+ → S` if each `y n` is the ordered sum
of `x` over a nonempty finite block `H n ⊆ ℕ+` with `H n < H (n + 1)` elementwise. -/]
def IsProdSubsystem {S : Type*} [Semigroup S] (y x : ℕ+ → S) : Prop :=
  ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
    (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧ ∀ n, y n = orderedProd (H n) (hH n) x

/-- Definitional expansion of `Combinatorics.IsProdSubsystem`. -/
@[to_additive /-- Definitional expansion of `Combinatorics.IsSumSubsystem`. -/]
theorem isProdSubsystem_def {S : Type*} [Semigroup S] (y x : ℕ+ → S) :
    IsProdSubsystem y x =
      (∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧ ∀ n, y n = orderedProd (H n) (hH n) x) :=
  rfl

/-- Characterization of `Combinatorics.IsProdSubsystem`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of `Combinatorics.IsSumSubsystem`. -/]
theorem isProdSubsystem_iff {S : Type*} [Semigroup S] {y x : ℕ+ → S} :
    IsProdSubsystem y x ↔
      ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) ∧ ∀ n, y n = orderedProd (H n) (hH n) x :=
  Iff.rfl

/-- Characterization of `Combinatorics.IsProdSubsystem` via `Finset.max' < Finset.min'`. -/
@[to_additive /-- Characterization of `Combinatorics.IsSumSubsystem` via
`Finset.max' < Finset.min'`. -/]
theorem isProdSubsystem_iff_max'_lt_min' {S : Type*} [Semigroup S] {y x : ℕ+ → S} :
    IsProdSubsystem y x ↔
      ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1))) ∧
        ∀ n, y n = orderedProd (H n) (hH n) x := by
  refine exists_congr fun H ↦ exists_congr fun hH ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h n ↦ h n _ (Finset.max'_mem _ (hH n)) _ (Finset.min'_mem _ (hH (n + 1))),
    fun h n a ha b hb ↦ lt_of_le_of_lt (Finset.le_max' _ a ha)
      (lt_of_lt_of_le (h n) (Finset.min'_le _ b hb))⟩

private lemma blocks_lt_of_lt {H : ℕ+ → Finset ℕ+} (hH : ∀ n, (H n).Nonempty)
    (hstep : ∀ n, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b) :
    ∀ {m n : ℕ+}, m < n → ∀ a ∈ H m, ∀ b ∈ H n, a < b := by
  intro m n hmn
  obtain ⟨d, hd⟩ : ∃ d : ℕ+, m + d = n :=
    ⟨⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hmn⟩, PNat.eq (Nat.add_sub_cancel' (le_of_lt hmn))⟩
  subst hd; clear hmn
  induction d using PNat.recOn with
  | one => exact hstep m
  | succ d ih =>
    intro a ha b hb; obtain ⟨c, hc⟩ := hH (m + d)
    exact lt_trans (ih a ha c hc) (hstep (m + d) c hc b hb)

/-- A product subsystem has `fpSet y ⊆ fpSet x`. -/
@[to_additive IsSumSubsystem.fsSet_subset
/-- A sum subsystem has `fsSet y ⊆ fsSet x`. -/]
theorem IsProdSubsystem.fpSet_subset {S : Type*} [Semigroup S] {y x : ℕ+ → S}
    (hy : IsProdSubsystem y x) : fpSet y ⊆ fpSet x := by
  obtain ⟨H, hH, hstep, hval⟩ := hy
  rintro z ⟨K, hK, rfl⟩
  have hbi : (K.biUnion H).Nonempty := by
    obtain ⟨k, hk⟩ := hK; exact (hH k).mono (Finset.subset_biUnion_of_mem H hk)
  rw [orderedProd_congr hK fun n _ ↦ hval n,
    ← orderedProd_biUnion_blocks K hK H hH
      (fun k₁ _ k₂ _ hk₁₂ ↦ blocks_lt_of_lt hH hstep hk₁₂) x (hbi := hbi)]
  exact orderedProd_mem_fpSet x hbi

/-- Every sequence is a product subsystem of itself. -/
@[to_additive /-- Every sequence is a sum subsystem of itself. -/]
theorem IsProdSubsystem.refl {S : Type*} [Semigroup S] (x : ℕ+ → S) : IsProdSubsystem x x :=
  ⟨fun n ↦ {n}, fun n ↦ Finset.singleton_nonempty n,
    fun n a ha b hb ↦ by
      rw [Finset.mem_singleton] at ha hb; rw [ha, hb]; exact PNat.lt_add_right n 1,
    fun n ↦ (orderedProd_singleton n _ x).symm⟩

/-- Transitivity of `Combinatorics.IsProdSubsystem`. -/
@[to_additive /-- Transitivity of `Combinatorics.IsSumSubsystem`. -/]
theorem IsProdSubsystem.trans {S : Type*} [Semigroup S] {z y x : ℕ+ → S}
    (hzy : IsProdSubsystem z y) (hyx : IsProdSubsystem y x) : IsProdSubsystem z x := by
  obtain ⟨K, hK, hKstep, hKz⟩ := hzy; obtain ⟨H, hH, hHstep, hHy⟩ := hyx
  have hM : ∀ n, ((K n).biUnion H).Nonempty := fun n ↦ by
    obtain ⟨k, hk⟩ := hK n; exact (hH k).mono (Finset.subset_biUnion_of_mem H hk)
  refine ⟨fun n ↦ (K n).biUnion H, hM, fun n a ha b hb ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨k₁, hk₁, haH⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨k₂, hk₂, hbH⟩ := Finset.mem_biUnion.mp hb
    exact blocks_lt_of_lt hH hHstep (hKstep n k₁ hk₁ k₂ hk₂) a haH b hbH
  · rw [hKz n, orderedProd_congr (hK n) (fun k _ ↦ hHy k)]
    exact (orderedProd_biUnion_blocks (K n) (hK n) H hH
      (fun k₁ _ k₂ _ hk₁₂ ↦ blocks_lt_of_lt hH hHstep hk₁₂) x (hbi := hM n)).symm

/-- Every finite cover of a nonempty semigroup admits a monochromatic `Combinatorics.fpSet`. -/
@[to_additive exists_fsSet_of_finite_cover
/-- Every finite cover of a nonempty additive semigroup admits a monochromatic
`Combinatorics.fsSet`. -/]
theorem exists_fpSet_of_finite_cover {ι S : Type*} [Finite ι] [Semigroup S] [Nonempty S]
    (C : ι → Set S) (hC : ⋃ i, C i = Set.univ) : ∃ i : ι, ∃ x : ℕ+ → S, fpSet x ⊆ C i := by
  obtain ⟨c, ⟨i, rfl⟩, a, ha⟩ := Hindman.exists_FP_of_finite_cover (Set.range C)
    (Set.finite_range C) (by rw [Set.sUnion_range, hC]; exact Subset.rfl)
  let x : ℕ+ → S := fun n ↦ a.get n.natPred
  refine ⟨i, x, fun z hz ↦ ?_⟩; rw [fpSet_eq_hindman_FP] at hz
  exact ha z (by simpa [x, Stream'.get] using hz)

/-- **Hindman's partition theorem on `ℕ+`**: every finite cover of `ℕ+` has a cell containing
`Combinatorics.fsSet x` for some `x : ℕ+ → ℕ+`. -/
theorem hindman_pnat_partition {r : ℕ} (C : Fin r → Set ℕ+) (hC : ⋃ i, C i = Set.univ) :
    ∃ i : Fin r, ∃ x : ℕ+ → ℕ+, fsSet x ⊆ C i := exists_fsSet_of_finite_cover C hC

/-- Left multiplicative quotient `s⁻¹ A = {t | s * t ∈ A}`. -/
@[to_additive leftAddQuotient /-- Left additive quotient `(-s) + A = {t | s + t ∈ A}`. -/]
def leftQuotient {S : Type*} [Mul S] (s : S) (A : Set S) : Set S := {t | s * t ∈ A}

/-- Definitional expansion of `Combinatorics.leftQuotient`. -/
@[to_additive leftAddQuotient_def /-- Definitional expansion of `Combinatorics.leftAddQuotient`. -/]
theorem leftQuotient_def {S : Type*} [Mul S] (s : S) (A : Set S) :
    leftQuotient s A = {t | s * t ∈ A} := rfl

/-- Membership characterization for `Combinatorics.leftQuotient`. -/
@[to_additive (attr := simp, grind =) mem_leftAddQuotient_iff
/-- Membership characterization for `Combinatorics.leftAddQuotient`. -/]
theorem mem_leftQuotient_iff {S : Type*} [Mul S] {s t : S} {A : Set S} :
    t ∈ leftQuotient s A ↔ s * t ∈ A := Iff.rfl

/-- Right multiplicative quotient `A s⁻¹ = {t | t * s ∈ A}`. -/
@[to_additive rightAddQuotient /-- Right additive quotient `A + (-s) = {t | t + s ∈ A}`. -/]
def rightQuotient {S : Type*} [Mul S] (A : Set S) (s : S) : Set S := {t | t * s ∈ A}

/-- Definitional expansion of `Combinatorics.rightQuotient`. -/
@[to_additive rightAddQuotient_def
/-- Definitional expansion of `Combinatorics.rightAddQuotient`. -/]
theorem rightQuotient_def {S : Type*} [Mul S] (A : Set S) (s : S) :
    rightQuotient A s = {t | t * s ∈ A} := rfl

/-- Membership characterization for `Combinatorics.rightQuotient`. -/
@[to_additive (attr := simp, grind =) mem_rightAddQuotient_iff
/-- Membership characterization for `Combinatorics.rightAddQuotient`. -/]
theorem mem_rightQuotient_iff {S : Type*} [Mul S] {A : Set S} {s t : S} :
    t ∈ rightQuotient A s ↔ t * s ∈ A := Iff.rfl

/-- Two-sided multiplicative quotient `{x | s * x * t ∈ A}`. -/
@[to_additive twoSidedAddQuotient /-- Two-sided additive quotient `{x | s + x + t ∈ A}`. -/]
def twoSidedQuotient {S : Type*} [Mul S] (s : S) (A : Set S) (t : S) : Set S := {x | s * x * t ∈ A}

/-- Definitional expansion of `Combinatorics.twoSidedQuotient`. -/
@[to_additive twoSidedAddQuotient_def
/-- Definitional expansion of `Combinatorics.twoSidedAddQuotient`. -/]
theorem twoSidedQuotient_def {S : Type*} [Mul S] (s : S) (A : Set S) (t : S) :
    twoSidedQuotient s A t = {x | s * x * t ∈ A} := rfl

/-- Membership characterization for `Combinatorics.twoSidedQuotient`. -/
@[to_additive (attr := simp, grind =) mem_twoSidedAddQuotient_iff
/-- Membership characterization for `Combinatorics.twoSidedAddQuotient`. -/]
theorem mem_twoSidedQuotient_iff {S : Type*} [Mul S] {s t x : S} {A : Set S} :
    x ∈ twoSidedQuotient s A t ↔ s * x * t ∈ A := Iff.rfl

/-- Two-sided quotient expressed as right quotient of left quotient in a semigroup. -/
@[to_additive twoSidedAddQuotient_eq_rightAddQuotient_leftAddQuotient
/-- Two-sided additive quotient expressed as right quotient of left quotient in an additive
semigroup. -/]
theorem twoSidedQuotient_eq_rightQuotient_leftQuotient {S : Type*} [Semigroup S]
    (s : S) (A : Set S) (t : S) :
    twoSidedQuotient s A t = rightQuotient (leftQuotient s A) t := by
  ext x
  simp only [mem_twoSidedQuotient_iff, mem_rightQuotient_iff, mem_leftQuotient_iff, mul_assoc]

/-- Two-sided quotient expressed as left quotient of right quotient in a semigroup. -/
@[to_additive twoSidedAddQuotient_eq_leftAddQuotient_rightAddQuotient
/-- Two-sided additive quotient expressed as left quotient of right quotient in an additive
semigroup. -/]
theorem twoSidedQuotient_eq_leftQuotient_rightQuotient {S : Type*} [Semigroup S]
    (s : S) (A : Set S) (t : S) :
    twoSidedQuotient s A t = leftQuotient s (rightQuotient A t) := rfl

/-- In a left-distributive weak ring, additive IP*-sets are closed under left multiplicative
quotients `Combinatorics.leftQuotient`. -/
theorem IsAddIPStarSet.leftQuotient {S : Type*} [AddSemigroup S] [Mul S] [LeftDistribClass S]
    {A : Set S} (hA : IsAddIPStarSet A) (s : S) : IsAddIPStarSet (leftQuotient s A) := by
  rw [isAddIPStarSet_iff_forall_fsSet] at hA ⊢; intro x
  obtain ⟨z, hzA, F, hF, hz_eq⟩ := hA (fun n ↦ s * x n)
  rw [← orderedSum_map_left_distrib s F hF x] at hz_eq
  exact ⟨orderedSum F hF x, mem_leftQuotient_iff.mpr (hz_eq ▸ hzA), orderedSum_mem_fsSet x hF⟩

/-- In a right-distributive weak ring, additive IP*-sets are closed under right multiplicative
quotients `Combinatorics.rightQuotient`. -/
theorem IsAddIPStarSet.rightQuotient {S : Type*} [AddSemigroup S] [Mul S] [RightDistribClass S]
    {A : Set S} (hA : IsAddIPStarSet A) (s : S) : IsAddIPStarSet (rightQuotient A s) := by
  rw [isAddIPStarSet_iff_forall_fsSet] at hA ⊢; intro x
  obtain ⟨z, hzA, F, hF, hz_eq⟩ := hA (fun n ↦ x n * s)
  rw [← orderedSum_map_right_distrib F hF x s] at hz_eq
  exact ⟨orderedSum F hF x, mem_rightQuotient_iff.mpr (hz_eq ▸ hzA), orderedSum_mem_fsSet x hF⟩

/-- In a two-sided weak ring, additive IP*-sets are closed under two-sided multiplicative
quotients `Combinatorics.twoSidedQuotient`. -/
theorem IsAddIPStarSet.twoSidedQuotient {S : Type*} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S} (hA : IsAddIPStarSet A) (s t : S) :
    IsAddIPStarSet (twoSidedQuotient s A t) := by
  rw [twoSidedQuotient_eq_rightQuotient_leftQuotient]
  exact (hA.leftQuotient s).rightQuotient t

end IPAndSubsystems

/-! ### 3. All-Products (`AP`) and Weak-Ring Hindman–Strauss (`FS ∪ AP`) -/

section AllProductsAndWeakRings

/-- Bounded all-products set `AP_k(x)`: all ordered products of distinct entries of `x` taken from
the initial segment `{1, ..., k}` in arbitrary order. -/
def apFinSet {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ) : Set S :=
  {z | ∃ (r : ℕ) (hr : 0 < r) (_ : r ≤ k) (τ : Fin r → ℕ+),
    Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
    orderedProd (Finset.univ : Finset (Fin r))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z}

/-- Definitional expansion of `Combinatorics.apFinSet`. -/
theorem apFinSet_def {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ) :
    apFinSet x k =
      {z | ∃ (r : ℕ) (hr : 0 < r) (_ : r ≤ k) (τ : Fin r → ℕ+),
        Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
        orderedProd (Finset.univ : Finset (Fin r))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z} :=
  rfl

/-- Membership characterization for `Combinatorics.apFinSet`. -/
@[simp, grind =] theorem mem_apFinSet_iff {S : Type*} [Semigroup S] {x : ℕ+ → S} {k : ℕ}
    {z : S} :
    z ∈ apFinSet x k ↔
      ∃ (r : ℕ) (hr : 0 < r) (_ : r ≤ k) (τ : Fin r → ℕ+),
        Function.Injective τ ∧ (∀ t, (τ t : ℕ) ≤ k) ∧
        orderedProd (Finset.univ : Finset (Fin r))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z :=
  Iff.rfl

/-- At `k = 0`, `Combinatorics.apFinSet x 0` is empty. -/
@[simp] theorem apFinSet_zero {S : Type*} [Semigroup S] (x : ℕ+ → S) : apFinSet x 0 = ∅ := by
  ext z; simp only [mem_apFinSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨r, hr, hr0, _⟩; omega

/-- Monotonicity of `Combinatorics.apFinSet` in the index bound `k`. -/
theorem apFinSet_mono {S : Type*} [Semigroup S] (x : ℕ+ → S) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    apFinSet x k₁ ⊆ apFinSet x k₂ := by
  rintro z ⟨r, hr, hrk, τ, hτ_inj, hτ_le, rfl⟩
  exact ⟨r, hr, le_trans hrk hk, τ, hτ_inj, fun t ↦ le_trans (hτ_le t) hk, rfl⟩

/-- Every `Combinatorics.apFinSet x k` is finite. -/
theorem apFinSet_finite {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ) :
    (apFinSet x k).Finite := by
  have hsub : apFinSet x k ⊆ ⋃ (r : Fin (k + 1)),
      if hr : 0 < r.1 then
        Set.range fun σ : Fin r.1 → Fin k ↦
          orderedProd (Finset.univ : Finset (Fin r.1))
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
            (fun t ↦ x (σ t).1.succPNat)
      else ∅ := by
    rintro z ⟨r, hr, hrk, τ, _, hτ_le, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hrk⟩, ?_⟩
    simp only [hr, ↓reduceDIte]
    refine ⟨fun t ↦ ⟨(τ t).natPred, by
        have := (τ t).pos; have := hτ_le t; dsimp [PNat.natPred]; omega⟩,
      orderedProd_congr _ fun t _ ↦ ?_⟩
    have hτt : ((τ t).natPred).succPNat = τ t := succPNat_natPred (τ t)
    dsimp only; rw [hτt]
  refine Set.Finite.subset (Set.finite_iUnion fun r : Fin (k + 1) ↦ ?_) hsub
  split_ifs with hr
  · exact Set.finite_range _
  · exact Set.finite_empty

private lemma card_fin_le_of_inj_le {r k : ℕ} {τ : Fin r → ℕ+}
    (hτ_inj : Function.Injective τ) (hτ_le : ∀ t, (τ t : ℕ) ≤ k) : r ≤ k := by
  let f' : Fin r → Fin k := fun t ↦ ⟨(τ t).natPred, by
    have := (τ t).pos; have := hτ_le t; dsimp [PNat.natPred]; omega⟩
  have hf'_inj : Function.Injective f' := fun a b h ↦ hτ_inj (by
    have hv := congrArg Fin.val h; dsimp [f', PNat.natPred] at hv
    exact PNat.eq (by have := (τ a).pos; have := (τ b).pos; omega))
  simpa using Fintype.card_le_of_injective f' hf'_inj

/-- One-step decomposition of `Combinatorics.apFinSet x (k + 1)` by position of index `k + 1`. -/
theorem apFinSet_succ_decomp {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ) {z : S}
    (hz : z ∈ apFinSet x (k + 1)) :
    z ∈ apFinSet x k ∨
      z = x k.succPNat ∨
      (∃ q ∈ apFinSet x k, z = x k.succPNat * q) ∨
      (∃ p ∈ apFinSet x k, z = p * x k.succPNat) ∨
      (∃ p ∈ apFinSet x k, ∃ q ∈ apFinSet x k, z = p * x k.succPNat * q) := by
  obtain ⟨r, hr, _, τ, hτ_inj, hτ_le, rfl⟩ := hz
  by_cases hhit : ∃ m : Fin r, τ m = k.succPNat
  · obtain ⟨m, hm⟩ := hhit
    have hne_le : ∀ t : Fin r, t ≠ m → (τ t : ℕ) ≤ k := fun t htm ↦ by
      have h1 := hτ_le t
      have hne : (τ t : ℕ) ≠ k + 1 := fun h ↦ htm (hτ_inj (hm ▸ PNat.eq (show (τ t : ℕ) =
        (k.succPNat : ℕ) from h)))
      omega
    by_cases hr1 : r = 1
    · subst hr1; right; left
      have hm0 : m = 0 := Subsingleton.elim m 0
      rw [orderedProd_univ_fin_one, ← hm0, hm]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 2 := ⟨r - 2, by omega⟩
      by_cases hm0 : m.1 = 0
      · right; right; left
        have hm_eq : m = 0 := Fin.ext hm0
        let τ' : Fin (n + 1) → ℕ+ := fun i ↦ τ i.succ
        have hτ'_inj : Function.Injective τ' := fun i j h ↦ Fin.succ_injective _ (hτ_inj h)
        have hτ'_le : ∀ i, (τ' i : ℕ) ≤ k := fun i ↦ hne_le i.succ (hm_eq ▸ Fin.succ_ne_zero i)
        refine ⟨orderedProd Finset.univ Finset.univ_nonempty (fun i ↦ x (τ' i)),
          ⟨n + 1, Nat.succ_pos n, card_fin_le_of_inj_le hτ'_inj hτ'_le, τ', hτ'_inj, hτ'_le, rfl⟩,
          ?_⟩
        rw [orderedProd_univ_fin_succ_left, ← hm_eq, hm]
      · by_cases hmlast : m.1 + 1 = n + 2
        · right; right; right; left
          have hm_eq : m = Fin.last (n + 1) := Fin.ext (by
            have := m.2; rw [Fin.val_last]; omega)
          let τ' : Fin (n + 1) → ℕ+ := fun i ↦ τ i.castSucc
          have hτ'_inj : Function.Injective τ' := fun i j h ↦ Fin.castSucc_injective _ (hτ_inj h)
          have hτ'_le : ∀ i, (τ' i : ℕ) ≤ k := fun i ↦
            hne_le i.castSucc (hm_eq ▸ (Fin.castSucc_lt_last i).ne)
          refine ⟨orderedProd Finset.univ Finset.univ_nonempty (fun i ↦ x (τ' i)),
            ⟨n + 1, Nat.succ_pos n, card_fin_le_of_inj_le hτ'_inj hτ'_le,
              τ', hτ'_inj, hτ'_le, rfl⟩, ?_⟩
          rw [orderedProd_univ_fin_succ_right, ← hm_eq, hm]
        · right; right; right; right
          have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
          have hm_lt : m.1 + 1 < n + 2 := by have := m.2; omega
          let τ₁ : Fin m.1 → ℕ+ := fun j ↦ τ ⟨j.1, lt_trans j.2 m.2⟩
          let τ₂ : Fin (n + 2 - (m.1 + 1)) → ℕ+ := fun j ↦ τ ⟨m.1 + 1 + j.1, by omega⟩
          have hτ₁_inj : Function.Injective τ₁ := fun i j h ↦
            Fin.ext (by simpa using congrArg Fin.val (hτ_inj h))
          have hτ₂_inj : Function.Injective τ₂ := fun i j h ↦ Fin.ext (by
            have hv := congrArg Fin.val (hτ_inj h); dsimp at hv; omega)
          have hτ₁_le : ∀ j, (τ₁ j : ℕ) ≤ k := fun j ↦
            hne_le ⟨j.1, lt_trans j.2 m.2⟩
              (Fin.ne_of_lt (show (⟨j.1, _⟩ : Fin (n + 2)) < m from j.2))
          have hτ₂_le : ∀ j, (τ₂ j : ℕ) ≤ k := fun j ↦
            hne_le ⟨m.1 + 1 + j.1, by omega⟩ (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
          refine ⟨orderedProd Finset.univ
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos)) (fun j ↦ x (τ₁ j)),
            ⟨m.1, hm_pos, card_fin_le_of_inj_le hτ₁_inj hτ₁_le, τ₁, hτ₁_inj, hτ₁_le, rfl⟩,
            orderedProd Finset.univ
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hm_lt)))
              (fun j ↦ x (τ₂ j)),
            ⟨n + 2 - (m.1 + 1), Nat.sub_pos_of_lt hm_lt,
              card_fin_le_of_inj_le hτ₂_inj hτ₂_le, τ₂, hτ₂_inj, hτ₂_le, rfl⟩, ?_⟩
          rw [orderedProd_univ_fin_split (fun t ↦ x (τ t)) m hm_pos hm_lt, hm]
  · left; push Not at hhit
    have hτ_le' : ∀ t, (τ t : ℕ) ≤ k := fun t ↦ by
      have h1 := hτ_le t
      have hne : (τ t : ℕ) ≠ k + 1 := fun h ↦
        hhit t (PNat.eq (show (τ t : ℕ) = (k.succPNat : ℕ) from h))
      omega
    exact ⟨r, hr, card_fin_le_of_inj_le hτ_inj hτ_le', τ, hτ_inj, hτ_le', rfl⟩

/-- Unbounded all-products set `AP(x)`: all ordered products of nonempty injective finite tuples of
entries of `x : ℕ+ → S`. -/
def apSet {S : Type*} [Semigroup S] (x : ℕ+ → S) : Set S :=
  {z | ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+), Function.Injective τ ∧
    orderedProd (Finset.univ : Finset (Fin r))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z}

/-- Definitional expansion of `Combinatorics.apSet`. -/
theorem apSet_def {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    apSet x =
      {z | ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+), Function.Injective τ ∧
        orderedProd (Finset.univ : Finset (Fin r))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z} :=
  rfl

/-- Membership characterization for `Combinatorics.apSet`. -/
@[simp, grind =] theorem mem_apSet_iff {S : Type*} [Semigroup S] {x : ℕ+ → S} {z : S} :
    z ∈ apSet x ↔
      ∃ (r : ℕ) (hr : 0 < r) (τ : Fin r → ℕ+), Function.Injective τ ∧
        orderedProd (Finset.univ : Finset (Fin r))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ x (τ t)) = z :=
  Iff.rfl

/-- `Combinatorics.apFinSet x k` is contained in `Combinatorics.apSet x`. -/
theorem apFinSet_subset_apSet {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ) :
    apFinSet x k ⊆ apSet x := by
  rintro z ⟨r, hr, _, τ, hτ_inj, _, rfl⟩; exact ⟨r, hr, τ, hτ_inj, rfl⟩

/-- `Combinatorics.apSet x` is the union of `Combinatorics.apFinSet x k` over all `k : ℕ`. -/
theorem apSet_eq_iUnion_apFinSet {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    apSet x = ⋃ k : ℕ, apFinSet x k := by
  ext z; simp only [mem_apSet_iff, Set.mem_iUnion, mem_apFinSet_iff]
  constructor
  · rintro ⟨r, hr, τ, hτ_inj, rfl⟩
    let k := Finset.univ.sup fun t : Fin r ↦ (τ t : ℕ)
    have hτ_le : ∀ t : Fin r, (τ t : ℕ) ≤ k :=
      fun t ↦ Finset.le_sup (f := fun t : Fin r ↦ (τ t : ℕ)) (Finset.mem_univ t)
    exact ⟨k, r, hr, card_fin_le_of_inj_le hτ_inj hτ_le, τ, hτ_inj, hτ_le, rfl⟩
  · rintro ⟨k, r, hr, _, τ, hτ_inj, _, rfl⟩; exact ⟨r, hr, τ, hτ_inj, rfl⟩

/-- Every `Combinatorics.fpSet x` is contained in `Combinatorics.apSet x`. -/
theorem fpSet_subset_apSet {S : Type*} [Semigroup S] (x : ℕ+ → S) : fpSet x ⊆ apSet x := by
  rintro z ⟨F, hF, rfl⟩
  let e := F.orderEmbOfFin rfl
  refine ⟨F.card, hF.card_pos, e, e.injective, ?_⟩
  have hne : (Finset.univ : Finset (Fin F.card)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hF.card_pos)
  rw [orderedProd_eq_of_eq (Finset.map_orderEmbOfFin_univ F rfl).symm hF hne.map,
    orderedProd_map Finset.univ hne e x]; rfl

section WeakRingProof

attribute [local instance] Ultrafilter.add
attribute [local instance] Ultrafilter.addSemigroup

private def fsFinSet {S : Type*} [AddSemigroup S] (x : ℕ+ → S) (k : ℕ) : Set S :=
  {z | ∃ (F : Finset ℕ+) (hF : F.Nonempty), (∀ n ∈ F, (n : ℕ) ≤ k) ∧ orderedSum F hF x = z}

private lemma fsFinSet_finite {S : Type*} [AddSemigroup S] (x : ℕ+ → S) (k : ℕ) :
    (fsFinSet x k).Finite := by
  let e : Fin k ↪ ℕ+ := ⟨fun i ↦ i.1.succPNat, fun _ _ h ↦
    Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩
  have hsub : fsFinSet x k ⊆ Set.range (fun K : {K : Finset (Fin k) // K.Nonempty} ↦
      orderedSum (K.1.map e) K.2.map x) := by
    rintro z ⟨F, hF, hFle, rfl⟩
    let K : Finset (Fin k) := Finset.univ.filter fun i ↦ i.1.succPNat ∈ F
    have hK : K.Nonempty := by
      obtain ⟨n, hn⟩ := hF
      have hn_lt : n.natPred < k := by
        have := hFle n hn; have := n.pos; dsimp [PNat.natPred]; omega
      exact ⟨⟨n.natPred, hn_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (succPNat_natPred n).symm ▸ hn⟩⟩
    have hKF : K.map e = F := by
      ext n; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, K, e]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hn ↦ ?_⟩
      have hn_lt : n.natPred < k := by
        have := hFle n hn; have := n.pos; dsimp [PNat.natPred]; omega
      exact ⟨⟨n.natPred, hn_lt⟩, (succPNat_natPred n).symm ▸ hn, succPNat_natPred n⟩
    exact ⟨⟨K, hK⟩, orderedSum_eq_of_eq hKF (Finset.Nonempty.map hK (f := e)) hF x⟩
  exact Set.Finite.subset (Set.finite_range _) hsub

private lemma fsFinSet_succ_decomp {S : Type*} [AddSemigroup S] (x : ℕ+ → S) (k : ℕ) {z : S}
    (hz : z ∈ fsFinSet x (k + 1)) :
    z ∈ fsFinSet x k ∨ z = x k.succPNat ∨ ∃ s ∈ fsFinSet x k, z = s + x k.succPNat := by
  obtain ⟨F, hF, hFle, rfl⟩ := hz
  by_cases hmem : k.succPNat ∈ F
  · let F' := F.erase k.succPNat
    rcases F'.eq_empty_or_nonempty with hemp | hF'
    · have hFeq : F = {k.succPNat} := by
        ext n; simp only [Finset.mem_singleton]
        refine ⟨fun hn ↦ ?_, by rintro rfl; exact hmem⟩
        by_contra hne; have h' : n ∈ F' := Finset.mem_erase.mpr ⟨hne, hn⟩
        rw [hemp] at h'; exact Finset.notMem_empty n h'
      right; left
      rw [orderedSum_eq_of_eq hFeq hF (Finset.singleton_nonempty _), orderedSum_singleton]
    · right; right
      have hF'_lt : ∀ n ∈ F', n < k.succPNat := fun n hn ↦ by
        have h1 := hFle n (Finset.mem_of_mem_erase hn)
        have h2 : n ≠ k.succPNat := Finset.ne_of_mem_erase hn
        have h3 : (n : ℕ) ≠ k + 1 := fun h ↦ h2 (PNat.eq (show (n : ℕ) = (k.succPNat : ℕ) from h))
        change (n : ℕ) < k + 1; omega
      refine ⟨orderedSum F' hF' x, ⟨F', hF', fun n hn ↦ by
        have := hF'_lt n hn; change (n : ℕ) < k + 1 at this; omega, rfl⟩, ?_⟩
      rw [orderedSum_eq_of_eq (Finset.insert_erase hmem).symm hF (Finset.insert_nonempty _ F'),
        orderedSum_insert_of_gt hF' hF'_lt x]
  · left
    exact ⟨F, hF, fun n hn ↦ by
      have h1 := hFle n hn
      have h2 : (n : ℕ) ≠ k + 1 := fun h ↦
        hmem (PNat.eq (show (n : ℕ) = (k.succPNat : ℕ) from h) ▸ hn)
      omega, rfl⟩

private lemma fsFinSet_congr {S : Type*} [AddSemigroup S] {x y : ℕ+ → S} {k : ℕ}
    (hxy : ∀ n : ℕ+, (n : ℕ) ≤ k → x n = y n) : fsFinSet x k = fsFinSet y k := by
  ext z; simp only [fsFinSet, Set.mem_ofPred_eq]
  exact exists_congr fun F ↦ exists_congr fun hF ↦ and_congr_right fun hFle ↦ by
    rw [orderedSum_congr hF fun n hn ↦ hxy n (hFle n hn)]

private lemma apFinSet_congr {S : Type*} [Semigroup S] {x y : ℕ+ → S} {k : ℕ}
    (hxy : ∀ n : ℕ+, (n : ℕ) ≤ k → x n = y n) : apFinSet x k = apFinSet y k := by
  ext z; simp only [mem_apFinSet_iff]
  exact exists_congr fun r ↦ exists_congr fun hr ↦ exists_congr fun _ ↦ exists_congr fun τ ↦
    and_congr_right fun _ ↦ and_congr_right fun hle ↦ by
      rw [orderedProd_congr _ fun t _ ↦ hxy (τ t) (hle t)]

private lemma exists_idempotent_ultrafilter_forall_drop_FS {S : Type*} [AddSemigroup S]
    (a : Stream' S) :
    ∃ U : Ultrafilter S, U + U = U ∧ ∀ n : ℕ, ∀ᶠ m in U, Hindman.FS (a.drop n) m := by
  let K : Set (Ultrafilter S) := ⋂ n : ℕ, {U | ∀ᶠ m in U, Hindman.FS (a.drop n) m}
  have hK_ne : K.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ {U : Ultrafilter S | ∀ᶠ m in U, Hindman.FS (a.drop n) m})
    (fun n U hU ↦ by
      filter_upwards [hU]; rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop]
      exact Hindman.FS.of_tail _)
    (fun n ↦ ⟨pure _, mem_pure.mpr <| Hindman.FS.head _⟩)
    (ultrafilter_isClosed_basic _).isCompact (fun _ ↦ ultrafilter_isClosed_basic _)
  have hK_add : ∀ U ∈ K, ∀ V ∈ K, U + V ∈ K := fun U hU V hV ↦ by
    rw [Set.mem_iInter] at hU hV ⊢
    intro n; rw [Set.mem_ofPred_eq, Ultrafilter.eventually_add]
    filter_upwards [hU n] with m hm
    obtain ⟨n', hn'⟩ := Hindman.FS.add hm
    filter_upwards [hV (n' + n)] with m' hm'
    exact hn' m' (by simpa only [Stream'.drop_drop, add_comm] using hm')
  obtain ⟨U, hUK, hU_idem⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left K hK_ne
    (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _).isCompact hK_add
  exact ⟨U, hU_idem, fun n ↦ Set.mem_iInter.mp hUK n⟩

private structure SubsumState {S : Type*} [AddSemigroup S] [Semigroup S]
    (x : ℕ+ → S) (A A₀ : Set S) where
  len : ℕ
  H : ℕ+ → Finset ℕ+
  hH_ne : ∀ n, (H n).Nonempty
  hH_step : ∀ n : ℕ+, (n : ℕ) < len → ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b
  bound : ℕ
  hbound : ∀ n : ℕ+, (n : ℕ) ≤ len → ∀ a ∈ H n, (a : ℕ) ≤ bound
  fs_sub : fsFinSet (fun n ↦ orderedSum (H n) (hH_ne n) x) len ⊆ A₀
  ap_sub : apFinSet (fun n ↦ orderedSum (H n) (hH_ne n) x) len ⊆ A

private noncomputable def subsumStateNext {S : Type*} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S]
    {x : ℕ+ → S} {A A₀ : Set S} (hA : IsAddIPStarSet A) {U : Ultrafilter S}
    (hU_idem : U + U = U) (hU_drop : ∀ n : ℕ, ∀ᶠ z in U,
      Hindman.FS ((pnatToStream x).drop n) z)
    (hA₀_sub : A₀ ⊆ A) (hA₀_mem : A₀ ∈ U) (hA₀_shift : ∀ z ∈ A₀, {w | z + w ∈ A₀} ∈ U)
    (st : SubsumState x A A₀) : SubsumState x A A₀ := by
  classical
  let y : ℕ+ → S := fun n ↦ orderedSum (st.H n) (st.hH_ne n) x
  let FS_fin : Finset S := (fsFinSet_finite y st.len).toFinset
  let AP_fin : Finset S := (apFinSet_finite y st.len).toFinset
  let goodSet : Set S :=
    A₀ ∩ (⋂ s ∈ FS_fin, {w | s + w ∈ A₀}) ∩ (⋂ q ∈ AP_fin, rightQuotient A q) ∩
    (⋂ p ∈ AP_fin, leftQuotient p A) ∩ (⋂ p ∈ AP_fin, ⋂ q ∈ AP_fin, twoSidedQuotient p A q) ∩
    {w | Hindman.FS ((pnatToStream x).drop st.bound) w}
  have hgood_U : goodSet ∈ U := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem hA₀_mem ?_) ?_) ?_) ?_) (hU_drop st.bound)
    · exact (Filter.biInter_finset_mem FS_fin).mpr fun s hs ↦
        hA₀_shift s (st.fs_sub ((Set.Finite.mem_toFinset _).mp hs))
    · exact (Filter.biInter_finset_mem AP_fin).mpr fun q _ ↦
        (hA.rightQuotient q).mem_of_idempotent hU_idem
    · exact (Filter.biInter_finset_mem AP_fin).mpr fun p _ ↦
        (hA.leftQuotient p).mem_of_idempotent hU_idem
    · exact (Filter.biInter_finset_mem AP_fin).mpr fun p _ ↦
        (Filter.biInter_finset_mem AP_fin).mpr fun q _ ↦
          (hA.twoSidedQuotient p q).mem_of_idempotent hU_idem
  let hex := Ultrafilter.nonempty_of_mem hgood_U
  let w := hex.some; have hw := hex.some_mem
  have hwA₀ : w ∈ A₀ := hw.1.1.1.1.1
  have hwFS : ∀ s ∈ FS_fin, s + w ∈ A₀ := Set.mem_iInter₂.mp hw.1.1.1.1.2
  have hwR : ∀ q ∈ AP_fin, w * q ∈ A := fun q hq ↦
    mem_rightQuotient_iff.mp (Set.mem_iInter₂.mp hw.1.1.1.2 q hq)
  have hwL : ∀ p ∈ AP_fin, p * w ∈ A := fun p hp ↦
    mem_leftQuotient_iff.mp (Set.mem_iInter₂.mp hw.1.1.2 p hp)
  have hwLR : ∀ p ∈ AP_fin, ∀ q ∈ AP_fin, p * w * q ∈ A := fun p hp q hq ↦
    mem_twoSidedQuotient_iff.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hw.1.2 p hp) q hq)
  have hblocks := orderedSum_of_hindman_FS_drop x _ w hw.2 st.bound rfl
  let H_new := hblocks.choose
  have hH_new : H_new.Nonempty := hblocks.choose_spec.choose
  have hge_new : ∀ a ∈ H_new, st.bound.succPNat ≤ a := hblocks.choose_spec.choose_spec.1
  have hw_sum : orderedSum H_new hH_new x = w := hblocks.choose_spec.choose_spec.2
  let H' : ℕ+ → Finset ℕ+ := fun n ↦ if n = st.len.succPNat then H_new else st.H n
  have hH'_ne : ∀ n, (H' n).Nonempty := fun n ↦ by
    dsimp [H']; split_ifs <;> [exact hH_new; exact st.hH_ne n]
  have hH'_agree : ∀ n : ℕ+, (n : ℕ) ≤ st.len → H' n = st.H n := fun n hn ↦ by
    have hne : n ≠ st.len.succPNat := fun h ↦ by
      have := congrArg PNat.val h; change (n : ℕ) = st.len + 1 at this; omega
    simp [H', hne]
  let y' : ℕ+ → S := fun n ↦ orderedSum (H' n) (hH'_ne n) x
  have hy'_agree : ∀ n : ℕ+, (n : ℕ) ≤ st.len → y' n = y n := fun n hn ↦ by
    dsimp [y', y]; congr 1; exact hH'_agree n hn
  have hy'_last : y' st.len.succPNat = w := by
    dsimp [y']; rw [orderedSum_eq_of_eq (by simp [H'] : H' st.len.succPNat = H_new) _ hH_new]
    exact hw_sum
  exact
    { len := st.len + 1
      H := H'
      hH_ne := hH'_ne
      hH_step := fun n hn a ha b hb ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
        · rw [hH'_agree n (le_of_lt hlt)] at ha
          rw [hH'_agree (n + 1) (by change (n : ℕ) + 1 ≤ st.len; omega)] at hb
          exact st.hH_step n hlt a ha b hb
        · rw [hH'_agree n (le_of_eq heq)] at ha
          have hn1 : n + 1 = st.len.succPNat := PNat.eq (by change (n : ℕ) + 1 = st.len + 1; omega)
          have hb' : b ∈ H_new := by simpa [H', hn1] using hb
          have h1 : (a : ℕ) ≤ st.bound := st.hbound n (le_of_eq heq) a ha
          have h2 : st.bound + 1 ≤ (b : ℕ) := hge_new b hb'
          change (a : ℕ) < (b : ℕ); omega
      bound := max st.bound (H_new.max' hH_new : ℕ)
      hbound := fun n hn a ha ↦ by
        rcases Nat.lt_or_eq_of_le hn with hlt | heq
        · rw [hH'_agree n (Nat.lt_succ_iff.mp hlt)] at ha
          exact le_trans (st.hbound n (Nat.lt_succ_iff.mp hlt) a ha) (le_max_left _ _)
        · have hns : n = st.len.succPNat := PNat.eq heq
          have ha' : a ∈ H_new := by simpa [H', hns] using ha
          exact le_trans (Finset.le_max' H_new a ha') (le_max_right _ _)
      fs_sub := fun z hz ↦ by
        rcases fsFinSet_succ_decomp y' st.len hz with h1 | rfl | ⟨s, hs, rfl⟩
        · rw [fsFinSet_congr hy'_agree] at h1; exact st.fs_sub h1
        · rw [hy'_last]; exact hwA₀
        · rw [fsFinSet_congr hy'_agree] at hs; rw [hy'_last]
          exact hwFS s ((Set.Finite.mem_toFinset _).mpr hs)
      ap_sub := fun z hz ↦ by
        rcases apFinSet_succ_decomp y' st.len hz with
            h1 | rfl | ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
        · rw [apFinSet_congr hy'_agree] at h1; exact st.ap_sub h1
        · rw [hy'_last]; exact hA₀_sub hwA₀
        · rw [apFinSet_congr hy'_agree] at hq; rw [hy'_last]
          exact hwR q ((Set.Finite.mem_toFinset _).mpr hq)
        · rw [apFinSet_congr hy'_agree] at hp; rw [hy'_last]
          exact hwL p ((Set.Finite.mem_toFinset _).mpr hp)
        · rw [apFinSet_congr hy'_agree] at hp hq; rw [hy'_last]
          exact hwLR p ((Set.Finite.mem_toFinset _).mpr hp) q ((Set.Finite.mem_toFinset _).mpr hq) }

/-- **Hindman–Strauss Weak-Ring Theorem**: in any two-sided weak ring
`(S, +, *)` (an additive semigroup and multiplicative semigroup satisfying both left and right
distributivity), every additive IP*-set `A` contains `fsSet y ∪ apSet y` for a sum subsystem `y`
of any prescribed sequence `x : ℕ+ → S`. -/
theorem weakRing_ipStarSet_fs_ap {S : Type*} [AddSemigroup S] [Semigroup S]
    [LeftDistribClass S] [RightDistribClass S] {A : Set S} (hA : IsAddIPStarSet A)
    (x : ℕ+ → S) :
    ∃ y : ℕ+ → S, IsSumSubsystem y x ∧ fsSet y ∪ apSet y ⊆ A := by
  classical
  obtain ⟨U, hU_idem, hU_drop⟩ := exists_idempotent_ultrafilter_forall_drop_FS (pnatToStream x)
  let A₀ : Set S := A ∩ {z | {w | z + w ∈ A} ∈ U}
  have hAU : A ∈ U := hA.mem_of_idempotent hU_idem
  have hA₀_mem : A₀ ∈ U := Filter.inter_mem hAU <| by
    have h' : A ∈ U + U := by rw [hU_idem]; exact hAU
    exact (Ultrafilter.eventually_add U U (· ∈ A)).mp h'
  have hA₀_shift : ∀ z ∈ A₀, {w | z + w ∈ A₀} ∈ U := fun z hz ↦ Filter.inter_mem hz.2 <| by
    have h' : {w | z + w ∈ A} ∈ U + U := by rw [hU_idem]; exact hz.2
    have h'' := (Ultrafilter.eventually_add U U (fun w ↦ z + w ∈ A)).mp h'
    simp only [← add_assoc] at h''
    exact h''
  let st0 : SubsumState x A A₀ :=
    ⟨0, fun _ ↦ {1}, fun _ ↦ Finset.singleton_nonempty 1, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      0, fun n hn ↦ absurd hn (Nat.not_le_of_gt n.pos),
      fun z ⟨F, ⟨n, hn⟩, hle, _⟩ ↦ absurd (hle n hn) (Nat.not_le_of_gt n.pos),
      fun z hz ↦ by simp at hz⟩
  let step := subsumStateNext hA hU_idem hU_drop Set.inter_subset_left hA₀_mem hA₀_shift
  let seq : ℕ → SubsumState x A A₀ := Nat.rec st0 (fun _ st ↦ step st)
  have hlen : ∀ m : ℕ, (seq m).len = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (· + 1) ih
  have hagree : ∀ m k : ℕ, m ≤ k → ∀ n : ℕ+, (n : ℕ) ≤ m → (seq k).H n = (seq m).H n := by
    intro m k hmk
    suffices ∀ d : ℕ, ∀ n : ℕ+, (n : ℕ) ≤ m → (seq (m + d)).H n = (seq m).H n by
      rw [← Nat.add_sub_cancel' hmk]; exact this (k - m)
    intro d; induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro n hn
      have hne : n ≠ (seq (m + d)).len.succPNat := fun h ↦ by
        have hv := congrArg PNat.val h; rw [hlen (m + d)] at hv
        change (n : ℕ) = m + d + 1 at hv; omega
      have hst : (seq (m + d + 1)).H n = (seq (m + d)).H n := by
        change (if n = (seq (m + d)).len.succPNat then _ else (seq (m + d)).H n) =
          (seq (m + d)).H n
        split_ifs with h
        · exact absurd h hne
        · rfl
      exact hst.trans (ih n hn)
  let H : ℕ+ → Finset ℕ+ := fun n ↦ (seq (n : ℕ)).H n
  have hH_ne : ∀ n : ℕ+, (H n).Nonempty := fun n ↦ (seq (n : ℕ)).hH_ne n
  have hcoh : ∀ (k : ℕ) (n : ℕ+), (n : ℕ) ≤ k → (seq k).H n = H n :=
    fun k n hn ↦ hagree (n : ℕ) k hn n le_rfl
  have hH_step : ∀ n : ℕ+, ∀ a ∈ H n, ∀ b ∈ H (n + 1), a < b := fun n a ha b hb ↦ by
    have ha' : a ∈ (seq ((n : ℕ) + 1)).H n := by rwa [hcoh ((n : ℕ) + 1) n (Nat.le_succ _)]
    have hlt : (n : ℕ) < (seq ((n : ℕ) + 1)).len := by
      have h1 := hlen ((n : ℕ) + 1); change (n : ℕ) < (seq ((n : ℕ) + 1)).len; omega
    exact (seq ((n : ℕ) + 1)).hH_step n hlt a ha' b hb
  let y : ℕ+ → S := fun n ↦ orderedSum (H n) (hH_ne n) x
  refine ⟨y, ⟨H, hH_ne, hH_step, fun _ ↦ rfl⟩, Set.union_subset ?_ ?_⟩
  · rintro z ⟨F, hF, rfl⟩
    let M : ℕ := (F.max' hF : ℕ)
    have hz : orderedSum F hF y ∈ fsFinSet y M := ⟨F, hF, fun n hn ↦ Finset.le_max' F n hn, rfl⟩
    have heq := fsFinSet_congr (x := y)
      (y := fun n ↦ orderedSum ((seq M).H n) ((seq M).hH_ne n) x)
      (fun n hn ↦ by dsimp [y]; congr 1; exact (hcoh M n hn).symm)
    have hsub := (seq M).fs_sub
    rw [hlen M] at hsub
    exact (hsub (heq ▸ hz)).1
  · rintro z ⟨r, hr, τ, hτ_inj, rfl⟩
    let M : ℕ := Finset.univ.sup fun t : Fin r ↦ (τ t : ℕ)
    have hτ_le : ∀ t : Fin r, (τ t : ℕ) ≤ M :=
      fun t ↦ Finset.le_sup (f := fun t : Fin r ↦ (τ t : ℕ)) (Finset.mem_univ t)
    have hz : orderedProd (Finset.univ : Finset (Fin r))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) (fun t ↦ y (τ t)) ∈
        apFinSet y M :=
      ⟨r, hr, card_fin_le_of_inj_le hτ_inj hτ_le, τ, hτ_inj, hτ_le, rfl⟩
    have heq := apFinSet_congr (x := y)
      (y := fun n ↦ orderedSum ((seq M).H n) ((seq M).hH_ne n) x)
      (fun n hn ↦ by dsimp [y]; congr 1; exact (hcoh M n hn).symm)
    have hsub := (seq M).ap_sub
    rw [hlen M] at hsub
    exact hsub (heq ▸ hz)

end WeakRingProof

/-- **Bergelson–Hindman Sum-Product Theorem on `ℕ+`**: every additive IP*-set `A ⊆ ℕ+` contains
`fsSet y ∪ fpSet y` for some sum subsystem `y` of any given sequence `x : ℕ+ → ℕ+`. -/
theorem bergelson_hindman_sum_prod {A : Set ℕ+} (hA : IsAddIPStarSet A) (x : ℕ+ → ℕ+) :
    ∃ y : ℕ+ → ℕ+, IsSumSubsystem y x ∧ fsSet y ∪ fpSet y ⊆ A := by
  obtain ⟨y, hy_sub, hy_mem⟩ := weakRing_ipStarSet_fs_ap hA x
  exact ⟨y, hy_sub, Set.union_subset (Set.subset_union_left.trans hy_mem)
    ((fpSet_subset_apSet y).trans (Set.subset_union_right.trans hy_mem))⟩

end AllProductsAndWeakRings

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- The set `{n : ℤ | ¬ Even n}` of odd integers is not an additive IP-set. -/
theorem odd_not_isAddIPSet_int : ¬ IsAddIPSet ({n : ℤ | ¬ Even n}) := by
  rintro ⟨x, hx⟩
  have h1 : ¬ Even (x 1) := hx (apply_mem_fsSet x 1)
  have h2 : ¬ Even (x 2) := hx (apply_mem_fsSet x 2)
  have h12 : ¬ Even (x 1 + x 2) := by
    have hsum : x 1 + x 2 =
        orderedSum (insert (1 : ℕ+) {2}) (Finset.insert_nonempty 1 {2}) x := by
      rw [orderedSum_insert_of_lt (Finset.singleton_nonempty (2 : ℕ+))
        (fun b hb ↦ by rw [Finset.mem_singleton] at hb; subst hb; decide) x,
        orderedSum_singleton]
    exact hx (hsum ▸ orderedSum_mem_fsSet x _)
  rw [Int.even_add] at h12; exact h12 (iff_of_false h1 h2)

/-- The set `{n : ℤ | Even n}` of even integers is an additive IP*-set in `ℤ`. -/
theorem even_isAddIPStarSet_int : IsAddIPStarSet ({n : ℤ | Even n}) := by
  rw [isAddIPStarSet_iff_not_isAddIPSet_compl]; exact odd_not_isAddIPSet_int

/-- The set `{n : ℤ | 0 < n}` of positive integers is an additive IP-set in `ℤ`, but is not an
additive IP*-set in `ℤ`. -/
theorem pos_isAddIPSet_not_isAddIPStarSet_int :
    IsAddIPSet ({n : ℤ | 0 < n}) ∧ ¬ IsAddIPStarSet ({n : ℤ | 0 < n}) := by
  refine ⟨⟨fun n ↦ (n : ℤ), fun z hz ↦ ?_⟩, ?_⟩
  · obtain ⟨F, hF, rfl⟩ := mem_fsSet_iff.mp hz
    rw [orderedSum_eq_finset_sum]
    exact Finset.sum_pos (fun n _ ↦ Int.natCast_pos.mpr n.pos) hF
  · intro hstar
    have hneg : IsAddIPSet ({n : ℤ | n < 0}) := by
      refine ⟨fun n ↦ -(n : ℤ), fun z hz ↦ ?_⟩
      obtain ⟨F, hF, rfl⟩ := mem_fsSet_iff.mp hz
      rw [orderedSum_eq_finset_sum]
      change ∑ n ∈ F, -(n : ℤ) < 0
      rw [Finset.sum_neg_distrib]
      exact neg_lt_zero.mpr (Finset.sum_pos (fun n _ ↦ Int.natCast_pos.mpr n.pos) hF)
    obtain ⟨z, hz_pos, hz_neg⟩ := hstar {n : ℤ | n < 0} hneg
    change 0 < z at hz_pos; change z < 0 at hz_neg; omega

/-- The set `{n : ℕ+ | Even (n : ℕ)}` of even positive integers is an additive IP*-set in `ℕ+`,
witnessing non-vacuity of `Combinatorics.bergelson_hindman_sum_prod` on a proper subset. -/
theorem even_isAddIPStarSet_pnat : IsAddIPStarSet ({n : ℕ+ | Even (n : ℕ)}) := by
  rw [isAddIPStarSet_iff_forall_fsSet]; intro x
  by_cases h1 : Even ((x 1 : ℕ))
  · exact ⟨x 1, h1, apply_mem_fsSet x 1⟩
  · by_cases h2 : Even ((x 2 : ℕ))
    · exact ⟨x 2, h2, apply_mem_fsSet x 2⟩
    · refine ⟨x 1 + x 2, ?_, ?_⟩
      · change Even ((x 1 : ℕ) + (x 2 : ℕ)); rw [Nat.even_add]; exact iff_of_false h1 h2
      · have hsum : x 1 + x 2 =
            orderedSum (insert (1 : ℕ+) {2}) (Finset.insert_nonempty 1 {2}) x := by
          rw [orderedSum_insert_of_lt (Finset.singleton_nonempty (2 : ℕ+))
            (fun b hb ↦ by rw [Finset.mem_singleton] at hb; subst hb; decide) x,
            orderedSum_singleton]
        exact hsum ▸ orderedSum_mem_fsSet x _

end Witnesses

end Papers.arxiv_2110_08052

end
