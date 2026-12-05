module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Papers.arxiv_2101_09125.DerangementBijections
public import Papers.arxiv_2101_09125.Preliminaries

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extraction Points, Exceptional Derangements, and the BBN Involution

This module formalizes the Benjamin--Bennett--Newberger extraction-point framework, exceptional
derangements $X_n$, and sign-reversing involution $f_n$ on $D_n \setminus X_n$ from Section 3
(Definition 3.5 and Remark 3.9) of Frether Getachew Kebede and Fanja Rakotondrajao, *Parity
alternating permutations starting with an odd integer* (`arXiv:2101.09125v1`), under standard Lean
axioms.

## Main declarations

- **Exceptional derangements $X_n$**: `exceptionalDerangement`, `exceptionalDerangement_def`,
  `exceptionalDerangement_mem_derangementFinset`, `sign_exceptionalDerangement`,
  `exceptionalDerangement_injective`, `exceptionalDerangementFinset`, and
  `card_exceptionalDerangementFinset`.
- **Extraction points and cycle-tail equivalence (Definition 3.5)**: `bbnPredFinset`,
  `mem_bbnPredFinset_iff`, `bbnPredFinset_nonempty`, `IsExtractionCand`, `isExtractionCand_def`,
  `instDecidablePredIsExtractionCand`, `HasExtractionPoint`, `hasExtractionPoint_def`,
  `not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset`, `bbnDescTail`,
  `isChain_bbnDescTail_iff`, `isExtractionCand_iff_not_isChain_bbnDescTail`,
  `sameCycle_zero_of_lt_of_forall_lt_not_isExtractionCand`, `extractionPoint`,
  `extractionPoint_isExtractionCand`, `extractionPoint_le`,
  `extractionPoint_not_isChain_bbnDescTail`, and `extractionPoint_sameCycle_zero_of_lt`.
- **BBN sign-reversing involution $f_n$ and signed derangement difference (Remark 3.9)**:
  `bbnInvolutionEquiv`, `bbnInvolutionEquiv_apply_apply`, `sign_bbnInvolutionEquiv`,
  `bbnEvenOddEquiv`, `filter_sign_card_sub_eq_of_sdiff_equiv`, and
  `evenDerangementCount_sub_oddDerangementCount_via_bbn`.

## Source correspondence

- `main.tex`, Section 3 (lines 457--459, 477--488):
  - Lines 457--459 (Definition 3.5): `bbnPredFinset`, `IsExtractionCand`, `HasExtractionPoint`,
    `exceptionalDerangement`, `exceptionalDerangementFinset`,
    `not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset`, `bbnDescTail`,
    `isChain_bbnDescTail_iff`, `isExtractionCand_iff_not_isChain_bbnDescTail`,
    `sameCycle_zero_of_lt_of_forall_lt_not_isExtractionCand`, `extractionPoint`,
    `extractionPoint_not_isChain_bbnDescTail`, `extractionPoint_sameCycle_zero_of_lt`.
  - Lines 477--479 (Remark 3.8, derangement sign part): `sign_exceptionalDerangement`.
  - Lines 480--488 (Remark 3.9): `bbnInvolutionEquiv`, `bbnInvolutionEquiv_apply_apply`,
    `sign_bbnInvolutionEquiv`, `bbnEvenOddEquiv`,
    `evenDerangementCount_sub_oddDerangementCount_via_bbn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09125

/-! ### 1. Exceptional derangements $X_n$ -/

/-- The Benjamin--Bennett--Newberger exceptional derangement $\delta_{n, i}$ in $S_n$
(for $n \ge 2$ and $i \in \{1, \dots, n - 1\}$ representing $1$-based $i + 1 \in \{2, \dots, n\}$):
in cycle notation, $(1\ (i + 1)\ n\ (n - 1)\ \dots\ (i + 2)\ (i)\ \dots\ 2)$. -/
def exceptionalDerangement (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  let a : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  List.formPerm
    ([⟨0, by have := i.isLt; omega⟩, a] ++
      ((List.finRange n).filter (fun x : Fin n ↦ x.val ≠ 0 ∧ x ≠ a)).reverse)

/-- Explicit cycle-list formula for `exceptionalDerangement`. -/
theorem exceptionalDerangement_def (n : ℕ) (i : Fin (n - 1)) :
    exceptionalDerangement n i =
      let a : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
      List.formPerm
        ([⟨0, by have := i.isLt; omega⟩, a] ++
          ((List.finRange n).filter (fun x : Fin n ↦ x.val ≠ 0 ∧ x ≠ a)).reverse) := by
  rfl

private lemma nodup_exceptionalCycle (n : ℕ) (i : Fin (n - 1)) :
    let a : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
    ([⟨0, by have := i.isLt; omega⟩, a] ++
      ((List.finRange n).filter (fun x : Fin n ↦ x.val ≠ 0 ∧ x ≠ a)).reverse).Nodup := by
  intro a
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.mem_singleton]
    refine ⟨?_, List.nodup_singleton a⟩
    intro h0
    have := congrArg Fin.val h0
    simp [a] at this
  · exact List.nodup_reverse.mpr ((List.nodup_finRange n).filter _)
  · intro x hx y hy heq
    subst heq
    simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
      true_and] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hy.1 rfl
    · exact hy.2 rfl

private lemma mem_exceptionalCycle (n : ℕ) (i : Fin (n - 1)) (x : Fin n) :
    let a : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
    x ∈ [⟨0, by have := i.isLt; omega⟩, a] ++
      ((List.finRange n).filter (fun y : Fin n ↦ y.val ≠ 0 ∧ y ≠ a)).reverse := by
  intro a
  rw [List.mem_append, List.mem_reverse, List.mem_filter]
  by_cases h0 : x = ⟨0, by have := i.isLt; omega⟩
  · exact Or.inl (by simp [h0])
  · by_cases ha : x = a
    · exact Or.inl (by simp [ha])
    · refine Or.inr ⟨List.mem_finRange x, decide_eq_true ⟨?_, ha⟩⟩
      intro hx0
      exact h0 (Fin.ext hx0)

/-- Every `exceptionalDerangement n i` is a single $n$-cycle and hence a derangement. -/
theorem exceptionalDerangement_mem_derangementFinset (n : ℕ) (i : Fin (n - 1)) :
    exceptionalDerangement n i ∈ derangementFinset n := by
  rw [mem_derangementFinset_iff, Equiv.Perm.mem_derangements]
  intro x
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  have hnd := nodup_exceptionalCycle n i
  have hmem := mem_exceptionalCycle n i x
  let a : Fin n := ⟨i.val + 1, by omega⟩
  let cyc : List (Fin n) := [⟨0, by omega⟩, a] ++
    ((List.finRange n).filter (fun y : Fin n ↦ y.val ≠ 0 ∧ y ≠ a)).reverse
  have hlen : 2 ≤ cyc.length := by simp [cyc]
  have hne : ∀ y : Fin n, cyc ≠ [y] := fun y h ↦ by
    have := congrArg List.length h
    simp only [List.length_singleton] at this
    omega
  have hsupp := List.support_formPerm_of_nodup cyc hnd hne
  have hxsupp : x ∈ (exceptionalDerangement n i).support := by
    change x ∈ (List.formPerm cyc).support
    rw [hsupp, List.mem_toFinset]
    exact hmem
  exact Equiv.Perm.mem_support.mp hxsupp

/-- Sign of `exceptionalDerangement n i` is $(-1)^{n - 1}$. -/
theorem sign_exceptionalDerangement (n : ℕ) (i : Fin (n - 1)) :
    Equiv.Perm.sign (exceptionalDerangement n i) = (-1 : ℤˣ) ^ (n - 1) := by
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  have hnd := nodup_exceptionalCycle n i
  let a : Fin n := ⟨i.val + 1, by omega⟩
  let cyc : List (Fin n) := [⟨0, by omega⟩, a] ++
    ((List.finRange n).filter (fun y : Fin n ↦ y.val ≠ 0 ∧ y ≠ a)).reverse
  have hlen2 : 2 ≤ cyc.length := by simp [cyc]
  have hlen : cyc.length = n := by
    have hs : cyc.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      List.mem_toFinset.mpr (mem_exceptionalCycle n i x)
    rw [← List.toFinset_card_of_nodup hnd, hs, Finset.card_univ, Fintype.card_fin]
  have hcyc : (exceptionalDerangement n i).IsCycle := List.isCycle_formPerm hnd hlen2
  have hne : ∀ y : Fin n, cyc ≠ [y] := fun y h ↦ by
    have := congrArg List.length h
    simp only [List.length_singleton] at this
    omega
  have hsupp : (exceptionalDerangement n i).support.card = n := by
    change (List.formPerm cyc).support.card = n
    rw [List.support_formPerm_of_nodup cyc hnd hne, List.toFinset_card_of_nodup hnd, hlen]
  rw [hcyc.sign, hsupp]
  have hexp : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hexp, pow_succ', neg_mul, one_mul]
  rw [neg_neg]

private lemma exceptionalDerangement_apply_zero (n : ℕ) (i : Fin (n - 1)) :
    exceptionalDerangement n i ⟨0, by have := i.isLt; omega⟩ =
      ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have hnd := nodup_exceptionalCycle n i
  rw [exceptionalDerangement_def]
  exact List.formPerm_apply_lt_getElem _ hnd 0 (by simp)

/-- Distinct indices in `Fin (n - 1)` yield distinct exceptional derangements. -/
theorem exceptionalDerangement_injective (n : ℕ) :
    Function.Injective (exceptionalDerangement n) := by
  intro i j hij
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  have h0 : exceptionalDerangement n i ⟨0, by omega⟩ =
      exceptionalDerangement n j ⟨0, by omega⟩ := congrArg (· ⟨0, by omega⟩) hij
  rw [exceptionalDerangement_apply_zero, exceptionalDerangement_apply_zero] at h0
  ext
  exact Nat.succ.inj (congrArg Fin.val h0)

/-- Set $X_n$ of exceptional derangements over $[n]$ (for $n \ge 2$, $|X_n| = n - 1$; empty for
$n \le 1$). -/
def exceptionalDerangementFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image (exceptionalDerangement n)

theorem exceptionalDerangementFinset_def (n : ℕ) :
    exceptionalDerangementFinset n = Finset.univ.image (exceptionalDerangement n) := by
  rfl

@[simp, grind =] theorem mem_exceptionalDerangementFinset_iff {n : ℕ}
    {δ : Equiv.Perm (Fin n)} :
    δ ∈ exceptionalDerangementFinset n ↔ ∃ i : Fin (n - 1), exceptionalDerangement n i = δ := by
  simp [exceptionalDerangementFinset]

/-- Cardinality $|X_n| = n - 1$ of the exceptional derangement set. -/
theorem card_exceptionalDerangementFinset (n : ℕ) :
    (exceptionalDerangementFinset n).card = n - 1 := by
  rw [exceptionalDerangementFinset,
    Finset.card_image_of_injective _ (exceptionalDerangement_injective n),
    Finset.card_univ, Fintype.card_fin]

/-! ### 2. Extraction points and cycle-tail equivalence -/

/-- Predecessor finset $\{x \in \mathrm{Fin}\ n \mid x < e \text{ and } x \ne \delta(0)\}$ for an
element $e \in \mathrm{Fin}\ n$ ($n \ge 2$). -/
def bbnPredFinset {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n)) (e : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x < e ∧ x ≠ δ ⟨0, by omega⟩

@[simp, grind =] theorem mem_bbnPredFinset_iff {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (e x : Fin n) :
    x ∈ bbnPredFinset hn δ e ↔ x < e ∧ x ≠ δ ⟨0, by omega⟩ := by
  simp [bbnPredFinset]

/-- For any derangement $\delta \in D_n$ ($n \ge 2$) and $e \ge 1$, $0 \in \mathrm{Fin}\ n$ lies in
`bbnPredFinset hn δ e`. -/
theorem bbnPredFinset_nonempty {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) {e : Fin n} (he : 1 ≤ e.val) :
    (bbnPredFinset hn δ e).Nonempty :=
  ⟨⟨0, by omega⟩, (mem_bbnPredFinset_iff hn δ e _).mpr ⟨he, (hδ ⟨0, by omega⟩).symm⟩⟩

/-- An element $e \in \mathrm{Fin}\ n$ is an extraction-point candidate of a derangement $\delta$
($n \ge 2$) if $1 \le e$, $e \ne \delta(0)$, and
$\delta(e) \ne \max \{x < e \mid x \ne \delta(0)\}$. -/
def IsExtractionCand {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (e : Fin n) : Prop :=
  ∃ he : 1 ≤ e.val, e ≠ δ ⟨0, by omega⟩ ∧
    δ e ≠ (bbnPredFinset hn δ e).max' (bbnPredFinset_nonempty hn hδ he)

theorem isExtractionCand_def {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (e : Fin n) :
    IsExtractionCand hn δ hδ e =
      (∃ he : 1 ≤ e.val, e ≠ δ ⟨0, by omega⟩ ∧
        δ e ≠ (bbnPredFinset hn δ e).max' (bbnPredFinset_nonempty hn hδ he)) := by
  rfl

/-- Decidability of `IsExtractionCand` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsExtractionCand {n : ℕ} (hn : 2 ≤ n)
    (δ : Equiv.Perm (Fin n)) (hδ : δ ∈ derangements (Fin n)) :
    DecidablePred (IsExtractionCand hn δ hδ) := fun e ↦
  if he : 1 ≤ e.val then
    decidable_of_iff
      (e ≠ δ ⟨0, by omega⟩ ∧ δ e ≠ (bbnPredFinset hn δ e).max' (bbnPredFinset_nonempty hn hδ he))
      ⟨fun h ↦ ⟨he, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨he', _⟩ ↦ he he'

attribute [instance] instDecidablePredIsExtractionCand

/-- A derangement $\delta \in D_n$ ($n \ge 2$) has an extraction point if at least one element of
`Fin n` satisfies `IsExtractionCand`. -/
def HasExtractionPoint {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) : Prop :=
  ∃ e : Fin n, IsExtractionCand hn δ hδ e

theorem hasExtractionPoint_def {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) :
    HasExtractionPoint hn δ hδ = ∃ e : Fin n, IsExtractionCand hn δ hδ e := by
  rfl

private lemma max'_congr {α : Type*} [LinearOrder α] {s t : Finset α} {hs : s.Nonempty}
    {ht : t.Nonempty} (h : s = t) : s.max' hs = t.max' ht := by
  subst h; rfl

private lemma apply_eq_max'_of_not_isExtractionCand {n : ℕ} (hn : 2 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) {x : Fin n}
    (hx1 : 1 ≤ x.val) (hxa : x ≠ δ ⟨0, by omega⟩) (hnc : ¬ IsExtractionCand hn δ hδ x) :
    δ x = (bbnPredFinset hn δ x).max' (bbnPredFinset_nonempty hn hδ hx1) := by
  by_contra hne
  exact hnc ⟨hx1, hxa, hne⟩

private lemma exceptionalDerangement_apply_of_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    {x : Fin n} (hx1 : 1 ≤ x.val) (hxa : x ≠ ⟨i.val + 1, by have := i.isLt; omega⟩) :
    exceptionalDerangement n i x =
      (bbnPredFinset hn (exceptionalDerangement n i) x).max'
        (bbnPredFinset_nonempty hn
          (mem_derangementFinset_iff.mp
            (exceptionalDerangement_mem_derangementFinset n i)) hx1) := by
  let a : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  set ε := exceptionalDerangement n i
  have hε0 : ε z0 = a := exceptionalDerangement_apply_zero n i
  let M : List (Fin n) := (List.finRange n).filter (fun y : Fin n ↦ y.val ≠ 0 ∧ y ≠ a)
  let L : List (Fin n) := M.reverse
  let cyc : List (Fin n) := z0 :: a :: L
  have hmemL : ∀ y : Fin n, y ∈ L ↔ 1 ≤ y.val ∧ y ≠ a := fun y ↦ by
    simp only [L, M, List.mem_reverse, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
      true_and]
    exact ⟨fun ⟨h0, hne⟩ ↦ ⟨by omega, hne⟩, fun ⟨h1, hne⟩ ↦ ⟨by omega, hne⟩⟩
  have hfr : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun j k hj hk hjk ↦ by simp [hjk]
  have hL_pair : L.Pairwise (fun u v ↦ v < u) := List.pairwise_reverse.mpr (hfr.filter _)
  have hL_gt : ∀ j k (hj : j < L.length) (hk : k < L.length), j < k → L[k] < L[j] :=
    fun j k hj hk hjk ↦ List.pairwise_iff_getElem.mp hL_pair j k hj hk hjk
  obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hmemL x).mpr ⟨hx1, hxa⟩)
  have hnd : cyc.Nodup := nodup_exceptionalCycle n i
  have hcyc_get : cyc[k + 2]'(by simp [cyc]; omega) = x := hLk
  have happ : ε x = cyc[(k + 2 + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc])) := by
    conv_lhs => rw [← hcyc_get]
    exact List.formPerm_apply_getElem cyc hnd (k + 2) (by simp [cyc]; omega)
  rw [happ]
  by_cases hk1 : k + 1 < L.length
  · have hmod : (k + 2 + 1) % cyc.length = k + 3 :=
      Nat.mod_eq_of_lt (by simp [cyc]; omega)
    have hget : cyc[(k + 2 + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc])) = L[k + 1] := by
      have hidx : ∀ (m : ℕ) (hm : m < cyc.length), m = k + 3 → cyc[m]'hm = L[k + 1] := by
        rintro _ _ rfl; rfl
      exact hidx _ _ hmod
    rw [hget]
    apply le_antisymm
    · refine Finset.le_max' _ _ ((mem_bbnPredFinset_iff hn ε x _).mpr ⟨?_, ?_⟩)
      · rw [← hLk]; exact hL_gt k (k + 1) hk hk1 (by omega)
      · rw [hε0]; exact ((hmemL _).mp (List.getElem_mem hk1)).2
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨hyx, hya⟩ := (mem_bbnPredFinset_iff hn ε x y).mp hy
      rw [hε0] at hya
      by_cases hy0 : y.val = 0
      · exact Fin.le_def.mpr (by omega)
      · obtain ⟨m, hm, hLm⟩ := List.getElem_of_mem ((hmemL y).mpr ⟨by omega, hya⟩)
        have hkm : k + 1 ≤ m := by
          by_contra hnot
          rw [← hLm, ← hLk] at hyx
          rcases (by omega : m = k ∨ m < k) with rfl | hlt
          · exact lt_irrefl _ hyx
          · exact lt_asymm hyx (hL_gt m k hm hk hlt)
        rcases (by omega : m = k + 1 ∨ k + 1 < m) with rfl | hlt
        · exact le_of_eq hLm.symm
        · rw [← hLm]; exact (hL_gt (k + 1) m hk1 hm hlt).le
  · have hk_eq : k + 1 = L.length := by omega
    have hmod : (k + 2 + 1) % cyc.length = 0 := by
      have hlen_eq : k + 2 + 1 = cyc.length := by simp [cyc]; omega
      rw [hlen_eq, Nat.mod_self]
    have hget : cyc[(k + 2 + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc])) = z0 := by
      have hidx : ∀ (m : ℕ) (hm : m < cyc.length), m = 0 → cyc[m]'hm = z0 := by
        rintro _ _ rfl; rfl
      exact hidx _ _ hmod
    rw [hget]
    apply le_antisymm
    · exact Finset.le_max' _ _
        ((mem_bbnPredFinset_iff hn ε x z0).mpr ⟨hx1, by rw [hε0]; intro h; simp [z0, a] at h⟩)
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨hyx, hya⟩ := (mem_bbnPredFinset_iff hn ε x y).mp hy
      rw [hε0] at hya
      by_contra hnot
      have hy1 : 1 ≤ y.val := by
        have : ¬ y.val ≤ 0 := fun hle ↦ hnot (Fin.le_def.mpr hle)
        omega
      obtain ⟨m, hm, hLm⟩ := List.getElem_of_mem ((hmemL y).mpr ⟨hy1, hya⟩)
      rw [← hLm, ← hLk] at hyx
      rcases (by omega : m = k ∨ m < k) with rfl | hlt
      · exact lt_irrefl _ hyx
      · exact lt_asymm hyx (hL_gt m k hm hk hlt)

private lemma perm_eq_of_forall_ne_eq {α : Type*} {σ τ : Equiv.Perm α} (a : α)
    (h : ∀ x : α, x ≠ a → σ x = τ x) : σ = τ := by
  classical
  apply Equiv.ext; intro x
  by_cases hxa : x = a
  · subst hxa
    by_contra hne
    have hmem : σ.symm (τ x) ≠ x := fun heq ↦ by
      have happ := congrArg σ heq
      rw [σ.apply_symm_apply] at happ
      exact hne happ.symm
    have happ := h (σ.symm (τ x)) hmem
    rw [σ.apply_symm_apply] at happ
    exact hmem (τ.injective happ.symm)
  · exact h x hxa

/-- A derangement $\delta \in D_n$ ($n \ge 2$) has no extraction point if and only if it belongs to
the exceptional derangement set $X_n$. -/
theorem not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset {n : ℕ} (hn : 2 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) :
    ¬ HasExtractionPoint hn δ hδ ↔ δ ∈ exceptionalDerangementFinset n := by
  constructor
  · intro hnot
    let z0 : Fin n := ⟨0, by omega⟩
    have hz0 : z0.val = 0 := rfl
    have ha0 : δ z0 ≠ z0 := hδ z0
    have ha1 : 1 ≤ (δ z0).val := by
      by_contra hle; exact ha0 (Fin.ext (by omega))
    let i : Fin (n - 1) := ⟨(δ z0).val - 1, by have := (δ z0).isLt; omega⟩
    have hi_eq : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n) = δ z0 :=
      Fin.ext (by dsimp [i]; omega)
    set ε := exceptionalDerangement n i
    have hε0 : ε z0 = δ z0 := (exceptionalDerangement_apply_zero n i).trans hi_eq
    have hpred : ∀ x : Fin n, bbnPredFinset hn δ x = bbnPredFinset hn ε x := fun x ↦ by
      ext y; simp [bbnPredFinset, z0, hε0]
    have heq : δ = ε := by
      refine perm_eq_of_forall_ne_eq (δ z0) fun x hxa ↦ ?_
      by_cases hx0 : x = z0
      · subst hx0; exact hε0.symm
      · have hx1 : 1 ≤ x.val := by
          by_contra hle; exact hx0 (Fin.ext (by omega))
        have hnc : ¬ IsExtractionCand hn δ hδ x := fun hc ↦ hnot ⟨x, hc⟩
        have hδx := apply_eq_max'_of_not_isExtractionCand hn hδ hx1 hxa hnc
        have hεx := exceptionalDerangement_apply_of_ne hn i hx1 (by rwa [hi_eq])
        rw [hδx, hεx]
        exact max'_congr (hpred x)
    rw [heq, exceptionalDerangementFinset]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rintro hmem ⟨e, he1, hea, hne⟩
    rw [exceptionalDerangementFinset, Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    have h0 := exceptionalDerangement_apply_zero n i
    have he_ne : e ≠ ⟨i.val + 1, by have := i.isLt; omega⟩ := by rwa [← h0]
    exact hne (exceptionalDerangement_apply_of_ne hn i he1 he_ne)

/-- Decreasing list of elements in $\{x \in \mathrm{Fin}\ n \mid x \le e \text{ and }
x \ne \delta(0)\}$, ending at $0 \in \mathrm{Fin}\ n$: in $1$-based standard cycle notation,
`(bbnDescTail hn δ e).IsChain (fun x y ↦ δ x = y)` states that the cycle of $1$ ends with the
entries of $\{2, \dots, e + 1\} \setminus \{\delta(1)\}$ written in decreasing order before
returning to $1$. -/
def bbnDescTail {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n)) (e : Fin n) : List (Fin n) :=
  ((List.finRange n).filter (fun x : Fin n ↦ x ≤ e ∧ x ≠ δ ⟨0, by omega⟩)).reverse

/-- Cycle-tail characterization: `(bbnDescTail hn δ e).IsChain (fun x y ↦ δ x = y)` holds if and
only if no element $x \le e$ is an extraction-point candidate of $\delta$. -/
theorem isChain_bbnDescTail_iff {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (e : Fin n) :
    (bbnDescTail hn δ e).IsChain (fun x y ↦ δ x = y) ↔
      ∀ x : Fin n, x ≤ e → ¬ IsExtractionCand hn δ hδ x := by
  let z0 : Fin n := ⟨0, by omega⟩
  let M : List (Fin n) := (List.finRange n).filter (fun x : Fin n ↦ x ≤ e ∧ x ≠ δ z0)
  change M.reverse.IsChain (fun x y ↦ δ x = y) ↔ _
  rw [List.isChain_reverse, List.isChain_iff_getElem]
  have hmemM : ∀ y : Fin n, y ∈ M ↔ y ≤ e ∧ y ≠ δ z0 := fun y ↦ by
    simp [M]
  have hfr : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun j k hj hk hjk ↦ by simp [hjk]
  have hM_lt : ∀ j k (hj : j < M.length) (hk : k < M.length), j < k → M[j] < M[k] :=
    fun j k hj hk hjk ↦ List.pairwise_iff_getElem.mp (hfr.filter _) j k hj hk hjk
  have hz0_mem : z0 ∈ M := (hmemM z0).mpr ⟨Fin.le_def.mpr (Nat.zero_le _), (hδ z0).symm⟩
  obtain ⟨k0, hk0, hMk0⟩ := List.getElem_of_mem hz0_mem
  have hk0_zero : k0 = 0 := by
    by_contra hne0
    have hlt := hM_lt 0 k0 (by omega) hk0 (by omega)
    rw [hMk0] at hlt
    exact Nat.not_lt_zero _ hlt
  have hM0 : M[0]'(by omega) = z0 := by subst hk0_zero; exact hMk0
  have hmax_step : ∀ (i : ℕ) (hi : i + 1 < M.length),
      ∃ hx1 : 1 ≤ (M[i + 1]'hi).val,
        (bbnPredFinset hn δ (M[i + 1]'hi)).max' (bbnPredFinset_nonempty hn hδ hx1) =
          M[i]'(by omega) := by
    intro i hi
    have h0lt : z0 < M[i + 1]'hi := hM0 ▸ hM_lt 0 (i + 1) (by omega) hi (by omega)
    have hx1 : 1 ≤ (M[i + 1]'hi).val := h0lt
    refine ⟨hx1, le_antisymm ?_ ?_⟩
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      obtain ⟨hylt, hyne⟩ := (mem_bbnPredFinset_iff hn δ _ y).mp hy
      have hxe : M[i + 1]'hi ≤ e := ((hmemM _).mp (List.getElem_mem hi)).1
      obtain ⟨m, hm, hMm⟩ := List.getElem_of_mem ((hmemM y).mpr ⟨hylt.le.trans hxe, hyne⟩)
      have hmi : m ≤ i := by
        by_contra hnot
        rw [← hMm] at hylt
        rcases (by omega : m = i + 1 ∨ i + 1 < m) with rfl | hgt
        · exact lt_irrefl _ hylt
        · exact lt_asymm hylt (hM_lt (i + 1) m hi hm hgt)
      rcases (by omega : m = i ∨ m < i) with rfl | hlt
      · exact le_of_eq hMm.symm
      · rw [← hMm]; exact (hM_lt m i hm (by omega) hlt).le
    · refine Finset.le_max' _ _ ((mem_bbnPredFinset_iff hn δ _ _).mpr ⟨?_, ?_⟩)
      · exact hM_lt i (i + 1) (by omega) hi (by omega)
      · exact ((hmemM _).mp (List.getElem_mem (by omega))).2
  constructor
  · intro hchain x hxe ⟨hx1, hxa, hne⟩
    obtain ⟨k, hk, hMk⟩ := List.getElem_of_mem ((hmemM x).mpr ⟨hxe, hxa⟩)
    have hk_pos : 0 < k := by
      by_contra hk0'
      have hkz : k = 0 := by omega
      subst hkz
      rw [hM0] at hMk
      subst hMk
      simp [z0] at hx1
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hx1', hmax⟩ := hmax_step i hk
    have happ := hchain i hk
    subst hMk
    exact hne (happ.trans hmax.symm)
  · intro hall i hi
    obtain ⟨hx1, hmax⟩ := hmax_step i hi
    obtain ⟨hxe, hxa⟩ := (hmemM (M[i + 1]'hi)).mp (List.getElem_mem hi)
    have hδx := apply_eq_max'_of_not_isExtractionCand hn hδ hx1 hxa (hall _ hxe)
    exact hδx.trans hmax

/-- Under minimality ($\forall x < e, \neg \mathrm{IsExtractionCand}\ x$), $e$ is an
extraction-point candidate if and only if $1 \le e$, $e \ne \delta(0)$, and the cycle of $0$ does
not end with `bbnDescTail hn δ e`. -/
theorem isExtractionCand_iff_not_isChain_bbnDescTail {n : ℕ} (hn : 2 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) {e : Fin n}
    (hmin : ∀ x : Fin n, x < e → ¬ IsExtractionCand hn δ hδ x) :
    IsExtractionCand hn δ hδ e ↔
      1 ≤ e.val ∧ e ≠ δ ⟨0, by omega⟩ ∧
        ¬ (bbnDescTail hn δ e).IsChain (fun x y ↦ δ x = y) := by
  rw [isChain_bbnDescTail_iff hn hδ e]
  refine ⟨fun he ↦ ⟨he.1, he.2.1, fun hall ↦ hall e le_rfl he⟩, fun ⟨he1, hea, hnot⟩ ↦ ?_⟩
  by_contra hne
  apply hnot
  intro x hxe
  rcases lt_or_eq_of_le hxe with hlt | rfl
  · exact hmin x hlt
  · exact hne

/-- If no element below $e$ is an extraction-point candidate of $\delta$, then every element
$x < e$ lies in the same cycle of $\delta$ as $0$ (and every $x \in \mathrm{bbnPredFinset}\ e$ with
$1 \le x$ steps strictly downward inside `bbnPredFinset hn δ e`). -/
theorem sameCycle_zero_of_lt_of_forall_lt_not_isExtractionCand {n : ℕ} (hn : 2 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) {e : Fin n}
    (hmin : ∀ x : Fin n, x < e → ¬ IsExtractionCand hn δ hδ x) :
    (∀ x ∈ bbnPredFinset hn δ e, 1 ≤ x.val → δ x < x ∧ δ x ∈ bbnPredFinset hn δ e) ∧
      ∀ x : Fin n, x < e → δ.SameCycle x ⟨0, by omega⟩ := by
  have hstep : ∀ x ∈ bbnPredFinset hn δ e, 1 ≤ x.val → δ x < x ∧ δ x ∈ bbnPredFinset hn δ e := by
    intro x hx hx1
    obtain ⟨hxe, hxa⟩ := (mem_bbnPredFinset_iff hn δ e x).mp hx
    have hδx := apply_eq_max'_of_not_isExtractionCand hn hδ hx1 hxa (hmin x hxe)
    have hmem : δ x ∈ bbnPredFinset hn δ x := hδx ▸ Finset.max'_mem _ _
    obtain ⟨hlt, hne⟩ := (mem_bbnPredFinset_iff hn δ x (δ x)).mp hmem
    exact ⟨hlt, (mem_bbnPredFinset_iff hn δ e (δ x)).mpr ⟨hlt.trans hxe, hne⟩⟩
  refine ⟨hstep, ?_⟩
  suffices hall : ∀ m : ℕ, ∀ x : Fin n, x.val = m → x < e → δ.SameCycle x ⟨0, by omega⟩ from
    fun x hxe ↦ hall x.val x rfl hxe
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hxm hxe
    by_cases hx0 : x.val = 0
    · have hxeq : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [hxeq]
    · by_cases hxa : x = δ ⟨0, by omega⟩
      · rw [hxa, Equiv.Perm.sameCycle_apply_left]
      · have hxmem : x ∈ bbnPredFinset hn δ e := (mem_bbnPredFinset_iff hn δ e x).mpr ⟨hxe, hxa⟩
        obtain ⟨hlt, hδmem⟩ := hstep x hxmem (by omega)
        have hlt_m : (δ x).val < m := hxm ▸ hlt
        exact Equiv.Perm.sameCycle_apply_left.mp
          (ih (δ x).val hlt_m (δ x) rfl ((mem_bbnPredFinset_iff hn δ e _).mp hδmem).1)

/-- The extraction point of a derangement $\delta \in D_n$ ($n \ge 2$) possessing an extraction
point, defined as the minimum element of `Fin n` satisfying `IsExtractionCand`. -/
def extractionPoint {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) : Fin n :=
  (Finset.univ.filter (IsExtractionCand hn δ hδ)).min'
    (let ⟨e, he⟩ := hh; ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩)

/-- `extractionPoint` satisfies `IsExtractionCand`. -/
theorem extractionPoint_isExtractionCand {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    IsExtractionCand hn δ hδ (extractionPoint hn δ hδ hh) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Minimality of `extractionPoint` among all extraction-point candidates of $\delta$. -/
theorem extractionPoint_le {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) {x : Fin n}
    (hx : IsExtractionCand hn δ hδ x) :
    extractionPoint hn δ hδ hh ≤ x :=
  Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- At $e = \mathrm{extractionPoint}$, the cycle of $0$ fails to end with `bbnDescTail hn δ e`,
whereas for every $x < e$ it ends with `bbnDescTail hn δ x`. -/
theorem extractionPoint_not_isChain_bbnDescTail {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    ¬ (bbnDescTail hn δ (extractionPoint hn δ hδ hh)).IsChain (fun x y ↦ δ x = y) ∧
      ∀ x : Fin n, x < extractionPoint hn δ hδ hh →
        (bbnDescTail hn δ x).IsChain (fun u v ↦ δ u = v) := by
  have hmin : ∀ x : Fin n, x < extractionPoint hn δ hδ hh → ¬ IsExtractionCand hn δ hδ x :=
    fun x hlt hxc ↦ not_le_of_gt hlt (extractionPoint_le hn hδ hh hxc)
  refine ⟨((isExtractionCand_iff_not_isChain_bbnDescTail hn hδ hmin).mp
      (extractionPoint_isExtractionCand hn hδ hh)).2.2, fun x hlt ↦ ?_⟩
  exact (isChain_bbnDescTail_iff hn hδ x).mpr fun y hye ↦ hmin y (lt_of_le_of_lt hye hlt)

/-- Every element strictly smaller than `extractionPoint hn δ hδ hh` already belongs to the cycle
of $0$ in $\delta$; consequently, `extractionPoint` either lies in the first cycle (the cycle of
$0$) or is the minimum element outside the cycle of $0$ (the starter of the second cycle). -/
theorem extractionPoint_sameCycle_zero_of_lt {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) {x : Fin n}
    (hx : x < extractionPoint hn δ hδ hh) :
    δ.SameCycle x ⟨0, by omega⟩ :=
  (sameCycle_zero_of_lt_of_forall_lt_not_isExtractionCand hn hδ
    (fun _ hlt hyc ↦ not_le_of_gt hlt (extractionPoint_le hn hδ hh hyc))).2 x hx

/-! ### 3. The BBN sign-reversing involution $f_n$ and signed derangement difference -/

private lemma extractionPoint_eq_of_minimal {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) {e : Fin n}
    (he : IsExtractionCand hn δ hδ e) (hmin : ∀ x : Fin n, x < e → ¬ IsExtractionCand hn δ hδ x) :
    extractionPoint hn δ hδ hh = e := by
  apply le_antisymm (extractionPoint_le hn hδ hh he)
  by_contra hlt
  exact hmin _ (not_le.mp hlt) (extractionPoint_isExtractionCand hn hδ hh)

private def bbnTarget {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) : Fin n :=
  (bbnPredFinset hn δ (extractionPoint hn δ hδ hh)).max'
    (bbnPredFinset_nonempty hn hδ (extractionPoint_isExtractionCand hn hδ hh).1)

private lemma bbnTarget_def {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    bbnTarget hn δ hδ hh =
      (bbnPredFinset hn δ (extractionPoint hn δ hδ hh)).max'
        (bbnPredFinset_nonempty hn hδ (extractionPoint_isExtractionCand hn hδ hh).1) :=
  rfl

private def bbnRawFun {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) : Equiv.Perm (Fin n) :=
  Equiv.swap (extractionPoint hn δ hδ hh) (bbnTarget hn δ hδ hh) * δ

private lemma bbnRawFun_eq {n : ℕ} (hn : 2 ≤ n) (δ : Equiv.Perm (Fin n))
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    bbnRawFun hn δ hδ hh = Equiv.swap (extractionPoint hn δ hδ hh) (bbnTarget hn δ hδ hh) * δ :=
  rfl

private lemma bbnRawFun_mem_derangements {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    bbnRawFun hn δ hδ hh ∈ derangements (Fin n) := by
  rw [bbnRawFun_eq]
  generalize he_def : extractionPoint hn δ hδ hh = e
  generalize hz_def : bbnTarget hn δ hδ hh = z
  have hec : IsExtractionCand hn δ hδ e := he_def ▸ extractionPoint_isExtractionCand hn hδ hh
  obtain ⟨he1, hea, he_ne⟩ := hec
  have hz_eq : (bbnPredFinset hn δ e).max' (bbnPredFinset_nonempty hn hδ he1) = z := by
    subst he_def hz_def; rfl
  obtain ⟨hze, hza⟩ := (mem_bbnPredFinset_iff hn δ e z).mp (hz_eq ▸ Finset.max'_mem _ _)
  intro x
  rw [Equiv.Perm.mul_apply]
  by_cases hxe : δ x = e
  · rw [hxe, Equiv.swap_apply_left]
    rintro rfl
    by_cases hz0 : z.val = 0
    · have hz_eq0 : z = (⟨0, by omega⟩ : Fin n) := Fin.ext hz0
      exact hea (hz_eq0 ▸ hxe).symm
    · have hz1 : 1 ≤ z.val := by omega
      have hnc : ¬ IsExtractionCand hn δ hδ z := fun hzc ↦
        not_le_of_gt hze (he_def ▸ extractionPoint_le hn hδ hh hzc)
      have hδz := apply_eq_max'_of_not_isExtractionCand hn hδ hz1 hza hnc
      have hlt_z : δ z < z := hδz ▸ ((mem_bbnPredFinset_iff hn δ z _).mp (Finset.max'_mem _ _)).1
      exact lt_irrefl e ((hxe ▸ hlt_z).trans hze)
  · by_cases hxz : δ x = z
    · rw [hxz, Equiv.swap_apply_right]
      rintro rfl; exact he_ne (hz_eq ▸ hxz).symm.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hxe hxz]; exact hδ x

private lemma bbnRawFun_step {n : ℕ} (hn : 2 ≤ n) {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ)
    (δ' : Equiv.Perm (Fin n)) (hmem' : δ' ∈ derangements (Fin n))
    (hδ'_eq : δ' = bbnRawFun hn δ hδ hh) :
    ∃ hh' : HasExtractionPoint hn δ' hmem',
      bbnRawFun hn δ' hmem' hh' = δ ∧ Equiv.Perm.sign δ' = -Equiv.Perm.sign δ := by
  obtain ⟨e, he_def⟩ : ∃ e, extractionPoint hn δ hδ hh = e := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z, bbnTarget hn δ hδ hh = z := ⟨_, rfl⟩
  have hδ'_def : δ' = Equiv.swap e z * δ := by rw [hδ'_eq, bbnRawFun_eq, he_def, hz_def]
  obtain ⟨he1, hea, _⟩ : IsExtractionCand hn δ hδ e :=
    he_def ▸ extractionPoint_isExtractionCand hn hδ hh
  have hz_max : (bbnPredFinset hn δ e).max' (bbnPredFinset_nonempty hn hδ he1) = z := by
    subst he_def hz_def; rfl
  obtain ⟨hze, hza⟩ := (mem_bbnPredFinset_iff hn δ e z).mp (hz_max ▸ Finset.max'_mem _ _)
  have h0_eq : δ' ⟨0, by omega⟩ = δ ⟨0, by omega⟩ := by
    rw [hδ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hea.symm hza.symm]
  have hpred : ∀ x : Fin n, bbnPredFinset hn δ' x = bbnPredFinset hn δ x := fun x ↦ by
    ext y; simp [bbnPredFinset, h0_eq]
  have hec' : IsExtractionCand hn δ' hmem' e := by
    refine ⟨he1, by rwa [h0_eq], ?_⟩
    rw [max'_congr (ht := bbnPredFinset_nonempty hn hδ he1) (hpred e), hz_max, hδ'_def,
      Equiv.Perm.mul_apply]
    intro heq
    exact hδ e ((Equiv.swap e z).injective (heq.trans (Equiv.swap_apply_left e z).symm))
  have hh' : HasExtractionPoint hn δ' hmem' := ⟨e, hec'⟩
  have hmin' : ∀ x : Fin n, x < e → ¬ IsExtractionCand hn δ' hmem' x := by
    intro x hxe ⟨hx1, hxa', hne'⟩
    have hxa : x ≠ δ ⟨0, by omega⟩ := by rwa [h0_eq] at hxa'
    have hnc : ¬ IsExtractionCand hn δ hδ x := fun hxc ↦
      not_le_of_gt hxe (he_def ▸ extractionPoint_le hn hδ hh hxc)
    have hδx := apply_eq_max'_of_not_isExtractionCand hn hδ hx1 hxa hnc
    have hδx_lt_x : δ x < x := hδx ▸ ((mem_bbnPredFinset_iff hn δ x _).mp (Finset.max'_mem _ _)).1
    have hx_le_z : x ≤ z :=
      hz_max ▸ Finset.le_max' _ x ((mem_bbnPredFinset_iff hn δ e x).mpr ⟨hxe, hxa⟩)
    have hδ'x : δ' x = δ x := by
      rw [hδ'_def, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (hδx_lt_x.trans hxe).ne (lt_of_lt_of_le hδx_lt_x hx_le_z).ne]
    exact hne' (by rw [hδ'x, hδx]; exact max'_congr (hpred x).symm)
  have he_eq' : extractionPoint hn δ' hmem' hh' = e :=
    extractionPoint_eq_of_minimal hn hmem' hh' hec' hmin'
  have hz_eq' : bbnTarget hn δ' hmem' hh' = z := by
    rw [bbnTarget_def]
    have hc : bbnPredFinset hn δ' (extractionPoint hn δ' hmem' hh') = bbnPredFinset hn δ e := by
      rw [he_eq', hpred e]
    exact (max'_congr hc).trans hz_max
  refine ⟨hh', ?_, ?_⟩
  · rw [bbnRawFun_eq, he_eq', hz_eq', hδ'_def, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  · rw [hδ'_def, map_mul, Equiv.Perm.sign_swap hze.ne', neg_mul, one_mul]

private lemma bbnRawFun_hasExtractionPoint_and_involutive {n : ℕ} (hn : 2 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) (hh : HasExtractionPoint hn δ hδ) :
    ∃ hh' : HasExtractionPoint hn (bbnRawFun hn δ hδ hh) (bbnRawFun_mem_derangements hn hδ hh),
      bbnRawFun hn (bbnRawFun hn δ hδ hh) (bbnRawFun_mem_derangements hn hδ hh) hh' = δ ∧
        Equiv.Perm.sign (bbnRawFun hn δ hδ hh) = -Equiv.Perm.sign δ :=
  bbnRawFun_step hn hδ hh _ (bbnRawFun_mem_derangements hn hδ hh) rfl

private def bbnSubFun {n : ℕ} (hn : 2 ≤ n)
    (d : ↥(derangementFinset n \ exceptionalDerangementFinset n)) :
    ↥(derangementFinset n \ exceptionalDerangementFinset n) :=
  have hd : d.1 ∈ derangements (Fin n) :=
    mem_derangementFinset_iff.mp (Finset.mem_sdiff.mp d.2).1
  have hh : HasExtractionPoint hn d.1 hd :=
    not_not.mp fun hnot ↦
      (Finset.mem_sdiff.mp d.2).2
        ((not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset hn hd).mp hnot)
  ⟨bbnRawFun hn d.1 hd hh, Finset.mem_sdiff.mpr
    ⟨mem_derangementFinset_iff.mpr (bbnRawFun_mem_derangements hn hd hh), fun hmem ↦
      (not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset hn
        (bbnRawFun_mem_derangements hn hd hh)).mpr hmem
        (bbnRawFun_hasExtractionPoint_and_involutive hn hd hh).1⟩⟩

private lemma bbnSubFun_involutive {n : ℕ} (hn : 2 ≤ n) :
    Function.Involutive (bbnSubFun hn) := fun d ↦ by
  apply Subtype.ext
  have hd := mem_derangementFinset_iff.mp (Finset.mem_sdiff.mp d.2).1
  have hh : HasExtractionPoint hn d.1 hd :=
    not_not.mp fun hnot ↦ (Finset.mem_sdiff.mp d.2).2
      ((not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset hn hd).mp hnot)
  exact (bbnRawFun_hasExtractionPoint_and_involutive hn hd hh).2.1

/-- Benjamin--Bennett--Newberger's sign-reversing involution
$f_n : (D_n \setminus X_n) \simeq (D_n \setminus X_n)$ for $n \ge 2$, sending $\delta$ to
$(e\ z) \cdot \delta$ where $e$ is the extraction point of $\delta$ and
$z = \max \{x < e \mid x \ne \delta(0)\}$. -/
def bbnInvolutionEquiv {n : ℕ} (hn : 2 ≤ n) :
    ↥(derangementFinset n \ exceptionalDerangementFinset n) ≃
      ↥(derangementFinset n \ exceptionalDerangementFinset n) where
  toFun := bbnSubFun hn
  invFun := bbnSubFun hn
  left_inv := bbnSubFun_involutive hn
  right_inv := bbnSubFun_involutive hn

/-- `bbnInvolutionEquiv` is an involution on $D_n \setminus X_n$. -/
@[simp, grind =] theorem bbnInvolutionEquiv_apply_apply {n : ℕ} (hn : 2 ≤ n)
    (d : ↥(derangementFinset n \ exceptionalDerangementFinset n)) :
    bbnInvolutionEquiv hn (bbnInvolutionEquiv hn d) = d :=
  bbnSubFun_involutive hn d

/-- `bbnInvolutionEquiv` reverses the sign of every non-exceptional derangement. -/
@[grind =] theorem sign_bbnInvolutionEquiv {n : ℕ} (hn : 2 ≤ n)
    (d : ↥(derangementFinset n \ exceptionalDerangementFinset n)) :
    Equiv.Perm.sign (bbnInvolutionEquiv hn d).1 = -Equiv.Perm.sign d.1 := by
  have hd := mem_derangementFinset_iff.mp (Finset.mem_sdiff.mp d.2).1
  have hh : HasExtractionPoint hn d.1 hd :=
    not_not.mp fun hnot ↦ (Finset.mem_sdiff.mp d.2).2
      ((not_hasExtractionPoint_iff_mem_exceptionalDerangementFinset hn hd).mp hnot)
  exact (bbnRawFun_hasExtractionPoint_and_involutive hn hd hh).2.2

/-- Bijection between even and odd non-exceptional derangements in $D_n \setminus X_n$ ($n \ge 2$)
induced by `bbnInvolutionEquiv`. -/
def bbnEvenOddEquiv {n : ℕ} (hn : 2 ≤ n) :
    {d : ↥(derangementFinset n \ exceptionalDerangementFinset n) // Equiv.Perm.sign d.1 = 1} ≃
      {d : ↥(derangementFinset n \ exceptionalDerangementFinset n) //
        Equiv.Perm.sign d.1 = -1} where
  toFun d := ⟨bbnInvolutionEquiv hn d.1, by rw [sign_bbnInvolutionEquiv, d.2]⟩
  invFun d := ⟨bbnInvolutionEquiv hn d.1, by rw [sign_bbnInvolutionEquiv, d.2, neg_neg]⟩
  left_inv d := Subtype.ext (bbnInvolutionEquiv_apply_apply hn d.1)
  right_inv d := Subtype.ext (bbnInvolutionEquiv_apply_apply hn d.1)

private lemma card_filter_sign_subtype {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (s : ℤˣ) :
    Fintype.card {δ : S // Equiv.Perm.sign δ.1 = s} =
      (S.filter fun δ ↦ Equiv.Perm.sign δ = s).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨δ, hδ⟩, hs⟩ ↦ ⟨δ, Finset.mem_filter.mpr ⟨hδ, hs⟩⟩
      invFun := fun ⟨δ, h⟩ ↦ ⟨⟨δ, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- General sign-cancellation principle for a finite set of permutations $D$ and subset
$X \subseteq D$: if every element of $X$ has sign $(-1)^k$ and the even and odd elements of
$D \setminus X$ are in bijection, then $|D^e| - |D^o| = (-1)^k |X|$. -/
theorem filter_sign_card_sub_eq_of_sdiff_equiv {n : ℕ}
    (D X : Finset (Equiv.Perm (Fin n))) (hsub : X ⊆ D) (k : ℕ)
    (hsign : ∀ x ∈ X, Equiv.Perm.sign x = (-1 : ℤˣ) ^ k)
    (e : {x : ↥(D \ X) // Equiv.Perm.sign x.1 = 1} ≃
      {x : ↥(D \ X) // Equiv.Perm.sign x.1 = -1}) :
    (((D.filter fun x ↦ Equiv.Perm.sign x = 1).card : ℤ) -
      ((D.filter fun x ↦ Equiv.Perm.sign x = -1).card : ℤ)) =
      (-1 : ℤ) ^ k * (X.card : ℤ) := by
  have hbij := Fintype.card_congr e
  rw [card_filter_sign_subtype, card_filter_sign_subtype] at hbij
  have hdisj : Disjoint (D \ X) X :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 h2
  have hpart : ∀ s : ℤˣ,
      (D.filter fun x ↦ Equiv.Perm.sign x = s).card =
        ((D \ X).filter fun x ↦ Equiv.Perm.sign x = s).card +
          (X.filter fun x ↦ Equiv.Perm.sign x = s).card := by
    intro s
    conv_lhs => rw [← Finset.sdiff_union_of_subset hsub]
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [hpart 1, hpart (-1), hbij]
  push_cast
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow_u : (-1 : ℤˣ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpow_z : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hf1 : (X.filter fun x ↦ Equiv.Perm.sign x = 1) = X :=
      Finset.filter_true_of_mem fun x hx ↦ (hsign x hx).trans hpow_u
    have hf2 : (X.filter fun x ↦ Equiv.Perm.sign x = -1) = ∅ :=
      Finset.filter_false_of_mem fun x hx hneg ↦
        absurd (((hsign x hx).trans hpow_u).symm.trans hneg) (by decide)
    rw [hf1, hf2, hpow_z, Finset.card_empty]
    ring
  · have hpow_u : (-1 : ℤˣ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hpow_z : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hf1 : (X.filter fun x ↦ Equiv.Perm.sign x = 1) = ∅ :=
      Finset.filter_false_of_mem fun x hx hpos ↦
        absurd (((hsign x hx).trans hpow_u).symm.trans hpos) (by decide)
    have hf2 : (X.filter fun x ↦ Equiv.Perm.sign x = -1) = X :=
      Finset.filter_true_of_mem fun x hx ↦ (hsign x hx).trans hpow_u
    rw [hf1, hf2, hpow_z, Finset.card_empty]
    ring

/-- Bijective Benjamin--Bennett--Newberger proof of the signed derangement difference
$d_n^e - d_n^o = (-1)^{n-1}(n - 1)$ for $n \ge 2$, cancelling $D_n \setminus X_n$ via
`bbnEvenOddEquiv` (`bbnInvolutionEquiv`) and counting $X_n$ with sign $(-1)^{n-1}$. -/
theorem evenDerangementCount_sub_oddDerangementCount_via_bbn {n : ℕ} (hn : 2 ≤ n) :
    (evenDerangementCount n : ℤ) - (oddDerangementCount n : ℤ) =
      (-1 : ℤ) ^ (n - 1) * ((n : ℤ) - 1) := by
  have hsub : exceptionalDerangementFinset n ⊆ derangementFinset n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact exceptionalDerangement_mem_derangementFinset n i
  have hsign : ∀ x ∈ exceptionalDerangementFinset n, Equiv.Perm.sign x = (-1 : ℤˣ) ^ (n - 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact sign_exceptionalDerangement n i
  rw [evenDerangementCount_def, evenDerangementFinset_def, oddDerangementCount_def,
    oddDerangementFinset_def,
    filter_sign_card_sub_eq_of_sdiff_equiv (derangementFinset n) (exceptionalDerangementFinset n)
      hsub (n - 1) hsign (bbnEvenOddEquiv hn),
    card_exceptionalDerangementFinset]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]

end Papers.arxiv_2101_09125
