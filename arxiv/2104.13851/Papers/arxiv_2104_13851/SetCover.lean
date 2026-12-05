module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13851.Hoare
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 7: Weighted Set Cover (`H(d*)`-Approximation)

This module formalizes Section 7 (*Set Cover*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:1395-1520`), verifying the greedy `H(d*)`-approximation algorithm
for weighted set cover via a purely invariant-based charging function `c` without element
re-indexing, using Mathlib's `harmonic : ℕ → ℚ`.

## Main definitions

* `Papers.arxiv_2104_13851.SetCover.IsSetCover` : set-cover predicate `sc C U`.
* `Papers.arxiv_2104_13851.SetCover.coverWeight` : total weight `W C = ∑ᶠ i ∈ C, w i`.
* `Papers.arxiv_2104_13851.SetCover.setCost` : amortized cost `cost R i = w i / |S i ∩ R|`.
* `Papers.arxiv_2104_13851.SetCover.maxSetCard` : largest set cardinality `d*`.
* `Papers.arxiv_2104_13851.SetCover.minArg` : linear-scan subset selector minimizing cost over
  sets with nonempty overlap with `R`.
* `Papers.arxiv_2104_13851.SetCover.CExists`, `Invar` : charging-function predicate and loop
  invariant (`main.tex:1467-1475`).
* `Papers.arxiv_2104_13851.SetCover.scProg` : greedy weighted set-cover `WHILE` program.

## Main results

* `Papers.arxiv_2104_13851.SetCover.minArg_mem_Icc`, `minArg_inter_eq_empty`,
  `minArg_cost_le` (`lem:min_arg`, `main.tex:1434-1444`).
* `Papers.arxiv_2104_13851.SetCover.invar_step` : preservation of `Invar` across one greedy
  iteration (`main.tex:1484-1504`).
* `Papers.arxiv_2104_13851.SetCover.approx_of_invar` : `H(d*)`-approximation bound upon
  termination (Lemma at `main.tex:1507-1509`).
* `Papers.arxiv_2104_13851.SetCover.sc_hoare`, `sc_terminates`, `sc_total` : partial
  correctness (framed Hoare triple at `main.tex:1411-1420`), termination, and total correctness.
-/

public section

namespace Papers.arxiv_2104_13851.SetCover

open Papers.arxiv_2104_13851.Hoare

universe u

/-- A set of indices `C ⊆ {1..m}` is a set cover of `U` if the union of `S i` for `i ∈ C`
equals `U` (`sc C U` in `main.tex:1399-1400`). -/
def IsSetCover {α : Type u} (m : ℕ) (S : ℕ → Set α) (C : Set ℕ) (U : Set α) : Prop :=
  C ⊆ Set.Icc 1 m ∧ (⋃ i ∈ C, S i) = U

/-- Total weight of a collection of set indices `C` (`W C` in `main.tex:1402`). -/
noncomputable def coverWeight (w : ℕ → ℝ) (C : Set ℕ) : ℝ :=
  ∑ᶠ i ∈ C, w i

/-- Cost-effectiveness ratio `w i / |S i ∩ R|` of subset `S i` with respect to uncovered
elements `R` (`cost R i` in `main.tex:1406`). -/
noncomputable def setCost {α : Type u} (S : ℕ → Set α) (w : ℕ → ℝ) (R : Set α) (i : ℕ) : ℝ :=
  w i / ((S i ∩ R).ncard : ℝ)

/-- Maximum cardinality `d*` of the subsets `S 1, …, S m` (`main.tex:1409`). -/
noncomputable def maxSetCard {α : Type u} (m : ℕ) (S : ℕ → Set α) : ℕ :=
  sSup ((fun i ↦ (S i).ncard) '' Set.Icc 1 m)

/-- Linear-scan selector choosing an index in `{1..m}` with nonempty intersection with `R`
and minimum `setCost` (`min_arg` in `main.tex:1425-1430`). -/
noncomputable def minArg {α : Type u} (S : ℕ → Set α) (w : ℕ → ℝ) (R : Set α) : ℕ → ℕ
  | 0 => 1
  | x + 1 =>
      let j := minArg S w R x
      @ite _
        (S j ∩ R = ∅ ∨ ((S (x + 1) ∩ R).Nonempty ∧ setCost S w R (x + 1) < setCost S w R j))
        (Classical.propDecidable _) (x + 1) j

/-- Existence of a non-negative element-charging function `c` accounting for `coverWeight w C`
and bounded on every `S k` by the tail harmonic sum (`c_exists C R` in `main.tex:1470-1475`). -/
def CExists {α : Type u} (m : ℕ) (S : ℕ → Set α) (w : ℕ → ℝ) (U : Set α)
    (C : Set ℕ) (R : Set α) : Prop :=
  ∃ c : α → ℝ,
    coverWeight w C = (∑ᶠ s ∈ U \ R, c s) ∧
    (∀ x, 0 ≤ c x) ∧
    ∀ k ∈ Set.Icc 1 m,
      (∑ᶠ s ∈ S k ∩ (U \ R), c s) ≤
        (∑ j ∈ Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ)) * w k

/-- Loop invariant for greedy weighted set cover (`inv C R` in `main.tex:1467-1468`). -/
def Invar {α : Type u} (m : ℕ) (S : ℕ → Set α) (w : ℕ → ℝ) (U : Set α)
    (C : Set ℕ) (R : Set α) : Prop :=
  IsSetCover m S C (U \ R) ∧ R ⊆ U ∧ CExists m S w U C R

/-- First part of `lem:min_arg` (`main.tex:1440`): for `0 < m`, `minArg S w R m ∈ {1..m}`. -/
theorem minArg_mem_Icc {α : Type u} (S : ℕ → Set α) (w : ℕ → ℝ) (R : Set α) :
    ∀ {m : ℕ}, 0 < m → minArg S w R m ∈ Set.Icc 1 m
  | 0, hm => (Nat.lt_irrefl 0 hm).elim
  | 1, _ => by
      rw [minArg]
      split <;> simp [minArg]
  | m + 2, _ => by
      have ih := minArg_mem_Icc S w R (Nat.succ_pos m)
      rw [minArg]
      split
      · exact ⟨Nat.succ_pos _, le_rfl⟩
      · exact ⟨ih.1, ih.2.trans (Nat.le_succ _)⟩

/-- Second part of `lem:min_arg` (`main.tex:1441`): if the chosen subset has empty intersection
with `R`, then every subset `S i` for `i ∈ {1..m}` has empty intersection with `R`. -/
theorem minArg_inter_eq_empty {α : Type u} (S : ℕ → Set α) (w : ℕ → ℝ) (R : Set α) :
    ∀ {m : ℕ}, S (minArg S w R m) ∩ R = ∅ → ∀ i ∈ Set.Icc 1 m, S i ∩ R = ∅
  | 0, _, i, hi => by simp at hi
  | m + 1, hmt, i, hi => by
      rw [minArg] at hmt
      split at hmt
      · rename_i hcond
        rcases eq_or_lt_of_le hi.2 with rfl | hlt
        · exact hmt
        · rcases hcond with hj_empty | ⟨hne, _⟩
          · exact minArg_inter_eq_empty S w R hj_empty i ⟨hi.1, Nat.lt_succ_iff.mp hlt⟩
          · exact (Set.not_nonempty_iff_eq_empty.mpr hmt hne).elim
      · rename_i hnot
        push Not at hnot
        exact (Set.not_nonempty_iff_eq_empty.mpr hmt hnot.1).elim

/-- Third part of `lem:min_arg` (`main.tex:1442`): `minArg` minimizes `setCost` among all
indices `k ∈ {1..m}` whose subset meets `R`. -/
theorem minArg_cost_le {α : Type u} (S : ℕ → Set α) (w : ℕ → ℝ) (R : Set α) :
    ∀ {m k : ℕ}, k ∈ Set.Icc 1 m → (S k ∩ R).Nonempty →
      setCost S w R (minArg S w R m) ≤ setCost S w R k
  | 0, k, hk, _ => by simp at hk
  | m + 1, k, hk, hkne => by
      rw [minArg]
      split
      · rename_i hcond
        rcases hcond with hj_empty | ⟨_, hlt_cost⟩
        · rcases eq_or_lt_of_le hk.2 with rfl | hlt
          · exact le_rfl
          · have he := minArg_inter_eq_empty S w R hj_empty k ⟨hk.1, Nat.lt_succ_iff.mp hlt⟩
            exact (Set.not_nonempty_iff_eq_empty.mpr he hkne).elim
        · rcases eq_or_lt_of_le hk.2 with rfl | hlt
          · exact le_rfl
          · exact (le_of_lt hlt_cost).trans
              (minArg_cost_le S w R ⟨hk.1, Nat.lt_succ_iff.mp hlt⟩ hkne)
      · rename_i hnot
        push Not at hnot
        rcases eq_or_lt_of_le hk.2 with rfl | hlt
        · exact hnot.2 hkne
        · exact minArg_cost_le S w R ⟨hk.1, Nat.lt_succ_iff.mp hlt⟩ hkne

private lemma harmonic_cast_eq_sum_Icc (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [one_div]

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) :
    ((harmonic a : ℚ) : ℝ) ≤ ((harmonic b : ℚ) : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc, harmonic_cast_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun j _ _ ↦ by positivity

private lemma subset_U_of_cover {α : Type u} {m : ℕ} {S : ℕ → Set α} {U : Set α}
    (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i) {k : ℕ} (hk : k ∈ Set.Icc 1 m) :
    S k ⊆ U := by
  intro s hs
  rw [hcover]
  exact Set.mem_biUnion hk hs

/-- Preservation of `Invar` across one iteration of the greedy weighted set-cover loop
(`main.tex:1484-1504`). -/
theorem invar_step {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U R : Set α} {C : Set ℕ}
    (hU_fin : U.Finite) (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i)
    (hw_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ w i)
    (hinv : Invar m S w U C R) (hR_ne : R.Nonempty) :
    let i := minArg S w R m
    Invar m S w U (C ∪ {i}) (R \ S i) := by
  classical
  intro i
  obtain ⟨⟨hCm, hCunion⟩, hRU, c, hWC, hc_nonneg, hc_bound⟩ := hinv
  obtain ⟨r₀, hr₀R⟩ := hR_ne
  have hr₀U : r₀ ∈ U := hRU hr₀R
  rw [hcover] at hr₀U
  obtain ⟨k₀, hk₀m, hr₀Sk₀⟩ := Set.mem_iUnion₂.mp hr₀U
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (hk₀m.1.trans hk₀m.2)
  have hi_mem : i ∈ Set.Icc 1 m := minArg_mem_Icc S w R hm_pos
  have hSi_sub_U : S i ⊆ U := subset_U_of_cover hcover hi_mem
  have hSiR_ne : (S i ∩ R).Nonempty := by
    by_contra h
    have hempty := minArg_inter_eq_empty S w R (Set.not_nonempty_iff_eq_empty.mp h) k₀ hk₀m
    have : r₀ ∈ S k₀ ∩ R := ⟨hr₀Sk₀, hr₀R⟩
    rw [hempty] at this
    exact this
  have hi_not_C : i ∉ C := by
    intro hiC
    obtain ⟨x, hxSi, hxR⟩ := hSiR_ne
    have hxUR : x ∈ U \ R := hCunion ▸ Set.mem_biUnion hiC hxSi
    exact hxUR.2 hxR
  have hC_fin : C.Finite := (Set.finite_Icc 1 m).subset hCm
  have hUR_fin : (U \ R).Finite := hU_fin.sdiff
  have hSiR_fin : (S i ∩ R).Finite := (hU_fin.subset hSi_sub_U).subset Set.inter_subset_left
  have hSiR_card_pos : (0 : ℝ) < ((S i ∩ R).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hSiR_fin).mpr hSiR_ne)
  -- Step 1: Set-cover preservation and `R \ S i ⊆ U`.
  have hdiff_eq : U \ (R \ S i) = (U \ R) ∪ (S i ∩ R) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxU, hnot⟩
      by_cases hxR : x ∈ R
      · right
        exact ⟨Classical.byContradiction fun h ↦ hnot ⟨hxR, h⟩, hxR⟩
      · exact Or.inl ⟨hxU, hxR⟩
    · rintro (⟨hxU, hxR⟩ | ⟨hxSi, hxR⟩)
      · exact ⟨hxU, fun h ↦ hxR h.1⟩
      · exact ⟨hSi_sub_U hxSi, fun h ↦ h.2 hxSi⟩
  have hsc_g : IsSetCover m S (C ∪ {i}) (U \ (R \ S i)) := by
    refine ⟨Set.union_subset hCm (Set.singleton_subset_iff.mpr hi_mem), ?_⟩
    rw [Set.biUnion_union, hCunion, Set.biUnion_singleton, hdiff_eq]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro (⟨hxU, hxR⟩ | hxSi)
      · exact Or.inl ⟨hxU, hxR⟩
      · by_cases hxR : x ∈ R
        · exact Or.inr ⟨hxSi, hxR⟩
        · exact Or.inl ⟨hSi_sub_U hxSi, hxR⟩
    · rintro (⟨hxU, hxR⟩ | ⟨hxSi, _⟩)
      · exact Or.inl ⟨hxU, hxR⟩
      · exact Or.inr hxSi
  refine ⟨hsc_g, Set.sdiff_subset.trans hRU, ?_⟩
  -- Step 2: Updated charging function `cg`.
  let cg : α → ℝ := fun x ↦ if x ∈ S i ∩ R then setCost S w R i else c x
  refine ⟨cg, ?_, ?_, ?_⟩
  · have hweight_eq : coverWeight w (C ∪ {i}) = coverWeight w C + w i := by
      unfold coverWeight
      rw [Set.union_singleton, finsum_mem_insert w hi_not_C hC_fin, add_comm]
    have hdisj : Disjoint (U \ R) (S i ∩ R) :=
      Set.disjoint_left.mpr fun _ hxUR hxSiR ↦ hxUR.2 hxSiR.2
    have hsum1 : (∑ᶠ s ∈ U \ R, cg s) = ∑ᶠ s ∈ U \ R, c s := by
      refine finsum_mem_congr rfl fun s hs ↦ ?_
      have hnot : s ∉ S i ∩ R := fun h ↦ hs.2 h.2
      dsimp only [cg]
      split
      · contradiction
      · rfl
    have hsum2 : (∑ᶠ s ∈ S i ∩ R, cg s) = w i := by
      rw [finsum_mem_eq_finite_toFinset_sum cg hSiR_fin]
      have hcongr : ∑ s ∈ hSiR_fin.toFinset, cg s = ∑ _s ∈ hSiR_fin.toFinset, setCost S w R i := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hmem : s ∈ S i ∩ R := hSiR_fin.mem_toFinset.mp hs
        dsimp only [cg]
        split
        · rfl
        · contradiction
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hSiR_fin,
        setCost, mul_div_cancel₀ _ (ne_of_gt hSiR_card_pos)]
    rw [hweight_eq, hWC, hdiff_eq, finsum_mem_union hdisj hUR_fin hSiR_fin, hsum1, hsum2]
  · intro x
    dsimp only [cg]
    split
    · exact div_nonneg (hw_nonneg i hi_mem) (Nat.cast_nonneg _)
    · exact hc_nonneg x
  · -- Step 3: Harmonic-tail bound for every subset `S k`, `k ∈ {1..m}`.
    intro k hk
    have hSk_sub_U : S k ⊆ U := subset_U_of_cover hcover hk
    have hSk_fin : (S k).Finite := hU_fin.subset hSk_sub_U
    set A := S k ∩ (S i ∩ R)
    have hA_fin : A.Finite := hSk_fin.subset Set.inter_subset_left
    have hSkUR_fin : (S k ∩ (U \ R)).Finite := hSk_fin.subset Set.inter_subset_left
    have hdecomp : S k ∩ (U \ (R \ S i)) = (S k ∩ (U \ R)) ∪ A := by
      rw [hdiff_eq, Set.inter_union_distrib_left]
    have hdisj_A : Disjoint (S k ∩ (U \ R)) A :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2
    have hsum_old : (∑ᶠ s ∈ S k ∩ (U \ R), cg s) = ∑ᶠ s ∈ S k ∩ (U \ R), c s := by
      refine finsum_mem_congr rfl fun s hs ↦ ?_
      have hnot : s ∉ S i ∩ R := fun h ↦ hs.2.2 h.2
      dsimp only [cg]
      split
      · contradiction
      · rfl
    have hsum_A : (∑ᶠ s ∈ A, cg s) = (A.ncard : ℝ) * setCost S w R i := by
      rw [finsum_mem_eq_finite_toFinset_sum cg hA_fin]
      have hcongr : ∑ s ∈ hA_fin.toFinset, cg s = ∑ _s ∈ hA_fin.toFinset, setCost S w R i := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsA : s ∈ S i ∩ R := (hA_fin.mem_toFinset.mp hs).2
        dsimp only [cg]
        split
        · rfl
        · contradiction
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hA_fin]
    have hSkRg_eq : S k ∩ (R \ S i) = (S k ∩ R) \ A := by
      ext x
      simp only [A, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    have hSkR_fin : (S k ∩ R).Finite := hSk_fin.subset Set.inter_subset_left
    have hA_sub_SkR : A ⊆ S k ∩ R := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    have hcard_Rg : (S k ∩ (R \ S i)).ncard + A.ncard = (S k ∩ R).ncard := by
      rw [hSkRg_eq]
      have hunion : (S k ∩ R) \ A ∪ A = S k ∩ R := Set.sdiff_union_of_subset hA_sub_SkR
      have hcard := congrArg Set.ncard hunion
      rwa [Set.ncard_union_eq Set.disjoint_sdiff_left hSkR_fin.sdiff hA_fin] at hcard
    have hcard_le_Sk : (S k ∩ R).ncard ≤ (S k).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left hSk_fin
    by_cases hA_ne : A.Nonempty
    · have hSkR_ne : (S k ∩ R).Nonempty := hA_ne.mono hA_sub_SkR
      have hcost_le : setCost S w R i ≤ setCost S w R k := minArg_cost_le S w R hk hSkR_ne
      have hcard_const :
          (A.ncard : ℝ) * ((1 : ℝ) / ((S k ∩ R).ncard : ℝ)) =
          ∑ _j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard,
            (1 : ℝ) / ((S k ∩ R).ncard : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hlen : (S k ∩ R).ncard + 1 - ((S k ∩ (R \ S i)).ncard + 1) = A.ncard := by omega
        rw [hlen]
      have htail_le :
          ∑ _j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard,
            (1 : ℝ) / ((S k ∩ R).ncard : ℝ) ≤
          ∑ j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard,
            (1 : ℝ) / (j : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        exact one_div_le_one_div_of_le hj_pos (Nat.cast_le.mpr hj.2)
      have hsum_merge :
          (∑ j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard, (1 : ℝ) / (j : ℝ)) +
          (∑ j ∈ Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ)) =
          ∑ j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ) := by
        have hdisj_Icc :
            Disjoint (Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard)
                     (Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Icc] at hj1 hj2
          omega
        rw [← Finset.sum_union hdisj_Icc]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hwk : 0 ≤ w k := hw_nonneg k hk
      calc (∑ᶠ s ∈ S k ∩ (U \ (R \ S i)), cg s)
          = (∑ᶠ s ∈ S k ∩ (U \ R), c s) + (A.ncard : ℝ) * setCost S w R i := by
              rw [hdecomp, finsum_mem_union hdisj_A hSkUR_fin hA_fin, hsum_old, hsum_A]
        _ ≤ (∑ j ∈ Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ)) * w k +
              (A.ncard : ℝ) * setCost S w R k :=
              add_le_add (hc_bound k hk)
                (mul_le_mul_of_nonneg_left hcost_le (Nat.cast_nonneg _))
        _ = ((∑ j ∈ Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ)) +
              (A.ncard : ℝ) * ((1 : ℝ) / ((S k ∩ R).ncard : ℝ))) * w k := by
              unfold setCost
              ring
        _ ≤ ((∑ j ∈ Finset.Icc ((S k ∩ R).ncard + 1) (S k).ncard, (1 : ℝ) / (j : ℝ)) +
              ∑ j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k ∩ R).ncard,
                (1 : ℝ) / (j : ℝ)) * w k := by
              rw [hcard_const]
              exact mul_le_mul_of_nonneg_right (add_le_add le_rfl htail_le) hwk
        _ = (∑ j ∈ Finset.Icc ((S k ∩ (R \ S i)).ncard + 1) (S k).ncard,
              (1 : ℝ) / (j : ℝ)) * w k := by
              rw [add_comm, hsum_merge]
    · have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
      have hcard_eq : (S k ∩ (R \ S i)).ncard = (S k ∩ R).ncard := by
        rw [hA_empty, Set.ncard_empty] at hcard_Rg
        omega
      rw [hdecomp, hA_empty, Set.union_empty, hsum_old, hcard_eq]
      exact hc_bound k hk

/-- Derivation of the `H(d*)`-approximation ratio at loop exit (`R = ∅`)
(Lemma at `main.tex:1507-1509`). -/
theorem approx_of_invar {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U : Set α}
    {C C' : Set ℕ}
    (hU_fin : U.Finite) (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i)
    (hw_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ w i)
    (hinv : Invar m S w U C ∅) (hC' : IsSetCover m S C' U) :
    coverWeight w C ≤ ((harmonic (maxSetCard m S) : ℚ) : ℝ) * coverWeight w C' := by
  classical
  obtain ⟨_, _, c, hWC, hc_nonneg, hc_bound⟩ := hinv
  have hC'_fin : C'.Finite := (Set.finite_Icc 1 m).subset hC'.1
  have hSk_fin : ∀ k ∈ C', (S k).Finite := fun k hk ↦
    hU_fin.subset (subset_U_of_cover hcover (hC'.1 hk))
  have hd_bdd : BddAbove ((fun i ↦ (S i).ncard) '' Set.Icc 1 m) :=
    ((Set.finite_Icc 1 m).image _).bddAbove
  have hsum_U_le : (∑ᶠ s ∈ U, c s) ≤ ∑ k ∈ hC'_fin.toFinset, ∑ᶠ s ∈ S k, c s := by
    have hU_eq : U = ⋃ k ∈ (hC'_fin.toFinset : Set ℕ), S k := by
      simpa only [Set.Finite.coe_toFinset] using hC'.2.symm
    rw [hU_eq]
    have hsub_gen : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ C' →
        (∑ᶠ s ∈ ⋃ k ∈ (t : Set ℕ), S k, c s) ≤ ∑ k ∈ t, ∑ᶠ s ∈ S k, c s := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t hat ih =>
        intro hsub
        have haC' : a ∈ C' := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        have htC' : (t : Set ℕ) ⊆ C' :=
          fun k hk ↦ hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk))
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hat]
        have ha_fin : (S a).Finite := hSk_fin a haC'
        have ht_fin : (⋃ k ∈ (t : Set ℕ), S k).Finite :=
          t.finite_toSet.biUnion fun k hk ↦ hSk_fin k (htC' hk)
        have hunion_eq : S a ∪ (⋃ k ∈ (t : Set ℕ), S k) =
            S a ∪ ((⋃ k ∈ (t : Set ℕ), S k) \ S a) := by
          ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
        have hdisj_sa : Disjoint (S a) ((⋃ k ∈ (t : Set ℕ), S k) \ S a) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
        have hdiff_le : (∑ᶠ s ∈ (⋃ k ∈ (t : Set ℕ), S k) \ S a, c s) ≤
            ∑ᶠ s ∈ (⋃ k ∈ (t : Set ℕ), S k), c s := by
          rw [finsum_mem_eq_finite_toFinset_sum c ht_fin.sdiff,
            finsum_mem_eq_finite_toFinset_sum c ht_fin]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ ht_fin.mem_toFinset.mpr (ht_fin.sdiff.mem_toFinset.mp hx).1)
            fun x _ _ ↦ hc_nonneg x
        calc (∑ᶠ s ∈ S a ∪ ⋃ k ∈ (t : Set ℕ), S k, c s)
            = (∑ᶠ s ∈ S a, c s) + ∑ᶠ s ∈ (⋃ k ∈ (t : Set ℕ), S k) \ S a, c s := by
                rw [hunion_eq, finsum_mem_union hdisj_sa ha_fin ht_fin.sdiff]
          _ ≤ (∑ᶠ s ∈ S a, c s) + ∑ᶠ s ∈ (⋃ k ∈ (t : Set ℕ), S k), c s :=
                add_le_add le_rfl hdiff_le
          _ ≤ (∑ᶠ s ∈ S a, c s) + ∑ k ∈ t, ∑ᶠ s ∈ S k, c s :=
                add_le_add le_rfl (ih htC')
    exact hsub_gen hC'_fin.toFinset (by simp)
  have hWC' : coverWeight w C' = ∑ k ∈ hC'_fin.toFinset, w k :=
    finsum_mem_eq_finite_toFinset_sum w hC'_fin
  calc coverWeight w C
      = ∑ᶠ s ∈ U, c s := by simpa using hWC
    _ ≤ ∑ k ∈ hC'_fin.toFinset, ∑ᶠ s ∈ S k, c s := hsum_U_le
    _ ≤ ∑ k ∈ hC'_fin.toFinset, ((harmonic (S k).ncard : ℚ) : ℝ) * w k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkC' : k ∈ C' := hC'_fin.mem_toFinset.mp hk
          have hkm : k ∈ Set.Icc 1 m := hC'.1 hkC'
          have hbound := hc_bound k hkm
          have hSkU : S k ∩ (U \ ∅) = S k := by
            rw [Set.sdiff_empty, Set.inter_eq_left]
            exact subset_U_of_cover hcover hkm
          rw [hSkU, Set.inter_empty, Set.ncard_empty, zero_add,
            ← harmonic_cast_eq_sum_Icc] at hbound
          exact hbound
    _ ≤ ∑ k ∈ hC'_fin.toFinset, ((harmonic (maxSetCard m S) : ℚ) : ℝ) * w k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ∈ Set.Icc 1 m := hC'.1 (hC'_fin.mem_toFinset.mp hk)
          have hle : (S k).ncard ≤ maxSetCard m S := le_csSup hd_bdd ⟨k, hkm, rfl⟩
          exact mul_le_mul_of_nonneg_right (harmonic_mono hle) (hw_nonneg k hkm)
    _ = ((harmonic (maxSetCard m S) : ℚ) : ℝ) * coverWeight w C' := by
          rw [← Finset.mul_sum, hWC']

/-- Program state for greedy weighted set cover (`R`, `C`, and chosen index `i`). -/
@[ext]
structure SCState (α : Type u) where
  /-- Remaining uncovered elements `R`. -/
  R : Set α
  /-- Chosen set indices `C`. -/
  C : Set ℕ
  /-- Index `i` selected in the current iteration. -/
  i : ℕ

/-- Greedy weighted set-cover `WHILE` program (`main.tex:1413-1418`). -/
noncomputable def scProg {α : Type u} (m : ℕ) (S : ℕ → Set α) (w : ℕ → ℝ)
    (U : Set α) : Com (SCState α) :=
  .seq (.basic fun st ↦ { st with R := U, C := ∅ })
    (.while (fun st ↦ st.R.Nonempty)
      (.seq (.basic fun st ↦ { st with i := minArg S w st.R m })
        (.seq (.basic fun st ↦ { st with R := st.R \ S st.i })
              (.basic fun st ↦ { st with C := st.C ∪ {st.i} }))))

private lemma invar_init {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U : Set α}
    (hw_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ w i) :
    Invar m S w U ∅ U := by
  refine ⟨⟨Set.empty_subset _, by simp⟩, Set.Subset.rfl, fun _ ↦ 0, ?_, fun _ ↦ le_rfl, ?_⟩
  · simp [coverWeight]
  · intro k hk
    simp only [Set.sdiff_self, Set.inter_empty, finsum_mem_empty]
    refine mul_nonneg ?_ (hw_nonneg k hk)
    exact Finset.sum_nonneg fun j _ ↦ by positivity

/-- Partial correctness and `H(d*)`-approximation guarantee of greedy weighted set cover
(framed Hoare triple at `main.tex:1411-1420`). -/
theorem sc_hoare {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U : Set α}
    (hU_fin : U.Finite) (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i)
    (hw_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ w i) :
    HoareTriple (fun _ ↦ True) (scProg m S w U)
      (fun st ↦ IsSetCover m S st.C U ∧
        ∀ C', IsSetCover m S C' U →
          coverWeight w st.C ≤ ((harmonic (maxSetCard m S) : ℚ) : ℝ) * coverWeight w C') := by
  refine hoare_seq (M := fun st ↦ Invar m S w U st.C st.R) ?_ ?_
  · exact hoare_basic_of fun _ _ ↦ invar_init hw_nonneg
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq (M := fun st ↦ Invar m S w U (st.C ∪ {st.i}) (st.R \ S st.i)) ?_ ?_
      · exact hoare_basic_of fun st ⟨hinv, hne⟩ ↦ invar_step hU_fin hcover hw_nonneg hinv hne
      · exact hoare_seq (M := fun st ↦ Invar m S w U (st.C ∪ {st.i}) st.R)
          (hoare_basic_of fun _ h ↦ h) (hoare_basic_of fun _ h ↦ h)
    · intro st ⟨hinv, hnotne⟩
      have hR_empty : st.R = ∅ := Set.not_nonempty_iff_eq_empty.mp hnotne
      rw [hR_empty] at hinv
      refine ⟨by simpa using hinv.1, fun C' hC' ↦ approx_of_invar hU_fin hcover hw_nonneg hinv hC'⟩

/-- Termination of greedy weighted set cover. -/
theorem sc_terminates {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U : Set α}
    (hU_fin : U.Finite) (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i) :
    Terminates (fun _ ↦ True) (scProg m S w U) := by
  refine terminates_seq (M := fun st ↦ st.R ⊆ U)
    (hoare_basic_of fun _ _ ↦ Set.Subset.rfl) (terminates_basic _ _) ?_
  refine terminates_while_nat (fun st ↦ st.R.ncard) ?_
  intro st hRU hne
  obtain ⟨r₀, hr₀R⟩ := hne
  have hr₀U : r₀ ∈ U := hRU hr₀R
  rw [hcover] at hr₀U
  obtain ⟨k₀, hk₀m, hr₀Sk₀⟩ := Set.mem_iUnion₂.mp hr₀U
  set i := minArg S w st.R m
  have hSiR_ne : (S i ∩ st.R).Nonempty := by
    by_contra h
    have hempty := minArg_inter_eq_empty S w st.R (Set.not_nonempty_iff_eq_empty.mp h) k₀ hk₀m
    have : r₀ ∈ S k₀ ∩ st.R := ⟨hr₀Sk₀, hr₀R⟩
    rw [hempty] at this
    exact this
  let st1 : SCState α := { st with i := i }
  let st2 : SCState α := { st1 with R := st1.R \ S i }
  let st3 : SCState α := { st2 with C := st2.C ∪ {i} }
  refine ⟨st3, .seq (.basic _ st) (.seq (.basic _ st1) (.basic _ st2)),
    Set.sdiff_subset.trans hRU, ?_⟩
  have hss : st.R \ S i ⊂ st.R := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ ?_⟩
    obtain ⟨x, hxSi, hxR⟩ := hSiR_ne
    have hx' : x ∈ st.R \ S i := heq.symm ▸ hxR
    exact hx'.2 hxSi
  exact Set.ncard_lt_ncard hss (hU_fin.subset hRU)

/-- Total correctness of greedy weighted set cover. -/
theorem sc_total {α : Type u} {m : ℕ} {S : ℕ → Set α} {w : ℕ → ℝ} {U : Set α}
    (hU_fin : U.Finite) (hcover : U = ⋃ i ∈ Set.Icc 1 m, S i)
    (hw_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ w i) :
    TotalTriple (fun _ ↦ True) (scProg m S w U)
      (fun st ↦ IsSetCover m S st.C U ∧
        ∀ C', IsSetCover m S C' U →
          coverWeight w st.C ≤ ((harmonic (maxSetCard m S) : ℚ) : ℝ) * coverWeight w C') :=
  totalTriple_of_hoare_terminates (sc_hoare hU_fin hcover hw_nonneg)
    (sc_terminates hU_fin hcover)

/-- Non-degenerate intended-domain witness for `sc_total` on `U = Set.univ : Set (Fin 3)` covered
by `m = 3` weighted subsets. -/
theorem sc_nonvacuous_witness :
    ∃ (S : ℕ → Set (Fin 3)) (w : ℕ → ℝ) (st : SCState (Fin 3)),
      (Set.univ : Set (Fin 3)) = (⋃ i ∈ Set.Icc 1 3, S i) ∧
      (∀ i ∈ Set.Icc 1 3, 0 ≤ w i) ∧
      BigStep (scProg 3 S w Set.univ) ⟨∅, ∅, 0⟩ st ∧
      IsSetCover 3 S st.C Set.univ ∧
      ∀ C', IsSetCover 3 S C' Set.univ →
        coverWeight w st.C ≤ ((harmonic (maxSetCard 3 S) : ℚ) : ℝ) * coverWeight w C' := by
  let S : ℕ → Set (Fin 3)
    | 1 => {0, 1}
    | 2 => {1, 2}
    | 3 => {0, 2}
    | _ => ∅
  let w : ℕ → ℝ
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 0
  have hcover : (Set.univ : Set (Fin 3)) = ⋃ i ∈ Set.Icc 1 3, S i := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    fin_cases x
    · exact ⟨1, ⟨by omega, by omega⟩, Or.inl rfl⟩
    · exact ⟨1, ⟨by omega, by omega⟩, Or.inr rfl⟩
    · exact ⟨2, ⟨by omega, by omega⟩, Or.inr rfl⟩
  have hw : ∀ i ∈ Set.Icc 1 3, 0 ≤ w i := by
    intro i hi
    obtain ⟨hi1, hi3⟩ := Set.mem_Icc.mp hi
    interval_cases i <;> norm_num [w]
  obtain ⟨st, hstep, hsc, happrox⟩ :=
    (sc_total (Set.toFinite _) hcover hw).run (s := ⟨∅, ∅, 0⟩) trivial
  exact ⟨S, w, st, hcover, hw, hstep, hsc, happrox⟩

end Papers.arxiv_2104_13851.SetCover
