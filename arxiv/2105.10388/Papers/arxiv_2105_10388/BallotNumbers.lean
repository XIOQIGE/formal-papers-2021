module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Ballot
public import Papers.arxiv_2105_10388.PinnacleDiffPoly

import Mathlib.Tactic.Field

/-!
# Admissible Pinnacle Sets with Prescribed Maximum and Ballot Numbers

This module proves that the numbers `pinnacleMaxCardCount m d` (`\mathfrak{p}(m, d)`) of admissible
pinnacle sets with maximum `m` and cardinality `d` coincide with the ballot numbers
`#(ballotSequences (m - d) (d - 1))` for all `1 ≤ d` and `2 * d < m`, establishing both proofs in
Section 3 of Domagalski–Liang–Minnich–Sagan–Schmidt–Sietsema (`arXiv:2105.10388`) under standard
Lean axioms (re-exporting `PinnacleDiffPoly`):

1. **Finite-difference method**: establishes the combinatorial erase-maximum summation,
   forward-difference recurrence, and Catalan boundary value of `pinnacleMaxCardCount`, compares
   with `pinnacleDiffEval d m` for `2 ≤ d`, and deduces the closed binomial and ballot-number
   formulas for all `1 ≤ d` and `2 * d < m`.
2. **Bijective method**: constructs the explicit equivalence `ballotToPinnacleMaxCardEquiv` (`\eta`)
   between `ballotSequences (m - d) (d - 1)` and `pinnacleMaxCardSets m d` sending a ballot sequence
   `\beta` to `{i ∈ [1, m - 1] | \beta_i = Y} ∪ {m}` and inverting via the `1`-based indicator word
   of length `m - 1`, verified on the benchmark witness `m = 9, d = 3, \beta = XXXYXXYX`.

## Main declarations

- `Papers.arxiv_2105_10388.pinnacleMaxCardSets_zero_right`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_zero_right`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardSets_eq_empty_of_le`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_zero_of_le`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardSets_one`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_one`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_three_one_ne_pinnacleDiffEval`.
- `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_sum_Icc`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_add_one`,
  `Papers.arxiv_2105_10388.fwdDiff_pinnacleMaxCardCount`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_two_mul_add_one`.
- `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_pinnacleDiffEval`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_choose_rat`,
  `Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_card_ballotSequences`.
- `Papers.arxiv_2105_10388.ballotToPinnacleMaxCardEquiv`,
  `Papers.arxiv_2105_10388.ballotToPinnacleMaxCardEquiv_apply`,
  `Papers.arxiv_2105_10388.ballotToPinnacleMaxCardEquiv_symm_apply`,
  `Papers.arxiv_2105_10388.length_ballotToPinnacleMaxCardEquiv_symm`,
  `Papers.arxiv_2105_10388.getElem?_ballotToPinnacleMaxCardEquiv_symm`,
  `Papers.arxiv_2105_10388.ballotToPinnacleMaxCardEquiv_benchmark_nine_three`.

## Source correspondence

`main.tex`:
- Section 3 (``, lines 883–1006):
  - `` and Catalan specialization at `(d + 1, d)` (lines 896–911): imported from
    `PaperLib.Combinatorics.Enumerative.Ballot` (`Combinatorics.card_ballotSequences_rat`,
    `Combinatorics.card_ballotSequences_succ_self`,
    `Combinatorics.card_ballotSequences_succ_self_rat`).
  - Finite-difference enumeration of `\mathfrak{p}(m, d)` (lines 957–969):
    `pinnacleMaxCardCount_eq_zero_of_le`, `pinnacleMaxCardCount_add_one`,
    `fwdDiff_pinnacleMaxCardCount`, `pinnacleMaxCardCount_two_mul_add_one`,
    `pinnacleMaxCardCount_eq_pinnacleDiffEval`, `pinnacleMaxCardCount_eq_choose_rat`,
    `pinnacleMaxCardCount_eq_card_ballotSequences`.
  - Bijection `\eta : \mathcal{B}_{m-d, d-1} \to \mathfrak{P}(m, d)` and benchmark `m = 9, d = 3`
    (lines 971–1005): `ballotToPinnacleMaxCardEquiv`, `ballotToPinnacleMaxCardEquiv_apply`,
    `ballotToPinnacleMaxCardEquiv_symm_apply`, `getElem?_ballotToPinnacleMaxCardEquiv_symm`,
    `ballotToPinnacleMaxCardEquiv_benchmark_nine_three`.

## Formalization Notes

In `main.tex` lines 958–962, the first displayed equality
`\mathfrak{p}(m, d) = p_d(m)` fails at `d = 1` (e.g. at `m = 3 > 2`, `\mathfrak{p}(3, 1) = 1 \neq 2
= p_1(3)`, disproved in
`Papers.arxiv_2105_10388.pinnacleMaxCardCount_three_one_ne_pinnacleDiffEval`) and holds sharply
for `2 ≤ d` (`Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_pinnacleDiffEval`), whereas the
binomial and ballot-sequence equalities `\mathfrak{p}(m, d) = \frac{m - 2d + 1}{m - 1}
\binom{m-1}{d-1} = \#\mathcal{B}_{m-d, d-1}` hold unconditionally for all `1 ≤ d` and `2 * d < m`
(`Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_choose_rat`,
`Papers.arxiv_2105_10388.pinnacleMaxCardCount_eq_card_ballotSequences`).
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

open Combinatorics

/-! ### Finite-difference enumeration of `pinnacleMaxCardCount` -/

section FiniteDifferenceProof

/-- No set in `pinnacleMaxCardSets m 0` exists because `S.Nonempty` and `S.card = 0` are
incompatible. -/
@[simp, grind =]
theorem pinnacleMaxCardSets_zero_right (m : ℕ) : pinnacleMaxCardSets m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨_, ⟨hne, _⟩, hcard⟩ := mem_pinnacleMaxCardSets_iff.mp hS
  exact absurd hcard hne.card_pos.ne'

/-- For every `m : ℕ`, `pinnacleMaxCardCount m 0 = 0`. -/
@[simp, grind =]
theorem pinnacleMaxCardCount_zero_right (m : ℕ) : pinnacleMaxCardCount m 0 = 0 := by
  rw [pinnacleMaxCardCount_def, pinnacleMaxCardSets_zero_right, Finset.card_empty]

/-- For `1 ≤ d` and `m ≤ 2 * d`, no admissible pinnacle set of cardinality `d` has maximum `m`. -/
theorem pinnacleMaxCardSets_eq_empty_of_le {m d : ℕ} (hd : 1 ≤ d) (hmd : m ≤ 2 * d) :
    pinnacleMaxCardSets m d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hadm, ⟨hne, hmax⟩, hcard⟩ := mem_pinnacleMaxCardSets_iff.mp hS
  let i_last : Fin S.card := ⟨d - 1, by omega⟩
  have hgt := (isAdmissiblePinnacleSet_iff S).mp hadm i_last
  have hle_m : S.orderEmbOfFin rfl i_last ≤ m :=
    hmax ▸ Finset.le_max' S _ (Finset.orderEmbOfFin_mem S rfl i_last)
  have hval : i_last.val + 1 = d := by dsimp [i_last]; omega
  omega

/-- For `1 ≤ d` and `m ≤ 2 * d`, `pinnacleMaxCardCount m d = 0`. -/
theorem pinnacleMaxCardCount_eq_zero_of_le {m d : ℕ} (hd : 1 ≤ d) (hmd : m ≤ 2 * d) :
    pinnacleMaxCardCount m d = 0 := by
  rw [pinnacleMaxCardCount_def, pinnacleMaxCardSets_eq_empty_of_le hd hmd, Finset.card_empty]

private lemma mem_pinnacleMaxCardSets_insert_iff {m d : ℕ} {T : Finset ℕ}
    (hd : 1 ≤ d) (hmd : 2 * d < m) (hT : ∀ t ∈ T, t < m) :
    insert m T ∈ pinnacleMaxCardSets m d ↔ IsAdmissiblePinnacleSet T ∧ T.card = d - 1 := by
  have hm_notMem : m ∉ T := fun hm ↦ Nat.lt_irrefl m (hT m hm)
  rw [mem_pinnacleMaxCardSets_iff, isAdmissiblePinnacleSet_iff_forall_mem,
    isAdmissiblePinnacleSet_iff_forall_mem]
  constructor
  · rintro ⟨hadm, _, hcard⟩
    have hcardT : T.card = d - 1 := by
      rw [Finset.card_insert_of_notMem hm_notMem] at hcard; omega
    refine ⟨fun t ht ↦ ?_, hcardT⟩
    have hfilt : (insert m T).filter (· ≤ t) = T.filter (· ≤ t) := by
      rw [Finset.filter_insert, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt (hT t ht))]
    rw [← hfilt]
    exact hadm t (Finset.mem_insert_of_mem ht)
  · rintro ⟨hadmT, hcardT⟩
    have hcard : (insert m T).card = d := by
      rw [Finset.card_insert_of_notMem hm_notMem, hcardT]; omega
    refine ⟨fun s hs ↦ ?_, ⟨Finset.insert_nonempty m T, ?_⟩, hcard⟩
    · rcases Finset.mem_insert.mp hs with hs_eq | hsT
      · subst s
        have hall : (insert m T).filter (· ≤ m) = insert m T :=
          Finset.filter_eq_self.mpr fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact le_rfl
            · exact (hT x hxT).le
        rw [hall, hcard]
        exact hmd
      · have hfilt : (insert m T).filter (· ≤ s) = T.filter (· ≤ s) := by
          rw [Finset.filter_insert,
            ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt (hT s hsT))]
        rw [hfilt]
        exact hadmT s hsT
    · refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
        (Finset.le_max' _ m (Finset.mem_insert_self m T))
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact le_rfl
      · exact (hT x hxT).le

/-- Base case `d = 1`: for `2 < m`, `{m}` is the unique admissible pinnacle set with maximum `m` and
cardinality `1`. -/
theorem pinnacleMaxCardSets_one {m : ℕ} (hm : 2 < m) :
    pinnacleMaxCardSets m 1 = {{m}} := by
  ext S
  rw [Finset.mem_singleton]
  constructor
  · intro hS
    obtain ⟨_, ⟨hne, hmax⟩, hcard⟩ := mem_pinnacleMaxCardSets_iff.mp hS
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.max'_singleton] at hmax
    rw [hmax]
  · rintro rfl
    have h := (mem_pinnacleMaxCardSets_insert_iff (m := m) (d := 1) (T := ∅)
      le_rfl (by omega) (by simp)).mpr ⟨isAdmissiblePinnacleSet_empty, rfl⟩
    simpa using h

/-- For `2 < m`, `pinnacleMaxCardCount m 1 = 1`. -/
theorem pinnacleMaxCardCount_one {m : ℕ} (hm : 2 < m) :
    pinnacleMaxCardCount m 1 = 1 := by
  rw [pinnacleMaxCardCount_def, pinnacleMaxCardSets_one hm, Finset.card_singleton]

/-- Boundary disproof of `\mathfrak{p}(m, d) = p_d(m)` at `m = 3, d = 1` (`m > 2 * d`):
`(pinnacleMaxCardCount 3 1 : ℚ) = 1 ≠ 2 = pinnacleDiffEval 1 3`. -/
theorem pinnacleMaxCardCount_three_one_ne_pinnacleDiffEval :
    (pinnacleMaxCardCount 3 1 : ℚ) ≠ pinnacleDiffEval 1 3 := by
  have hemp : Finset.Icc (2 : ℕ) (1 - 1) = ∅ := by decide
  rw [pinnacleMaxCardCount_one (by decide)]
  simp only [Nat.cast_one, pinnacleDiffEval_apply, hemp, Finset.prod_empty]
  norm_num

private lemma pinnacleMaxCardSets_eq_biUnion {m d : ℕ} (hd : 2 ≤ d) (hmd : 2 * d < m) :
    pinnacleMaxCardSets m d =
      (Finset.Icc 1 (m - 1)).biUnion
        (fun k ↦ (pinnacleMaxCardSets k (d - 1)).image (insert m)) := by
  ext S
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro hS
    obtain ⟨hadm, ⟨hne, hmax⟩, hcard⟩ := mem_pinnacleMaxCardSets_iff.mp hS
    have hmS : m ∈ S := hmax ▸ Finset.max'_mem S hne
    let T := S.erase m
    have hins : insert m T = S := Finset.insert_erase hmS
    have hT_lt : ∀ t ∈ T, t < m := fun t ht ↦ by
      have ht_ne : t ≠ m := (Finset.mem_erase.mp ht).1
      have ht_le : t ≤ m := hmax ▸ Finset.le_max' S t (Finset.mem_of_mem_erase ht)
      omega
    have hS' : insert m T ∈ pinnacleMaxCardSets m d := hins.symm ▸ hS
    obtain ⟨hadmT, hcardT⟩ :=
      (mem_pinnacleMaxCardSets_insert_iff (by omega) hmd hT_lt).mp hS'
    have hneT : T.Nonempty := Finset.card_pos.mp (by omega)
    let k := T.max' hneT
    have hkT : k ∈ T := Finset.max'_mem T hneT
    have hk_ge : 3 ≤ k := three_le_of_mem_of_isAdmissiblePinnacleSet hadmT k hkT
    have hk_lt : k < m := hT_lt k hkT
    refine ⟨k, ⟨by omega, by omega⟩, T,
      mem_pinnacleMaxCardSets_iff.mpr ⟨hadmT, ⟨hneT, rfl⟩, hcardT⟩, hins⟩
  · rintro ⟨k, ⟨_, hk_le⟩, T, hT, rfl⟩
    obtain ⟨hadmT, ⟨hneT, hmaxT⟩, hcardT⟩ := mem_pinnacleMaxCardSets_iff.mp hT
    have hT_lt : ∀ t ∈ T, t < m := fun t ht ↦ by
      have ht_le : t ≤ k := hmaxT ▸ Finset.le_max' T t ht
      omega
    exact (mem_pinnacleMaxCardSets_insert_iff (by omega) hmd hT_lt).mpr ⟨hadmT, hcardT⟩

/-- Erase-maximum summation identity: for `2 ≤ d` and `2 * d < m`, removing `m` partitions
`pinnacleMaxCardSets m d` by the second-largest element `k ∈ [1, m - 1]`, giving
`pinnacleMaxCardCount m d = ∑ k ∈ Finset.Icc 1 (m - 1), pinnacleMaxCardCount k (d - 1)`. -/
theorem pinnacleMaxCardCount_eq_sum_Icc {m d : ℕ} (hd : 2 ≤ d) (hmd : 2 * d < m) :
    pinnacleMaxCardCount m d =
      ∑ k ∈ Finset.Icc 1 (m - 1), pinnacleMaxCardCount k (d - 1) := by
  have hnotMem : ∀ {k : ℕ} {T : Finset ℕ}, k ∈ Finset.Icc 1 (m - 1) →
      T ∈ pinnacleMaxCardSets k (d - 1) → m ∉ T := fun {k} {T} hk hT hmT ↦ by
    obtain ⟨_, ⟨hneT, hmaxT⟩, _⟩ := mem_pinnacleMaxCardSets_iff.mp hT
    have hm_le : m ≤ k := hmaxT ▸ Finset.le_max' T m hmT
    have hk_le : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
    omega
  rw [pinnacleMaxCardCount_def, pinnacleMaxCardSets_eq_biUnion hd hmd, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [pinnacleMaxCardCount_def]
    refine Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
    have h₁ := Finset.erase_insert (hnotMem hk hT₁)
    have h₂ := Finset.erase_insert (hnotMem hk hT₂)
    rw [← h₁, ← h₂, heq]
  · intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨T₂, hT₂, heq⟩ := Finset.mem_image.mp hS₂
    have hT_eq : T₁ = T₂ := by
      have h₁ := Finset.erase_insert (hnotMem hk₁ hT₁)
      have h₂ := Finset.erase_insert (hnotMem hk₂ hT₂)
      rw [← h₁, ← h₂, heq]
    subst hT_eq
    obtain ⟨_, ⟨hne₁, hmax₁⟩, _⟩ := mem_pinnacleMaxCardSets_iff.mp hT₁
    obtain ⟨_, ⟨_, hmax₂⟩, _⟩ := mem_pinnacleMaxCardSets_iff.mp hT₂
    exact hne (hmax₁.symm.trans hmax₂)

/-- Combinatorial Pascal-type recurrence for `pinnacleMaxCardCount`: for `2 ≤ d` and `2 * d < m`,
`pinnacleMaxCardCount (m + 1) d = pinnacleMaxCardCount m d + pinnacleMaxCardCount m (d - 1)`. -/
theorem pinnacleMaxCardCount_add_one {m d : ℕ} (hd : 2 ≤ d) (hmd : 2 * d < m) :
    pinnacleMaxCardCount (m + 1) d =
      pinnacleMaxCardCount m d + pinnacleMaxCardCount m (d - 1) := by
  rw [pinnacleMaxCardCount_eq_sum_Icc hd (by omega), pinnacleMaxCardCount_eq_sum_Icc hd hmd,
    Nat.add_sub_cancel]
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot, add_comm]

/-- Forward difference of `pinnacleMaxCardCount`: for `2 ≤ d` and `2 * d < m`,
`fwdDiff 1 (fun k ↦ (pinnacleMaxCardCount k d : ℚ)) m = (pinnacleMaxCardCount m (d - 1) : ℚ)`. -/
theorem fwdDiff_pinnacleMaxCardCount {m d : ℕ} (hd : 2 ≤ d) (hmd : 2 * d < m) :
    fwdDiff 1 (fun k ↦ (pinnacleMaxCardCount k d : ℚ)) m =
      (pinnacleMaxCardCount m (d - 1) : ℚ) := by
  simp only [fwdDiff, pinnacleMaxCardCount_add_one hd hmd, Nat.cast_add, add_sub_cancel_left]

private lemma pinnacleMaxCardCount_two_mul_add_one_eq_add {d : ℕ} (hd : 2 ≤ d) :
    pinnacleMaxCardCount (2 * d + 1) d =
      pinnacleMaxCardCount (2 * d - 1) (d - 1) + pinnacleMaxCardCount (2 * d) (d - 1) := by
  rw [pinnacleMaxCardCount_eq_sum_Icc hd (by omega), show 2 * d + 1 - 1 = 2 * d by omega]
  have hsplit₁ : Finset.Icc 1 (2 * d) = insert (2 * d) (Finset.Icc 1 (2 * d - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot₁ : 2 * d ∉ Finset.Icc 1 (2 * d - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hsplit₂ : Finset.Icc 1 (2 * d - 1) = insert (2 * d - 1) (Finset.Icc 1 (2 * d - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot₂ : 2 * d - 1 ∉ Finset.Icc 1 (2 * d - 2) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit₁, Finset.sum_insert hnot₁, hsplit₂, Finset.sum_insert hnot₂]
  have hzero : ∑ k ∈ Finset.Icc 1 (2 * d - 2), pinnacleMaxCardCount k (d - 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_le : k ≤ 2 * (d - 1) := by
        have := (Finset.mem_Icc.mp hk).2; omega
      exact pinnacleMaxCardCount_eq_zero_of_le (by omega) hk_le
  rw [hzero, add_zero, add_comm]

private lemma eq_of_fwdDiff_eq_of_ge {f g : ℕ → ℚ} {m₀ : ℕ} (h₀ : f m₀ = g m₀)
    (hΔ : ∀ k, m₀ ≤ k → fwdDiff 1 f k = fwdDiff 1 g k) {m : ℕ} (hm : m₀ ≤ m) :
    f m = g m := by
  induction m, hm using Nat.le_induction with
  | base => exact h₀
  | succ k hk ih =>
    have hstep := hΔ k hk
    simp only [fwdDiff] at hstep
    linarith

/-- Sharp finite-difference polynomial formula: for `2 ≤ d` and `2 * d < m`,
`(pinnacleMaxCardCount m d : ℚ) = pinnacleDiffEval d m`. -/
theorem pinnacleMaxCardCount_eq_pinnacleDiffEval {m d : ℕ} (hd : 2 ≤ d) (hmd : 2 * d < m) :
    (pinnacleMaxCardCount m d : ℚ) = pinnacleDiffEval d m := by
  induction d, hd using Nat.le_induction generalizing m with
  | base =>
    refine eq_of_fwdDiff_eq_of_ge (f := fun k ↦ (pinnacleMaxCardCount k 2 : ℚ))
      (g := pinnacleDiffEval 2) (m₀ := 5) ?_ (fun k hk ↦ ?_) (by omega)
    · rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, pinnacleMaxCardCount_two_mul_add_one_eq_add le_rfl,
        pinnacleMaxCardCount_one (by decide), pinnacleMaxCardCount_one (by decide),
        pinnacleDiffEval_two_mul_add_one le_rfl, catalan_two]
    · rw [fwdDiff_pinnacleMaxCardCount le_rfl (by omega), pinnacleMaxCardCount_one (by omega)]
      have hemp : Finset.Icc (2 : ℕ) (2 - 1) = ∅ := by decide
      have hfac : ((2 - 1).factorial : ℚ) = 1 := by norm_num
      simp only [fwdDiff, pinnacleDiffEval_apply, hemp, Finset.prod_empty, hfac]
      push_cast
      ring
  | succ d' hd' ih =>
    have hd_ge3 : 3 ≤ d' + 1 := by omega
    refine eq_of_fwdDiff_eq_of_ge (f := fun k ↦ (pinnacleMaxCardCount k (d' + 1) : ℚ))
      (g := pinnacleDiffEval (d' + 1)) (m₀ := 2 * (d' + 1) + 1) ?_ (fun k hk ↦ ?_) (by omega)
    · rw [pinnacleMaxCardCount_two_mul_add_one_eq_add (by omega), Nat.cast_add, Nat.add_sub_cancel,
        ih (by omega), ih (by omega)]
      have hΔ₁ := congrFun (fwdDiff_pinnacleDiffEval hd_ge3) (2 * (d' + 1) - 1)
      have hΔ₂ := congrFun (fwdDiff_pinnacleDiffEval hd_ge3) (2 * (d' + 1))
      rw [Nat.add_sub_cancel] at hΔ₁ hΔ₂
      simp only [fwdDiff] at hΔ₁ hΔ₂
      rw [show 2 * (d' + 1) - 1 + 1 = 2 * (d' + 1) by omega] at hΔ₁
      have hroot : pinnacleDiffEval (d' + 1) (2 * (d' + 1) - 1) = 0 := by
        rw [pinnacleDiffEval_apply, Nat.cast_sub (by omega)]
        push_cast
        ring
      linarith
    · rw [fwdDiff_pinnacleMaxCardCount (by omega) (by omega), Nat.add_sub_cancel, ih (by omega)]
      have hΔ := congrFun (fwdDiff_pinnacleDiffEval hd_ge3) k
      rw [Nat.add_sub_cancel] at hΔ
      exact hΔ.symm

/-- For every `1 ≤ d`, the number of admissible pinnacle sets of cardinality `d` with minimal
possible maximum `2 * d + 1` equals the `d`-th Catalan number `catalan d`. -/
theorem pinnacleMaxCardCount_two_mul_add_one {d : ℕ} (hd : 1 ≤ d) :
    pinnacleMaxCardCount (2 * d + 1) d = catalan d := by
  rcases eq_or_lt_of_le hd with rfl | hd₂
  · rw [pinnacleMaxCardCount_one (by decide), catalan_one]
  · exact_mod_cast (pinnacleMaxCardCount_eq_pinnacleDiffEval hd₂ (by omega)).trans
      (pinnacleDiffEval_two_mul_add_one hd₂)

/-- For all `1 ≤ d` and `2 * d < m`, `(pinnacleMaxCardCount m d : ℚ)` equals
`((m - 2d + 1) / (m - 1)) * (m - 1).choose (d - 1)`. -/
theorem pinnacleMaxCardCount_eq_choose_rat {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m) :
    (pinnacleMaxCardCount m d : ℚ) =
      ((m : ℚ) - 2 * (d : ℚ) + 1) / ((m : ℚ) - 1) * ((m - 1).choose (d - 1) : ℚ) := by
  rcases eq_or_lt_of_le hd with rfl | hd₂
  · rw [pinnacleMaxCardCount_one (by omega), Nat.sub_self, Nat.choose_zero_right]
    have hm_ne : (m : ℚ) - 1 ≠ 0 := by
      have : (3 : ℚ) ≤ (m : ℚ) := Nat.ofNat_le_cast.mpr hmd
      linarith
    push_cast
    field
  · exact (pinnacleMaxCardCount_eq_pinnacleDiffEval hd₂ hmd).trans
      (pinnacleDiffEval_eq_choose_rat hd₂ (by omega))

/-- For all `1 ≤ d` and `2 * d < m`, the number `pinnacleMaxCardCount m d` of admissible pinnacle
sets with maximum `m` and cardinality `d` equals `#(ballotSequences (m - d) (d - 1))`. -/
theorem pinnacleMaxCardCount_eq_card_ballotSequences {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m) :
    pinnacleMaxCardCount m d = (ballotSequences (m - d) (d - 1)).card := by
  apply Nat.cast_injective (R := ℚ)
  rw [pinnacleMaxCardCount_eq_choose_rat hd hmd, card_ballotSequences_rat (by omega),
    show m - d + (d - 1) = m - 1 by omega, Nat.cast_sub (by omega), Nat.cast_sub hd]
  push_cast
  congr 1
  ring

end FiniteDifferenceProof

/-! ### Explicit bijection `η` between ballot sequences and `pinnacleMaxCardSets` -/

section BijectiveProof

private lemma ofFn_pinnacleMaxCard_eq_symm {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m)
    (S : pinnacleMaxCardSets m d) :
    ∃ Tsub : {U : Finset ℕ //
        U ⊆ Finset.Icc 1 (m - d + (d - 1)) ∧ U.card = d - 1 ∧
          ∀ t ∈ U, 2 * (U.filter (· ≤ t)).card < t},
      insert m Tsub.1 = (S : Finset ℕ) ∧
        List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈ (S : Finset ℕ))) =
          ((ballotSequencesEquivFalsePos (by omega : d - 1 < m - d)).symm Tsub : List Bool) := by
  rcases S with ⟨S, hS⟩
  have hpq : d - 1 < m - d := by omega
  have hsum : m - d + (d - 1) = m - 1 := by omega
  obtain ⟨_, ⟨hne, hmax⟩, _⟩ := mem_pinnacleMaxCardSets_iff.mp hS
  have hmS : m ∈ S := hmax ▸ Finset.max'_mem S hne
  let T := S.erase m
  have hins : insert m T = S := Finset.insert_erase hmS
  have hT_lt : ∀ t ∈ T, t < m := fun t ht ↦ by
    have ht_ne : t ≠ m := (Finset.mem_erase.mp ht).1
    have ht_le : t ≤ m := hmax ▸ Finset.le_max' S t (Finset.mem_of_mem_erase ht)
    omega
  have hS_ins : insert m T ∈ pinnacleMaxCardSets m d := hins.symm ▸ hS
  obtain ⟨hadmT, hcardT⟩ := (mem_pinnacleMaxCardSets_insert_iff hd hmd hT_lt).mp hS_ins
  have hsub : T ⊆ Finset.Icc 1 (m - d + (d - 1)) := fun t ht ↦ by
    have ht3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadmT t ht
    have htlt := hT_lt t ht
    rw [Finset.mem_Icc]; omega
  refine ⟨⟨T, hsub, hcardT, isAdmissiblePinnacleSet_iff_forall_mem.mp hadmT⟩, hins, ?_⟩
  rw [ballotSequencesEquivFalsePos_symm_apply]
  refine List.ext_getElem (by simp [hsum]) fun i hi₁ hi₂ ↦ ?_
  have hne_m : i + 1 ≠ m := by simp only [List.length_ofFn] at hi₁; omega
  simp [T, hne_m]

/-- Explicit bijection `η : ballotSequences (m - d) (d - 1) ≃ pinnacleMaxCardSets m d` for `1 ≤ d`
and `2 * d < m`: sends a `(m - d, d - 1)`-ballot sequence `β` to
`insert m {i ∈ [1, m - 1] | β[i - 1]? = some false}`, with inverse sending `S` to the binary word of
length `m - 1` whose `i`-th entry (`1`-based) is `false` if `i ∈ S` and `true` if `i ∉ S`. -/
def ballotToPinnacleMaxCardEquiv {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m) :
    ballotSequences (m - d) (d - 1) ≃ pinnacleMaxCardSets m d where
  toFun β :=
    ⟨insert m ((Finset.Icc 1 (m - 1)).filter (fun i ↦ (β : List Bool)[i - 1]? = some false)), by
      have hpq : d - 1 < m - d := by omega
      have hsum : m - d + (d - 1) = m - 1 := by omega
      let T₀ := ballotSequencesEquivFalsePos hpq β
      have hT_eq :
          (Finset.Icc 1 (m - 1)).filter (fun i ↦ (β : List Bool)[i - 1]? = some false) = T₀.1 := by
        rw [ballotSequencesEquivFalsePos_apply, hsum]
      obtain ⟨hsub, hcard, hbal⟩ := T₀.2
      have hT_lt : ∀ t ∈ T₀.1, t < m := fun t ht ↦ by
        have := (Finset.mem_Icc.mp (hsub ht)).2; omega
      rw [hT_eq]
      exact (mem_pinnacleMaxCardSets_insert_iff hd hmd hT_lt).mpr
        ⟨isAdmissiblePinnacleSet_iff_forall_mem.mpr hbal, hcard⟩⟩
  invFun S :=
    ⟨List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈ (S : Finset ℕ))), by
      obtain ⟨Tsub, _, hw_eq⟩ := ofFn_pinnacleMaxCard_eq_symm hd hmd S
      rw [hw_eq]
      exact ((ballotSequencesEquivFalsePos (by omega : d - 1 < m - d)).symm Tsub).2⟩
  left_inv β := by
    ext1
    have hpq : d - 1 < m - d := by omega
    have hsum : m - d + (d - 1) = m - 1 := by omega
    let T₀ := ballotSequencesEquivFalsePos hpq β
    have hT_eq :
        (Finset.Icc 1 (m - 1)).filter (fun i ↦ (β : List Bool)[i - 1]? = some false) = T₀.1 := by
      rw [ballotSequencesEquivFalsePos_apply, hsum]
    have hw_eq :
        List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈ insert m T₀.1)) =
          ((ballotSequencesEquivFalsePos hpq).symm T₀ : List Bool) := by
      rw [ballotSequencesEquivFalsePos_symm_apply]
      refine List.ext_getElem (by simp [hsum]) fun i hi₁ hi₂ ↦ ?_
      have hne_m : i + 1 ≠ m := by simp only [List.length_ofFn] at hi₁; omega
      simp [hne_m]
    change List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈
        insert m ((Finset.Icc 1 (m - 1)).filter (fun i ↦ (β : List Bool)[i - 1]? = some false)))) =
      (β : List Bool)
    simp_rw [hT_eq]
    rw [hw_eq]
    exact congrArg Subtype.val ((ballotSequencesEquivFalsePos hpq).symm_apply_apply β)
  right_inv S := by
    ext1
    obtain ⟨Tsub, hins, hw_eq⟩ := ofFn_pinnacleMaxCard_eq_symm hd hmd S
    have hpq : d - 1 < m - d := by omega
    have hsum : m - d + (d - 1) = m - 1 := by omega
    change insert m ((Finset.Icc 1 (m - 1)).filter (fun i ↦
        (List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈ (S : Finset ℕ))))[i - 1]? =
          some false)) = (S : Finset ℕ)
    simp_rw [hw_eq]
    rw [← hsum, ← ballotSequencesEquivFalsePos_apply hpq _,
      (ballotSequencesEquivFalsePos hpq).apply_symm_apply Tsub, hins]

@[simp, grind =]
theorem ballotToPinnacleMaxCardEquiv_apply {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m)
    (β : ballotSequences (m - d) (d - 1)) :
    (ballotToPinnacleMaxCardEquiv hd hmd β : Finset ℕ) =
      insert m ((Finset.Icc 1 (m - 1)).filter (fun i ↦ (β : List Bool)[i - 1]? = some false)) :=
  rfl

@[simp, grind =]
theorem ballotToPinnacleMaxCardEquiv_symm_apply {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m)
    (S : pinnacleMaxCardSets m d) :
    ((ballotToPinnacleMaxCardEquiv hd hmd).symm S : List Bool) =
      List.ofFn (fun j : Fin (m - 1) ↦ !decide ((j : ℕ) + 1 ∈ (S : Finset ℕ))) :=
  rfl

/-- For any `S : pinnacleMaxCardSets m d`, the inverse ballot sequence
`((ballotToPinnacleMaxCardEquiv hd hmd).symm S : List Bool)` has length `m - 1`. -/
theorem length_ballotToPinnacleMaxCardEquiv_symm {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m)
    (S : pinnacleMaxCardSets m d) :
    ((ballotToPinnacleMaxCardEquiv hd hmd).symm S : List Bool).length = m - 1 := by
  rw [ballotToPinnacleMaxCardEquiv_symm_apply, List.length_ofFn]

/-- Entrywise `1`-based characterization of `(ballotToPinnacleMaxCardEquiv hd hmd).symm`: for every
`1 ≤ i ≤ m - 1`, the `i`-th entry (`[i - 1]?`) equals `false` (`Y`) if `i ∈ S` and `true` (`X`) if
`i ∉ S`. -/
theorem getElem?_ballotToPinnacleMaxCardEquiv_symm {m d : ℕ} (hd : 1 ≤ d) (hmd : 2 * d < m)
    (S : pinnacleMaxCardSets m d) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ m - 1) :
    ((ballotToPinnacleMaxCardEquiv hd hmd).symm S : List Bool)[i - 1]? =
      some (if i ∈ (S : Finset ℕ) then false else true) := by
  have hlt : i - 1 < m - 1 := by omega
  have hsub : i - 1 + 1 = i := by omega
  rw [ballotToPinnacleMaxCardEquiv_symm_apply, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.some.injEq, hsub]
  by_cases hiS : i ∈ (S : Finset ℕ) <;> simp [hiS]

/-- Concrete benchmark witness (`m = 9`, `d = 3`, `β = XXXYXXYX`): `ballotToPinnacleMaxCardEquiv`
maps `[true, true, true, false, true, true, false, true] ∈ ballotSequences 6 2` to `{4, 7, 9}`, and
`pinnacleMaxCardCount 9 3 = 14`. -/
theorem ballotToPinnacleMaxCardEquiv_benchmark_nine_three :
    (ballotToPinnacleMaxCardEquiv (m := 9) (d := 3) (by decide) (by decide)
        ⟨[true, true, true, false, true, true, false, true],
          mem_ballotSequences_six_two⟩ : Finset ℕ) = {4, 7, 9} ∧
      pinnacleMaxCardCount 9 3 = 14 := by
  refine ⟨?_, ?_⟩
  · rw [ballotToPinnacleMaxCardEquiv_apply]
    decide
  · rw [pinnacleMaxCardCount_eq_card_ballotSequences (by decide) (by decide)]
    exact card_ballotSequences_six_two

end BijectiveProof

end Papers.arxiv_2105_10388
