module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Difference Rows, Maximum Inner Distance, and Odd-Order Classification

Lean 4 formalization of Section 1.1 and Section 2.1 of Omar Aceval Garcia, *On the Number of
Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`):

- Difference-row reconstruction and validity (`fromDiffRow_diffRow`, `diffRow_fromDiffRow`,
  `isLatinRow_iff_isValidDiffRow`, `lemma_diffRow_strict_lt_counterexample`).
- Row-product construction and lower bound on inner distance (`rowProduct`,
  `rowProduct_innerDist_ge`).
- Maximum inner distance upper bound and achievability for all `n ≥ 3` (`rowInnerDist_le_max`,
  `innerDist_le_max`, `evenMiDRow`, `isNormalMiDRow_evenMiDRow`, `exists_mem_MiD_of_three_le`).
- Complete classification and `4n` enumeration of odd-order maximum inner distance Latin squares
  (`oddAffineSquare`, `oddAffineSquare_mem_MiD`, `mem_MiD_odd_iff`, `natCard_MiD_odd`,
  `natCard_MiD_of_odd`).
- Addition equivalence classes, `n ∣ |LS(n, k)|`, symbol-choice normalization, downward distance
  interpolation on symbol-permutation-closed sets, and existence of all inner distances
  `1 ≤ k ≤ ⌊(n - 1) / 2⌋` (`addEquiv`, `equivalence_addEquiv`, `natCard_LS_eq_mul_normal`,
  `dvd_natCard_LS`, `exists_mem_LS_at_iff`, `exists_mem_of_symbolPerm_closed`,
  `exists_LS_of_le_max`, `exists_isotopic_LS_of_le`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `fromDiffRow_zero`, `diffRow_fromDiffRow`, `fromDiffRow_diffRow`, `fromDiffRow_sub_eq`,
  `isLatinRow_iff_isValidDiffRow`, `isLatinRow_fromDiffRow_iff`,
  `lemma_diffRow_strict_lt_counterexample`.
- `rowInnerDist_le_max`, `innerDist_le_max`, `evenMiDRow`, `isNormalMiDRow_evenMiDRow`,
  `rowProduct`, `rowProduct_apply`, `rowProduct_innerDist_ge`, `exists_mem_MiD_of_three_le`.
- `oddAffineSquare`, `oddAffineSquare_apply`, `oddAffineSquare_mem_MiD`, `mem_MiD_odd_iff`,
  `oddAffineSquare_injective`, `natCard_MiD_odd`, `natCard_MiD_of_odd`.
- `addEquiv`, `equivalence_addEquiv`, `lsEquivNormalProd`, `natCard_LS_eq_mul_normal`,
  `dvd_natCard_LS`, `exists_mem_LS_at_iff`, `exists_mem_of_symbolPerm_closed`,
  `exists_LS_of_le_max`, `exists_isotopic_LS_of_le`.

## Source correspondence

- Section 1.1 (`main.tex`, Theorems 1.1–1.2): `innerDist_le_max`,
  `exists_mem_MiD_of_three_le`, `oddAffineSquare`, `mem_MiD_odd_iff`, `natCard_MiD_odd`.
- Section 2.1 (Theorem 2.1 `\label{equivalence by adding}`, Corollary 2.2
  `\label{choice of symbol}`, Theorem 2.3, Corollary 2.4, lines 178–216): `addEquiv`,
  `equivalence_addEquiv`, `dvd_natCard_LS`, `exists_mem_LS_at_iff`,
  `exists_mem_of_symbolPerm_closed`, `exists_LS_of_le_max`, `exists_isotopic_LS_of_le`.
- Section 2.3 (Lemma 2.7 `\label{H V conditions}` item 0, line 363; row product definition,
  line 460): `isLatinRow_iff_isValidDiffRow`, `lemma_diffRow_strict_lt_counterexample`,
  `rowProduct`.

## Formalization Notes

- Lemma 2.7 item 0 (`\label{H V conditions}`, `main.tex:363`, `arXiv:2112.13912v1`) writes
  `1 ≤ j₁ < j₂ ≤ n - 1` instead of `1 ≤ j₁ ≤ j₂ ≤ n - 1`, omitting single-step sums
  `h_j ≢ 0 (mod n)`; counterexample at `n = 5` formalized in
  `lemma_diffRow_strict_lt_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Difference Row Reconstruction and Validity -/

section DiffRows

private lemma finFilter_lt_succ {n : ℕ} (k : ℕ) (hk : k < n - 1) :
    Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < k)) := by
  ext t
  have ht := t.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma finFilter_sub_eq {n : ℕ} (j₁ j₂ : Fin (n - 1)) (_h : j₁.val ≤ j₂.val) :
    (Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j₂.val + 1)) =
      (Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j₁.val)) ∪
        (Finset.univ.filter (fun t : Fin (n - 1) ↦ j₁.val ≤ t.val ∧ t.val ≤ j₂.val)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  omega

private lemma finFilter_disjoint {n : ℕ} (j₁ j₂ : Fin (n - 1)) :
    Disjoint (Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j₁.val))
      (Finset.univ.filter (fun t : Fin (n - 1) ↦ j₁.val ≤ t.val ∧ t.val ≤ j₂.val)) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  omega

private lemma mod_sub_add_step (n a b : ℕ) (hn : 0 < n) (hb : b < n) :
    ((a + b) % n + n - a % n) % n = b := by
  have ha : a % n < n := Nat.mod_lt a hn
  have h1 : (a + b) % n + n - a % n = (a + b) % n + (n - a % n) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : a + b + (n - a % n) = b + n * (a / n + 1) := by
    have hdiv := Nat.div_add_mod a n
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Evaluating `fromDiffRow` at index `0` returns the initial symbol `s`. -/
@[simp] lemma fromDiffRow_zero {n : ℕ} (hn : 0 < n) (s : Fin n) (d : Fin (n - 1) → Fin n) :
    fromDiffRow hn s d ⟨0, hn⟩ = s := by
  ext
  simp [fromDiffRow_val, Nat.mod_eq_of_lt s.isLt]

/-- Recovering `diffRow (fromDiffRow hn s d) = d`. -/
@[simp] lemma diffRow_fromDiffRow {n : ℕ} (hn : 0 < n) (s : Fin n) (d : Fin (n - 1) → Fin n) :
    diffRow (fromDiffRow hn s d) = d := by
  ext j
  simp only [diffRow_apply, finSubMod_val, fromDiffRow_val]
  have hj := j.isLt
  rw [finFilter_lt_succ j.val hj, Finset.sum_insert (by simp)]
  set S := ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j.val), (d t).val
  have hadd : s.val + ((d j).val + S) = (s.val + S) + (d j).val := by ring
  rw [hadd]
  exact mod_sub_add_step n (s.val + S) (d j).val hn (d j).isLt

/-- Reconstructing a row from its initial entry and difference row recovers the original row. -/
@[simp] lemma fromDiffRow_diffRow {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    fromDiffRow hn (r ⟨0, hn⟩) (diffRow r) = r := by
  funext j
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => exact fromDiffRow_zero hn (r ⟨0, hn⟩) (diffRow r)
  | succ k ih =>
    have hk1 : k < n := by omega
    have hk2 : k < n - 1 := by omega
    have hstep : diffRow (fromDiffRow hn (r ⟨0, hn⟩) (diffRow r)) ⟨k, hk2⟩ = diffRow r ⟨k, hk2⟩ :=
      congrFun (diffRow_fromDiffRow hn (r ⟨0, hn⟩) (diffRow r)) ⟨k, hk2⟩
    simp only [diffRow_apply] at hstep
    rw [ih hk1] at hstep
    have hadd := congrArg (fun x ↦ finAddMod n x (r ⟨k, hk1⟩)) hstep
    simpa [finAddMod_finSubMod_cancel] using hadd

/-- The modular difference between entries `j₁ < j₂` of `fromDiffRow` equals the partial sum of
`d` over `[j₁, j₂ - 1]` modulo `n`. -/
theorem fromDiffRow_sub_eq {n : ℕ} (hn : 0 < n) (s : Fin n) (d : Fin (n - 1) → Fin n)
    {j₁ j₂ : ℕ} (h1 : j₁ < j₂) (h2 : j₂ < n) :
    finSubMod n (fromDiffRow hn s d ⟨j₂, h2⟩) (fromDiffRow hn s d ⟨j₁, by omega⟩) =
      ⟨(∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ j₁ ≤ t.val ∧ t.val ≤ j₂ - 1),
        (d t).val) % n, Nat.mod_lt _ hn⟩ := by
  have hj1 : j₁ < n - 1 := by omega
  have hj2 : j₂ - 1 < n - 1 := by omega
  have hsplit := finFilter_sub_eq ⟨j₁, hj1⟩ ⟨j₂ - 1, hj2⟩ (by dsimp; omega)
  have hdisj := finFilter_disjoint ⟨j₁, hj1⟩ ⟨j₂ - 1, hj2⟩
  have hj2eq : j₂ - 1 + 1 = j₂ := by omega
  simp only at hsplit hdisj
  rw [hj2eq] at hsplit
  ext
  simp only [finSubMod_val, fromDiffRow_val]
  set A := ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j₁), (d t).val
  set B := ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ j₁ ≤ t.val ∧ t.val ≤ j₂ - 1), (d t).val
  have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j₂), (d t).val = A + B := by
    rw [hsplit, Finset.sum_union hdisj]
  rw [hsum, ← Nat.add_assoc, ← Nat.add_mod_mod]
  exact mod_sub_add_step n (s.val + A) (B % n) hn (Nat.mod_lt B hn)

/-- A row `r` is a Latin row iff `diffRow r` has no non-empty contiguous partial sum divisible by
`n`. -/
theorem isLatinRow_iff_isValidDiffRow {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    IsLatinRow r ↔ IsValidDiffRow (diffRow r) := by
  have hr : r = fromDiffRow hn (r ⟨0, hn⟩) (diffRow r) := (fromDiffRow_diffRow hn r).symm
  constructor
  · intro hlat j₁ j₂ hle hzero
    have hj₂ : j₂.val + 1 < n := by omega
    have hj₁ : j₁.val < j₂.val + 1 := by omega
    have hsub := fromDiffRow_sub_eq hn (r ⟨0, hn⟩) (diffRow r) hj₁ hj₂
    have hsub' : finSubMod n (r ⟨j₂.val + 1, hj₂⟩) (r ⟨j₁.val, by omega⟩) =
        ⟨(∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ j₁.val ≤ t.val ∧ t.val ≤ j₂.val),
          (diffRow r t).val) % n, Nat.mod_lt _ hn⟩ := by
      have hsub1 := hsub
      conv_lhs at hsub1 => rw [← hr]
      simpa only [Nat.add_sub_cancel] using hsub1
    have hval : (finSubMod n (r ⟨j₂.val + 1, hj₂⟩) (r ⟨j₁.val, by omega⟩)).val = 0 := by
      rw [congrArg Fin.val hsub']
      exact hzero
    rw [finSubMod_val_eq_zero_iff] at hval
    have heq : j₂.val + 1 = j₁.val := congrArg Fin.val (hlat.injective hval)
    omega
  · intro hvalid
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    suffices key : ∀ i j : Fin n, r i = r j → i.val ≤ j.val → i = j by
      intro i j hij
      rcases Nat.le_total i.val j.val with hle | hle
      · exact key i j hij hle
      · exact (key j i hij.symm hle).symm
    intro i j hij hle
    by_cases heq : i.val = j.val
    · exact Fin.ext heq
    · have hlt : i.val < j.val := by omega
      have hsub := fromDiffRow_sub_eq hn (r ⟨0, hn⟩) (diffRow r) hlt j.isLt
      have h0 : (finSubMod n (r j) (r i)).val = 0 := by rw [hij]; exact finSubMod_self _
      have hval := congrArg Fin.val hsub
      conv_lhs at hval => rw [← hr]
      have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j j.isLt
      have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.eta i i.isLt
      rw [hj_eq, hi_eq, h0] at hval
      exact False.elim (hvalid ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega) hval.symm)

/-- A difference row `d` induces a Latin row `fromDiffRow hn s d` iff `IsValidDiffRow d`. -/
theorem isLatinRow_fromDiffRow_iff {n : ℕ} (hn : 0 < n) (s : Fin n) (d : Fin (n - 1) → Fin n) :
    IsLatinRow (fromDiffRow hn s d) ↔ IsValidDiffRow d := by
  rw [isLatinRow_iff_isValidDiffRow hn, diffRow_fromDiffRow]

/-- Counterexample showing why non-strict `j₁ ≤ j₂` (including single-entry zero sums) is needed
in the difference-row validity criterion: at `n = 5`, `d = ![0, 1, 1, 1]` satisfies every strict
`j₁ < j₂` partial-sum condition mod `5`, yet `fromDiffRow` repeats entry `0` (`r 0 = r 1`). -/
theorem lemma_diffRow_strict_lt_counterexample :
    let d : Fin 4 → Fin 5 := ![0, 1, 1, 1]
    (∀ j₁ j₂ : Fin 4, j₁.val < j₂.val →
      (∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val),
        (d j).val) % 5 ≠ 0) ∧
    ¬ IsLatinRow (fromDiffRow (by omega : 0 < 5) (0 : Fin 5) d) := by
  intro d
  constructor
  · have hcheck : ∀ j₁ j₂ : Fin 4, j₁.val < j₂.val →
        (∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val),
          ((![0, 1, 1, 1] : Fin 4 → Fin 5) j).val) % 5 ≠ 0 := by decide
    exact hcheck
  · intro hlat
    have h01 : fromDiffRow (by omega : 0 < 5) (0 : Fin 5) d 0 =
        fromDiffRow (by omega : 0 < 5) (0 : Fin 5) d 1 := by
      ext
      simp only [fromDiffRow_val, d]
      decide
    have := congrArg Fin.val (hlat.injective h01)
    simp at this

end DiffRows

/-! ### Row Products and Maximum Inner Distance (`n ≥ 3`) -/

section MaxInnerDistance

/-- Every Latin row of order `n ≥ 3` has inner distance at most `⌊(n - 1) / 2⌋`. -/
theorem rowInnerDist_le_max {n : ℕ} (hn : 3 ≤ n) {r : Fin n → Fin n} (hr : IsLatinRow r) :
    rowInnerDist r ≤ (n - 1) / 2 := by
  have hle : rowInnerDist r ≤ n / 2 := by
    have hadj : rectAdj ((⟨0, Nat.zero_lt_one⟩ : Fin 1), (⟨0, by omega⟩ : Fin n))
        ((⟨0, Nat.zero_lt_one⟩ : Fin 1), (⟨1, by omega⟩ : Fin n)) := Or.inl ⟨rfl, Or.inl rfl⟩
    exact (rectInnerDist_le_of_adj (fun (_ : Fin 1) j ↦ r j) hadj).trans
      (cyclicDist_le_half _ _ _)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 ≤ m := by omega
    have hdiv : (m + m - 1) / 2 = m - 1 := by omega
    have hdiv2 : (m + m) / 2 = m := by omega
    rw [hdiv]
    rw [hdiv2] at hle
    by_contra hgt
    push Not at hgt
    have heq : rowInnerDist r = m := by omega
    have hmle : m ≤ rowInnerDist r := heq.ge
    rw [le_rowInnerDist_iff (by omega)] at hmle
    have h0 := hmle ⟨0, by omega⟩
    have h1 := hmle ⟨1, by omega⟩
    have hle0 := cyclicDist_le_half (m + m) (r ⟨0, by omega⟩) (r ⟨1, by omega⟩)
    have hle1 := cyclicDist_le_half (m + m) (r ⟨1, by omega⟩) (r ⟨2, by omega⟩)
    rw [hdiv2] at hle0 hle1
    have hd0 : cyclicDist (m + m) (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) = m := le_antisymm hle0 h0
    have hd1 : cyclicDist (m + m) (r ⟨1, by omega⟩) (r ⟨2, by omega⟩) = m := le_antisymm hle1 h1
    have hsub0 : finSubMod (m + m) (r ⟨1, by omega⟩) (r ⟨0, by omega⟩) = ⟨m, by omega⟩ := by
      ext
      have hge := (le_cyclicDist_iff (by omega : 1 ≤ m) (r ⟨1, by omega⟩) (r ⟨0, by omega⟩)).mp
        ((cyclicDist_comm _ _ _ ▸ hd0).ge)
      dsimp only
      omega
    have hsub1 : finSubMod (m + m) (r ⟨2, by omega⟩) (r ⟨1, by omega⟩) = ⟨m, by omega⟩ := by
      ext
      have hge := (le_cyclicDist_iff (by omega : 1 ≤ m) (r ⟨2, by omega⟩) (r ⟨1, by omega⟩)).mp
        ((cyclicDist_comm _ _ _ ▸ hd1).ge)
      dsimp only
      omega
    have hdiff0 : r ⟨1, by omega⟩ = finAddMod (m + m) (r ⟨0, by omega⟩) ⟨m, by omega⟩ := by
      rw [← hsub0, finAddMod_comm, finAddMod_finSubMod_cancel]
    have hdiff1 : r ⟨2, by omega⟩ = finAddMod (m + m) (r ⟨1, by omega⟩) ⟨m, by omega⟩ := by
      rw [← hsub1, finAddMod_comm, finAddMod_finSubMod_cancel]
    have h02 : r ⟨2, by omega⟩ = r ⟨0, by omega⟩ := by
      rw [hdiff1, hdiff0, finAddMod_assoc]
      have h2m : finAddMod (m + m) ⟨m, by omega⟩ ⟨m, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp
      rw [h2m, finAddMod_zero]
    have hinj := hr.injective h02
    simp [Fin.ext_iff] at hinj
  · have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    omega

/-- Every Latin square of order `n ≥ 3` has inner distance at most `⌊(n - 1) / 2⌋`. -/
theorem innerDist_le_max {n : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    innerDist L ≤ (n - 1) / 2 := by
  have hrow : innerDist L ≤ rowInnerDist (L ⟨0, by omega⟩) := by
    rw [le_rowInnerDist_iff (by omega)]
    intro j
    have hj := j.isLt
    have hadj : rectAdj ((⟨0, by omega⟩ : Fin n), (⟨j.val, by omega⟩ : Fin n))
        ((⟨0, by omega⟩ : Fin n), (⟨j.val + 1, by omega⟩ : Fin n)) := Or.inl ⟨rfl, Or.inl rfl⟩
    exact innerDist_le_of_adj L hadj
  exact hrow.trans (rowInnerDist_le_max hn (isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)))

/-- An explicit normal row of order `2 * m` (`m ≥ 2`) achieving maximum inner distance `m - 1`:
`0, m, 2m - 1, m - 1, 2m - 2, m - 2, ..., m + 1, 1`. -/
def evenMiDRow (m : ℕ) (hm : 2 ≤ m) : Fin (2 * m) → Fin (2 * m) :=
  fun j ↦
    if j.val % 2 = 0 then
      ⟨(2 * m - j.val / 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
    else
      ⟨m - j.val / 2, by omega⟩

/-- `evenMiDRow m hm` is a normal Latin row of inner distance `m - 1`. -/
theorem isNormalMiDRow_evenMiDRow {m : ℕ} (hm : 2 ≤ m) :
    IsNormalMiDRow (by omega : 0 < 2 * m) (evenMiDRow m hm) := by
  have hlat : IsLatinRow (evenMiDRow m hm) := by
    rw [isLatinRow_iff, Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    have hval := congrArg Fin.val hab
    dsimp only [evenMiDRow] at hval
    by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0 <;>
      simp only [ha0, hb0, ↓reduceIte] at hval
    · by_cases ha_z : a.val = 0 <;> by_cases hb_z : b.val = 0
      · exact Fin.ext (by omega)
      · have h1 : (2 * m - a.val / 2) % (2 * m) = 0 := by simp [ha_z]
        have h2 : 0 < 2 * m - b.val / 2 ∧ 2 * m - b.val / 2 < 2 * m := by omega
        rw [h1, Nat.mod_eq_of_lt h2.2] at hval; omega
      · have h1 : (2 * m - b.val / 2) % (2 * m) = 0 := by simp [hb_z]
        have h2 : 0 < 2 * m - a.val / 2 ∧ 2 * m - a.val / 2 < 2 * m := by omega
        rw [h1, Nat.mod_eq_of_lt h2.2] at hval; omega
      · have h1 : 2 * m - a.val / 2 < 2 * m := by omega
        have h2 : 2 * m - b.val / 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
        exact Fin.ext (by omega)
    · by_cases ha_z : a.val = 0
      · have h1 : (2 * m - a.val / 2) % (2 * m) = 0 := by simp [ha_z]
        rw [h1] at hval; omega
      · have h1 : 2 * m - a.val / 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt h1] at hval; omega
    · by_cases hb_z : b.val = 0
      · have h1 : (2 * m - b.val / 2) % (2 * m) = 0 := by simp [hb_z]
        rw [h1] at hval; omega
      · have h1 : 2 * m - b.val / 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt h1] at hval; omega
    · exact Fin.ext (by omega)
  have hnorm : evenMiDRow m hm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [evenMiDRow]
  have hge : m - 1 ≤ rowInnerDist (evenMiDRow m hm) := by
    rw [le_rowInnerDist_iff (by omega)]
    intro j
    have hj := j.isLt
    rw [le_cyclicDist_even_mid_iff hm]
    simp only [finSubMod_val, evenMiDRow]
    by_cases hj0 : j.val % 2 = 0
    · have hj1 : (j.val + 1) % 2 ≠ 0 := by omega
      simp only [hj0, hj1, ↓reduceIte]
      have hdiv : (j.val + 1) / 2 = j.val / 2 := by omega
      rw [hdiv]
      by_cases hjz : j.val = 0
      · have hzero : (2 * m - j.val / 2) % (2 * m) = 0 := by simp [hjz]
        have hm0 : m - j.val / 2 = m := by omega
        rw [hzero, hm0]
        have hsub : (0 + 2 * m - m) % (2 * m) = m := by
          rw [show 0 + 2 * m - m = m by omega, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
        rw [hsub]
        exact Or.inr (Or.inl rfl)
      · have hlt : 2 * m - j.val / 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hcalc : 2 * m - j.val / 2 + 2 * m - (m - j.val / 2) = m + 2 * m := by omega
        rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
        exact Or.inr (Or.inl rfl)
    · have hj1 : (j.val + 1) % 2 = 0 := by omega
      simp only [hj0, hj1, ↓reduceIte]
      have hdiv : (j.val + 1) / 2 = j.val / 2 + 1 := by omega
      rw [hdiv]
      have hlt : 2 * m - (j.val / 2 + 1) < 2 * m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hcalc : m - j.val / 2 + 2 * m - (2 * m - (j.val / 2 + 1)) = m + 1 := by omega
      rw [hcalc, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m)]
      exact Or.inr (Or.inr rfl)
  have hle : rowInnerDist (evenMiDRow m hm) ≤ m - 1 := by
    simpa [show (2 * m - 1) / 2 = m - 1 by omega] using rowInnerDist_le_max (by omega) hlat
  refine ⟨⟨hlat, hnorm⟩, ?_⟩
  rw [show (2 * m - 1) / 2 = m - 1 by omega]
  exact le_antisymm hle hge

private lemma mod_add_mid_eq (s a b n : ℕ) :
    (s + a + b) % n = ((s + a % n) % n + b) % n := by
  rw [← Nat.mod_add_mod (s + a) n b, ← Nat.add_mod_mod s a n, Nat.mod_add_mod]

/-- A Latin square constructed as the row product of two valid difference rows `d, d'`. -/
def rowProduct {n : ℕ} (hn : 0 < n) (s : Fin n) (d d' : Fin (n - 1) → Fin n)
    (hd : IsValidDiffRow d) (hd' : IsValidDiffRow d') : LatinSquare (Fin n) where
  toFun := rowProductTable hn s d d'
  row_bijective i := by
    set Si := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < i.val), (d' k).val
    have hlat : IsLatinRow (fromDiffRow hn
        (finAddMod n s ⟨Si % n, Nat.mod_lt _ hn⟩) d) :=
      (isLatinRow_fromDiffRow_iff hn _ d).mpr hd
    have heq : rowProductTable hn s d d' i =
        fromDiffRow hn (finAddMod n s ⟨Si % n, Nat.mod_lt _ hn⟩) d := by
      funext j
      ext
      simp only [rowProductTable_def, fromDiffMatrices_val, fromDiffRow_val, finAddMod_val]
      set Sj := ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j.val), (d t).val
      exact mod_add_mid_eq s.val Si Sj n
    rw [heq]; exact hlat
  col_bijective j := by
    set Sj := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (d k).val
    have hlat : IsLatinRow (fromDiffRow hn
        (finAddMod n s ⟨Sj % n, Nat.mod_lt _ hn⟩) d') :=
      (isLatinRow_fromDiffRow_iff hn _ d').mpr hd'
    have heq : (fun i ↦ rowProductTable hn s d d' i j) =
        fromDiffRow hn (finAddMod n s ⟨Sj % n, Nat.mod_lt _ hn⟩) d' := by
      funext i
      ext
      simp only [rowProductTable_def, fromDiffMatrices_val, fromDiffRow_val, finAddMod_val]
      set Si := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < i.val), (d' k).val
      have hcomm : s.val + Si + Sj = s.val + Sj + Si := by ring
      rw [hcomm]
      exact mod_add_mid_eq s.val Sj Si n
    rw [heq]; exact hlat

/-- Evaluating `rowProduct` at `(i, j)`. -/
@[simp, grind =] lemma rowProduct_apply {n : ℕ} (hn : 0 < n) (s : Fin n)
    (d d' : Fin (n - 1) → Fin n) (hd : IsValidDiffRow d) (hd' : IsValidDiffRow d')
    (i j : Fin n) :
    rowProduct hn s d d' hd hd' i j = rowProductTable hn s d d' i j := rfl

/-- The inner distance of a `rowProduct` is bounded below by the minimum of the two component
row inner distances. -/
theorem rowProduct_innerDist_ge {n : ℕ} (hn : 2 ≤ n) (s : Fin n)
    (r₁ r₂ : Fin n → Fin n) (hr₁ : IsLatinRow r₁) (hr₂ : IsLatinRow r₂) :
    min (rowInnerDist r₁) (rowInnerDist r₂) ≤
      innerDist (rowProduct (by omega : 0 < n) s (diffRow r₁) (diffRow r₂)
        ((isLatinRow_iff_isValidDiffRow (by omega) r₁).mp hr₁)
        ((isLatinRow_iff_isValidDiffRow (by omega) r₂).mp hr₂)) := by
  set hd₁ := (isLatinRow_iff_isValidDiffRow (by omega) r₁).mp hr₁
  set hd₂ := (isLatinRow_iff_isValidDiffRow (by omega) r₂).mp hr₂
  set L := rowProduct (by omega : 0 < n) s (diffRow r₁) (diffRow r₂) hd₁ hd₂
  rw [le_innerDist_iff hn]
  constructor
  · intro i j
    have hdiff : finSubMod n (L i ⟨j.val + 1, by omega⟩) (L i ⟨j.val, by omega⟩) =
        diffRow r₁ j := by
      ext
      simp only [L, rowProduct_apply, rowProductTable_def, finSubMod_val, fromDiffMatrices_val]
      rw [finFilter_lt_succ j.val j.isLt, Finset.sum_insert (by simp)]
      set A := s.val + ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < i.val),
        (diffRow r₂ k).val
      set B := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (diffRow r₁ k).val
      have hsum : A + ((diffRow r₁ j).val + B) = (A + B) + (diffRow r₁ j).val := by ring
      rw [hsum]
      exact mod_sub_add_step n (A + B) (diffRow r₁ j).val (by omega) (diffRow r₁ j).isLt
    have hcd : cyclicDist n (L i ⟨j.val, by omega⟩) (L i ⟨j.val + 1, by omega⟩) =
        cyclicDist n (r₁ ⟨j.val, by omega⟩) (r₁ ⟨j.val + 1, by omega⟩) := by
      rw [cyclicDist_comm, cyclicDist_def, cyclicDist_comm (n := n) (r₁ _), cyclicDist_def]
      have hneg1 : finSubMod n (L i ⟨j.val, by omega⟩) (L i ⟨j.val + 1, by omega⟩) =
          finNegMod n (finSubMod n (L i ⟨j.val + 1, by omega⟩) (L i ⟨j.val, by omega⟩)) :=
        (finNegMod_finSubMod n _ _).symm
      have hneg2 : finSubMod n (r₁ ⟨j.val, by omega⟩) (r₁ ⟨j.val + 1, by omega⟩) =
          finNegMod n (diffRow r₁ j) := (finNegMod_finSubMod n _ _).symm
      rw [hneg1, hneg2, hdiff]
      rfl
    rw [hcd]
    exact le_trans (min_le_left _ _) ((le_rowInnerDist_iff hn r₁).mp le_rfl j)
  · intro i j
    have hdiff : finSubMod n (L ⟨i.val + 1, by omega⟩ j) (L ⟨i.val, by omega⟩ j) =
        diffRow r₂ i := by
      ext
      simp only [L, rowProduct_apply, rowProductTable_def, finSubMod_val, fromDiffMatrices_val]
      rw [finFilter_lt_succ i.val i.isLt, Finset.sum_insert (by simp)]
      set A := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < i.val), (diffRow r₂ k).val
      set B := ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (diffRow r₁ k).val
      have hsum : s.val + ((diffRow r₂ i).val + A) + B =
          (s.val + A + B) + (diffRow r₂ i).val := by ring
      rw [hsum]
      exact mod_sub_add_step n (s.val + A + B) (diffRow r₂ i).val (by omega) (diffRow r₂ i).isLt
    have hcd : cyclicDist n (L ⟨i.val, by omega⟩ j) (L ⟨i.val + 1, by omega⟩ j) =
        cyclicDist n (r₂ ⟨i.val, by omega⟩) (r₂ ⟨i.val + 1, by omega⟩) := by
      rw [cyclicDist_comm, cyclicDist_def, cyclicDist_comm (n := n) (r₂ _), cyclicDist_def]
      have hneg1 : finSubMod n (L ⟨i.val, by omega⟩ j) (L ⟨i.val + 1, by omega⟩ j) =
          finNegMod n (finSubMod n (L ⟨i.val + 1, by omega⟩ j) (L ⟨i.val, by omega⟩ j)) :=
        (finNegMod_finSubMod n _ _).symm
      have hneg2 : finSubMod n (r₂ ⟨i.val, by omega⟩) (r₂ ⟨i.val + 1, by omega⟩) =
          finNegMod n (diffRow r₂ i) := (finNegMod_finSubMod n _ _).symm
      rw [hneg1, hneg2, hdiff]
      rfl
    rw [hcd]
    exact le_trans (min_le_right _ _) ((le_rowInnerDist_iff hn r₂).mp le_rfl i)

end MaxInnerDistance

/-! ### Theorem 1.2: Odd-Order Classification and `4n` Enumeration -/

section OddOrder

private lemma coprime_mid_odd (m : ℕ) (b : Bool) :
    Nat.Coprime (if b then m else m + 1) (2 * m + 1) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (m + 1) (2 * m + 1) ∣ 2 * (m + 1) - (2 * m + 1) :=
      Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left (m + 1) 2))
        (Nat.gcd_dvd_right _ _)
    have hsub : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
    rw [hsub] at hd1
    exact Nat.dvd_one.mp hd1
  · simp only [↓reduceIte]
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd m (2 * m + 1) ∣ (2 * m + 1) - 2 * m :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left m 2))
    have hsub : (2 * m + 1) - 2 * m = 1 := by omega
    rw [hsub] at hd1
    exact Nat.dvd_one.mp hd1

private lemma affine_mul_injective {m : ℕ} (b : Bool) (c : Fin (2 * m + 1)) :
    Function.Injective (fun j : Fin (2 * m + 1) ↦
      (⟨(c.val + (if b then m else m + 1) * j.val) % (2 * m + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1))) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only at hv
  set step := if b then m else m + 1
  have hcon : (c.val : ZMod (2 * m + 1)) + (step : ZMod (2 * m + 1)) * (j₁.val : ZMod (2 * m + 1)) =
      (c.val : ZMod (2 * m + 1)) + (step : ZMod (2 * m + 1)) * (j₂.val : ZMod (2 * m + 1)) := by
    have h1 : (((c.val + step * j₁.val) % (2 * m + 1) : ℕ) : ZMod (2 * m + 1)) =
        (((c.val + step * j₂.val) % (2 * m + 1) : ℕ) : ZMod (2 * m + 1)) := by rw [hv]
    simpa [ZMod.natCast_mod] using h1
  have hmul : (step : ZMod (2 * m + 1)) * (j₁.val : ZMod (2 * m + 1)) =
      (step : ZMod (2 * m + 1)) * (j₂.val : ZMod (2 * m + 1)) := add_left_cancel hcon
  have hu : IsUnit (step : ZMod (2 * m + 1)) :=
    (ZMod.isUnit_iff_coprime step (2 * m + 1)).mpr (coprime_mid_odd m b)
  have hj := hu.mul_left_cancel hmul
  have hjv : ZMod.val (j₁.val : ZMod (2 * m + 1)) = ZMod.val (j₂.val : ZMod (2 * m + 1)) := by
    rw [hj]
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j₁.isLt,
    Nat.mod_eq_of_lt j₂.isLt] at hjv
  exact Fin.ext hjv

/-- The linear affine Latin square `m_{i,j} = s + rStep * i + cStep * j (mod 2m + 1)` of odd
order `2m + 1` (`1 ≤ m`), where `rStep, cStep ∈ {m, m + 1}` (`±m mod (2m + 1)`). -/
def oddAffineSquare {m : ℕ} (_hm : 1 ≤ m) (s : Fin (2 * m + 1)) (rSign cSign : Bool) :
    LatinSquare (Fin (2 * m + 1)) where
  toFun i j :=
    ⟨(s.val + (if rSign then m else m + 1) * i.val +
      (if cSign then m else m + 1) * j.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  row_bijective i := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    let c : Fin (2 * m + 1) :=
      ⟨(s.val + (if rSign then m else m + 1) * i.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    have hinj := affine_mul_injective cSign c
    intro j₁ j₂ h
    apply hinj
    ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    dsimp only [c]
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  col_bijective j := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    let c : Fin (2 * m + 1) :=
      ⟨(s.val + (if cSign then m else m + 1) * j.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    have hinj := affine_mul_injective rSign c
    intro i₁ i₂ h
    apply hinj
    ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    dsimp only [c]
    have hswap1 : s.val + (if cSign then m else m + 1) * j.val +
        (if rSign then m else m + 1) * i₁.val =
        s.val + (if rSign then m else m + 1) * i₁.val +
          (if cSign then m else m + 1) * j.val := by ring
    have hswap2 : s.val + (if cSign then m else m + 1) * j.val +
        (if rSign then m else m + 1) * i₂.val =
        s.val + (if rSign then m else m + 1) * i₂.val +
          (if cSign then m else m + 1) * j.val := by ring
    rw [Nat.mod_add_mod, Nat.mod_add_mod, hswap1, hswap2]
    exact hv

/-- Evaluating `oddAffineSquare` at `(i, j)`. -/
@[simp, grind =] lemma oddAffineSquare_apply {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1))
    (rSign cSign : Bool) (i j : Fin (2 * m + 1)) :
    (oddAffineSquare hm s rSign cSign i j).val =
      (s.val + (if rSign then m else m + 1) * i.val +
        (if cSign then m else m + 1) * j.val) % (2 * m + 1) := rfl

/-- Every `oddAffineSquare hm s rSign cSign` has maximum inner distance `m`. -/
theorem oddAffineSquare_mem_MiD {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1)) (rSign cSign : Bool) :
    oddAffineSquare hm s rSign cSign ∈ MiD (2 * m + 1) := by
  rw [mem_MiD_iff, show (2 * m + 1 - 1) / 2 = m by omega]
  refine le_antisymm ?_ ?_
  · simpa [show (2 * m + 1 - 1) / 2 = m by omega] using
      innerDist_le_max (by omega) (oddAffineSquare hm s rSign cSign)
  · rw [le_innerDist_iff (by omega)]
    constructor
    · intro i j
      rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm]
      have hstep : (finSubMod (2 * m + 1)
          (oddAffineSquare hm s rSign cSign i ⟨j.val + 1, by omega⟩)
          (oddAffineSquare hm s rSign cSign i ⟨j.val, by omega⟩)).val =
          (if cSign then m else m + 1) := by
        simp only [finSubMod_val, oddAffineSquare_apply]
        have hadd : s.val + (if rSign then m else m + 1) * i.val +
            (if cSign then m else m + 1) * (j.val + 1) =
            (s.val + (if rSign then m else m + 1) * i.val +
              (if cSign then m else m + 1) * j.val) + (if cSign then m else m + 1) := by ring
        rw [hadd]
        exact mod_sub_add_step (2 * m + 1) _ _ (by omega) (by cases cSign <;> simp <;> omega)
      rw [hstep]
      cases cSign <;> simp
    · intro i j
      rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm]
      have hstep : (finSubMod (2 * m + 1)
          (oddAffineSquare hm s rSign cSign ⟨i.val + 1, by omega⟩ j)
          (oddAffineSquare hm s rSign cSign ⟨i.val, by omega⟩ j)).val =
          (if rSign then m else m + 1) := by
        simp only [finSubMod_val, oddAffineSquare_apply]
        have hadd : s.val + (if rSign then m else m + 1) * (i.val + 1) +
            (if cSign then m else m + 1) * j.val =
            (s.val + (if rSign then m else m + 1) * i.val +
              (if cSign then m else m + 1) * j.val) + (if rSign then m else m + 1) := by ring
        rw [hadd]
        exact mod_sub_add_step (2 * m + 1) _ _ (by omega) (by cases rSign <;> simp <;> omega)
      rw [hstep]
      cases rSign <;> simp

/-- There exists a Latin square of order `n ≥ 3` achieving the maximum inner distance
`⌊(n - 1) / 2⌋`. -/
theorem exists_mem_MiD_of_three_le {n : ℕ} (hn : 3 ≤ n) : (MiD n).Nonempty := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 ≤ m := by omega
    have hrow := isNormalMiDRow_evenMiDRow hm
    have h2m : m + m = 2 * m := by omega
    rw [h2m] at hn ⊢
    set r := evenMiDRow m hm
    set hd := (isLatinRow_iff_isValidDiffRow (by omega : 0 < 2 * m) r).mp hrow.1.1
    set L := rowProduct (by omega : 0 < 2 * m) ⟨0, by omega⟩ (diffRow r) (diffRow r) hd hd
    refine ⟨L, ?_⟩
    rw [mem_MiD_iff]
    refine le_antisymm (innerDist_le_max hn L) ?_
    have hge := rowProduct_innerDist_ge (by omega : 2 ≤ 2 * m) ⟨0, by omega⟩ r r hrow.1.1 hrow.1.1
    simpa [hrow.2] using hge
  · have hm : 1 ≤ m := by omega
    exact ⟨oddAffineSquare hm ⟨0, by omega⟩ true true, oddAffineSquare_mem_MiD hm _ _ _⟩

private lemma finSubMod_trans_add {n : ℕ} (a b c : Fin n) :
    finSubMod n c a = finAddMod n (finSubMod n b a) (finSubMod n c b) := by
  apply finAddMod_right_cancel (c := a)
  rw [finAddMod_finSubMod_cancel]
  rw [finAddMod_assoc, finAddMod_comm n (finSubMod n c b) a, ← finAddMod_assoc,
    finAddMod_finSubMod_cancel, finAddMod_comm, finAddMod_finSubMod_cancel]

/-- Every maximum inner distance Latin square of odd order `2m + 1` (`m ≥ 1`) is an
`oddAffineSquare`. -/
theorem mem_MiD_odd_iff {m : ℕ} (hm : 1 ≤ m) (L : LatinSquare (Fin (2 * m + 1))) :
    L ∈ MiD (2 * m + 1) ↔
      ∃ (s : Fin (2 * m + 1)) (rSign cSign : Bool), L = oddAffineSquare hm s rSign cSign := by
  constructor
  · intro hL
    rw [mem_MiD_iff, show (2 * m + 1 - 1) / 2 = m by omega] at hL
    have hge := hL.ge
    rw [le_innerDist_iff (by omega)] at hge
    have hrow_const : ∀ (i : Fin (2 * m + 1)) (j : Fin (2 * m)),
        horizDiff L.toFun i j = horizDiff L.toFun i ⟨0, by omega⟩ := by
      intro i j
      rcases j with ⟨jv, hjv⟩
      induction jv with
      | zero => rfl
      | succ k ih =>
        have h1 := hge.1 i ⟨k, by omega⟩
        have h2 := hge.1 i ⟨k + 1, hjv⟩
        rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at h1 h2
        have hsum := finSubMod_trans_add (L i ⟨k, by omega⟩) (L i ⟨k + 1, by omega⟩)
          (L i ⟨k + 2, by omega⟩)
        rcases h1 with h1m | h1m <;> rcases h2 with h2m | h2m
        · have heq : horizDiff L.toFun i ⟨k + 1, hjv⟩ = horizDiff L.toFun i ⟨k, by omega⟩ := by
            ext; simp only [horizDiff_apply]; rw [h1m, h2m]
          exact heq.trans (ih (by omega))
        · have h0 : (finSubMod (2 * m + 1) (L i ⟨k + 2, by omega⟩)
              (L i ⟨k, by omega⟩)).val = 0 := by
            rw [hsum, finAddMod_val, h1m, h2m, show m + (m + 1) = 2 * m + 1 by omega, Nat.mod_self]
          rw [finSubMod_val_eq_zero_iff] at h0
          have hinj := congrArg Fin.val ((L.row_bijective i).injective h0)
          dsimp only at hinj
          omega
        · have h0 : (finSubMod (2 * m + 1) (L i ⟨k + 2, by omega⟩)
              (L i ⟨k, by omega⟩)).val = 0 := by
            rw [hsum, finAddMod_val, h1m, h2m, show m + 1 + m = 2 * m + 1 by omega, Nat.mod_self]
          rw [finSubMod_val_eq_zero_iff] at h0
          have hinj := congrArg Fin.val ((L.row_bijective i).injective h0)
          dsimp only at hinj
          omega
        · have heq : horizDiff L.toFun i ⟨k + 1, hjv⟩ = horizDiff L.toFun i ⟨k, by omega⟩ := by
            ext; simp only [horizDiff_apply]; rw [h1m, h2m]
          exact heq.trans (ih (by omega))
    have hcol_const : ∀ (i : Fin (2 * m)) (j : Fin (2 * m + 1)),
        vertDiff L.toFun i j = vertDiff L.toFun ⟨0, by omega⟩ j := by
      intro i j
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero => rfl
      | succ k ih =>
        have h1 := hge.2 ⟨k, by omega⟩ j
        have h2 := hge.2 ⟨k + 1, hiv⟩ j
        rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at h1 h2
        have hsum := finSubMod_trans_add (L ⟨k, by omega⟩ j) (L ⟨k + 1, by omega⟩ j)
          (L ⟨k + 2, by omega⟩ j)
        rcases h1 with h1m | h1m <;> rcases h2 with h2m | h2m
        · have heq : vertDiff L.toFun ⟨k + 1, hiv⟩ j = vertDiff L.toFun ⟨k, by omega⟩ j := by
            ext; simp only [vertDiff_apply]; rw [h1m, h2m]
          exact heq.trans (ih (by omega))
        · have h0 : (finSubMod (2 * m + 1) (L ⟨k + 2, by omega⟩ j)
              (L ⟨k, by omega⟩ j)).val = 0 := by
            rw [hsum, finAddMod_val, h1m, h2m, show m + (m + 1) = 2 * m + 1 by omega, Nat.mod_self]
          rw [finSubMod_val_eq_zero_iff] at h0
          have hinj := congrArg Fin.val ((L.col_bijective j).injective h0)
          dsimp only at hinj
          omega
        · have h0 : (finSubMod (2 * m + 1) (L ⟨k + 2, by omega⟩ j)
              (L ⟨k, by omega⟩ j)).val = 0 := by
            rw [hsum, finAddMod_val, h1m, h2m, show m + 1 + m = 2 * m + 1 by omega, Nat.mod_self]
          rw [finSubMod_val_eq_zero_iff] at h0
          have hinj := congrArg Fin.val ((L.col_bijective j).injective h0)
          dsimp only at hinj
          omega
        · have heq : vertDiff L.toFun ⟨k + 1, hiv⟩ j = vertDiff L.toFun ⟨k, by omega⟩ j := by
            ext; simp only [vertDiff_apply]; rw [h1m, h2m]
          exact heq.trans (ih (by omega))
    have hcomp : ∀ (i : Fin (2 * m)) (j : Fin (2 * m)),
        finAddMod (2 * m + 1) (horizDiff L.toFun ⟨i.val, by omega⟩ j)
          (vertDiff L.toFun i ⟨j.val + 1, by omega⟩) =
        finAddMod (2 * m + 1) (vertDiff L.toFun i ⟨j.val, by omega⟩)
          (horizDiff L.toFun ⟨i.val + 1, by omega⟩ j) := by
      intro i j
      have h1 := finSubMod_trans_add (L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        (L ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩) (L ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
      have h2 := finSubMod_trans_add (L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        (L ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩) (L ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
      exact h1.symm.trans h2
    have hrow_all : ∀ i : Fin (2 * m + 1),
        horizDiff L.toFun i ⟨0, by omega⟩ = horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro i
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero => rfl
      | succ k ih =>
        have hk : k < 2 * m := by omega
        have heq_step : horizDiff L.toFun ⟨k + 1, hiv⟩ ⟨0, by omega⟩ =
            horizDiff L.toFun ⟨k, by omega⟩ ⟨0, by omega⟩ := by
          have hc0 := hcomp ⟨k, hk⟩ ⟨0, by omega⟩
          have hc1 := hcomp ⟨k, hk⟩ ⟨1, by omega⟩
          simp only [hrow_const] at hc0 hc1
          set c0 := horizDiff L.toFun ⟨k, by omega⟩ ⟨0, by omega⟩
          set c1 := horizDiff L.toFun ⟨k + 1, hiv⟩ ⟨0, by omega⟩
          set v0 := vertDiff L.toFun ⟨k, hk⟩ ⟨0, by omega⟩
          set v1 := vertDiff L.toFun ⟨k, hk⟩ ⟨1, by omega⟩
          set v2 := vertDiff L.toFun ⟨k, hk⟩ ⟨2, by omega⟩
          have hv_mem0 : v0.val = m ∨ v0.val = m + 1 := by
            have := hge.2 ⟨k, hk⟩ ⟨0, by omega⟩
            rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at this; exact this
          have hv_mem1 : v1.val = m ∨ v1.val = m + 1 := by
            have := hge.2 ⟨k, hk⟩ ⟨1, by omega⟩
            rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at this; exact this
          have hv_mem2 : v2.val = m ∨ v2.val = m + 1 := by
            have := hge.2 ⟨k, hk⟩ ⟨2, by omega⟩
            rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at this; exact this
          have hc_mem0 : c0.val = m ∨ c0.val = m + 1 := by
            have := hge.1 ⟨k, by omega⟩ ⟨0, by omega⟩
            rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at this; exact this
          have hc_mem1 : c1.val = m ∨ c1.val = m + 1 := by
            have := hge.1 ⟨k + 1, hiv⟩ ⟨0, by omega⟩
            rw [cyclicDist_comm, le_cyclicDist_odd_mid_iff hm] at this; exact this
          have hcontra_12 : c0.val = m → c1.val = m + 1 → False := by
            intro h0a h1b
            have hsub0 : v0 = finSubMod (2 * m + 1) (finAddMod (2 * m + 1) c0 v1) c1 := by
              rw [hc0, finSubMod_finAddMod_cancel]
            have hsub1 : v1 = finSubMod (2 * m + 1) (finAddMod (2 * m + 1) c0 v2) c1 := by
              rw [hc1, finSubMod_finAddMod_cancel]
            have hstep0 : v0.val = (v1.val + 2 * m) % (2 * m + 1) := by
              have hval := congrArg Fin.val hsub0
              simp only [finSubMod_val, finAddMod_val, h0a, h1b] at hval
              have hrw : (m + v1.val) % (2 * m + 1) + (2 * m + 1) - (m + 1) =
                  (m + v1.val) % (2 * m + 1) + m := by omega
              rw [hrw, Nat.mod_add_mod] at hval
              have hrw2 : m + v1.val + m = v1.val + 2 * m := by ring
              rw [hrw2] at hval
              exact hval
            have hstep1 : v1.val = (v2.val + 2 * m) % (2 * m + 1) := by
              have hval := congrArg Fin.val hsub1
              simp only [finSubMod_val, finAddMod_val, h0a, h1b] at hval
              have hrw : (m + v2.val) % (2 * m + 1) + (2 * m + 1) - (m + 1) =
                  (m + v2.val) % (2 * m + 1) + m := by omega
              rw [hrw, Nat.mod_add_mod] at hval
              have hrw2 : m + v2.val + m = v2.val + 2 * m := by ring
              rw [hrw2] at hval
              exact hval
            rcases hv_mem2 with h2a | h2b
            · rw [h2a] at hstep1
              have hv1_eq : v1.val = m - 1 := by
                have hrw : m + 2 * m = (m - 1) + (2 * m + 1) := by omega
                have hlt : m - 1 < 2 * m + 1 := by omega
                rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hstep1
                exact hstep1
              rcases hv_mem1 with h1v | h1v <;> omega
            · rw [h2b] at hstep1
              have hv1_eq : v1.val = m := by
                have hrw : (m + 1) + 2 * m = m + (2 * m + 1) := by omega
                rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m < 2 * m + 1)] at hstep1
                exact hstep1
              rw [hv1_eq] at hstep0
              have hv0_eq : v0.val = m - 1 := by
                have hrw : m + 2 * m = (m - 1) + (2 * m + 1) := by omega
                have hlt : m - 1 < 2 * m + 1 := by omega
                rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hstep0
                exact hstep0
              rcases hv_mem0 with h0v | h0v <;> omega
          have hcontra_21 : c0.val = m + 1 → c1.val = m → False := by
            intro h0b h1a
            have hsub0 : v0 = finSubMod (2 * m + 1) (finAddMod (2 * m + 1) c0 v1) c1 := by
              rw [hc0, finSubMod_finAddMod_cancel]
            have hsub1 : v1 = finSubMod (2 * m + 1) (finAddMod (2 * m + 1) c0 v2) c1 := by
              rw [hc1, finSubMod_finAddMod_cancel]
            have hstep0 : v0.val = (v1.val + 1) % (2 * m + 1) := by
              have hval := congrArg Fin.val hsub0
              simp only [finSubMod_val, finAddMod_val, h0b, h1a] at hval
              have hrw : (m + 1 + v1.val) % (2 * m + 1) + (2 * m + 1) - m =
                  (m + 1 + v1.val) % (2 * m + 1) + (m + 1) := by omega
              rw [hrw, Nat.mod_add_mod] at hval
              have hrw2 : m + 1 + v1.val + (m + 1) = (v1.val + 1) + (2 * m + 1) := by ring
              rw [hrw2, Nat.add_mod_right] at hval
              exact hval
            have hstep1 : v1.val = (v2.val + 1) % (2 * m + 1) := by
              have hval := congrArg Fin.val hsub1
              simp only [finSubMod_val, finAddMod_val, h0b, h1a] at hval
              have hrw : (m + 1 + v2.val) % (2 * m + 1) + (2 * m + 1) - m =
                  (m + 1 + v2.val) % (2 * m + 1) + (m + 1) := by omega
              rw [hrw, Nat.mod_add_mod] at hval
              have hrw2 : m + 1 + v2.val + (m + 1) = (v2.val + 1) + (2 * m + 1) := by ring
              rw [hrw2, Nat.add_mod_right] at hval
              exact hval
            rcases hv_mem2 with h2a | h2b
            · rw [h2a, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)] at hstep1
              have hv1_eq : v1.val = m + 1 := hstep1
              rw [hv1_eq] at hstep0
              by_cases hm1 : m = 1
              · subst hm1
                simp only [show (1 + 1 + 1) % (2 * 1 + 1) = 0 by decide] at hstep0
                rcases hv_mem0 with h0v | h0v <;> omega
              · rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < 2 * m + 1)] at hstep0
                rcases hv_mem0 with h0v | h0v <;> omega
            · by_cases hm1 : m = 1
              · subst hm1
                rw [h2b] at hstep1
                simp only [show (1 + 1 + 1) % (2 * 1 + 1) = 0 by decide] at hstep1
                rcases hv_mem1 with h1v | h1v <;> omega
              · rw [h2b, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < 2 * m + 1)] at hstep1
                rcases hv_mem1 with h1v | h1v <;> omega
          rcases hc_mem0 with h0a | h0b <;> rcases hc_mem1 with h1a | h1b
          · ext; rw [h0a, h1a]
          · exact False.elim (hcontra_12 h0a h1b)
          · exact False.elim (hcontra_21 h0b h1a)
          · ext; rw [h0b, h1b]
        exact heq_step.trans (ih (by omega))
    set s := L ⟨0, by omega⟩ ⟨0, by omega⟩
    have hc_mem := (le_cyclicDist_odd_mid_iff hm _ _).mp
      (cyclicDist_comm (2 * m + 1) _ _ ▸ hge.1 ⟨0, by omega⟩ ⟨0, by omega⟩)
    have hr_mem := (le_cyclicDist_odd_mid_iff hm _ _).mp
      (cyclicDist_comm (2 * m + 1) _ _ ▸ hge.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
    set cVal := (horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩).val
    set rVal := (vertDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩).val
    refine ⟨s, decide (rVal = m), decide (cVal = m), ?_⟩
    apply LatinSquare.ext
    intro i j
    have hrow_step : ∀ (i₀ : Fin (2 * m + 1)) (k : ℕ) (hk : k < 2 * m + 1),
        (L i₀ ⟨k, hk⟩).val = ((L i₀ ⟨0, by omega⟩).val + cVal * k) % (2 * m + 1) := by
      intro i₀ k hk
      induction k with
      | zero =>
        rw [mul_zero, add_zero, Nat.mod_eq_of_lt (L i₀ ⟨0, by omega⟩).isLt]
      | succ t iht =>
        have hd : finSubMod (2 * m + 1) (L i₀ ⟨t + 1, hk⟩) (L i₀ ⟨t, by omega⟩) =
            horizDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [← hrow_all i₀, ← hrow_const i₀ ⟨t, by omega⟩]; rfl
        have hadd := congrArg (fun x ↦ (finAddMod (2 * m + 1) x (L i₀ ⟨t, by omega⟩)).val) hd
        rw [finAddMod_finSubMod_cancel] at hadd
        rw [hadd, finAddMod_val, iht (by omega)]
        rw [Nat.add_comm cVal, Nat.mod_add_mod, Nat.mul_add, Nat.mul_one]
        congr 1; ring
    have hcol_step : ∀ (k : ℕ) (hk : k < 2 * m + 1),
        (L ⟨k, hk⟩ ⟨0, by omega⟩).val = (s.val + rVal * k) % (2 * m + 1) := by
      intro k hk
      induction k with
      | zero =>
        rw [mul_zero, add_zero, Nat.mod_eq_of_lt s.isLt]
      | succ t iht =>
        have hd : finSubMod (2 * m + 1) (L ⟨t + 1, hk⟩ ⟨0, by omega⟩)
            (L ⟨t, by omega⟩ ⟨0, by omega⟩) =
            vertDiff L.toFun ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [← hcol_const ⟨t, by omega⟩ ⟨0, by omega⟩]; rfl
        have hadd := congrArg (fun x ↦ (finAddMod (2 * m + 1) x
          (L ⟨t, by omega⟩ ⟨0, by omega⟩)).val) hd
        rw [finAddMod_finSubMod_cancel] at hadd
        rw [hadd, finAddMod_val, iht (by omega)]
        rw [Nat.add_comm rVal, Nat.mod_add_mod, Nat.mul_add, Nat.mul_one]
        congr 1; ring
    ext
    simp only [oddAffineSquare_apply]
    rw [hrow_step i j.val j.isLt, hcol_step i.val i.isLt, Nat.mod_add_mod]
    have h_if_r : (if decide (rVal = m) = true then m else m + 1) = rVal := by
      rcases hr_mem with hr1 | hr2
      · have hr1' : rVal = m := hr1
        simp [hr1']
      · have hr2' : rVal = m + 1 := hr2
        simp [hr2']
    have h_if_c : (if decide (cVal = m) = true then m else m + 1) = cVal := by
      rcases hc_mem with hc1 | hc2
      · have hc1' : cVal = m := hc1
        simp [hc1']
      · have hc2' : cVal = m + 1 := hc2
        simp [hc2']
    rw [h_if_r, h_if_c, Nat.add_assoc]
  · rintro ⟨s, rSign, cSign, rfl⟩
    exact oddAffineSquare_mem_MiD hm s rSign cSign

/-- Distinct triples `(s, rSign, cSign)` produce distinct `oddAffineSquare`s. -/
theorem oddAffineSquare_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun p : Fin (2 * m + 1) × Bool × Bool ↦
      oddAffineSquare hm p.1 p.2.1 p.2.2) := by
  rintro ⟨s₁, r₁, c₁⟩ ⟨s₂, r₂, c₂⟩ h
  have h00 : (oddAffineSquare hm s₁ r₁ c₁ ⟨0, by omega⟩ ⟨0, by omega⟩).val =
      (oddAffineSquare hm s₂ r₂ c₂ ⟨0, by omega⟩ ⟨0, by omega⟩).val :=
    congrArg (fun L ↦ (L ⟨0, by omega⟩ ⟨0, by omega⟩).val) h
  dsimp only [oddAffineSquare_apply] at h00
  simp only [mul_zero, add_zero, Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at h00
  have hs : s₁ = s₂ := Fin.ext h00
  subst hs
  have hr : r₁ = r₂ := by
    have hstep : ∀ b : Bool, (finSubMod (2 * m + 1)
        (oddAffineSquare hm s₁ b c₁ ⟨1, by omega⟩ ⟨0, by omega⟩) s₁).val =
        if b then m else m + 1 := by
      intro b
      simp only [finSubMod_val, oddAffineSquare_apply, mul_one, mul_zero, add_zero]
      have hmod := mod_sub_add_step (2 * m + 1) s₁.val (if b then m else m + 1) (by omega)
        (by cases b <;> simp <;> omega)
      simpa only [Nat.mod_eq_of_lt s₁.isLt] using hmod
    have h1 := hstep r₁
    have h2 := hstep r₂
    have heq : oddAffineSquare hm s₁ r₁ c₁ ⟨1, by omega⟩ ⟨0, by omega⟩ =
        oddAffineSquare hm s₁ r₂ c₂ ⟨1, by omega⟩ ⟨0, by omega⟩ :=
      congrArg (fun L ↦ L ⟨1, by omega⟩ ⟨0, by omega⟩) h
    have heq2 : oddAffineSquare hm s₁ r₂ c₂ ⟨1, by omega⟩ ⟨0, by omega⟩ =
        oddAffineSquare hm s₁ r₂ c₁ ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      ext; simp [oddAffineSquare_apply]
    rw [heq, heq2, h2] at h1
    cases r₁ <;> cases r₂ <;> simp at h1 ⊢
  have hc : c₁ = c₂ := by
    have hstep : ∀ b : Bool, (finSubMod (2 * m + 1)
        (oddAffineSquare hm s₁ r₁ b ⟨0, by omega⟩ ⟨1, by omega⟩) s₁).val =
        if b then m else m + 1 := by
      intro b
      simp only [finSubMod_val, oddAffineSquare_apply, mul_one, mul_zero, add_zero]
      have hmod := mod_sub_add_step (2 * m + 1) s₁.val (if b then m else m + 1) (by omega)
        (by cases b <;> simp <;> omega)
      simpa only [Nat.mod_eq_of_lt s₁.isLt] using hmod
    have h1 := hstep c₁
    have h2 := hstep c₂
    have heq : oddAffineSquare hm s₁ r₁ c₁ ⟨0, by omega⟩ ⟨1, by omega⟩ =
        oddAffineSquare hm s₁ r₁ c₂ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have h' := congrArg (fun L ↦ L ⟨0, by omega⟩ ⟨1, by omega⟩) h
      simpa only [hr] using h'
    rw [heq, h2] at h1
    cases c₁ <;> cases c₂ <;> simp at h1 ⊢
  subst hr; subst hc; rfl

/-- For odd order `n = 2 * m + 1` (`1 ≤ m`), `|MiD(n)| = 4 * n`. -/
theorem natCard_MiD_odd {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (MiD (2 * m + 1)) = 4 * (2 * m + 1) := by
  have hequiv : (Fin (2 * m + 1) × Bool × Bool) ≃ MiD (2 * m + 1) :=
    Equiv.ofBijective
      (fun p ↦ ⟨oddAffineSquare hm p.1 p.2.1 p.2.2, oddAffineSquare_mem_MiD hm p.1 p.2.1 p.2.2⟩)
      ⟨fun p q h ↦ oddAffineSquare_injective hm (congrArg Subtype.val h), fun ⟨L, hL⟩ ↦ by
        obtain ⟨s, rSign, cSign, rfl⟩ := (mem_MiD_odd_iff hm L).mp hL
        exact ⟨(s, rSign, cSign), rfl⟩⟩
  rw [← Nat.card_congr hequiv, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Odd-order `4n` enumeration stated directly for `{n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)`. -/
theorem natCard_MiD_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) : Nat.card (MiD n) = 4 * n := by
  rcases hodd with ⟨m, rfl⟩
  exact natCard_MiD_odd (by omega)

end OddOrder

/-! ### Section 2.1: Addition Equivalence and Distance Interpolation -/

section AdditionAndInterpolation

/-- Two Latin squares are addition-equivalent if one is an addition shift `addShift L i` of the
other. -/
def addEquiv {n : ℕ} (L₁ L₂ : LatinSquare (Fin n)) : Prop :=
  ∃ i : Fin n, L₂ = addShift L₁ i

/-- Characterization of `addEquiv`. -/
@[simp, grind =] lemma addEquiv_iff {n : ℕ} {L₁ L₂ : LatinSquare (Fin n)} :
    addEquiv L₁ L₂ ↔ ∃ i : Fin n, L₂ = addShift L₁ i := Iff.rfl

/-- Addition is an equivalence relation on `LatinSquare (Fin n)` (`0 < n`). -/
theorem equivalence_addEquiv {n : ℕ} (hn : 0 < n) : Equivalence (addEquiv (n := n)) where
  refl L := ⟨⟨0, hn⟩, (addShift_zero hn L).symm⟩
  symm := by
    rintro L₁ L₂ ⟨i, rfl⟩
    refine ⟨finNegMod n i, ?_⟩
    rw [addShift_addShift]
    have h0 : finAddMod n i (finNegMod n i) = ⟨0, hn⟩ := by
      rw [← finSubMod_eq_finAddMod_finNegMod]
      ext; exact finSubMod_self i
    rw [h0, addShift_zero]
  trans := by
    rintro L₁ L₂ L₃ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨finAddMod n i j, addShift_addShift L₁ i j⟩

/-- `LS n k` is in bijection with normalized squares in `LS n k` (top-left entry `0`) times
`Fin n`. -/
def lsEquivNormalProd {n k : ℕ} (hn : 0 < n) :
    {L : LatinSquare (Fin n) // L ∈ LS n k ∧ L ⟨0, hn⟩ ⟨0, hn⟩ = ⟨0, hn⟩} × Fin n ≃ LS n k where
  toFun p := ⟨addShift p.1.1 p.2, by
    rw [mem_LS_iff, innerDist_addShift]
    exact p.1.2.1⟩
  invFun L :=
    (⟨addShift L.1 (finNegMod n (L.1 ⟨0, hn⟩ ⟨0, hn⟩)), by
      refine ⟨?_, ?_⟩
      · rw [mem_LS_iff, innerDist_addShift]; exact L.2
      · simp only [addShift_apply]
        rw [← finSubMod_eq_finAddMod_finNegMod]
        ext; exact finSubMod_self _⟩,
      L.1 ⟨0, hn⟩ ⟨0, hn⟩)
  left_inv p := by
    rcases p with ⟨⟨L, hLk, hL0⟩, s⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [addShift_addShift]
      have h0 : finAddMod n s (finNegMod n (addShift L s ⟨0, hn⟩ ⟨0, hn⟩)) = ⟨0, hn⟩ := by
        simp only [addShift_apply, hL0, zero_finAddMod]
        rw [← finSubMod_eq_finAddMod_finNegMod]
        ext; exact finSubMod_self s
      rw [h0, addShift_zero]
    · simp [addShift_apply, hL0]
  right_inv L := by
    apply Subtype.ext
    dsimp only
    rw [addShift_addShift]
    have h0 : finAddMod n (finNegMod n (L.1 ⟨0, hn⟩ ⟨0, hn⟩)) (L.1 ⟨0, hn⟩ ⟨0, hn⟩) =
        ⟨0, hn⟩ := by
      rw [finAddMod_comm, ← finSubMod_eq_finAddMod_finNegMod]
      ext; exact finSubMod_self _
    rw [h0, addShift_zero]

/-- Cardinality of `LS n k` factors as `n` times the number of normalized squares in `LS n k`. -/
theorem natCard_LS_eq_mul_normal {n k : ℕ} (hn : 0 < n) :
    Nat.card (LS n k) =
      n * Nat.card {L : LatinSquare (Fin n) // L ∈ LS n k ∧ L ⟨0, hn⟩ ⟨0, hn⟩ = ⟨0, hn⟩} := by
  rw [← Nat.card_congr (lsEquivNormalProd hn), Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin, mul_comm]

/-- `n` divides `|LS(n, k)|` for every `0 < n` and `k`. -/
theorem dvd_natCard_LS {n k : ℕ} (hn : 0 < n) : n ∣ Nat.card (LS n k) :=
  ⟨_, natCard_LS_eq_mul_normal hn⟩

/-- For any symbol `x` and cell `(i, j)`, `LS n k` is nonempty iff it contains a Latin square with
entry `x` at `(i, j)`. -/
theorem exists_mem_LS_at_iff {n k : ℕ} (x i j : Fin n) :
    (LS n k).Nonempty ↔ ∃ L ∈ LS n k, L i j = x := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨addShift L (finSubMod n x (L i j)), ?_, ?_⟩
    · simpa [mem_LS_iff] using hL
    · simp only [addShift_apply]
      rw [finAddMod_comm, finAddMod_finSubMod_cancel]
  · rintro ⟨L, hL, _⟩; exact ⟨L, hL⟩

/-- If a set `X` of Latin squares of order `n ≥ 2` is closed under symbol permutation and contains
a square `L₀`, then `X` contains a square of inner distance `k` for every `1 ≤ k ≤ innerDist L₀`.
-/
theorem exists_mem_of_symbolPerm_closed {n : ℕ} (hn : 2 ≤ n)
    (X : Set (LatinSquare (Fin n)))
    (hclosed : ∀ (σ : Equiv.Perm (Fin n)) {L : LatinSquare (Fin n)}, L ∈ X → symbolPerm σ L ∈ X)
    {L₀ : LatinSquare (Fin n)} (hL₀ : L₀ ∈ X) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_le : k ≤ innerDist L₀) :
    ∃ L ∈ X, innerDist L = k := by
  suffices hstep : ∀ (m : ℕ) (L : LatinSquare (Fin n)), L ∈ X → innerDist L = m → 1 < m →
      ∃ L' ∈ X, innerDist L' = m - 1 by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le
    induction d generalizing L₀ with
    | zero => exact ⟨L₀, hL₀, by omega⟩
    | succ t ih =>
      have hm1 : 1 < innerDist L₀ := by omega
      obtain ⟨L₁, hL₁, hdist₁⟩ := hstep (innerDist L₀) L₀ hL₀ rfl hm1
      exact ih hL₁ (by omega) (by omega)
  intro m L hL hdist hm
  have hm_le_half : m ≤ n / 2 := by
    rw [← hdist]
    have hadj : rectAdj ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))
        ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) := Or.inl ⟨rfl, Or.inl rfl⟩
    exact (innerDist_le_of_adj L hadj).trans (cyclicDist_le_half _ _ _)
  have hn4 : 4 ≤ n := by omega
  obtain ⟨_, p, q, hpq, hpq_dist⟩ := (innerDist_eq_iff hn L).mp hdist
  have hdiff : (finSubMod n (L q.1 q.2) (L p.1 p.2)).val = m ∨
      (finSubMod n (L p.1 p.2) (L q.1 q.2)).val = m := by
    rw [cyclicDist_def] at hpq_dist
    rcases min_choice (finSubMod n (L p.1 p.2) (L q.1 q.2)).val
        (finSubMod n (L q.1 q.2) (L p.1 p.2)).val with h | h
    · exact Or.inr (h ▸ hpq_dist)
    · exact Or.inl (h ▸ hpq_dist)
  have hex : ∃ p' q' : Fin n × Fin n, rectAdj p' q' ∧
      (finSubMod n (L q'.1 q'.2) (L p'.1 p'.2)).val = m := by
    rcases hdiff with h1 | h2
    · exact ⟨p, q, hpq, h1⟩
    · exact ⟨q, p, rectAdj_symm hpq, h2⟩
  rcases hex with ⟨p', q', hp'q', hp'q'_sub⟩
  set shift : Fin n := finNegMod n (L p'.1 p'.2)
  set L₁ : LatinSquare (Fin n) := addShift L shift
  have hL₁_mem : L₁ ∈ X := hclosed (addPerm n shift) hL
  have hL₁_dist : innerDist L₁ = m := by rw [innerDist_addShift, hdist]
  have hLp' : L₁ p'.1 p'.2 = ⟨0, by omega⟩ := by
    simp only [L₁, addShift_apply, shift]
    rw [← finSubMod_eq_finAddMod_finNegMod]
    ext; exact finSubMod_self _
  have hLq' : L₁ q'.1 q'.2 = ⟨m, by omega⟩ := by
    have hsub : finSubMod n (L₁ q'.1 q'.2) (L₁ p'.1 p'.2) = ⟨m, by omega⟩ := by
      ext
      simp only [L₁, addShift_apply, finSubMod_finAddMod_right]
      exact hp'q'_sub
    rw [hLp', finSubMod_zero] at hsub
    exact hsub
  set σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  set M : LatinSquare (Fin n) := symbolPerm σ L₁
  refine ⟨M, hclosed σ hL₁_mem, ?_⟩
  rw [innerDist_eq_iff hn]
  constructor
  · rw [innerDist_def,
      le_rectInnerDist_iff ((rectAdjPairs_nonempty_iff n n).mpr (Or.inl ⟨by omega, by omega⟩))]
    intro u v huv
    have huv_dist : m ≤ cyclicDist n (L₁ u.1 u.2) (L₁ v.1 v.2) := by
      rw [← hL₁_dist]; exact innerDist_le_of_adj L₁ huv
    set y₁ := L₁ u.1 u.2
    set y₂ := L₁ v.1 v.2
    change m - 1 ≤ cyclicDist n (σ y₁) (σ y₂)
    have h01 : cyclicDist n ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      rw [cyclicDist_def]
      have h10 : (finSubMod n ⟨0, by omega⟩ ⟨1, by omega⟩).val = n - 1 := by
        simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have h01' : (finSubMod n ⟨1, by omega⟩ ⟨0, by omega⟩).val = 1 := by
        simp [finSubMod_zero]
      rw [h10, h01']; omega
    have hnot01 : ¬ (y₁ = ⟨0, by omega⟩ ∧ y₂ = ⟨1, by omega⟩) ∧
        ¬ (y₁ = ⟨1, by omega⟩ ∧ y₂ = ⟨0, by omega⟩) := by
      constructor
      · rintro ⟨hy1, hy2⟩; rw [hy1, hy2, h01] at huv_dist; omega
      · rintro ⟨hy1, hy2⟩; rw [hy1, hy2, cyclicDist_comm, h01] at huv_dist; omega
    have hswap0 : ∀ (a b : Fin n), a = ⟨0, by omega⟩ → b ≠ ⟨0, by omega⟩ →
        b ≠ ⟨1, by omega⟩ → m ≤ cyclicDist n a b → m - 1 ≤ cyclicDist n (σ a) (σ b) := by
      intro a b ha hb0 hb1 hdist_ab
      subst ha
      have hσa : σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
      have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hb1
      rw [hσa, hσb, le_cyclicDist_iff (by omega : 1 ≤ m - 1)]
      rw [le_cyclicDist_iff (by omega : 1 ≤ m)] at hdist_ab
      have hbge : 2 ≤ b.val := by
        have h0' : b.val ≠ 0 := fun hv ↦ hb0 (Fin.ext hv)
        have h1' : b.val ≠ 1 := fun hv ↦ hb1 (Fin.ext hv)
        omega
      have hblt := b.isLt
      have hb_val : (finSubMod n ⟨0, by omega⟩ b).val = n - b.val := by
        simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : n - b.val < n)]
      rw [hb_val] at hdist_ab
      have hsub : (finSubMod n ⟨1, by omega⟩ b).val = 1 + n - b.val := by
        simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : 1 + n - b.val < n)]
      rw [hsub]; omega
    have hswap1 : ∀ (a b : Fin n), a = ⟨1, by omega⟩ → b ≠ ⟨0, by omega⟩ →
        b ≠ ⟨1, by omega⟩ → m ≤ cyclicDist n a b → m - 1 ≤ cyclicDist n (σ a) (σ b) := by
      intro a b ha hb0 hb1 hdist_ab
      subst ha
      have hσa : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
      have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hb1
      rw [hσa, hσb, le_cyclicDist_iff (by omega : 1 ≤ m - 1)]
      rw [le_cyclicDist_iff (by omega : 1 ≤ m)] at hdist_ab
      have hbge : 2 ≤ b.val := by
        have h0' : b.val ≠ 0 := fun hv ↦ hb0 (Fin.ext hv)
        have h1' : b.val ≠ 1 := fun hv ↦ hb1 (Fin.ext hv)
        omega
      have hblt := b.isLt
      have hsub1 : (finSubMod n ⟨1, by omega⟩ b).val = 1 + n - b.val := by
        simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : 1 + n - b.val < n)]
      have hsub0 : (finSubMod n ⟨0, by omega⟩ b).val = n - b.val := by
        simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : n - b.val < n)]
      rw [hsub1] at hdist_ab
      rw [hsub0]; omega
    by_cases h10' : y₁ = ⟨0, by omega⟩
    · exact hswap0 y₁ y₂ h10' (fun h ↦ by rw [h10', h] at huv_dist; simp at huv_dist; omega)
        (fun h ↦ hnot01.1 ⟨h10', h⟩) huv_dist
    · by_cases h11' : y₁ = ⟨1, by omega⟩
      · exact hswap1 y₁ y₂ h11' (fun h ↦ hnot01.2 ⟨h11', h⟩)
          (fun h ↦ by rw [h11', h] at huv_dist; simp at huv_dist; omega) huv_dist
      · by_cases h20' : y₂ = ⟨0, by omega⟩
        · rw [cyclicDist_comm]
          exact hswap0 y₂ y₁ h20' h10' h11' (cyclicDist_comm n y₁ y₂ ▸ huv_dist)
        · by_cases h21' : y₂ = ⟨1, by omega⟩
          · rw [cyclicDist_comm]
            exact hswap1 y₂ y₁ h21' h10' h11' (cyclicDist_comm n y₁ y₂ ▸ huv_dist)
          · rw [Equiv.swap_apply_of_ne_of_ne h10' h11',
              Equiv.swap_apply_of_ne_of_ne h20' h21']
            omega
  · refine ⟨p', q', hp'q', ?_⟩
    have hm_ne0 : (⟨m, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; omega
    have hm_ne1 : (⟨m, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; omega
    have hMp' : M p'.1 p'.2 = ⟨1, by omega⟩ := by
      simp only [M, symbolPerm_apply, hLp', σ, Equiv.swap_apply_left]
    have hMq' : M q'.1 q'.2 = ⟨m, by omega⟩ := by
      simp only [M, symbolPerm_apply, hLq', σ, Equiv.swap_apply_of_ne_of_ne hm_ne0 hm_ne1]
    rw [hMp', hMq', cyclicDist_comm, cyclicDist_def]
    have h1 : (finSubMod n ⟨m, by omega⟩ ⟨1, by omega⟩).val = m - 1 := by
      simp only [finSubMod_val]
      rw [show m + n - 1 = (m - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m - 1 < n)]
    have h2 : (finSubMod n ⟨1, by omega⟩ ⟨m, by omega⟩).val = 1 + n - m := by
      simp only [finSubMod_val, Nat.mod_eq_of_lt (by omega : 1 + n - m < n)]
    rw [h1, h2]
    omega

/-- For all `n ≥ 3` and `1 ≤ k ≤ ⌊(n - 1) / 2⌋`, there exists a Latin square of order `n` and inner
distance `k`. -/
theorem exists_LS_of_le_max {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ (n - 1) / 2) :
    (LS n k).Nonempty := by
  obtain ⟨L₀, hL₀⟩ := exists_mem_MiD_of_three_le hn
  rw [mem_MiD_iff] at hL₀
  obtain ⟨L, _, hLk⟩ := exists_mem_of_symbolPerm_closed (by omega) Set.univ
    (fun _ _ _ ↦ trivial) (Set.mem_univ L₀) hk1 (hL₀ ▸ hkm)
  exact ⟨L, hLk⟩

/-- Every Latin square `L` of order `n ≥ 2` is isotopic (via symbol permutation) to a Latin square
of every inner distance `1 ≤ k ≤ innerDist L`. -/
theorem exists_isotopic_LS_of_le {n k : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n))
    (hk1 : 1 ≤ k) (hkm : k ≤ innerDist L) :
    ∃ L' : LatinSquare (Fin n), L.Isotopic L' ∧ innerDist L' = k := by
  have hclosed : ∀ (σ : Equiv.Perm (Fin n)) {M : LatinSquare (Fin n)},
      L.Isotopic M → L.Isotopic (symbolPerm σ M) := fun σ _ hM ↦
    hM.trans (isotopic_symbolPerm σ _)
  exact exists_mem_of_symbolPerm_closed hn {M | L.Isotopic M} hclosed (Isotopic.refl L) hk1 hkm

end AdditionAndInterpolation

end Papers.arxiv_2112_13912
