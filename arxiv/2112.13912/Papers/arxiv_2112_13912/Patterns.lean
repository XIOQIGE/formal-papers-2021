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

public import Papers.arxiv_2112_13912.ExtDiffRows

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Interval Sums and Disallowed Patterns in Extended Difference Rows

Lean 4 formalization of the interval-sum validity criterion and Lemma 3.2 (disallowed contiguous
patterns in maximum-inner-distance extended difference rows) of Omar Aceval Garcia, *On the
Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`):

- Interval-sum formula for `diffRowOfExt` and characterization of `IsValidDiffRow` via signed
  extended differences (`diffRowOfExt_val_eq_add`, `sum_diffRowOfExt_interval`,
  `isValidDiffRow_diffRowOfExt_iff`).
- Lemma 3.2 disallowed contiguous patterns: Rule 1 forbidding `(0, 0)`, `(1, -1)`, `(-1, 1)`
  (`extDiff_rule1`, `extDiff_rule1_cyclic`), Rule 2 bounding `-1`-flanking around `(0, 1^M, 0)`
  (`extDiff_rule2`, `extDiff_rule2_neg`), and Rule 3 parity and outer-zero rules for `1`-blocks
  separated by `0`s (`extDiff_rule3_outer_zero`, `extDiff_rule3_parity`,
  `extDiff_rule3_outer_zero_neg`, `extDiff_rule3_parity_neg`).
- Exclusion of mixed-sign blocks bounded by zeroes (`extDiff_no_mixed_zero_block`), used to
  classify both cyclic and non-cyclic maximum-inner-distance rows.

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `diffRowOfExt_val_eq_add`, `sum_diffRowOfExt_interval`, `isValidDiffRow_diffRowOfExt_iff`.
- `extDiff_abs_le_one`, `extDiff_interval_sum_modEq_ne_zero`, `extDiff_rule1`,
  `extDiff_rule1_cyclic`, `extDiff_rule2`, `extDiff_rule2_neg`, `extDiff_rule3_outer_zero`,
  `extDiff_rule3_parity`, `extDiff_rule3_outer_zero_neg`, `extDiff_rule3_parity_neg`,
  `extDiff_no_mixed_zero_block`.

## Source correspondence

- Section 3.2 (`main.tex`, lines 644–666, Lemma 3.2
  `\label{disallowed patterns}`): `extDiff_rule1`, `extDiff_rule1_cyclic`, `extDiff_rule2`,
  `extDiff_rule2_neg`, `extDiff_rule3_outer_zero`, `extDiff_rule3_parity`.
- Section 3.3 (`main.tex`, line 738): `extDiff_no_mixed_zero_block`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Partial Sums and Validity Criterion for Extended Difference Rows -/

section IntervalSums

/-- When `|d j| ≤ 1` and `m ≥ 2`, `diffRowOfExt` has integer value `m + d j`. -/
lemma diffRowOfExt_val_eq_add {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (j : Fin (2 * m - 1)) (hbd : |d ⟨j.val, by omega⟩| ≤ 1) :
    ((diffRowOfExt (by omega : 0 < 2 * m) d j).val : ℤ) = (m : ℤ) + d ⟨j.val, by omega⟩ := by
  rw [diffRowOfExt_val_coe]
  have hhalf : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  rw [hhalf, add_comm (d _)]
  rw [abs_le] at hbd
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Integer sum of `diffRowOfExt` over an index interval `[a, b]` inside `Fin (2 * m - 1)`. -/
lemma sum_diffRowOfExt_interval {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1)
    (a b : ℕ) (hab : a ≤ b) (hb : b < 2 * m - 1) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
      (diffRowOfExt (by omega : 0 < 2 * m) d j).val : ℕ) : ℤ) =
      ((b - a + 1 : ℕ) : ℤ) * (m : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
          d ⟨j.val, by omega⟩ := by
  have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
      ((diffRowOfExt (by omega : 0 < 2 * m) d j).val : ℤ) = (m : ℤ) + d ⟨j.val, by omega⟩ :=
    fun j _ ↦ diffRowOfExt_val_eq_add hm j (hbd j)
  have hcast : ((∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
      (diffRowOfExt (by omega : 0 < 2 * m) d j).val : ℕ) : ℤ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
        ((diffRowOfExt (by omega : 0 < 2 * m) d j).val : ℤ) := by
    induction Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b)
      using Finset.induction with
    | empty => simp
    | @insert x s hx ih => simp [hx, ih]
  rw [hcast, Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hbij : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b) =
      (Finset.Icc a b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Icc]
    constructor
    · intro hj; exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  congr 1
  omega

/-- An extended difference row `d` with interior entries in `{-1, 0, 1}` induces a valid
difference row iff no nonempty interval `[a, b]` in `Fin (2 * m - 1)` has
`(b - a + 1) * m + ∑_{j=a}^b d j` divisible by `2 * m`. -/
theorem isValidDiffRow_diffRowOfExt_iff {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    IsValidDiffRow (diffRowOfExt (by omega : 0 < 2 * m) d) ↔
      ∀ a b : ℕ, a ≤ b → b < 2 * m - 1 →
        (((b - a + 1 : ℕ) : ℤ) * (m : ℤ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
            d ⟨j.val, by omega⟩) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  constructor
  · intro hval a b hab hb
    have hv := hval ⟨a, by omega⟩ ⟨b, hb⟩ hab
    have hs := sum_diffRowOfExt_interval hm hbd a b hab hb
    intro hmod
    apply hv
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, hs]
    exact hmod
  · intro hsum j₁ j₂ hle hzero
    have hs := sum_diffRowOfExt_interval hm hbd j₁.val j₂.val hle j₂.isLt
    have hne := hsum j₁.val j₂.val hle j₂.isLt
    apply hne
    rw [← hs, ← Int.natCast_emod, hzero]
    rfl

end IntervalSums

/-! ### Lemma 3.2: Disallowed Patterns in MiD Extended Difference Rows -/

section DisallowedPatterns

/-- Every interior entry of an even-order `IsExtDiffRowMiD` has absolute value at most `1`. -/
theorem extDiff_abs_le_one {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (j : Fin (2 * m - 1)) :
    |d ⟨j.val, by omega⟩| ≤ 1 :=
  ((isExtDiffRowMiD_iff_spec hm d).mp hd).1 j

/-- Every nonempty interval `[a, b]` in `Fin (2 * m - 1)` of an even-order `IsExtDiffRowMiD` has
non-vanishing difference sum modulo `2 * m`. -/
theorem extDiff_interval_sum_modEq_ne_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1) :
    (((b - a + 1 : ℕ) : ℤ) * (m : ℤ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
        d ⟨j.val, by omega⟩) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  have hspec := (isExtDiffRowMiD_iff_spec hm d).mp hd
  exact (isValidDiffRow_diffRowOfExt_iff hm hspec.1).mp hspec.2.2.2 a b hab hb

/-- Rule 1: no two consecutive interior entries of an even-order `IsExtDiffRowMiD` sum to `0`
(forbidding `(0, 0)`, `(1, -1)`, and `(-1, 1)`). -/
theorem extDiff_rule1 {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (j : Fin (2 * m - 2)) :
    d ⟨j.val, by omega⟩ + d ⟨j.val + 1, by omega⟩ ≠ 0 := by
  intro hsum
  have hj := j.isLt
  have hmod := extDiff_interval_sum_modEq_ne_zero hm hd (a := j.val) (b := j.val + 1)
    (by omega) (by omega)
  have hflt : Finset.univ.filter (fun x : Fin (2 * m - 1) ↦ j.val ≤ x.val ∧ x.val ≤ j.val + 1) =
      {⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨j.val, by omega⟩ : Fin (2 * m - 1)) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [hflt, Finset.sum_pair hne] at hmod
  dsimp only at hmod
  rw [hsum, add_zero, show (j.val + 1 - j.val + 1 : ℕ) = 2 by omega] at hmod
  rw [show ((2 : ℕ) : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, Int.emod_self] at hmod
  exact hmod rfl

/-- Rule 1 for cyclic even-order `IsExtDiffRowMiD`: adjacent entries never sum to `0` at any
rotation, including the wrap-around pair `(d (2 * m - 1), d 0)`. -/
theorem extDiff_rule1_cyclic {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1) :
    d ⟨2 * m - 1, by omega⟩ + d ⟨0, by omega⟩ ≠ 0 := by
  have hd1 := (isExtDiffRowMiD_extDiffRotate hm hd hcyc 1).1
  have hr := extDiff_rule1 hm hd1 ⟨0, by omega⟩
  simpa [extDiffRotate_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
    show (0 + 2 * m - 1) % (2 * m) = 2 * m - 1 from Nat.mod_eq_of_lt (by omega),
    show (1 + 2 * m - 1) % (2 * m) = 0 by simp] using hr

private lemma filter_Icc_subinterval {n a b : ℕ} (f : Fin n → ℤ) (_hab : a ≤ b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j +
        if hb : b < n then f ⟨b, hb⟩ else 0 := by
  by_cases hb : b < n
  · rw [dite_eq_left hb]
    have hflt : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) =
        insert ⟨b, hb⟩ (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hflt, Finset.sum_insert (by simp), add_comm]
  · rw [dite_eq_right hb, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    have hx := x.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma filter_sum_split {n a k b : ℕ} (f : Fin n → ℤ) (_hak : a ≤ k) (_hkb : k ≤ b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k), f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val ≤ b), f j := by
  have h1 : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) =
      Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k) ∪
        Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val ≤ b) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k))
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val ≤ b)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
  rw [h1, Finset.sum_union hdj]

private lemma filter_sum_lt_split {n a k b : ℕ} (f : Fin n → ℤ) (_hak : a ≤ k) (_hkb : k ≤ b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k), f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val < b), f j := by
  have h1 : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) =
      Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k) ∪
        Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val < b) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < k))
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val ∧ j.val < b)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
  rw [h1, Finset.sum_union hdj]

private lemma sum_filter_const {n a b : ℕ} (_hn : b ≤ n) (_hab : a ≤ b) (c : ℤ)
    {f : Fin n → ℤ} (hf : ∀ j : Fin n, a ≤ j.val → j.val < b → f j = c) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j =
      ((b - a : ℕ) : ℤ) * c := by
  have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b), f j = c :=
    fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hf j hj.1 hj.2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hbij : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b) =
      (Finset.Ico a b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Ico.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico]
    constructor
    · intro hj; exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- Rule 2: if a contiguous pattern `(-1)^{p - a}, 0, 1^{q - p - 1}, 0, (-1)^{b - q}` lies
inside `Fin (2 * m - 1)` of an even-order `IsExtDiffRowMiD`, then `(p - a) + (b - q) < q - p - 1`.
-/
theorem extDiff_rule2 {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} (hd : IsExtDiffRowMiD d)
    {a p q b : ℕ} (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (hb : b < 2 * m - 1)
    (hL : ∀ (j : ℕ), a ≤ j → ∀ _ : j < p, d ⟨j, by omega⟩ = -1)
    (hz1 : d ⟨p, by omega⟩ = 0)
    (hM : ∀ (j : ℕ), p < j → ∀ _ : j < q, d ⟨j, by omega⟩ = 1)
    (hz2 : d ⟨q, by omega⟩ = 0)
    (hR : ∀ (j : ℕ), q ≤ j → ∀ _ : j < b, d ⟨j + 1, by omega⟩ = -1) :
    (p - a) + (b - q) < q - p - 1 := by
  have hpq2 : p + 1 < q := by
    by_contra hle
    have hq1 : q = p + 1 := by omega
    have hr := extDiff_rule1 hm hd ⟨p, by omega⟩
    have hz2' : d ⟨p + 1, by omega⟩ = 0 := by subst hq1; exact hz2
    rw [hz1, hz2'] at hr
    exact hr rfl
  set M := q - p - 1
  by_contra hge
  push Not at hge
  set m1 := min (p - a) M
  set m2 := M - m1
  have hm12 : m1 + m2 = M := by omega
  have hm1_le : m1 ≤ p - a := min_le_left _ _
  have hm2_le : m2 ≤ b - q := by omega
  set a' := p - m1
  set b' := q + m2
  have ha'_le : a' ≤ p := by omega
  have hb'_le : q ≤ b' := by omega
  have hb'_lt : b' < 2 * m - 1 := by omega
  have hmod := extDiff_interval_sum_modEq_ne_zero hm hd (a := a') (b := b') (by omega) hb'_lt
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a' ≤ j.val ∧ j.val ≤ b'),
      d ⟨j.val, by omega⟩ = 0 := by
    rw [filter_sum_split (k := p) _ ha'_le (by omega),
      filter_Icc_subinterval (a := p) (b := b') _ (by omega), dite_eq_left hb'_lt]
    rw [filter_sum_lt_split (a := p) (k := p + 1) (b := b') _ (by omega) (by omega),
      filter_sum_lt_split (a := p + 1) (k := q) (b := b') _ (by omega) (by omega)]
    have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a' ≤ j.val ∧ j.val < p),
        d ⟨j.val, by omega⟩ = ((p - a' : ℕ) : ℤ) * (-1) :=
      sum_filter_const (by omega) ha'_le (-1) fun j hj1 hj2 ↦ hL j.val (by omega) hj2
    have hpart2 : ∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m - 1) ↦ p ≤ j.val ∧ j.val < p + 1), d ⟨j.val, by omega⟩ = 0 := by
      have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ p ≤ j.val ∧ j.val < p + 1) =
          {⟨p, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_singleton]; exact hz1
    have hpart3 : ∑ j ∈ Finset.univ.filter
        (fun j : Fin (2 * m - 1) ↦ p + 1 ≤ j.val ∧ j.val < q), d ⟨j.val, by omega⟩ =
        ((q - (p + 1) : ℕ) : ℤ) * 1 :=
      sum_filter_const (by omega) (by omega) 1 fun j hj1 hj2 ↦ hM j.val (by omega) hj2
    have hpart4 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < b'),
        d ⟨j.val, by omega⟩ + d ⟨b', by omega⟩ = ((m2 : ℕ) : ℤ) * (-1) := by
      by_cases hm20 : m2 = 0
      · have hbq : b' = q := by omega
        have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < b') =
            ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [Finset.mem_filter] at hx; omega
        have hdb' : d ⟨b', by omega⟩ = 0 := by
          have heq : (⟨b', by omega⟩ : Fin (2 * m)) = ⟨q, by omega⟩ := Fin.ext hbq
          rw [heq]; exact hz2
        rw [hflt, Finset.sum_empty, hdb', hm20]; simp
      · rw [filter_sum_lt_split (a := q) (k := q + 1) (b := b') _ (by omega) (by omega)]
        have hz_q : ∑ j ∈ Finset.univ.filter
            (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < q + 1), d ⟨j.val, by omega⟩ = 0 := by
          have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < q + 1) =
              {⟨q, by omega⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hflt, Finset.sum_singleton]; exact hz2
        have h_mid : ∑ j ∈ Finset.univ.filter
            (fun j : Fin (2 * m - 1) ↦ q + 1 ≤ j.val ∧ j.val < b'), d ⟨j.val, by omega⟩ =
            ((b' - (q + 1) : ℕ) : ℤ) * (-1) :=
          sum_filter_const (by omega) (by omega) (-1) fun j hj1 hj2 ↦ by
            have heq : (⟨j.val, by omega⟩ : Fin (2 * m)) = ⟨(j.val - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]
            exact hR (j.val - 1) (by omega) (by omega)
        have h_last : d ⟨b', by omega⟩ = -1 := by
          have heq : (⟨b', by omega⟩ : Fin (2 * m)) = ⟨(b' - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]
          exact hR (b' - 1) (by omega) (by omega)
        rw [hz_q, zero_add, h_mid, h_last]
        have hlen' : ((b' - (q + 1) : ℕ) : ℤ) + 1 = (m2 : ℤ) := by omega
        rw [← hlen']; ring
    dsimp only
    rw [hpart1, hpart2, hpart3, zero_add]
    have hassoc : ((p - a' : ℕ) : ℤ) * -1 + (((q - (p + 1) : ℕ) : ℤ) * 1 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < b'),
          d ⟨j.val, by omega⟩) + d ⟨b', by omega⟩) =
        ((p - a' : ℕ) : ℤ) * -1 + ((q - (p + 1) : ℕ) : ℤ) * 1 +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ q ≤ j.val ∧ j.val < b'),
            d ⟨j.val, by omega⟩ + d ⟨b', by omega⟩) := by ring
    rw [hassoc, hpart4]
    have hm1_val : ((p - a' : ℕ) : ℤ) = (m1 : ℤ) := by omega
    have hM_val : ((q - (p + 1) : ℕ) : ℤ) = (M : ℤ) := by omega
    have hm12' : (m1 : ℤ) + (m2 : ℤ) = (M : ℤ) := by exact_mod_cast hm12
    rw [hm1_val, hM_val, ← hm12']; ring
  rw [hsum_eq, add_zero] at hmod
  have hlen : b' - a' + 1 = 2 * (M + 1) := by omega
  rw [hlen, Nat.cast_mul, mul_assoc] at hmod
  rw [show ((2 : ℕ) : ℤ) * (((M + 1 : ℕ) : ℤ) * (m : ℤ)) =
      ((M + 1 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) by push_cast; ring] at hmod
  exact hmod (Int.mul_emod_left _ _)

/-- Negated Rule 2: if `(1^{p - a}, 0, (-1)^{q - p - 1}, 0, 1^{b - q})` lies inside
`Fin (2 * m - 1)` of an even-order `IsExtDiffRowMiD`, then `(p - a) + (b - q) < q - p - 1`. -/
theorem extDiff_rule2_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} (hd : IsExtDiffRowMiD d)
    {a p q b : ℕ} (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (hb : b < 2 * m - 1)
    (hL : ∀ (j : ℕ), a ≤ j → ∀ _ : j < p, d ⟨j, by omega⟩ = 1)
    (hz1 : d ⟨p, by omega⟩ = 0)
    (hM : ∀ (j : ℕ), p < j → ∀ _ : j < q, d ⟨j, by omega⟩ = -1)
    (hz2 : d ⟨q, by omega⟩ = 0)
    (hR : ∀ (j : ℕ), q ≤ j → ∀ _ : j < b, d ⟨j + 1, by omega⟩ = 1) :
    (p - a) + (b - q) < q - p - 1 := by
  have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
  exact extDiff_rule2 hm hd_neg hap hpq hqb hb
    (fun j hj1 hj2 ↦ by simp [hL j hj1 hj2]) (by simp [hz1])
    (fun j hj1 hj2 ↦ by simp [hM j hj1 hj2]) (by simp [hz2])
    (fun j hj1 hj2 ↦ by simp [hR j hj1 hj2])

private lemma sum_ones_zeros_interval {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} {a b : ℕ}
    (_hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
      d ⟨j.val, by omega⟩ =
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card : ℤ) := by
  have h1 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1) ∪
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hxa, hxb⟩
      rcases h01 x.val hxa hxb with h0 | h1'
      · exact Or.inr ⟨hxa, hxb, h0⟩
      · exact Or.inl ⟨hxa, hxb, h1'⟩
    · rintro (⟨hxa, hxb, _⟩ | ⟨hxa, hxb, _⟩) <;> exact ⟨hxa, hxb⟩
  have hdj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1))
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2; omega
  rw [h1, Finset.sum_union hdj]
  have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1), d ⟨j.val, by omega⟩ =
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2.2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0), d ⟨j.val, by omega⟩ = 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2.2, Finset.sum_const,
      nsmul_eq_mul, mul_zero]
  rw [hs1, hs0, add_zero]

private lemma ones_zeros_card_add {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} {a b : ℕ}
    (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1) :
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card +
    (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card = b - a + 1 := by
  have h1 : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1) ∪
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hxa, hxb⟩
      rcases h01 x.val hxa hxb with h0 | h1'
      · exact Or.inr ⟨hxa, hxb, h0⟩
      · exact Or.inl ⟨hxa, hxb, h1'⟩
    · rintro (⟨hxa, hxb, _⟩ | ⟨hxa, hxb, _⟩) <;> exact ⟨hxa, hxb⟩
  have hdj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1))
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2; omega
  rw [← Finset.card_union_of_disjoint hdj, ← h1]
  have hbij : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b) =
      (Finset.Icc a b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Icc]
    constructor
    · intro hj; exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

private lemma exists_prefix_ones_eq_m {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} {a b : ℕ}
    (hab : a ≤ b) (hb : b < 2 * m - 1)
    (hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card) :
    ∃ b' : ℕ, a ≤ b' ∧ b' ≤ b ∧
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1)).card = m ∧
      (∀ t : ℕ, a ≤ t → t < b' →
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ t ∧ d ⟨j.val, by omega⟩ = 1)).card < m) := by
  have hex : ∃ b' : ℕ, a ≤ b' ∧ b' ≤ b ∧
      m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1)).card := ⟨b, hab, le_rfl, hm_le⟩
  classical
  let b' := Nat.find hex
  have hb'_spec := Nat.find_spec hex
  have hb'_ge : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1)).card := hb'_spec.2.2
  have hlt : ∀ t : ℕ, a ≤ t → t < b' →
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ t ∧ d ⟨j.val, by omega⟩ = 1)).card < m := by
    intro t hat htb'
    by_contra hge
    exact Nat.find_min hex htb' ⟨hat, by omega, by omega⟩
  refine ⟨b', hb'_spec.1, hb'_spec.2.1, ?_, hlt⟩
  by_cases hba : b' = a
  · have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1) ⊆ {⟨a, by omega⟩} := by
      intro x hx; simp only [Finset.mem_filter] at hx
      simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    have hcard : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hm1 : m ≤ 1 := hb'_ge.trans hcard
    omega
  · have hprev := hlt (b' - 1) (by omega) (by omega)
    have hsplit : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1) ⊆
        insert ⟨b', by omega⟩ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b' - 1 ∧ d ⟨j.val, by omega⟩ = 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at hx ⊢
      omega
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_insert_le _ _)
    omega

private lemma exists_suffix_ones_eq_m {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ} {a b : ℕ}
    (hab : a ≤ b) (hb : b < 2 * m - 1)
    (hm_le : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card) :
    ∃ a' : ℕ, a ≤ a' ∧ a' ≤ b ∧
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a' ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card = m := by
  have hex : ∃ k : ℕ, k ≤ b - a ∧
      m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        (b - k) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card :=
    ⟨b - a, le_rfl, by rwa [show b - (b - a) = a by omega]⟩
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk_le : k ≤ b - a := hk_spec.1
  have hk_ge : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      (b - k) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card := hk_spec.2
  refine ⟨b - k, by omega, by omega, ?_⟩
  by_cases hk0 : k = 0
  · have hsub : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        b - k ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1) ⊆ {⟨b, hb⟩} := by
      intro x hx; simp only [Finset.mem_filter] at hx
      simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    have hcard : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        b - k ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hm1 : m ≤ 1 := hk_ge.trans hcard
    omega
  · have hprev_fail : ¬ (k - 1 ≤ b - a ∧ m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        (b - (k - 1)) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card) :=
      Nat.find_min hex (by omega)
    have hprev : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        (b - (k - 1)) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card < m := by omega
    have hsplit : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        (b - k) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1) ⊆
        insert ⟨b - k, by omega⟩ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          (b - (k - 1)) ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at hx ⊢
      omega
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_insert_le _ _)
    omega

private lemma rule3_odd_of_interval {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1)
    (hones : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card = m) :
    Odd (m + (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card + 1) := by
  have hmod := extDiff_interval_sum_modEq_ne_zero hm hd hab hb
  have hsum := sum_ones_zeros_interval hm hab hb h01
  have hlen := ones_zeros_card_add hm hab hb h01
  rw [hones] at hsum hlen
  set z := (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card
  rw [hsum, ← hlen] at hmod
  rw [show (((m + z : ℕ) : ℤ) * (m : ℤ) + (m : ℤ)) =
      (m : ℤ) * ((m + z + 1 : ℕ) : ℤ) by push_cast; ring] at hmod
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  rcases hev with ⟨t, ht⟩
  have hmul : (m : ℤ) * ((m + z + 1 : ℕ) : ℤ) = (t : ℤ) * ((2 * m : ℕ) : ℤ) := by
    have ht' : m + z + 1 = 2 * t := by omega
    rw [ht']; push_cast; ring
  rw [hmul] at hmod
  exact hmod (Int.mul_emod_left _ _)

/-- Rule 3 (outer zero): a block inside `Fin (2 * m - 1)` of `{0, 1}` entries containing at least
`m` ones cannot have a `0` immediately preceding it or immediately following it inside
`Fin (2 * m - 1)`. -/
theorem extDiff_rule3_outer_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1)
    (hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card) :
    (∀ ha : 0 < a, d ⟨a - 1, by omega⟩ ≠ 0) ∧
    (∀ hb1 : b + 1 < 2 * m - 1, d ⟨b + 1, by omega⟩ ≠ 0) := by
  constructor
  · intro ha hz
    obtain ⟨b', hab', hb'b, hones', _⟩ := exists_prefix_ones_eq_m hm hab hb hones
    have h01' : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b', d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
      fun j hj1 hj2 ↦ h01 j hj1 (hj2.trans hb'b)
    have h01'' : ∀ (j : ℕ), a - 1 ≤ j → ∀ _ : j ≤ b',
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 := by
      intro j hj1 hj2
      by_cases hja : j = a - 1
      · left; exact (Fin.ext (by dsimp; omega) : (⟨j, by omega⟩ : Fin (2 * m)) =
          ⟨a - 1, by omega⟩) ▸ hz
      · exact h01' j (by omega) hj2
    have hones'' : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a - 1 ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 1)).card = m := by
      refine Eq.trans ?_ hones'
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx1, hx2, hdx⟩
        refine ⟨?_, hx2, hdx⟩
        by_contra hlt
        have hxa : x.val = a - 1 := by omega
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨a - 1, by omega⟩ := Fin.ext hxa
        rw [heq, hz] at hdx; omega
      · rintro ⟨hx1, hx2, hdx⟩; exact ⟨by omega, hx2, hdx⟩
    have hzeros'' : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a - 1 ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 0)).card =
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 0)).card + 1 := by
      have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a - 1 ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 0) =
          insert ⟨a - 1, by omega⟩ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 0)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hx1, hx2, hdx⟩
          by_cases hxa : x.val = a - 1
          · exact Or.inl hxa
          · exact Or.inr ⟨by omega, hx2, hdx⟩
        · rintro (hxa | ⟨hx1, hx2, hdx⟩)
          · exact ⟨by omega, by omega, (Fin.ext hxa : (⟨x.val, by omega⟩ : Fin (2 * m)) =
              ⟨a - 1, by omega⟩) ▸ hz⟩
          · exact ⟨by omega, hx2, hdx⟩
      rw [hflt, Finset.card_insert_of_notMem
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
    rcases rule3_odd_of_interval hm hd hab' (by omega) h01' hones' with ⟨k1, hk1⟩
    rcases rule3_odd_of_interval hm hd (by omega) (by omega) h01'' hones'' with ⟨k2, hk2⟩
    rw [hzeros''] at hk2
    omega
  · intro hb1 hz
    obtain ⟨a', haa', ha'b, hones'⟩ := exists_suffix_ones_eq_m hm hab hb hones
    have h01' : ∀ (j : ℕ), a' ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
      fun j hj1 hj2 ↦ h01 j (haa'.trans hj1) hj2
    have h01'' : ∀ (j : ℕ), a' ≤ j → ∀ _ : j ≤ b + 1,
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 := by
      intro j hj1 hj2
      by_cases hjb : j = b + 1
      · left; exact (Fin.ext (by dsimp; omega) : (⟨j, by omega⟩ : Fin (2 * m)) =
          ⟨b + 1, by omega⟩) ▸ hz
      · exact h01' j hj1 (by omega)
    have hones'' : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a' ≤ j.val ∧ j.val ≤ b + 1 ∧ d ⟨j.val, by omega⟩ = 1)).card = m := by
      refine Eq.trans ?_ hones'
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx1, hx2, hdx⟩
        refine ⟨hx1, ?_, hdx⟩
        by_contra hlt
        have hxb : x.val = b + 1 := by omega
        have heq : (⟨x.val, by omega⟩ : Fin (2 * m)) = ⟨b + 1, by omega⟩ := Fin.ext hxb
        rw [heq, hz] at hdx; omega
      · rintro ⟨hx1, hx2, hdx⟩; exact ⟨hx1, by omega, hdx⟩
    have hzeros'' : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a' ≤ j.val ∧ j.val ≤ b + 1 ∧ d ⟨j.val, by omega⟩ = 0)).card =
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a' ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card + 1 := by
      have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a' ≤ j.val ∧ j.val ≤ b + 1 ∧ d ⟨j.val, by omega⟩ = 0) =
          insert ⟨b + 1, hb1⟩ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            a' ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hx1, hx2, hdx⟩
          by_cases hxb : x.val = b + 1
          · exact Or.inl hxb
          · exact Or.inr ⟨hx1, by omega, hdx⟩
        · rintro (hxb | ⟨hx1, hx2, hdx⟩)
          · exact ⟨by omega, by omega, (Fin.ext hxb : (⟨x.val, by omega⟩ : Fin (2 * m)) =
              ⟨b + 1, by omega⟩) ▸ hz⟩
          · exact ⟨hx1, by omega, hdx⟩
      rw [hflt, Finset.card_insert_of_notMem (by simp)]
    rcases rule3_odd_of_interval hm hd ha'b hb h01' hones' with ⟨k1, hk1⟩
    rcases rule3_odd_of_interval hm hd (by omega) hb1 h01'' hones'' with ⟨k2, hk2⟩
    rw [hzeros''] at hk2
    omega

/-- Rule 3 (parity): if a block `[a, b]` inside `Fin (2 * m - 1)` of `{0, 1}` entries has
`z` zeroes and at least `m` ones, then `m + z + 1` is odd (i.e., if `q = z + 1`, either
`4 ∣ 2 * m` and `q` is odd, or `4 ∣ 2 * m + 2` and `q` is even). -/
theorem extDiff_rule3_parity {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1)
    (hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 1)).card) :
    Odd (m + (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card + 1) := by
  obtain ⟨b', hab', hb'b, hones', _⟩ := exists_prefix_ones_eq_m hm hab hb hones
  have h01' : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b', d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
    fun j hj1 hj2 ↦ h01 j hj1 (hj2.trans hb'b)
  by_cases hno_zero : ∀ (j : ℕ), b' < j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ ≠ 0
  · have hzeq : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card =
        (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b' ∧ d ⟨j.val, by omega⟩ = 0)).card := by
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx1, hx2, hdx⟩
        refine ⟨hx1, ?_, hdx⟩
        by_contra hgt
        exact hno_zero x.val (by omega) hx2 hdx
      · rintro ⟨hx1, hx2, hdx⟩; exact ⟨hx1, hx2.trans hb'b, hdx⟩
    rw [hzeq]
    exact rule3_odd_of_interval hm hd hab' (by omega) h01' hones'
  · push Not at hno_zero
    obtain ⟨z₀, hzb', hzb, hz₀⟩ := hno_zero
    have hones_pre : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ z₀ - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
      refine hones'.symm.le.trans (Finset.card_le_card fun x hx ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by omega, hx.2.2⟩
    have h01_pre : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ z₀ - 1,
        d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
      fun j hj1 hj2 ↦ h01 j hj1 (by omega)
    have hcontra := (extDiff_rule3_outer_zero hm hd (a := a) (b := z₀ - 1)
      (by omega) (by omega) h01_pre hones_pre).2 (by omega)
    exact False.elim (hcontra (by
      have heq : (⟨z₀ - 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨z₀, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; exact hz₀))

/-- Negated Rule 3 (outer zero). -/
theorem extDiff_rule3_outer_zero_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1)
    (hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)).card) :
    (∀ ha : 0 < a, d ⟨a - 1, by omega⟩ ≠ 0) ∧
    (∀ hb1 : b + 1 < 2 * m - 1, d ⟨b + 1, by omega⟩ ≠ 0) := by
  have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
  have h01' : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b,
      extDiffNeg d ⟨j, by omega⟩ = 0 ∨ extDiffNeg d ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
    rcases h01 j hj1 hj2 with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hones' : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ extDiffNeg d ⟨j.val, by omega⟩ = 1)).card := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ extDiffNeg d ⟨j.val, by omega⟩ = 1) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [extDiffNeg_apply]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
    rw [hflt]; exact hones
  have h := extDiff_rule3_outer_zero hm hd_neg hab hb h01' hones'
  exact ⟨fun ha hz ↦ h.1 ha (by simp [hz]), fun hb1 hz ↦ h.2 hb1 (by simp [hz])⟩

/-- Negated Rule 3 (parity). -/
theorem extDiff_rule3_parity_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * m - 1)
    (h01 : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1)
    (hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1)).card) :
    Odd (m + (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0)).card + 1) := by
  have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
  have h01' : ∀ (j : ℕ), a ≤ j → ∀ _ : j ≤ b,
      extDiffNeg d ⟨j, by omega⟩ = 0 ∨ extDiffNeg d ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
    rcases h01 j hj1 hj2 with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hones' : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
      a ≤ j.val ∧ j.val ≤ b ∧ extDiffNeg d ⟨j.val, by omega⟩ = 1)).card := by
    have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ extDiffNeg d ⟨j.val, by omega⟩ = 1) =
        Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = -1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [extDiffNeg_apply]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
    rw [hflt]; exact hones
  have ho := extDiff_rule3_parity hm hd_neg hab hb h01' hones'
  have hz_eq : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ extDiffNeg d ⟨j.val, by omega⟩ = 0) =
      Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
        a ≤ j.val ∧ j.val ≤ b ∧ d ⟨j.val, by omega⟩ = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [extDiffNeg_apply]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
  rwa [hz_eq] at ho

private lemma no_mixed_pos_then_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a z b : ℕ} (haz : a < z) (hzb : z < b) (hb : b < 2 * m - 1)
    (hza : d ⟨a, by omega⟩ = 0) (hzz : d ⟨z, by omega⟩ = 0) (hzb' : d ⟨b, by omega⟩ = 0)
    (hno_neg : ∀ (j : ℕ), a < j → ∀ _ : j < z, d ⟨j, by omega⟩ ≠ -1)
    (hno_pos : ∀ (j : ℕ), z < j → ∀ _ : j < b, d ⟨j, by omega⟩ ≠ 1) : False := by
  classical
  have hzero_L : ∃ p : Fin (2 * m - 1), a ≤ p.val ∧ p.val < z ∧ d ⟨p.val, by omega⟩ = 0 ∧
      ∀ (j : ℕ), p.val < j → ∀ _ : j < z, d ⟨j, by omega⟩ ≠ 0 := by
    let S := Finset.univ.filter (fun t : Fin (2 * m - 1) ↦
      a ≤ t.val ∧ t.val < z ∧ d ⟨t.val, by have := t.isLt; omega⟩ = 0)
    have hne : S.Nonempty := ⟨⟨a, by omega⟩, by simp [S, haz, hza]⟩
    obtain ⟨t, ht, _⟩ := Finset.exists_mem_eq_sup' hne Fin.val
    have ht' := ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    refine ⟨t, ht'.1, ht'.2.1, ht'.2.2, fun j hj1 hj2 hz0 ↦ ?_⟩
    have hj_mem : (⟨j, by omega⟩ : Fin (2 * m - 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hj2, hz0⟩
    have hle := Finset.le_sup' Fin.val hj_mem
    dsimp only at hle
    omega
  have hzero_R : ∃ q : Fin (2 * m - 1), z < q.val ∧ q.val ≤ b ∧ d ⟨q.val, by omega⟩ = 0 ∧
      ∀ (j : ℕ), z < j → ∀ _ : j < q.val, d ⟨j, by omega⟩ ≠ 0 := by
    have hex : ∃ q : ℕ, ∃ _ : z < q ∧ q ≤ b, d ⟨q, by omega⟩ = 0 := ⟨b, ⟨hzb, le_rfl⟩, hzb'⟩
    let q := Nat.find hex
    have hq := Nat.find_spec hex
    have hqz : z < q := hq.1.1
    have hqb : q ≤ b := hq.1.2
    have hqd : d ⟨q, by omega⟩ = 0 := hq.2
    refine ⟨⟨q, by omega⟩, hqz, hqb, hqd, fun j hj1 hj2 hz0 ↦ ?_⟩
    have hjb : j ≤ b := by dsimp at hj2; omega
    exact Nat.find_min hex hj2 ⟨⟨hj1, hjb⟩, hz0⟩
  obtain ⟨p', hap, hpz, hzp, hp_max⟩ := hzero_L
  obtain ⟨q', hzq, hqb, hzq', hq_min⟩ := hzero_R
  set p := p'.val
  set q := q'.val
  have hM : ∀ (j : ℕ), p < j → ∀ _ : j < q, (j < z → d ⟨j, by omega⟩ = 1) ∧
      (z < j → d ⟨j, by omega⟩ = -1) := fun j hj1 hj2 ↦ by
    have hbd := extDiff_abs_le_one hm hd ⟨j, by omega⟩
    dsimp only at hbd
    rw [abs_le] at hbd
    refine ⟨fun hjz ↦ ?_, fun hzj ↦ ?_⟩
    · have h0 := hp_max j hj1 hjz
      have hm1 := hno_neg j (by omega) hjz
      omega
    · have h0 := hq_min j hzj hj2
      have hp1 := hno_pos j hzj (by omega)
      omega
  have hr2 := extDiff_rule2 hm hd (a := p) (p := p) (q := z) (b := q - 1)
    le_rfl hpz (by omega) (by omega) (fun j _ hj ↦ absurd hj (by omega)) hzp
    (fun j hj1 hj2 ↦ (hM j hj1 (by omega)).1 hj2) hzz
    (fun j hj1 hj2 ↦ (hM (j + 1) (by omega) (by omega)).2 (by omega))
  have hr2n := extDiff_rule2_neg hm hd (a := p + 1) (p := z) (q := q) (b := q)
    (by omega) hzq le_rfl (by omega) (fun j hj1 hj2 ↦ (hM j (by omega) (by omega)).1 hj2) hzz
    (fun j hj1 hj2 ↦ (hM j (by omega) hj2).2 hj1) hzq'
    (fun j hj1 hj2 ↦ absurd hj2 (by omega))
  omega

/-- No contiguous interval `[a, b]` inside `Fin (2 * m - 1)` of an even-order `IsExtDiffRowMiD`
with `d a = 0` and `d b = 0` can contain both a `1` and a `-1` strictly between `a` and `b`. -/
theorem extDiff_no_mixed_zero_block {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hab : a < b) (hb : b < 2 * m - 1)
    (hza : d ⟨a, by omega⟩ = 0) (hzb : d ⟨b, by omega⟩ = 0)
    (hpos : ∃ i : Fin (2 * m - 1), a < i.val ∧ i.val < b ∧ d ⟨i.val, by omega⟩ = 1)
    (hneg : ∃ j : Fin (2 * m - 1), a < j.val ∧ j.val < b ∧ d ⟨j.val, by omega⟩ = -1) : False := by
  suffices hstrong : ∀ k : ℕ, ∀ (d : Fin (2 * m) → ℤ), IsExtDiffRowMiD d →
      ∀ (a b : ℕ), b - a = k → ∀ (hab : a < b) (hb : b < 2 * m - 1),
      d ⟨a, by omega⟩ = 0 → d ⟨b, by omega⟩ = 0 →
      (∃ i : Fin (2 * m - 1), a < i.val ∧ i.val < b ∧ d ⟨i.val, by omega⟩ = 1) →
      (∃ j : Fin (2 * m - 1), a < j.val ∧ j.val < b ∧ d ⟨j.val, by omega⟩ = -1) → False from
    hstrong (b - a) d hd a b rfl hab hb hza hzb hpos hneg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro d hd a b rfl hab hb hza hzb ⟨i, hai, hib, hdi⟩ ⟨j, haj, hjb, hdj⟩
    by_cases hzero : ∃ z : Fin (2 * m - 1), a < z.val ∧ z.val < b ∧ d ⟨z.val, by omega⟩ = 0
    · obtain ⟨z, haz, hzb', hzz⟩ := hzero
      by_cases hno_neg_L :
          ∃ j' : Fin (2 * m - 1), a < j'.val ∧ j'.val < z.val ∧ d ⟨j'.val, by omega⟩ = -1
      · by_cases hno_pos_L :
            ∃ i' : Fin (2 * m - 1), a < i'.val ∧ i'.val < z.val ∧ d ⟨i'.val, by omega⟩ = 1
        · exact ih (z.val - a) (by omega) d hd a z.val rfl haz (by omega)
            hza hzz hno_pos_L hno_neg_L
        · push Not at hno_pos_L
          by_cases hno_neg_R :
              ∃ j'' : Fin (2 * m - 1), z.val < j''.val ∧ j''.val < b ∧ d ⟨j''.val, by omega⟩ = -1
          · by_cases hno_pos_R :
                ∃ i'' : Fin (2 * m - 1), z.val < i''.val ∧ i''.val < b ∧ d ⟨i''.val, by omega⟩ = 1
            · exact ih (b - z.val) (by omega) d hd z.val b rfl hzb' hb
                hzz hzb hno_pos_R hno_neg_R
            · push Not at hno_pos_R
              have hiz : i.val < z.val := by
                rcases lt_trichotomy i.val z.val with h | h | h
                · exact h
                · exact False.elim (by
                    have heq : (⟨i.val, by omega⟩ : Fin (2 * m)) = ⟨z.val, by omega⟩ := Fin.ext h
                    rw [heq, hzz] at hdi; omega)
                · exact False.elim (hno_pos_R i h hib hdi)
              exact False.elim (hno_pos_L i hai hiz hdi)
          · push Not at hno_neg_R
            have hd_neg := isExtDiffRowMiD_extDiffNeg (by omega) hd
            exact no_mixed_pos_then_neg hm hd_neg haz hzb' hb
              (by simp [hza]) (by simp [hzz]) (by simp [hzb])
              (fun t ht1 ht2 htneg ↦ hno_pos_L ⟨t, by omega⟩ ht1 ht2
                (by dsimp only; simp only [extDiffNeg_apply] at htneg; omega))
              (fun t ht1 ht2 htpos ↦ hno_neg_R ⟨t, by omega⟩ ht1 ht2
                (by dsimp only; simp only [extDiffNeg_apply] at htpos; omega))
      · push Not at hno_neg_L
        by_cases hno_pos_R :
            ∃ i'' : Fin (2 * m - 1), z.val < i''.val ∧ i''.val < b ∧ d ⟨i''.val, by omega⟩ = 1
        · by_cases hno_neg_R :
              ∃ j'' : Fin (2 * m - 1), z.val < j''.val ∧ j''.val < b ∧ d ⟨j''.val, by omega⟩ = -1
          · exact ih (b - z.val) (by omega) d hd z.val b rfl hzb' hb
              hzz hzb hno_pos_R hno_neg_R
          · push Not at hno_neg_R
            have hjz : j.val < z.val := by
              rcases lt_trichotomy j.val z.val with h | h | h
              · exact h
              · exact False.elim (by
                  have heq : (⟨j.val, by omega⟩ : Fin (2 * m)) = ⟨z.val, by omega⟩ := Fin.ext h
                  rw [heq, hzz] at hdj; omega)
              · exact False.elim (hno_neg_R j h hjb hdj)
            exact False.elim (hno_neg_L j haj hjz hdj)
        · push Not at hno_pos_R
          exact no_mixed_pos_then_neg hm hd haz hzb' hb hza hzz hzb
            (fun t ht1 ht2 htneg ↦ hno_neg_L ⟨t, by omega⟩ ht1 ht2 (by dsimp only; exact htneg))
            (fun t ht1 ht2 htpos ↦ hno_pos_R ⟨t, by omega⟩ ht1 ht2 (by dsimp only; exact htpos))
    · push Not at hzero
      have hsame : ∀ (t : ℕ), a + 1 ≤ t → ∀ _ : t < b,
          d ⟨t, by omega⟩ = d ⟨a + 1, by omega⟩ := by
        intro t hat htb
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hat
        induction u with
        | zero => rfl
        | succ u' ihu =>
          have ihu' := ihu (by omega)
          have hnz1 : d ⟨a + 1 + u', by omega⟩ ≠ 0 := by
            simpa using hzero ⟨a + 1 + u', by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hnz2 : d ⟨a + 1 + u' + 1, by omega⟩ ≠ 0 := by
            simpa using hzero ⟨a + 1 + u' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hb1 : -1 ≤ d ⟨a + 1 + u', by omega⟩ ∧ d ⟨a + 1 + u', by omega⟩ ≤ 1 := by
            simpa [abs_le] using extDiff_abs_le_one hm hd ⟨a + 1 + u', by omega⟩
          have hb2 : -1 ≤ d ⟨a + 1 + u' + 1, by omega⟩ ∧ d ⟨a + 1 + u' + 1, by omega⟩ ≤ 1 := by
            simpa [abs_le] using extDiff_abs_le_one hm hd ⟨a + 1 + u' + 1, by omega⟩
          have hr1 : d ⟨a + 1 + u', by omega⟩ + d ⟨a + 1 + u' + 1, by omega⟩ ≠ 0 := by
            simpa using extDiff_rule1 hm hd ⟨a + 1 + u', by omega⟩
          have heq_u : (⟨a + 1 + (u' + 1), by omega⟩ : Fin (2 * m)) =
              ⟨a + 1 + u' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_u, ← ihu' (by omega)]
          omega
      have hi1 := hsame i.val (by omega) hib
      have hj1 := hsame j.val (by omega) hjb
      omega

end DisallowedPatterns

end Papers.arxiv_2112_13912
