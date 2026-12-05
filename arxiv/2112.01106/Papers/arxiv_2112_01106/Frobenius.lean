module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01106.Apery

/-!
# The Frobenius Problem for Generalized Repunit Numerical Semigroups

This module formalizes Section 4 (`\label{Sect4}`, lines 311–367) and the Frobenius number formula
from Section 1 (lines 60–67) of Branco, Colaço, and Ojeda, *The Frobenius problem for generalized
repunit numerical semigroups* (`arXiv:2112.01106`).

## Main declarations

- `Papers.arxiv_2112_01106.alphaElem`, `Papers.arxiv_2112_01106.alphaElem_def`,
  `Papers.arxiv_2112_01106.alphaElem_eq_add_mul_sum`,
  `Papers.arxiv_2112_01106.alphaElem_eq_base_mul_add`, `Papers.arxiv_2112_01106.alphaElem_last`:
  the boundary Apéry elements `α_i = a_i + ∑ j ∈ [i, n], (b - 1) * a_j`.
- `Papers.arxiv_2112_01106.alphaCoeff`, `Papers.arxiv_2112_01106.alphaCoeff_def`,
  `Papers.arxiv_2112_01106.alphaCoeff_apply`,
  `Papers.arxiv_2112_01106.alphaCoeff_mem_aperyCoeffs`,
  `Papers.arxiv_2112_01106.aperyEval_alphaCoeff`: explicit coefficient tuples in `R(b, n)`
  evaluating to `α_i`.
- `Papers.arxiv_2112_01106.alphaElem_mem_aperySet_gen_one`,
  `Papers.arxiv_2112_01106.alphaElem_mem_aperySet`: membership of `α_i` (`2 ≤ i ≤ n`) in
  `Ap(S_a(b, n))` (`lema21`(a)).
- `Papers.arxiv_2112_01106.alphaElem_sub_succ`,
  `Papers.arxiv_2112_01106.alphaElem_sub_gen_one_eq`,
  `Papers.arxiv_2112_01106.alphaElem_strictAntiOn_of_lt`,
  `Papers.arxiv_2112_01106.alphaElem_strictMonoOn_of_gt`: differences and
  monotonicity/antitonicity of `i ↦ α_i` on `Set.Icc 2 n` (`lema21`(b)).
- `Papers.arxiv_2112_01106.semigroupLE_alphaElem_of_mem_aperySet_gen_one`,
  `Papers.arxiv_2112_01106.semigroupLE_alphaElem_of_mem_aperySet`,
  `Papers.arxiv_2112_01106.exists_le_alphaElem_of_mem_aperySet`: dominance of every Apéry element
  by some `α_i` (`2 ≤ i ≤ n`) under both `≤_{S_a(b, n)}` and `≤` (`lema21`(c)).
- `Papers.arxiv_2112_01106.sSup_aperySet_grepunitSemigroup_of_lt`,
  `Papers.arxiv_2112_01106.sSup_aperySet_grepunitSemigroup_of_gt`,
  `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup_of_lt`,
  `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup_of_gt`,
  `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup`: maximum of `Ap(S_a(b, n))` and
  closed formula for `F(S_a(b, n))` (`teo22` and Section 1).
- `Papers.arxiv_2112_01106.example_frobenius_two_three_one`,
  `Papers.arxiv_2112_01106.example_frobenius_two_three_nine`: joint intended-domain witnesses in
  both regimes `a < b^n - 1` and `a > b^n - 1`.

## Source correspondence

- `arXiv:2112.01106`, Section 1 (`\label{Sect1}`, lines 60–67):
  - Frobenius number formula: `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup`.
- `arXiv:2112.01106`, Section 4 (`\label{Sect4}`, lines 311–367):
  - `\label{prop20}` (Selmer's formulas): `AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub`,
    `AddSubmonoid.numericalFrobenius_eq_max'_aperySet_sub`,
    `AddSubmonoid.numericalGenus_cast_rat_eq`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`).
  - `\label{lema21}`: `Papers.arxiv_2112_01106.alphaElem`, `Papers.arxiv_2112_01106.alphaCoeff`,
    `Papers.arxiv_2112_01106.alphaElem_mem_aperySet_gen_one`,
    `Papers.arxiv_2112_01106.alphaElem_mem_aperySet`,
    `Papers.arxiv_2112_01106.alphaElem_sub_succ`,
    `Papers.arxiv_2112_01106.alphaElem_sub_gen_one_eq`,
    `Papers.arxiv_2112_01106.alphaElem_strictAntiOn_of_lt`,
    `Papers.arxiv_2112_01106.alphaElem_strictMonoOn_of_gt`,
    `Papers.arxiv_2112_01106.semigroupLE_alphaElem_of_mem_aperySet_gen_one`,
    `Papers.arxiv_2112_01106.semigroupLE_alphaElem_of_mem_aperySet`,
    `Papers.arxiv_2112_01106.exists_le_alphaElem_of_mem_aperySet`.
  - `\label{teo22}`: `Papers.arxiv_2112_01106.sSup_aperySet_grepunitSemigroup_of_lt`,
    `Papers.arxiv_2112_01106.sSup_aperySet_grepunitSemigroup_of_gt`,
    `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup_of_lt`,
    `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup_of_gt`,
    `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.example_frobenius_two_three_one`,
    `Papers.arxiv_2112_01106.example_frobenius_two_three_nine`.
-/

@[expose] public section

namespace Papers.arxiv_2112_01106

section BoundaryAperyElements

/-- The boundary Apéry element `α_i := a_i + ∑ j ∈ Finset.Icc i n, (b - 1) * a_j`. -/
def alphaElem (b n a i : ℕ) : ℕ :=
  grepunitGen b n a i + ∑ j ∈ Finset.Icc i n, (b - 1) * grepunitGen b n a j

/-- Definitional unfolding of `alphaElem`. -/
theorem alphaElem_def (b n a i : ℕ) :
    alphaElem b n a i =
      grepunitGen b n a i + ∑ j ∈ Finset.Icc i n, (b - 1) * grepunitGen b n a j :=
  rfl

/-- Factored-sum form of `alphaElem`:
`alphaElem b n a i = a_i + (b - 1) * ∑ j ∈ Finset.Icc i n, a_j`. -/
theorem alphaElem_eq_add_mul_sum (b n a i : ℕ) :
    alphaElem b n a i =
      grepunitGen b n a i + (b - 1) * ∑ j ∈ Finset.Icc i n, grepunitGen b n a j := by
  rw [alphaElem_def, Finset.mul_sum]

/-- Splitting off the `i`-th term from `alphaElem b n a i` when `1 ≤ b` and `i ≤ n`:
`alphaElem b n a i = b * a_i + ∑ j ∈ Finset.Icc (i + 1) n, (b - 1) * a_j`. -/
theorem alphaElem_eq_base_mul_add {b n i : ℕ} (hb : 1 ≤ b) (hi : i ≤ n) (a : ℕ) :
    alphaElem b n a i =
      b * grepunitGen b n a i + ∑ j ∈ Finset.Icc (i + 1) n, (b - 1) * grepunitGen b n a j := by
  have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : i ∉ Finset.Icc (i + 1) n := by simp
  rw [alphaElem_def, hIcc, Finset.sum_insert hnot]
  have hb_eq : grepunitGen b n a i + (b - 1) * grepunitGen b n a i = b * grepunitGen b n a i := by
    zify [hb]
    ring
  omega

/-- Evaluation of `alphaElem` at the last index `i = n` when `1 ≤ b`:
`alphaElem b n a n = b * a_n`. -/
theorem alphaElem_last {b : ℕ} (hb : 1 ≤ b) (n a : ℕ) :
    alphaElem b n a n = b * grepunitGen b n a n := by
  rw [alphaElem_eq_base_mul_add hb le_rfl a]
  simp

/-- The Apéry coefficient tuple in `Fin (n - 1) → ℕ` corresponding to `α_i` (`2 ≤ i ≤ n`):
`0` before index `i - 2`, `b` at index `i - 2`, and `b - 1` after index `i - 2`. -/
def alphaCoeff (b n i : ℕ) : Fin (n - 1) → ℕ :=
  fun j ↦ if j.1 < i - 2 then 0 else if j.1 = i - 2 then b else b - 1

/-- Definitional unfolding of `alphaCoeff`. -/
theorem alphaCoeff_def (b n i : ℕ) :
    alphaCoeff b n i = fun j : Fin (n - 1) ↦
      if j.1 < i - 2 then 0 else if j.1 = i - 2 then b else b - 1 :=
  rfl

/-- Coordinatewise evaluation of `alphaCoeff`. -/
@[simp, grind =]
theorem alphaCoeff_apply (b n i : ℕ) (j : Fin (n - 1)) :
    alphaCoeff b n i j = if j.1 < i - 2 then 0 else if j.1 = i - 2 then b else b - 1 :=
  rfl

/-- For all `b, n, i : ℕ` (in particular for `1 ≤ b` and `2 ≤ i ≤ n`), `alphaCoeff b n i`
belongs to `aperyCoeffs b n`. -/
theorem alphaCoeff_mem_aperyCoeffs (b n i : ℕ) : alphaCoeff b n i ∈ aperyCoeffs b n := by
  rw [mem_aperyCoeffs_iff]
  refine ⟨fun j ↦ ?_, fun j k hkj hj ↦ ?_⟩
  · rw [alphaCoeff_apply]
    split_ifs <;> omega
  · rw [alphaCoeff_apply] at hj ⊢
    have hlt : k.1 < j.1 := Fin.lt_def.mp hkj
    split_ifs at hj ⊢ <;> omega

/-- For `1 ≤ b` and `2 ≤ i ≤ n`, evaluating `alphaCoeff b n i` yields `alphaElem b n a i`. -/
theorem aperyEval_alphaCoeff {b n a i : ℕ} (hb : 1 ≤ b) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    aperyEval b n a (alphaCoeff b n i) = alphaElem b n a i := by
  rw [aperyEval_def, alphaElem_def]
  have hbij :
      ∑ j : Fin (n - 1), alphaCoeff b n i j * grepunitGen b n a (j.1 + 2) =
        ∑ k ∈ Finset.Icc 2 n,
          (if k < i then 0 else if k = i then b else b - 1) * grepunitGen b n a k := by
    refine Finset.sum_bij (fun j _ ↦ j.1 + 2) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 2, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hk; dsimp only; omega⟩)
      fun j _ ↦ ?_
    rw [alphaCoeff_apply]
    have hlt : j.1 < i - 2 ↔ j.1 + 2 < i := by omega
    have heq : j.1 = i - 2 ↔ j.1 + 2 = i := by omega
    simp only [hlt, heq]
  have hterm :
      ∑ k ∈ Finset.Icc 2 n,
          (if k < i then 0 else if k = i then b else b - 1) * grepunitGen b n a k =
        ∑ k ∈ Finset.Icc 2 n,
          ((if k = i then grepunitGen b n a k else 0) +
            (if i ≤ k then (b - 1) * grepunitGen b n a k else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_le.mpr hlt]
    · simp only [lt_irrefl, ↓reduceIte, le_refl]
      zify [hb]
      ring
    · have hnot_lt : ¬ k < i := not_lt.mpr hgt.le
      simp [hnot_lt, hgt.ne', hgt.le]
  have hhead : ∑ k ∈ Finset.Icc 2 n, (if k = i then grepunitGen b n a k else 0) =
      grepunitGen b n a i := by
    simp only [Finset.sum_ite_eq', Finset.mem_Icc, hi2, hin, and_self, ↓reduceIte]
  have htail : ∑ k ∈ Finset.Icc 2 n, (if i ≤ k then (b - 1) * grepunitGen b n a k else 0) =
      ∑ j ∈ Finset.Icc i n, (b - 1) * grepunitGen b n a j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hbij, hterm, Finset.sum_add_distrib, hhead, htail]

/-- Membership of `alphaElem b n a i` (`2 ≤ i ≤ n`) in the Apéry set of `S_a(b, n)` with respect
to `a_1` when `1 < b`, `1 < n`, and `gcd(r_b(n), a) = 1`. -/
theorem alphaElem_mem_aperySet_gen_one {b n a i : ℕ}
    (hb : 1 < b) (hn : 1 < n) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hi2 : 2 ≤ i) (hin : i ≤ n) :
    alphaElem b n a i ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1) := by
  rw [aperySet_grepunitSemigroup_gen_one hb hn hcop]
  exact ⟨alphaCoeff b n i, alphaCoeff_mem_aperyCoeffs b n i,
    aperyEval_alphaCoeff (by omega) hi2 hin⟩

/-- Membership of `alphaElem b n a i` (`2 ≤ i ≤ n`) in the Apéry set of `S_a(b, n)` with respect
to its multiplicity when `1 < b`, `1 < n`, `0 < a`, and `gcd(r_b(n), a) = 1`. -/
theorem alphaElem_mem_aperySet {b n a i : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hi2 : 2 ≤ i) (hin : i ≤ n) :
    alphaElem b n a i ∈
      (grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity := by
  rw [aperySet_grepunitSemigroup hb hn ha hcop]
  exact ⟨alphaCoeff b n i, alphaCoeff_mem_aperyCoeffs b n i,
    aperyEval_alphaCoeff (by omega) hi2 hin⟩

/-- Consecutive difference identity `(α_i : ℤ) - (α_{i+1} : ℤ) = b^n - 1 - a` for `1 ≤ b` and
`2 ≤ i < n`. -/
theorem alphaElem_sub_succ {b n a i : ℕ} (hb : 1 ≤ b) (hi2 : 2 ≤ i) (hin : i < n) :
    (alphaElem b n a i : ℤ) - (alphaElem b n a (i + 1) : ℤ) = (b : ℤ) ^ n - 1 - (a : ℤ) := by
  rw [alphaElem_eq_base_mul_add hb (by omega), alphaElem_def]
  have hrep : Nat.baseRepunit b i = 1 + b * Nat.baseRepunit b (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm,
      Nat.baseRepunit_succ]
  have hmul := intCast_sub_one_mul_baseRepunit b n
  rw [grepunitGen_def, grepunitGen_def, Nat.add_sub_cancel, hrep]
  push_cast
  linear_combination hmul

/-- Exact formula for `(α_i : ℤ) - (a_1 : ℤ)` when `1 ≤ b` and `2 ≤ i ≤ n`:
`(α_i : ℤ) - (a_1 : ℤ) = (n - i + 1) * (b^n - 1 - a) + a * a_1`. -/
theorem alphaElem_sub_gen_one_eq {b n a i : ℕ} (hb : 1 ≤ b) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    (alphaElem b n a i : ℤ) - (grepunitGen b n a 1 : ℤ) =
      ((n : ℤ) - i + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) + (a : ℤ) * (grepunitGen b n a 1 : ℤ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hin
  induction d generalizing i with
  | zero =>
    have hin_eq : i = n := by omega
    rw [hin_eq, alphaElem_last hb]
    have hn1 : 1 ≤ n := by omega
    have hrep : Nat.baseRepunit b n = 1 + b * Nat.baseRepunit b (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn1).symm,
        Nat.baseRepunit_succ]
    have hrep_z : (Nat.baseRepunit b n : ℤ) =
        1 + (b : ℤ) * (Nat.baseRepunit b (n - 1) : ℤ) := by
      exact_mod_cast hrep
    have hmul := intCast_sub_one_mul_baseRepunit b n
    rw [grepunitGen_def, grepunitGen_one]
    push_cast
    linear_combination hmul - (a : ℤ) * hrep_z
  | succ d ih =>
    have hsucc : (alphaElem b n a (i + 1) : ℤ) - (grepunitGen b n a 1 : ℤ) =
        ((n : ℤ) - (i + 1 : ℕ) + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) +
          (a : ℤ) * (grepunitGen b n a 1 : ℤ) :=
      ih (i := i + 1) (by omega) (by omega) (by omega)
    have hstep := alphaElem_sub_succ hb hi2 (by omega : i < n) (a := a)
    push_cast at hsucc
    linear_combination hstep + hsucc

/-- When `1 ≤ b` and `a < b^n - 1`, the sequence `i ↦ α_i` is strictly decreasing on
`Set.Icc 2 n`. -/
theorem alphaElem_strictAntiOn_of_lt {b n a : ℕ} (hb : 1 ≤ b) (hlt : a < b ^ n - 1) :
    StrictAntiOn (alphaElem b n a) (Set.Icc 2 n) := by
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  have hi_eq := alphaElem_sub_gen_one_eq hb hi.1 hi.2 (a := a)
  have hj_eq := alphaElem_sub_gen_one_eq hb hj.1 hj.2 (a := a)
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b hb
  have hlt_z : (a : ℤ) < (b : ℤ) ^ n - 1 := by
    have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub hpow]
      simp
    omega
  have hdiff : (alphaElem b n a i : ℤ) - (alphaElem b n a j : ℤ) =
      ((j : ℤ) - (i : ℤ)) * ((b : ℤ) ^ n - 1 - (a : ℤ)) := by
    linear_combination hi_eq - hj_eq
  have hpos : (0 : ℤ) < ((j : ℤ) - (i : ℤ)) * ((b : ℤ) ^ n - 1 - (a : ℤ)) :=
    mul_pos (by omega) (by omega)
  omega

/-- When `1 ≤ b` and `b^n - 1 < a`, the sequence `i ↦ α_i` is strictly increasing on
`Set.Icc 2 n`. -/
theorem alphaElem_strictMonoOn_of_gt {b n a : ℕ} (hb : 1 ≤ b) (hgt : b ^ n - 1 < a) :
    StrictMonoOn (alphaElem b n a) (Set.Icc 2 n) := by
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  have hi_eq := alphaElem_sub_gen_one_eq hb hi.1 hi.2 (a := a)
  have hj_eq := alphaElem_sub_gen_one_eq hb hj.1 hj.2 (a := a)
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b hb
  have hgt_z : (b : ℤ) ^ n - 1 < (a : ℤ) := by
    have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub hpow]
      simp
    omega
  have hdiff : (alphaElem b n a j : ℤ) - (alphaElem b n a i : ℤ) =
      ((j : ℤ) - (i : ℤ)) * ((a : ℤ) - ((b : ℤ) ^ n - 1)) := by
    linear_combination hj_eq - hi_eq
  have hpos : (0 : ℤ) < ((j : ℤ) - (i : ℤ)) * ((a : ℤ) - ((b : ℤ) ^ n - 1)) :=
    mul_pos (by omega) (by omega)
  omega

private lemma exists_alphaCoeff_le_of_mem_aperyCoeffs {b n : ℕ} (hn : 1 < n)
    {u : Fin (n - 1) → ℕ} (hu : u ∈ aperyCoeffs b n) :
    ∃ i ∈ Set.Icc 2 n, ∀ j : Fin (n - 1), u j ≤ alphaCoeff b n i j := by
  rw [mem_aperyCoeffs_iff] at hu
  let nz : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ u j ≠ 0
  by_cases hne : nz.Nonempty
  · let j₀ : Fin (n - 1) := nz.min' hne
    have hj₀_mem : j₀ ∈ nz := Finset.min'_mem nz hne
    have hj₀_ne : u j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    refine ⟨j₀.1 + 2, Set.mem_Icc.mpr ⟨by omega, by omega⟩, fun j ↦ ?_⟩
    rw [alphaCoeff_apply, Nat.add_sub_cancel]
    rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
    · have hj_not : j ∉ nz := fun hmem ↦ not_lt_of_ge (Finset.min'_le nz j hmem) hj_lt
      have hj0 : u j = 0 := by
        by_contra h
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hj0]
      exact Nat.zero_le _
    · have hle := hu.1 j₀
      split_ifs <;> omega
    · have hlt_val : j₀.1 < j.1 := Fin.lt_def.mp hj_gt
      have hne_b : u j ≠ b := fun hjb ↦ hj₀_ne (hu.2 j j₀ hj_gt hjb)
      have hle := hu.1 j
      split_ifs <;> omega
  · refine ⟨2, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun j ↦ ?_⟩
    have hj_not : j ∉ nz := fun hmem ↦ hne ⟨j, hmem⟩
    have hj0 : u j = 0 := by
      by_contra h
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hj0]
    exact Nat.zero_le _

/-- Semigroup-order dominance on `Ap(S_a(b, n), a_1)`: every `ω ∈ Ap(S_a(b, n), a_1)` satisfies
`ω ≤_{S_a(b, n)} α_i` for some `i ∈ Set.Icc 2 n` (`1 < b`, `1 < n`, `gcd(r_b(n), a) = 1`). -/
theorem semigroupLE_alphaElem_of_mem_aperySet_gen_one {b n a ω : ℕ}
    (hb : 1 < b) (hn : 1 < n) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitGen b n a 1)) :
    ∃ i ∈ Set.Icc 2 n, (grepunitSemigroup b n a).SemigroupLE (ω : ℤ) (alphaElem b n a i : ℤ) := by
  rw [aperySet_grepunitSemigroup_gen_one hb hn hcop, Set.mem_image] at hω
  obtain ⟨u, hu, rfl⟩ := hω
  obtain ⟨i, hi, hle⟩ := exists_alphaCoeff_le_of_mem_aperyCoeffs hn hu
  rw [Set.mem_Icc] at hi
  refine ⟨i, hi, ?_⟩
  rw [AddSubmonoid.semigroupLE_iff]
  refine ⟨aperyEval b n a (fun j ↦ alphaCoeff b n i j - u j),
    aperyEval_mem_grepunitSemigroup _, ?_⟩
  have heval_add :
      aperyEval b n a u + aperyEval b n a (fun j ↦ alphaCoeff b n i j - u j) =
        alphaElem b n a i := by
    rw [← aperyEval_alphaCoeff (by omega) hi.1 hi.2 (a := a), aperyEval_def, aperyEval_def,
      aperyEval_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadd : u j + (alphaCoeff b n i j - u j) = alphaCoeff b n i j :=
      Nat.add_sub_of_le (hle j)
    rw [← add_mul, hadd]
  omega

/-- Semigroup-order dominance on `Ap(S_a(b, n))`: every `ω ∈ Ap(S_a(b, n))` satisfies
`ω ≤_{S_a(b, n)} α_i` for some `i ∈ Set.Icc 2 n` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`). -/
theorem semigroupLE_alphaElem_of_mem_aperySet {b n a ω : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) :
    ∃ i ∈ Set.Icc 2 n, (grepunitSemigroup b n a).SemigroupLE (ω : ℤ) (alphaElem b n a i : ℤ) := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a] at hω
  exact semigroupLE_alphaElem_of_mem_aperySet_gen_one hb hn hcop hω

/-- Order dominance on `Ap(S_a(b, n))`: every `ω ∈ Ap(S_a(b, n))` satisfies `ω ≤ α_i` for some
`i ∈ Set.Icc 2 n` (`1 < b`, `1 < n`, `0 < a`, `gcd(r_b(n), a) = 1`). -/
theorem exists_le_alphaElem_of_mem_aperySet {b n a ω : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hω : ω ∈ (grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) :
    ∃ i ∈ Set.Icc 2 n, ω ≤ alphaElem b n a i := by
  obtain ⟨i, hi, hle⟩ := semigroupLE_alphaElem_of_mem_aperySet hb hn ha hcop hω
  rw [AddSubmonoid.semigroupLE_iff] at hle
  obtain ⟨s, -, hs⟩ := hle
  exact ⟨i, hi, by omega⟩

end BoundaryAperyElements

section FrobeniusNumber

/-- Maximum of `Ap(S_a(b, n))` when `a < b^n - 1`: `sSup Ap(S_a(b, n)) = α_2`. -/
theorem sSup_aperySet_grepunitSemigroup_of_lt {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hlt : a < b ^ n - 1) :
    sSup ((grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) =
      alphaElem b n a 2 := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  apply le_antisymm
  · refine csSup_le ⟨alphaElem b n a 2, alphaElem_mem_aperySet hb hn ha hcop le_rfl hn⟩
      fun ω hω ↦ ?_
    obtain ⟨i, hi, hle⟩ := exists_le_alphaElem_of_mem_aperySet hb hn ha hcop hω
    have hi_le : alphaElem b n a i ≤ alphaElem b n a 2 :=
      (alphaElem_strictAntiOn_of_lt (by omega) hlt).antitoneOn
        ⟨le_rfl, hn⟩ hi (Set.mem_Icc.mp hi).1
    exact le_trans hle hi_le
  · exact le_csSup (hS.finite_aperySet _).bddAbove
      (alphaElem_mem_aperySet hb hn ha hcop le_rfl hn)

/-- Maximum of `Ap(S_a(b, n))` when `b^n - 1 < a`: `sSup Ap(S_a(b, n)) = α_n`. -/
theorem sSup_aperySet_grepunitSemigroup_of_gt {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hgt : b ^ n - 1 < a) :
    sSup ((grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) =
      alphaElem b n a n := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  apply le_antisymm
  · refine csSup_le ⟨alphaElem b n a n, alphaElem_mem_aperySet hb hn ha hcop hn le_rfl⟩
      fun ω hω ↦ ?_
    obtain ⟨i, hi, hle⟩ := exists_le_alphaElem_of_mem_aperySet hb hn ha hcop hω
    have hi_le : alphaElem b n a i ≤ alphaElem b n a n :=
      (alphaElem_strictMonoOn_of_gt (by omega) hgt).monotoneOn
        hi ⟨hn, le_rfl⟩ (Set.mem_Icc.mp hi).2
    exact le_trans hle hi_le
  · exact le_csSup (hS.finite_aperySet _).bddAbove
      (alphaElem_mem_aperySet hb hn ha hcop hn le_rfl)

/-- Frobenius number of `S_a(b, n)` in the case `a < b^n - 1` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`): `F(S_a(b, n)) = (n - 1) * (b^n - 1 - a) + a * a_1`. -/
theorem numericalFrobenius_grepunitSemigroup_of_lt {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hlt : a < b ^ n - 1) :
    (grepunitSemigroup b n a).numericalFrobenius =
      ((n : ℤ) - 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) + (a : ℤ) * (grepunitGen b n a 1 : ℤ) := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS
      (AddSubmonoid.numericalMultiplicity_mem hS) (AddSubmonoid.numericalMultiplicity_pos hS),
    sSup_aperySet_grepunitSemigroup_of_lt hb hn ha hcop hlt,
    numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a]
  have hsub := alphaElem_sub_gen_one_eq (b := b) (by omega) le_rfl hn (a := a)
  push_cast at hsub
  linear_combination hsub

/-- Frobenius number of `S_a(b, n)` in the case `b^n - 1 < a` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`): `F(S_a(b, n)) = (b^n - 1 - a) + a * a_1`. -/
theorem numericalFrobenius_grepunitSemigroup_of_gt {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hgt : b ^ n - 1 < a) :
    (grepunitSemigroup b n a).numericalFrobenius =
      ((b : ℤ) ^ n - 1 - (a : ℤ)) + (a : ℤ) * (grepunitGen b n a 1 : ℤ) := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS
      (AddSubmonoid.numericalMultiplicity_mem hS) (AddSubmonoid.numericalMultiplicity_pos hS),
    sSup_aperySet_grepunitSemigroup_of_gt hb hn ha hcop hgt,
    numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a]
  have hsub := alphaElem_sub_gen_one_eq (b := b) (by omega) hn le_rfl (a := a)
  linear_combination hsub

/-- Combined formula for the Frobenius number of `S_a(b, n)` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`) expressed directly in terms of `a`, `b`, `n`, and `∑ j ∈ range n, b^j`. -/
theorem numericalFrobenius_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).numericalFrobenius =
      if a < b ^ n - 1 then
        ((n : ℤ) - 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) +
          (a : ℤ) * ∑ j ∈ Finset.range n, (b : ℤ) ^ j
      else
        ((b : ℤ) ^ n - 1 - (a : ℤ)) +
          (a : ℤ) * ∑ j ∈ Finset.range n, (b : ℤ) ^ j := by
  have hgen : (grepunitGen b n a 1 : ℤ) = ∑ j ∈ Finset.range n, (b : ℤ) ^ j := by
    rw [grepunitGen_one, baseRepunit_eq_sum_range]
    push_cast
    rfl
  split_ifs with hlt
  · rw [numericalFrobenius_grepunitSemigroup_of_lt hb hn ha hcop hlt, hgen]
  · have hne : a ≠ b ^ n - 1 := ne_pow_sub_one_of_coprime hb hn hcop
    have hgt : b ^ n - 1 < a := by omega
    rw [numericalFrobenius_grepunitSemigroup_of_gt hb hn ha hcop hgt, hgen]

/-- Non-vacuity witness in the `a < b^n - 1` regime: `(b, n, a) = (2, 3, 1)` gives `S_1(2, 3) =
⟨7, 8, 10⟩` with `F(S_1(2, 3)) = 19`. -/
theorem example_frobenius_two_three_one :
    1 < 2 ∧ 1 < 3 ∧ 0 < 1 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 1 ∧ 1 < 2 ^ 3 - 1 ∧
      (grepunitSemigroup 2 3 1).numericalFrobenius = 19 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [numericalFrobenius_grepunitSemigroup_of_lt (by decide) (by decide) (by decide)
    (by decide) (by decide), grepunitGen_one]
  decide

/-- Non-vacuity witness in the `b^n - 1 < a` regime: `(b, n, a) = (2, 3, 9)` gives `S_9(2, 3) =
⟨7, 16, 34⟩` with `F(S_9(2, 3)) = 61`. -/
theorem example_frobenius_two_three_nine :
    1 < 2 ∧ 1 < 3 ∧ 0 < 9 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 9 ∧ 2 ^ 3 - 1 < 9 ∧
      (grepunitSemigroup 2 3 9).numericalFrobenius = 61 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [numericalFrobenius_grepunitSemigroup_of_gt (by decide) (by decide) (by decide)
    (by decide) (by decide), grepunitGen_one]
  decide

end FrobeniusNumber

end Papers.arxiv_2112_01106
