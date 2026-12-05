module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set in more variables", arXiv:2101.04298v3,
   https://arxiv.org/abs/2101.04298, DOI: https://doi.org/10.2206/kyushujm.76.163. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generator Tuples, Sylvester Formulas, Brown–Shiue Identity, and Apéry Residue Invariants

This module formalizes the foundational Section 1 setup and classical invariants of
Takao Komatsu and Yuan Zhang, *Weighted Sylvester sums on the Frobenius set in more variables*
(`arXiv:2101.04298`), under standard Lean axioms directly on `AddSubmonoid ℕ` and its canonical
numerical-semigroup invariants (`AddSubmonoid.IsNumericalSemigroup`,
`AddSubmonoid.numericalFrobenius`, `AddSubmonoid.numericalGenus`, `AddSubmonoid.gapPowerSum`,
`AddSubmonoid.aperyMin`, and `AddSubmonoid.aperySet`):
- generator-tuple bridge lemmas connecting positive coprime tuples `a : Fin (k + 1) → ℕ` with
  `Nat.setGcd (Set.range a) = 1` to numerical semigroups, positive nonrepresentable integers,
  least positive representable residue-class elements modulo `a 0`, and two-generator Apéry sums;
- Sylvester's Frobenius formula (1884) and Sylvester's genus formula (1882) for two coprime
  positive generators;
- the Brown–Shiue formula (1993) for the linear Sylvester sum of two coprime positive generators;
- the Brauer–Shockley, Selmer, and Tripathi formulas expressing the Frobenius number, genus, and
  Sylvester sum of a `(k + 1)`-generator numerical semigroup in terms of its Apéry residue minima
  modulo `a 0`.

## Main declarations

- `Papers.«arxiv-2101.04298».isNumericalSemigroup_closure_range`,
  `Papers.«arxiv-2101.04298».mem_closure_range_self`,
  `Papers.«arxiv-2101.04298».numericalGaps_eq_pos_notMem`,
  `Papers.«arxiv-2101.04298».aperyMin_closure_range_pos`,
  `Papers.«arxiv-2101.04298».isLeast_pos_mem_closure_range_aperyMin`:
  generator-tuple numerical semigroup membership, gap characterization, and least-positive
  representable residue-class characterization of `aperyMin`.
- `Papers.«arxiv-2101.04298».closure_range_pair`,
  `Papers.«arxiv-2101.04298».sum_aperyMin_closure_pair`,
  `Papers.«arxiv-2101.04298».sum_Ico_aperyMin_closure_pair`:
  two-generator tuple specialization and permutation of Apéry residue sums into multiples of `b`.
- `Papers.«arxiv-2101.04298».sylvester_frobenius_pair`,
  `Papers.«arxiv-2101.04298».sylvester_genus_pair`,
  `Papers.«arxiv-2101.04298».brown_shiue_sylvester_sum`,
  `Papers.«arxiv-2101.04298».brown_shiue_sylvester_sum_nat`:
  Sylvester's Frobenius and genus formulas and the Brown–Shiue Sylvester-sum formula.
- `Papers.«arxiv-2101.04298».lem1_frobenius`,
  `Papers.«arxiv-2101.04298».lem1_genus`,
  `Papers.«arxiv-2101.04298».lem1_sylvester_sum`:
  multi-generator Frobenius, genus, and Sylvester-sum formulas in terms of Apéry residue minima.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.04298v3`), Section 1.

- Generator-tuple setup, nonrepresentable set `NR(a_1, ..., a_k)`, and Definition 1 (residue
  minima `m_i`):
  `isNumericalSemigroup_closure_range`, `mem_closure_range_self`, `numericalGaps_eq_pos_notMem`,
  `aperyMin_closure_range_pos`, `isLeast_pos_mem_closure_range_aperyMin`, `closure_range_pair`,
  `sum_aperyMin_closure_pair`, `sum_Ico_aperyMin_closure_pair`.
- Sylvester's Frobenius and genus formulas (Section 1):
  `sylvester_frobenius_pair`, `sylvester_genus_pair` (with natural-number counterpart
  `AddSubmonoid.numericalGenus_closure_pair`).
- Eq. (1) (Brown–Shiue Sylvester-sum formula, Section 1):
  `brown_shiue_sylvester_sum`, `brown_shiue_sylvester_sum_nat`.
- Lemma 1 (Brauer–Shockley, Selmer, and Tripathi formulas, Section 1):
  `lem1_frobenius`, `lem1_genus`, `lem1_sylvester_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04298

section GeneratorBridge

/-- For any tuple `a : Fin (k + 1) → ℕ` whose range has greatest common divisor `1`, the additive
submonoid `AddSubmonoid.closure (Set.range a)` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_range {k : ℕ} {a : Fin (k + 1) → ℕ}
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_iff (Set.range a)).mpr hgcd

/-- Every entry `a j` of a generator tuple belongs to `AddSubmonoid.closure (Set.range a)`. -/
theorem mem_closure_range_self {k : ℕ} (a : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    a j ∈ AddSubmonoid.closure (Set.range a) :=
  AddSubmonoid.subset_closure ⟨j, rfl⟩

/-- Since `0` belongs to every additive submonoid of `ℕ`, the gap set `S.numericalGaps` coincides
with the set of positive integers not belonging to `S`. -/
theorem numericalGaps_eq_pos_notMem (S : AddSubmonoid ℕ) :
    S.numericalGaps = {n : ℕ | 0 < n ∧ n ∉ S} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, Set.mem_ofPred_eq]
  refine ⟨fun hn ↦ ⟨?_, hn⟩, fun h ↦ h.2⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd S.zero_mem hn
  · exact hpos

/-- For coprime generators `a : Fin (k + 1) → ℕ` and any nonzero residue `1 ≤ i < a 0`, the Apéry
residue minimum `(AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i` is strictly positive. -/
theorem aperyMin_closure_range_pos {k : ℕ} {a : Fin (k + 1) → ℕ}
    (hgcd : Nat.setGcd (Set.range a) = 1) {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < a 0) :
    0 < (AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i := by
  have ha0 : 0 < a 0 := by omega
  have hmod := AddSubmonoid.aperyMin_modEq (isNumericalSemigroup_closure_range hgcd) ha0 i
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt] at hmod
  by_contra hle
  have h0 : (AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i = 0 := by omega
  rw [h0, Nat.zero_mod] at hmod
  omega

/-- For coprime generators `a : Fin (k + 1) → ℕ` and `1 ≤ i < a 0`, the Apéry residue minimum
`aperyMin (a 0) i` is the least positive representable integer congruent to `i` modulo `a 0`. -/
theorem isLeast_pos_mem_closure_range_aperyMin {k : ℕ} {a : Fin (k + 1) → ℕ}
    (hgcd : Nat.setGcd (Set.range a) = 1) {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < a 0) :
    IsLeast
      {m : ℕ | 0 < m ∧ m ∈ AddSubmonoid.closure (Set.range a) ∧ m ≡ i [MOD a 0]}
      ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) := by
  have ha0 : 0 < a 0 := by omega
  have hleast :=
    AddSubmonoid.isLeast_aperyMin (isNumericalSemigroup_closure_range hgcd) ha0 i
  refine ⟨⟨aperyMin_closure_range_pos hgcd hi_pos hi_lt, hleast.1.1, hleast.1.2⟩, ?_⟩
  rintro m ⟨_, hm_mem, hm_mod⟩
  exact hleast.2 ⟨hm_mem, hm_mod⟩

/-- The submonoid generated by the range of the two-element tuple `![a, b]` coincides with
`AddSubmonoid.closure {a, b}`. -/
theorem closure_range_pair (a b : ℕ) :
    AddSubmonoid.closure (Set.range ![a, b]) = AddSubmonoid.closure ({a, b} : Set ℕ) := by
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Summing any `AddCommMonoid`-valued function over the Apéry residue minima modulo `a` of the
two-generator numerical semigroup `AddSubmonoid.closure {a, b}` (with `0 < a` and `a.Coprime b`)
coincides with summing over `{k * b | 0 ≤ k < a}`. -/
theorem sum_aperyMin_closure_pair {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range a, f ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) =
      ∑ k ∈ Finset.range a, f (k * b) := by
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab
  have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have himg :
      (Finset.range a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) =
        (Finset.range a).image (· * b) := by
    rw [← AddSubmonoid.toFinset_aperySet_eq_image_aperyMin hS ha_mem ha,
      AddSubmonoid.toFinset_aperySet_closure_pair hab]
  have hinj_lhs :
      Set.InjOn ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) (Finset.range a) :=
    AddSubmonoid.injOn_aperyMin_range hS ha
  have hinj_rhs : Set.InjOn (· * b) (Finset.range a) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have ha1 : a = 1 := by simpa using hab
      subst ha1
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      omega
    · exact Nat.eq_of_mul_eq_mul_right hb heq
  calc
    ∑ i ∈ Finset.range a, f ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i)
      = ∑ s ∈ (Finset.range a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a), f s :=
        (Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ hinj_lhs hi₁ hi₂ h).symm
    _ = ∑ s ∈ (Finset.range a).image (· * b), f s := by rw [himg]
    _ = ∑ k ∈ Finset.range a, f (k * b) :=
        Finset.sum_image fun k₁ hk₁ k₂ hk₂ h ↦ hinj_rhs hk₁ hk₂ h

/-- Nonzero-residue `Finset.Ico 1 a` variant of `sum_aperyMin_closure_pair`: summing any
`AddCommMonoid`-valued function over `(AddSubmonoid.closure {a, b}).aperyMin a i` for `1 ≤ i < a`
coincides with summing over `k * b` for `1 ≤ k < a`. -/
theorem sum_Ico_aperyMin_closure_pair {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.Ico 1 a, f ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) =
      ∑ k ∈ Finset.Ico 1 a, f (k * b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    simp
  · have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab
    have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have himg_full :
        (Finset.range a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) =
          (Finset.range a).image (· * b) := by
      rw [← AddSubmonoid.toFinset_aperySet_eq_image_aperyMin hS ha_mem ha,
        AddSubmonoid.toFinset_aperySet_closure_pair hab]
    have h0_not_lhs :
        0 ∉ (Finset.Ico 1 a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) := by
      intro hmem
      obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Ico] at hi
      have hmod := AddSubmonoid.aperyMin_modEq hS ha i
      rw [hi0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hi.2] at hmod
      omega
    have h0_not_rhs : 0 ∉ (Finset.Ico 1 a).image (· * b) := by
      intro hmem
      obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Ico] at hk
      have hpos : 0 < k * b := Nat.mul_pos (by omega) hb
      omega
    have himg :
        (Finset.Ico 1 a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) =
          (Finset.Ico 1 a).image (· * b) := by
      rw [hrange, Finset.image_insert, Finset.image_insert, AddSubmonoid.aperyMin_zero_right,
        zero_mul] at himg_full
      have herase := congrArg (fun s ↦ s.erase 0) himg_full
      rwa [Finset.erase_insert h0_not_lhs, Finset.erase_insert h0_not_rhs] at herase
    have hinj_lhs :
        Set.InjOn ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a) (Finset.Ico 1 a) :=
      (AddSubmonoid.injOn_aperyMin_range hS ha).mono fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_Ico] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
    have hinj_rhs : Set.InjOn (· * b) (Finset.Ico 1 a) :=
      fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right hb heq
    calc
      ∑ i ∈ Finset.Ico 1 a, f ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i)
        = ∑ s ∈ (Finset.Ico 1 a).image ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a),
            f s :=
          (Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ hinj_lhs hi₁ hi₂ h).symm
      _ = ∑ s ∈ (Finset.Ico 1 a).image (· * b), f s := by rw [himg]
      _ = ∑ k ∈ Finset.Ico 1 a, f (k * b) :=
          Finset.sum_image fun k₁ hk₁ k₂ hk₂ h ↦ hinj_rhs hk₁ hk₂ h

end GeneratorBridge

section SylvesterAndBrownShiue

private lemma closure_pair_one_left (b : ℕ) :
    AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ :=
  eq_top_iff.mpr fun n _ ↦ by
    simpa using (AddSubmonoid.closure ({1, b} : Set ℕ)).nsmul_mem
      (AddSubmonoid.subset_closure (by simp : (1 : ℕ) ∈ ({1, b} : Set ℕ))) n

private lemma closure_pair_one_right (a : ℕ) :
    AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ := by
  rw [Set.pair_comm]
  exact closure_pair_one_left a

/-- **Sylvester's Frobenius formula (1884)**: for positive coprime integers `a` and `b`, the
integer-valued Frobenius number of `AddSubmonoid.closure {a, b}` equals `(a - 1) * (b - 1) - 1`. -/
theorem sylvester_frobenius_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      ((a : ℤ) - 1) * ((b : ℤ) - 1) - 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
  · rw [closure_pair_one_left, AddSubmonoid.numericalFrobenius_top]
    ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb1
    · rw [closure_pair_one_right, AddSubmonoid.numericalFrobenius_top]
      ring
    · have hfrob : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
          ((a * b - a - b : ℕ) : ℤ) :=
        (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ (a * b - a - b)).mpr
          (frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha1 hb1))
      have hab_le : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
      rw [hfrob, Nat.sub_sub, Int.ofNat_sub hab_le]
      push_cast
      ring

/-- **Sylvester's genus formula (1882)**: for positive coprime integers `a` and `b`, the genus
(Sylvester number) of `AddSubmonoid.closure {a, b}` in `ℚ` equals `((a - 1) * (b - 1)) / 2`. -/
theorem sylvester_genus_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) / 2 := by
  have hdvd : 2 ∣ (a - 1) * (b - 1) := by
    by_cases ha2 : 2 ∣ a
    · have hb2 : ¬ 2 ∣ b := fun hb2 ↦ by
        have h2 : 2 ∣ a.gcd b := Nat.dvd_gcd ha2 hb2
        rw [hab.gcd_eq_one] at h2
        omega
      exact dvd_mul_of_dvd_right ⟨b / 2, by omega⟩ (a - 1)
    · exact dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ (b - 1)
  rw [AddSubmonoid.numericalGenus_closure_pair ha hb hab,
    Nat.cast_div hdvd (by norm_num : (2 : ℚ) ≠ 0), Nat.cast_mul,
    Nat.cast_sub ha, Nat.cast_sub hb]
  simp

private lemma sum_range_sq_rat (a : ℕ) :
    ∑ k ∈ Finset.range a, (k : ℚ) ^ 2 =
      (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Brown–Shiue Sylvester-sum formula (1993)**: for positive coprime integers `a` and `b`, the
sum of all positive nonrepresentable integers in `AddSubmonoid.closure {a, b}` equals
`(a - 1) * (b - 1) * (2 * a * b - a - b - 1) / 12` in `ℚ`. -/
theorem brown_shiue_sylvester_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) *
        (2 * (a : ℚ) * (b : ℚ) - (a : ℚ) - (b : ℚ) - 1) / 12 := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab
  have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hlin : ∑ i ∈ Finset.range a, ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i : ℚ) =
      (a : ℚ) * ((a : ℚ) - 1) * (b : ℚ) / 2 := by
    have hgen := AddSubmonoid.numericalGenus_eq_sum_aperyMin hS ha_mem ha
    rw [sylvester_genus_pair ha hb hab] at hgen
    field_simp [ha0] at hgen ⊢
    linarith
  have hsq :
      ∑ i ∈ Finset.range a, ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i : ℚ) ^ 2 =
        (b : ℚ) ^ 2 * ((a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6) := by
    rw [sum_aperyMin_closure_pair ha hab (fun m ↦ (m : ℚ) ^ 2)]
    calc
      ∑ k ∈ Finset.range a, ((k * b : ℕ) : ℚ) ^ 2
        = ∑ k ∈ Finset.range a, (b : ℚ) ^ 2 * (k : ℚ) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring
      _ = (b : ℚ) ^ 2 * ∑ k ∈ Finset.range a, (k : ℚ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (b : ℚ) ^ 2 * ((a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6) := by
          rw [sum_range_sq_rat]
  rw [AddSubmonoid.gapPowerSum_one_eq_sum_aperyMin hS ha_mem ha, hsq, hlin]
  field_simp [ha0]
  ring

/-- Natural-number exact-division form of the Brown–Shiue Sylvester-sum formula: for positive
coprime integers `a` and `b`,
`(AddSubmonoid.closure {a, b}).gapPowerSum 1 = (a - 1) * (b - 1) * (2 * a * b - a - b - 1) / 12`. -/
theorem brown_shiue_sylvester_sum_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).gapPowerSum 1 =
      (a - 1) * (b - 1) * (2 * a * b - a - b - 1) / 12 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
  · rw [closure_pair_one_left]
    simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb1
    · rw [closure_pair_one_right]
      simp
    · have hsub_le : a + b + 1 ≤ 2 * a * b := by
        have hab_le : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
        have h4 : 4 ≤ a * b := Nat.mul_le_mul ha1 hb1
        linarith
      have hmul : 12 * (AddSubmonoid.closure ({a, b} : Set ℕ)).gapPowerSum 1 =
          (a - 1) * (b - 1) * (2 * a * b - a - b - 1) := by
        apply Nat.cast_injective (R := ℚ)
        have hq := brown_shiue_sylvester_sum ha hb hab
        have hcast :
            (((a - 1) * (b - 1) * (2 * a * b - a - b - 1) : ℕ) : ℚ) =
              ((a : ℚ) - 1) * ((b : ℚ) - 1) *
                (2 * (a : ℚ) * (b : ℚ) - (a : ℚ) - (b : ℚ) - 1) := by
          rw [Nat.sub_sub (2 * a * b) a b, Nat.sub_sub (2 * a * b) (a + b) 1]
          push_cast [ha, hb, hsub_le]
          ring
        rw [Nat.cast_mul, Nat.cast_ofNat, hq, hcast]
        ring
      omega

end SylvesterAndBrownShiue

section MultiGeneratorAperyFormulas

/-- **Brauer–Shockley Frobenius formula** for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ`: the Frobenius number of `S = AddSubmonoid.closure (Set.range a)` equals
`(((Finset.Ico 1 (a 0)).sup (S.aperyMin (a 0)) : ℕ) : ℤ) - a 0`. -/
theorem lem1_frobenius {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    (AddSubmonoid.closure (Set.range a)).numericalFrobenius =
      (((Finset.Ico 1 (a 0)).sup
        ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0)) : ℕ) : ℤ) - (a 0 : ℤ) :=
  AddSubmonoid.numericalFrobenius_eq_sup_Ico_aperyMin
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0)

/-- **Selmer's genus formula** for a positive coprime generator tuple `a : Fin (k + 1) → ℕ`: the
genus (Sylvester number) of `S = AddSubmonoid.closure (Set.range a)` equals
`(∑ i ∈ Finset.Ico 1 (a 0), S.aperyMin (a 0) i) / a 0 - (a 0 - 1) / 2` in `ℚ`. -/
theorem lem1_genus {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    ((AddSubmonoid.closure (Set.range a)).numericalGenus : ℚ) =
      (∑ i ∈ Finset.Ico 1 (a 0),
        ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : ℚ)) / (a 0 : ℚ) -
        ((a 0 : ℚ) - 1) / 2 :=
  AddSubmonoid.numericalGenus_eq_sum_Ico_aperyMin
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0)

/-- **Tripathi's Sylvester-sum formula** for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ`: the sum of positive nonrepresentable integers of
`S = AddSubmonoid.closure (Set.range a)` equals
`(∑ i ∈ Ico 1 (a 0), m_i^2) / (2 * a 0) - (∑ i ∈ Ico 1 (a 0), m_i) / 2 + (a 0 ^ 2 - 1) / 12`. -/
theorem lem1_sylvester_sum {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    ((AddSubmonoid.closure (Set.range a)).gapPowerSum 1 : ℚ) =
      (∑ i ∈ Finset.Ico 1 (a 0),
        ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : ℚ) ^ 2) / (2 * (a 0 : ℚ)) -
        (∑ i ∈ Finset.Ico 1 (a 0),
          ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : ℚ)) / 2 +
        ((a 0 : ℚ) ^ 2 - 1) / 12 :=
  AddSubmonoid.gapPowerSum_one_eq_sum_Ico_aperyMin
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0)

end MultiGeneratorAperyFormulas

section Witnesses

/-- Concrete two-generator benchmark on `⟨3, 5⟩`: Frobenius number `7`, genus `4`, and Sylvester
sum `1 + 2 + 4 + 7 = 14` in both `ℚ` and `ℕ`. -/
example :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalFrobenius = 7 ∧
      ((AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGenus : ℚ) = 4 ∧
      ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 : ℚ) = 14 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 = 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sylvester_frobenius_pair (by decide) (by decide) (by decide)]
    norm_num
  · rw [sylvester_genus_pair (by decide) (by decide) (by decide)]
    norm_num
  · rw [brown_shiue_sylvester_sum (by decide) (by decide) (by decide)]
    norm_num
  · rw [brown_shiue_sylvester_sum_nat (by decide) (by decide) (by decide)]

/-- Concrete three-generator benchmark on `a = ![3, 4, 5]` (`NR = {1, 2}`, `m_1 = 4`, `m_2 = 5`):
verifies joint satisfiability of `ha` and `hgcd` and evaluates `lem1_frobenius`, `lem1_genus`, and
`lem1_sylvester_sum` to `2`, `2`, and `3`. -/
example :
    (AddSubmonoid.closure (Set.range ![3, 4, 5])).IsNumericalSemigroup ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).numericalFrobenius = 2 ∧
      ((AddSubmonoid.closure (Set.range ![3, 4, 5])).numericalGenus : ℚ) = 2 ∧
      ((AddSubmonoid.closure (Set.range ![3, 4, 5])).gapPowerSum 1 : ℚ) = 3 := by
  let v : Fin 3 → ℕ := ![3, 4, 5]
  have hv0 : v 0 = 3 := rfl
  have hrange : Set.range v = ({3, 4, 5} : Set ℕ) := by
    ext x
    simp only [v, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have hS345 : (AddSubmonoid.closure (Set.range v)).IsNumericalSemigroup := by
    rw [hrange]
    exact AddSubmonoid.isNumericalSemigroup_closure_three_four_five
  have hgcd : Nat.setGcd (Set.range v) = 1 :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff _).mp hS345
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by
    fin_cases j <;> decide
  have hm1 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 1 = 4 := by
    rw [hrange]
    refine (AddSubmonoid.aperyMin_eq_iff
      AddSubmonoid.isNumericalSemigroup_closure_three_four_five (by decide) 1 4).mpr
      ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, ?_⟩
    rintro s ⟨hs, hsmod⟩
    rw [AddSubmonoid.mem_closure_three_four_five_iff] at hs
    have hmod : s % 3 = 1 := hsmod
    omega
  have hm2 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 2 = 5 := by
    rw [hrange]
    refine (AddSubmonoid.aperyMin_eq_iff
      AddSubmonoid.isNumericalSemigroup_closure_three_four_five (by decide) 2 5).mpr
      ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, ?_⟩
    rintro s ⟨hs, hsmod⟩
    rw [AddSubmonoid.mem_closure_three_four_five_iff] at hs
    have hmod : s % 3 = 2 := hsmod
    omega
  have hIco : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  refine ⟨isNumericalSemigroup_closure_range hgcd, ?_, ?_, ?_⟩
  · rw [lem1_frobenius ha hgcd, hv0, hIco, Finset.sup_insert, Finset.sup_singleton, hm1, hm2]
    decide
  · rw [lem1_genus ha hgcd, hv0, hIco, Finset.sum_pair (by decide), hm1, hm2]
    norm_num
  · rw [lem1_sylvester_sum ha hgcd, hv0, hIco, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), hm1, hm2]
    norm_num

/-- Boundary witness at `a 0 = 1` (`a = ![1, 2]`, `S = ⊤`): the `Finset.Ico 1 1` sums and supremum
are empty, yielding `numericalFrobenius = -1`, `numericalGenus = 0`, and `gapPowerSum 1 = 0`. -/
example :
    (AddSubmonoid.closure (Set.range ![1, 2])).numericalFrobenius = -1 ∧
      ((AddSubmonoid.closure (Set.range ![1, 2])).numericalGenus : ℚ) = 0 ∧
      ((AddSubmonoid.closure (Set.range ![1, 2])).gapPowerSum 1 : ℚ) = 0 := by
  let u : Fin 2 → ℕ := ![1, 2]
  have hu0 : u 0 = 1 := rfl
  have hS12 : (AddSubmonoid.closure (Set.range u)).IsNumericalSemigroup := by
    rw [closure_range_pair, closure_pair_one_left]
    exact AddSubmonoid.isNumericalSemigroup_top
  have hgcd : Nat.setGcd (Set.range u) = 1 :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff _).mp hS12
  have ha : ∀ j : Fin 2, 0 < u j := fun j ↦ by
    fin_cases j <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [lem1_frobenius ha hgcd, hu0]
    simp
  · rw [lem1_genus ha hgcd, hu0]
    norm_num
  · rw [lem1_sylvester_sum ha hgcd, hu0]
    norm_num

end Witnesses

end Papers.arxiv_2101_04298
