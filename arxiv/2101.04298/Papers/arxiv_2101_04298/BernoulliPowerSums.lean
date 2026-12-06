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

import Papers.arxiv_2101_04298.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unweighted Gap Power Sums via Bernoulli Numbers and Apéry Residue Differences

This module formalizes Section 3 (Theorem 5 and its specializations) of Takao Komatsu and
Yuan Zhang, *Weighted Sylvester sums on the Frobenius set in more variables*
(`arXiv:2101.04298v3`), under standard Lean axioms:
- the general numerical-semigroup Bernoulli power-sum formula expressing `S.gapPowerSum μ` in any
  characteristic-zero field `K` in terms of `bernoulli` numbers and the Apéry residue differences
  `S.aperyMin d i - i` for `1 ≤ i < d`;
- the multi-generator theorem for positive coprime generator tuples `a : Fin (k + 1) → ℕ`
  (`d = a 0`);
- the `μ = 1` specialization reducing the double Bernoulli sum algebraically to Tripathi's formula,
  and the further two-variable specialization `k = 1`, `a = ![x, y]` reducing to the Brown–Shiue
  Sylvester-sum formula;
- concrete non-vacuity witnesses evaluating the formula on `![3, 4, 5]` and `![3, 11, 17]`.

## Main declarations

- `Papers.arxiv_2101_04298.gapPowerSum_eq_sum_bernoulli_sub_aperyMin`:
  general numerical-semigroup Bernoulli power-sum formula in terms of `S.aperyMin d i - i`.
- `Papers.arxiv_2101_04298.th_h1`:
  multi-generator Bernoulli power-sum formula for positive coprime tuples `a : Fin (k + 1) → ℕ`.
- `Papers.arxiv_2101_04298.th_h1_rhs_one`,
  `Papers.arxiv_2101_04298.th_h1_one`:
  algebraic reduction of the `μ = 1` double sum to Tripathi's linear Sylvester-sum formula.
- `Papers.arxiv_2101_04298.th_h1_rhs_pair_one`,
  `Papers.arxiv_2101_04298.th_h1_pair_one`:
  algebraic reduction of the `μ = 1`, `k = 1` two-generator formula to the Brown–Shiue
  Sylvester-sum formula.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.04298v3`), Section 3.

- Theorem 5 (Section 3):
  `gapPowerSum_eq_sum_bernoulli_sub_aperyMin`, `th_h1`.
- Specializations to Lemma 1 (third formula) and Eq. (1) (Section 3):
  `th_h1_rhs_one`, `th_h1_one`, `th_h1_rhs_pair_one`, `th_h1_pair_one`.
- Section 3.1 example on `(3, 11, 17)` and `(3, 4, 5)` witness:
  witnesses section.
-/

public section

namespace Papers.arxiv_2101_04298

section BernoulliPowerSumFormula

private lemma aperyMin_eq_div_mul_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd_pos : 0 < d) {i : ℕ} (hi : i < d) :
    S.aperyMin d i = (S.aperyMin d i / d) * d + i := by
  have hmod : S.aperyMin d i % d = i := by
    have h := AddSubmonoid.aperyMin_modEq hS hd_pos i
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi] at h
  have hdiv := Nat.div_add_mod (S.aperyMin d i) d
  rw [mul_comm, hmod] at hdiv
  exact hdiv.symm

private lemma sum_Icc_one_pow_rat (ℓ κ : ℕ) :
    ∑ j ∈ Finset.Icc 1 ℓ, (j : ℚ) ^ κ =
      ∑ h ∈ Finset.Icc 1 (κ + 1),
        ((κ + 1).choose h : ℚ) * (-1 : ℚ) ^ (κ + 1 - h) *
          bernoulli (κ + 1 - h) * (ℓ : ℚ) ^ h / ((κ + 1 : ℕ) : ℚ) := by
  have hIco : Finset.Icc 1 ℓ = Finset.Ico 1 (ℓ + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIco, sum_Ico_pow]
  refine Finset.sum_bij (fun i _ ↦ κ + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro h hh
    rw [Finset.mem_Icc] at hh
    exact ⟨κ + 1 - h, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ κ + 1 := by omega
    have hsub : κ + 1 - (κ + 1 - i) = i := by omega
    have hchoose : (κ + 1).choose (κ + 1 - i) = (κ + 1).choose i := Nat.choose_symm hi_le
    rw [hsub, hchoose, bernoulli'_eq_bernoulli]
    push_cast
    ring

private lemma sum_range_pow_add_eq_sum_Icc_sub (m d ℓ i μ : ℕ) (hm : m = ℓ * d + i) :
    ∑ q ∈ Finset.range ℓ, ((q : ℚ) * (d : ℚ) + (i : ℚ)) ^ μ =
      ∑ j ∈ Finset.Icc 1 ℓ, ((m : ℚ) - (j : ℚ) * (d : ℚ)) ^ μ := by
  refine Finset.sum_bij (fun q _ ↦ ℓ - q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.mem_Icc]
    omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_range] at hq₁ hq₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨ℓ - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro q hq
    rw [Finset.mem_range] at hq
    have hq_le : q ≤ ℓ := by omega
    have hm_q : (m : ℚ) = (ℓ : ℚ) * (d : ℚ) + (i : ℚ) := by
      exact_mod_cast hm
    rw [Nat.cast_sub hq_le, hm_q]
    ring_nf

private lemma neg_one_pow_add_sub_add_one {κ j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ κ + 1) :
    (-1 : ℚ) ^ κ * (-1 : ℚ) ^ (κ + 1 - j) = (-1 : ℚ) ^ (j - 1) := by
  rw [← pow_add]
  have hexp : κ + (κ + 1 - j) = 2 * (κ + 1 - j) + (j - 1) := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private lemma gapPowerSum_eq_sum_bernoulli_sub_aperyMin_rat {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d) (μ : ℕ) :
    (S.gapPowerSum μ : ℚ) =
      ∑ κ ∈ Finset.range (μ + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
        (μ.choose κ : ℚ) * ((κ + 1).choose j : ℚ) *
          ((-1 : ℚ) ^ (j - 1) / ((κ + 1 : ℕ) : ℚ)) *
          (d : ℚ) ^ ((κ : ℤ) - (j : ℤ)) *
          bernoulli (κ + 1 - j) *
          ∑ i ∈ Finset.Ico 1 d,
            ((S.aperyMin d i : ℚ) - (i : ℚ)) ^ j * (S.aperyMin d i : ℚ) ^ (μ - κ) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hgap : (S.gapPowerSum μ : ℚ) =
      ∑ i ∈ Finset.Ico 1 d, ∑ q ∈ Finset.range (S.aperyMin d i / d),
        ((q : ℚ) * (d : ℚ) + (i : ℚ)) ^ μ := by
    rw [AddSubmonoid.gapPowerSum_eq_sum hS, Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    rw [AddSubmonoid.sum_numericalGaps_eq_sum_aperyMin hS hd hd_pos (fun g ↦ (g : ℚ) ^ μ),
      hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d),
      AddSubmonoid.aperyMin_zero_right]
    simp
  have hinner : ∀ i ∈ Finset.Ico 1 d,
      ∑ q ∈ Finset.range (S.aperyMin d i / d), ((q : ℚ) * (d : ℚ) + (i : ℚ)) ^ μ =
        ∑ κ ∈ Finset.range (μ + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
          (μ.choose κ : ℚ) * ((κ + 1).choose j : ℚ) *
            ((-1 : ℚ) ^ (j - 1) / ((κ + 1 : ℕ) : ℚ)) *
            (d : ℚ) ^ ((κ : ℤ) - (j : ℤ)) *
            bernoulli (κ + 1 - j) *
            (((S.aperyMin d i : ℚ) - (i : ℚ)) ^ j * (S.aperyMin d i : ℚ) ^ (μ - κ)) := by
    intro i hi
    have hi_lt : i < d := (Finset.mem_Ico.mp hi).2
    set m : ℕ := S.aperyMin d i
    set ℓ : ℕ := m / d
    have hm : m = ℓ * d + i := aperyMin_eq_div_mul_add hS hd_pos hi_lt
    have hmi_q : (m : ℚ) - (i : ℚ) = (ℓ : ℚ) * (d : ℚ) := by
      have hnat : (m : ℚ) = (ℓ : ℚ) * (d : ℚ) + (i : ℚ) := by exact_mod_cast hm
      linarith
    rw [sum_range_pow_add_eq_sum_Icc_sub m d ℓ i μ hm]
    have hbinom : ∀ j : ℕ, ((m : ℚ) - (j : ℚ) * (d : ℚ)) ^ μ =
        ∑ κ ∈ Finset.range (μ + 1),
          (μ.choose κ : ℚ) * (m : ℚ) ^ (μ - κ) * (-1 : ℚ) ^ κ * (d : ℚ) ^ κ *
            (j : ℚ) ^ κ := by
      intro j
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [show -((j : ℚ) * (d : ℚ)) = (-1 : ℚ) * (d : ℚ) * (j : ℚ) by ring, mul_pow, mul_pow]
      ring
    simp_rw [hbinom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hfactor :
        ∑ j ∈ Finset.Icc 1 ℓ,
            (μ.choose κ : ℚ) * (m : ℚ) ^ (μ - κ) * (-1 : ℚ) ^ κ * (d : ℚ) ^ κ *
              (j : ℚ) ^ κ =
          (μ.choose κ : ℚ) * (m : ℚ) ^ (μ - κ) * (-1 : ℚ) ^ κ * (d : ℚ) ^ κ *
            ∑ j ∈ Finset.Icc 1 ℓ, (j : ℚ) ^ κ :=
      (Finset.mul_sum _ _ _).symm
    rw [hfactor, sum_Icc_one_pow_rat ℓ κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hsign := neg_one_pow_add_sub_add_one hj.1 hj.2
    have hdz : (d : ℚ) ^ ((κ : ℤ) - (j : ℤ)) * (d : ℚ) ^ j = (d : ℚ) ^ κ := by
      rw [← zpow_natCast (d : ℚ) j, ← zpow_natCast (d : ℚ) κ, ← zpow_add₀ hd0]
      congr 1
      ring
    have hpow_d : (d : ℚ) ^ κ * (ℓ : ℚ) ^ j =
        (d : ℚ) ^ ((κ : ℤ) - (j : ℤ)) * ((m : ℚ) - (i : ℚ)) ^ j := by
      rw [hmi_q, mul_pow, ← mul_assoc, mul_right_comm _ ((ℓ : ℚ) ^ j), hdz, mul_comm]
    calc
      (μ.choose κ : ℚ) * (m : ℚ) ^ (μ - κ) * (-1 : ℚ) ^ κ * (d : ℚ) ^ κ *
          (((κ + 1).choose j : ℚ) * (-1 : ℚ) ^ (κ + 1 - j) *
            bernoulli (κ + 1 - j) * (ℓ : ℚ) ^ j / ((κ + 1 : ℕ) : ℚ))
        = (μ.choose κ : ℚ) * ((κ + 1).choose j : ℚ) *
            (((-1 : ℚ) ^ κ * (-1 : ℚ) ^ (κ + 1 - j)) / ((κ + 1 : ℕ) : ℚ)) *
            ((d : ℚ) ^ κ * (ℓ : ℚ) ^ j) * bernoulli (κ + 1 - j) * (m : ℚ) ^ (μ - κ) := by
          ring
      _ = (μ.choose κ : ℚ) * ((κ + 1).choose j : ℚ) *
            ((-1 : ℚ) ^ (j - 1) / ((κ + 1 : ℕ) : ℚ)) *
            (d : ℚ) ^ ((κ : ℤ) - (j : ℤ)) * bernoulli (κ + 1 - j) *
            (((m : ℚ) - (i : ℚ)) ^ j * (m : ℚ) ^ (μ - κ)) := by
          rw [hsign, hpow_d]
          ring
  rw [hgap, Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Finset.mul_sum _ _ _).symm

/-- **Bernoulli power-sum formula** for any numerical semigroup `S` and positive `d ∈ S`:
expresses `S.gapPowerSum μ` in any characteristic-zero field `K` in terms of Bernoulli numbers and
the Apéry residue differences `S.aperyMin d i - i` for `1 ≤ i < d`. -/
theorem gapPowerSum_eq_sum_bernoulli_sub_aperyMin {K : Type*} [Field K] [CharZero K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) :
    (S.gapPowerSum μ : K) =
      ∑ κ ∈ Finset.range (μ + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
        (μ.choose κ : K) * ((κ + 1).choose j : K) *
          ((-1 : K) ^ (j - 1) / ((κ + 1 : ℕ) : K)) *
          (d : K) ^ ((κ : ℤ) - (j : ℤ)) *
          algebraMap ℚ K (bernoulli (κ + 1 - j)) *
          ∑ i ∈ Finset.Ico 1 d,
            ((S.aperyMin d i : K) - (i : K)) ^ j * (S.aperyMin d i : K) ^ (μ - κ) := by
  have hq := congrArg (algebraMap ℚ K)
    (gapPowerSum_eq_sum_bernoulli_sub_aperyMin_rat hS hd hd_pos μ)
  simpa only [map_sum, map_mul, map_div₀, map_sub, map_pow, map_zpow₀, map_neg, map_one,
    map_natCast] using hq

/-- **Multi-generator Bernoulli gap power-sum formula** for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ`: expresses `gapPowerSum μ` of `AddSubmonoid.closure (Set.range a)` in any
characteristic-zero field `K` in terms of Bernoulli numbers and `aperyMin (a 0) i - i`. -/
theorem th_h1 {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha : ∀ j, 0 < a j) (hgcd : Nat.setGcd (Set.range a) = 1) (μ : ℕ) :
    ((AddSubmonoid.closure (Set.range a)).gapPowerSum μ : K) =
      ∑ κ ∈ Finset.range (μ + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
        (μ.choose κ : K) * ((κ + 1).choose j : K) *
          ((-1 : K) ^ (j - 1) / ((κ + 1 : ℕ) : K)) *
          (a 0 : K) ^ ((κ : ℤ) - (j : ℤ)) *
          algebraMap ℚ K (bernoulli (κ + 1 - j)) *
          ∑ i ∈ Finset.Ico 1 (a 0),
            (((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) - (i : K)) ^ j *
              ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) ^ (μ - κ) :=
  gapPowerSum_eq_sum_bernoulli_sub_aperyMin
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0) μ

end BernoulliPowerSumFormula

section Specializations

private lemma sum_Ico_id_field {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ∑ i ∈ Finset.Ico 1 d, (i : K) = (d : K) * ((d : K) - 1) / 2 := by
  have hrange : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : K) = (n : K) * ((n : K) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsum := hrange d
    rw [hsplit, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d), Nat.cast_zero,
      zero_add] at hsum
    exact hsum

private lemma sum_Ico_sq_field {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ∑ i ∈ Finset.Ico 1 d, (i : K) ^ 2 =
      (d : K) * ((d : K) - 1) * (2 * (d : K) - 1) / 6 := by
  have hrange : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : K) ^ 2 =
      (n : K) * ((n : K) - 1) * (2 * (n : K) - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hsum := hrange d
    rw [hsplit, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d), Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add] at hsum
    exact hsum

/-- Algebraic reduction of the `μ = 1` double Bernoulli sum to Tripathi's linear expression in
`(∑ i ∈ Ico 1 d, m i ^ 2) / (2 * d) - (∑ i ∈ Ico 1 d, m i) / 2 + (d ^ 2 - 1) / 12`. -/
theorem th_h1_rhs_one {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 0 < d) (m : ℕ → K) :
    (∑ κ ∈ Finset.range (1 + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
      ((1 : ℕ).choose κ : K) * ((κ + 1).choose j : K) *
        ((-1 : K) ^ (j - 1) / ((κ + 1 : ℕ) : K)) *
        (d : K) ^ ((κ : ℤ) - (j : ℤ)) *
        algebraMap ℚ K (bernoulli (κ + 1 - j)) *
        ∑ i ∈ Finset.Ico 1 d, (m i - (i : K)) ^ j * m i ^ (1 - κ)) =
      (∑ i ∈ Finset.Ico 1 d, m i ^ 2) / (2 * (d : K)) -
        (∑ i ∈ Finset.Ico 1 d, m i) / 2 + ((d : K) ^ 2 - 1) / 12 := by
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [show (0 + 1 : ℕ) = 1 from rfl, hIcc1, Finset.sum_singleton]
  rw [show (1 + 1 : ℕ) = 2 from rfl, hIcc2, Finset.sum_pair (by decide)]
  rw [show Nat.choose 2 1 = 2 by decide]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, tsub_self, Nat.reduceSub, pow_zero, pow_one,
    bernoulli_zero, bernoulli_one, map_one, map_div₀, map_neg, map_ofNat]
  rw [show (0 : ℤ) - 1 = -1 by decide, show (1 : ℤ) - 1 = 0 by decide,
    show (1 : ℤ) - 2 = -1 by decide, zpow_neg_one, zpow_zero]
  have hs0 : ∑ i ∈ Finset.Ico 1 d, (m i - (i : K)) * m i =
      ∑ i ∈ Finset.Ico 1 d, m i ^ 2 - ∑ i ∈ Finset.Ico 1 d, (i : K) * m i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hs1 : ∑ i ∈ Finset.Ico 1 d, (m i - (i : K)) * 1 =
      ∑ i ∈ Finset.Ico 1 d, m i - ∑ i ∈ Finset.Ico 1 d, (i : K) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hs2 : ∑ i ∈ Finset.Ico 1 d, (m i - (i : K)) ^ 2 * 1 =
      ∑ i ∈ Finset.Ico 1 d, m i ^ 2 - 2 * ∑ i ∈ Finset.Ico 1 d, (i : K) * m i +
        ∑ i ∈ Finset.Ico 1 d, (i : K) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hs0, hs1, hs2, sum_Ico_id_field d, sum_Ico_sq_field d]
  field_simp [hd0]
  ring

/-- Specialization of `th_h1` at `μ = 1`, recovering Tripathi's linear Sylvester-sum formula
over any characteristic-zero field `K` (and hence `lem1_sylvester_sum` over `ℚ`). -/
theorem th_h1_one {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha : ∀ j, 0 < a j) (hgcd : Nat.setGcd (Set.range a) = 1) :
    ((AddSubmonoid.closure (Set.range a)).gapPowerSum 1 : K) =
      (∑ i ∈ Finset.Ico 1 (a 0),
        ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) ^ 2) / (2 * (a 0 : K)) -
        (∑ i ∈ Finset.Ico 1 (a 0),
          ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K)) / 2 +
        ((a 0 : K) ^ 2 - 1) / 12 := by
  rw [th_h1 (K := K) ha hgcd 1, th_h1_rhs_one (ha 0)]

/-- Algebraic reduction of the `μ = 1`, `k = 1` (`a = ![x, y]`) double Bernoulli sum to the
Brown–Shiue polynomial expression `(x - 1) * (y - 1) * (2 * x * y - x - y - 1) / 12`. -/
theorem th_h1_rhs_pair_one {K : Type*} [Field K] [CharZero K] {x y : ℕ}
    (hx : 0 < x) (hxy : x.Coprime y) :
    (∑ κ ∈ Finset.range (1 + 1), ∑ j ∈ Finset.Icc 1 (κ + 1),
      ((1 : ℕ).choose κ : K) * ((κ + 1).choose j : K) *
        ((-1 : K) ^ (j - 1) / ((κ + 1 : ℕ) : K)) *
        (x : K) ^ ((κ : ℤ) - (j : ℤ)) *
        algebraMap ℚ K (bernoulli (κ + 1 - j)) *
        ∑ i ∈ Finset.Ico 1 x,
          (((AddSubmonoid.closure (Set.range ![x, y])).aperyMin x i : K) - (i : K)) ^ j *
            ((AddSubmonoid.closure (Set.range ![x, y])).aperyMin x i : K) ^ (1 - κ)) =
      ((x : K) - 1) * ((y : K) - 1) *
        (2 * (x : K) * (y : K) - (x : K) - (y : K) - 1) / 12 := by
  have hx0 : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [th_h1_rhs_one hx]
  simp_rw [closure_range_pair x y]
  rw [sum_Ico_aperyMin_closure_pair hx hxy (fun m ↦ (m : K) ^ 2),
    sum_Ico_aperyMin_closure_pair hx hxy (fun m ↦ (m : K))]
  have hsum_sq : ∑ m ∈ Finset.Ico 1 x, ((m * y : ℕ) : K) ^ 2 =
      (y : K) ^ 2 * ((x : K) * ((x : K) - 1) * (2 * (x : K) - 1) / 6) := by
    calc
      ∑ m ∈ Finset.Ico 1 x, ((m * y : ℕ) : K) ^ 2
        = ∑ m ∈ Finset.Ico 1 x, (y : K) ^ 2 * (m : K) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast
          ring
      _ = (y : K) ^ 2 * ∑ m ∈ Finset.Ico 1 x, (m : K) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (y : K) ^ 2 * ((x : K) * ((x : K) - 1) * (2 * (x : K) - 1) / 6) := by
          rw [sum_Ico_sq_field x]
  have hsum_id : ∑ m ∈ Finset.Ico 1 x, ((m * y : ℕ) : K) =
      (y : K) * ((x : K) * ((x : K) - 1) / 2) := by
    calc
      ∑ m ∈ Finset.Ico 1 x, ((m * y : ℕ) : K)
        = ∑ m ∈ Finset.Ico 1 x, (y : K) * (m : K) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast
          ring
      _ = (y : K) * ∑ m ∈ Finset.Ico 1 x, (m : K) := (Finset.mul_sum _ _ _).symm
      _ = (y : K) * ((x : K) * ((x : K) - 1) / 2) := by rw [sum_Ico_id_field x]
  rw [hsum_sq, hsum_id]
  field_simp [hx0]
  ring

/-- Specialization of `th_h1` at `μ = 1` and `k = 1` (`a = ![x, y]`), recovering the Brown–Shiue
Sylvester-sum formula over any characteristic-zero field `K` (and hence `brown_shiue_sylvester_sum`
over `ℚ`). -/
theorem th_h1_pair_one {K : Type*} [Field K] [CharZero K] {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x.Coprime y) :
    ((AddSubmonoid.closure ({x, y} : Set ℕ)).gapPowerSum 1 : K) =
      ((x : K) - 1) * ((y : K) - 1) *
        (2 * (x : K) * (y : K) - (x : K) - (y : K) - 1) / 12 := by
  have ha : ∀ j : Fin 2, 0 < ![x, y] j := fun j ↦ by
    fin_cases j <;> assumption
  have hgcd : Nat.setGcd (Set.range ![x, y]) = 1 := by
    rw [← AddSubmonoid.isNumericalSemigroup_closure_iff, closure_range_pair,
      AddSubmonoid.isNumericalSemigroup_closure_pair_iff]
    exact hxy
  rw [← closure_range_pair x y, th_h1 (K := K) ha hgcd 1]
  exact th_h1_rhs_pair_one hx hxy

end Specializations

section Witnesses

private lemma mem_closure_three_eleven_seventeen_prop {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure (Set.range ![3, 11, 17])) :
    n % 3 = 0 ∨ (n % 3 = 2 ∧ 11 ≤ n) ∨ (n % 3 = 1 ∧ 22 ≤ n) := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    fin_cases j <;> decide
  | zero => left; decide
  | add x y _ _ ihx ihy => omega

/-- Non-vacuity witness on `a = ![3, 4, 5]`: evaluates `th_h1` at `μ = 1, 2` to `1 + 2 = 3` and
`1^2 + 2^2 = 5`, and checks `th_h1_one`. -/
example :
    ((AddSubmonoid.closure (Set.range ![3, 4, 5])).gapPowerSum 1 : ℚ) = 3 ∧
      ((AddSubmonoid.closure (Set.range ![3, 4, 5])).gapPowerSum 2 : ℚ) = 5 := by
  let v : Fin 3 → ℕ := ![3, 4, 5]
  have hrange : Set.range v = ({3, 4, 5} : Set ℕ) := by
    ext x
    simp only [v, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have hS : (AddSubmonoid.closure (Set.range v)).IsNumericalSemigroup := by
    rw [hrange]
    exact AddSubmonoid.isNumericalSemigroup_closure_three_four_five
  have hgcd : Nat.setGcd (Set.range v) = 1 :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff _).mp hS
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
  have hv0 : v 0 = 3 := rfl
  have hIco : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  refine ⟨?_, ?_⟩
  · rw [th_h1_one (K := ℚ) ha hgcd, hv0, hIco, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), hm1, hm2]
    norm_num
  · rw [th_h1 (K := ℚ) ha hgcd 2, hv0, hIco]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hIcc1, hIcc2, hIcc3, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hm1, hm2]
    norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]

/-- Section 3.1 concrete non-vacuity witness on `a = ![3, 11, 17]` (`m_1 = 22`, `m_2 = 11`):
evaluates `th_h1` at `μ = 1, 2` to `85` and `1045`. -/
example :
    ((AddSubmonoid.closure (Set.range ![3, 11, 17])).gapPowerSum 1 : ℚ) = 85 ∧
      ((AddSubmonoid.closure (Set.range ![3, 11, 17])).gapPowerSum 2 : ℚ) = 1045 := by
  let v : Fin 3 → ℕ := ![3, 11, 17]
  have hgcd : Nat.setGcd (Set.range v) = 1 := by
    have h3 : Nat.setGcd (Set.range v) ∣ 3 := Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
    have h11 : Nat.setGcd (Set.range v) ∣ 11 := Nat.setGcd_dvd_of_mem ⟨1, rfl⟩
    exact Nat.dvd_one.mp (Nat.dvd_gcd h3 h11)
  have hS : (AddSubmonoid.closure (Set.range v)).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_range hgcd
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by
    fin_cases j <;> decide
  have hm1 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 1 = 22 := by
    refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 1 22).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact (AddSubmonoid.closure (Set.range v)).add_mem
        (mem_closure_range_self v 1) (mem_closure_range_self v 1)
    · rintro s ⟨hs, hsmod⟩
      have hprop := mem_closure_three_eleven_seventeen_prop hs
      have hmod : s % 3 = 1 := hsmod
      omega
  have hm2 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 2 = 11 := by
    refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 2 11).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact mem_closure_range_self v 1
    · rintro s ⟨hs, hsmod⟩
      have hprop := mem_closure_three_eleven_seventeen_prop hs
      have hmod : s % 3 = 2 := hsmod
      omega
  have hv0 : v 0 = 3 := rfl
  have hIco : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  refine ⟨?_, ?_⟩
  · rw [th_h1_one (K := ℚ) ha hgcd, hv0, hIco, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), hm1, hm2]
    norm_num
  · rw [th_h1 (K := ℚ) ha hgcd 2, hv0, hIco]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hIcc1, hIcc2, hIcc3, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hm1, hm2]
    norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]

/-- Two-generator specialization witness on `{3, 5}` (`th_h1_pair_one` evaluates to `14`) and
boundary witness at `a 0 = 1` (`![1, 2]`, where `Ico 1 1 = ∅` gives `0`). -/
example :
    ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 : ℚ) = 14 ∧
      ((AddSubmonoid.closure (Set.range ![1, 2])).gapPowerSum 3 : ℚ) = 0 := by
  let u : Fin 2 → ℕ := ![1, 2]
  have hgcd : Nat.setGcd (Set.range u) = 1 := by
    have h1 : Nat.setGcd (Set.range u) ∣ 1 := Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
    exact Nat.dvd_one.mp h1
  have ha : ∀ j : Fin 2, 0 < u j := fun j ↦ by
    fin_cases j <;> decide
  refine ⟨?_, ?_⟩
  · rw [th_h1_pair_one (K := ℚ) (by decide) (by decide) (by decide)]
    norm_num
  · rw [th_h1 (K := ℚ) ha hgcd 3]
    change ∑ κ ∈ Finset.range 4, ∑ j ∈ Finset.Icc 1 (κ + 1), _ * ∑ _ ∈ Finset.Ico 1 1, _ = 0
    simp

end Witnesses

end Papers.arxiv_2101_04298
