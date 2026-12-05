module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2106_06864.GeneratingFunctions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic

/-!
# Canonical Reduced Numerator and Denominator Polynomials of `D^n_1`

This module formalizes the polynomial structure, coprimality, and even-degree extraction
properties in Theorem 3.6 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and
Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*
(`arXiv:2106.06864v1`), under standard Lean axioms.

Iterating the starting-plate difference recursion `genSeries_eq_sub` constructs canonical integer
polynomials `nuPoly n` (`nu(D^n_1)`) and `dePoly n` (`de(D^n_1)`) in `ℤ[t_1, ..., t_n]` satisfying
`de(D^n_1) · D^n_1 = nu(D^n_1)`. We establish the parity of their monomial supports, the
independence of `nu(D^n_1)` from `t_1`, the shift recursion relating `de(D^{m+1}_1)` to
`de(D^m_1)` and `nu(D^{m+1}_1)`, their coprimality in `ℤ[t_1, ..., t_n]`, and the even-degree
generating series identity `e(D^n_1) · de(D^n_1) = 1`.

## Main declarations

* `Papers.arxiv_2106_06864.nuPoly`, `Papers.arxiv_2106_06864.dePoly`: canonical reduced
  numerator and denominator polynomials `nu(D^n_1)` and `de(D^n_1)` in `ℤ[t_1, ..., t_n]`.
* `Papers.arxiv_2106_06864.dePoly_mul_genSeries`: clearing-denominators identity
  `de(D^n_1) · D^n_1 = nu(D^n_1)` in `ℤ⟦t_1, ..., t_n⟧` for `n ≥ 1`.
* `Papers.arxiv_2106_06864.nuPoly_sub_one_support_odd`,
  `Papers.arxiv_2106_06864.dePoly_support_even`,
  `Papers.arxiv_2106_06864.degreeOf_zero_nuPoly`: parity of total degrees in `nu(D^n_1) - 1`
  and `de(D^n_1)` and independence of `nu(D^n_1)` from `t_1`.
* `Papers.arxiv_2106_06864.dePoly_succ_eq`,
  `Papers.arxiv_2106_06864.isRelPrime_nuPoly_dePoly`: variable-shift recursion and coprimality
  of `nu(D^n_1)` and `de(D^n_1)` in `ℤ[t_1, ..., t_n]`.
* `Papers.arxiv_2106_06864.evenSeries_genSeries_mul_dePoly`: even-degree generating series
  identity `e(D^n_1) · de(D^n_1) = 1` for `n ≥ 1`.

## Source correspondence

* Section 3, Theorem 3.6 (polynomial structure & parity identity): `nuPoly`, `dePoly`,
  `dePoly_mul_genSeries`, `nuPoly_sub_one_support_odd`, `dePoly_support_even`,
  `degreeOf_zero_nuPoly`, `dePoly_succ_eq`, `isRelPrime_nuPoly_dePoly`,
  `evenSeries_genSeries_mul_dePoly`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Canonical Reduced Numerator and Denominator Polynomials (`nuPoly`, `dePoly`) -/

private noncomputable def auxP (n : ℕ) : ℕ → MvPolynomial (Fin n) ℤ
  | 0 => 1
  | k + 1 =>
    1 - Finset.univ.attach.sum fun (x : {a : Fin n // a ∈ (Finset.univ : Finset (Fin n))}) ↦
      if x.1.val < k + 1 then
        (∑ b : Fin n with (x.1 < b ∧ b.val ≤ k + 1),
          MvPolynomial.X b * MvPolynomial.X x.1) * auxP n x.1.val
      else 0

private noncomputable def auxQ (n : ℕ) : ℕ → MvPolynomial (Fin n) ℤ
  | 0 => 0
  | k + 1 =>
    -(∑ j : Fin n with (0 < j.val ∧ j.val ≤ k + 1), MvPolynomial.X j) -
      Finset.univ.attach.sum fun (x : {a : Fin n // a ∈ (Finset.univ : Finset (Fin n))}) ↦
        if x.1.val < k + 1 then
          (∑ b : Fin n with (x.1 < b ∧ b.val ≤ k + 1),
            MvPolynomial.X b * MvPolynomial.X x.1) * auxQ n x.1.val
        else 0

private lemma auxP_zero (n : ℕ) : auxP n 0 = 1 := by simp [auxP]

private lemma auxQ_zero (n : ℕ) : auxQ n 0 = 0 := by simp [auxQ]

private lemma auxP_eq (n k : ℕ) :
    auxP n k =
      1 - ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b.val ≤ k),
        MvPolynomial.X b * MvPolynomial.X a * auxP n a.val := by
  cases k with
  | zero =>
    rw [auxP_zero]
    have hemp : ∀ a : Fin n, (Finset.univ.filter fun b : Fin n ↦ a < b ∧ b.val ≤ 0) = ∅ := by
      intro a; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := Fin.lt_def.mp h.1; omega
    simp_rw [hemp]
    simp
  | succ k =>
    rw [auxP, Finset.sum_attach (Finset.univ : Finset (Fin n)) fun a : Fin n ↦
      if a.val < k + 1 then
        (∑ b : Fin n with (a < b ∧ b.val ≤ k + 1),
          MvPolynomial.X b * MvPolynomial.X a) * auxP n a.val
      else 0]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [Finset.sum_mul]
    · symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have := Fin.lt_def.mp hb.1; omega

private lemma auxQ_eq (n k : ℕ) :
    auxQ n k =
      -(∑ j : Fin n with (0 < j.val ∧ j.val ≤ k), MvPolynomial.X j) -
        ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b.val ≤ k),
          MvPolynomial.X b * MvPolynomial.X a * auxQ n a.val := by
  cases k with
  | zero =>
    rw [auxQ_zero]
    have hemp1 : (Finset.univ.filter fun j : Fin n ↦ 0 < j.val ∧ j.val ≤ 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hemp2 : ∀ a : Fin n, (Finset.univ.filter fun b : Fin n ↦ a < b ∧ b.val ≤ 0) = ∅ := by
      intro a; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := Fin.lt_def.mp h.1; omega
    simp_rw [hemp1, hemp2]
    simp
  | succ k =>
    rw [auxQ, Finset.sum_attach (Finset.univ : Finset (Fin n)) fun a : Fin n ↦
      if a.val < k + 1 then
        (∑ b : Fin n with (a < b ∧ b.val ≤ k + 1),
          MvPolynomial.X b * MvPolynomial.X a) * auxQ n a.val
      else 0]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [Finset.sum_mul]
    · symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have := Fin.lt_def.mp hb.1; omega

private lemma genSeries_eq_auxP_mul_add_auxQ {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    genSeries ℤ n i =
      (auxP n i.val : MvPowerSeries (Fin n) ℤ) * genSeries ℤ n ⟨0, by omega⟩ +
        (auxQ n i.val : MvPowerSeries (Fin n) ℤ) := by
  suffices ∀ m : ℕ, ∀ i : Fin n, i.val = m →
      genSeries ℤ n i =
        (auxP n i.val : MvPowerSeries (Fin n) ℤ) * genSeries ℤ n ⟨0, by omega⟩ +
          (auxQ n i.val : MvPowerSeries (Fin n) ℤ) from this i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him
    subst him
    rw [genSeries_eq_sub hn i, auxP_eq n i.val, auxQ_eq n i.val]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_neg,
      map_sum, map_mul]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    have hfilt1 : (Finset.univ.filter fun j : Fin n ↦ 0 < j.val ∧ j.val ≤ i.val) =
        Finset.univ.filter (fun j : Fin n ↦ 0 < j.val ∧ j ≤ i) := rfl
    have hfilt2 : ∀ a : Fin n, (Finset.univ.filter fun b : Fin n ↦ a < b ∧ b.val ≤ i.val) =
        Finset.univ.filter (fun b : Fin n ↦ a < b ∧ b ≤ i) := fun _ ↦ rfl
    simp_rw [hfilt1, hfilt2]
    have hstep :
        (∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b ≤ i),
            MvPowerSeries.X b * MvPowerSeries.X a * genSeries ℤ n a) =
          (∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b ≤ i),
              MvPowerSeries.X b * MvPowerSeries.X a * (auxP n a.val : MvPowerSeries (Fin n) ℤ)) *
            genSeries ℤ n ⟨0, by omega⟩ +
          ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b ≤ i),
            MvPowerSeries.X b * MvPowerSeries.X a * (auxQ n a.val : MvPowerSeries (Fin n) ℤ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hlt : a.val < i.val := lt_of_lt_of_le (Fin.lt_def.mp hb.1) (Fin.le_def.mp hb.2)
      rw [ih a.val hlt a rfl]
      ring
    rw [hstep]
    ring

/-- Canonical reduced numerator polynomial `nu(D^n_1) ∈ ℤ[t_1, ..., t_n]` of the generating
function `D^n_1`. -/
noncomputable def nuPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  1 - auxQ n (n - 1)

/-- Canonical reduced denominator polynomial `de(D^n_1) ∈ ℤ[t_1, ..., t_n]` of the generating
function `D^n_1`. -/
noncomputable def dePoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  auxP n (n - 1)

private lemma nuPoly_def (n : ℕ) : nuPoly n = 1 - auxQ n (n - 1) := by rfl

private lemma dePoly_def (n : ℕ) : dePoly n = auxP n (n - 1) := by rfl

@[simp]
lemma nuPoly_zero : nuPoly 0 = 1 := by
  rw [nuPoly_def, show (0 : ℕ) - 1 = 0 by rfl, auxQ_zero, sub_zero]

@[simp]
lemma dePoly_zero : dePoly 0 = 1 := by
  rw [dePoly_def, show (0 : ℕ) - 1 = 0 by rfl, auxP_zero]

@[simp]
lemma nuPoly_one : nuPoly 1 = 1 := by
  rw [nuPoly_def, show (1 : ℕ) - 1 = 0 by rfl, auxQ_zero, sub_zero]

@[simp]
lemma dePoly_one : dePoly 1 = 1 := by
  rw [dePoly_def, show (1 : ℕ) - 1 = 0 by rfl, auxP_zero]

/-- Fundamental clearing-denominators identity: `de(D^n_1) · D^n_1 = nu(D^n_1)` in
`ℤ⟦t_1, ..., t_n⟧` for every `n ≥ 1`. -/
theorem dePoly_mul_genSeries {n : ℕ} (hn : 1 ≤ n) :
    (dePoly n : MvPowerSeries (Fin n) ℤ) * genSeries ℤ n ⟨0, hn⟩ =
      (nuPoly n : MvPowerSeries (Fin n) ℤ) := by
  by_cases hn2 : 2 ≤ n
  · have hlast := genSeries_eq_auxP_mul_add_auxQ hn2 ⟨n - 1, by omega⟩
    have h1 := genSeries_last ℤ (n := n) (by omega)
    have hidx : (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := rfl
    rw [hidx, h1] at hlast
    have hsub : ((nuPoly n : MvPolynomial (Fin n) ℤ) : MvPowerSeries (Fin n) ℤ) =
        1 - (auxQ n (n - 1) : MvPowerSeries (Fin n) ℤ) := by
      simpa [nuPoly_def] using map_sub MvPolynomial.coeToMvPowerSeries.ringHom 1 (auxQ n (n - 1))
    rw [dePoly_def, hsub]
    have hval : (⟨n - 1, by omega⟩ : Fin n).val = n - 1 := rfl
    rw [hval] at hlast
    linear_combination -hlast
  · have hn1 : n = 1 := by omega
    subst hn1
    have h1 := genSeries_last ℤ (n := 1) Nat.one_pos
    simpa [dePoly_one, nuPoly_one] using h1

@[simp, grind =]
lemma constantCoeff_dePoly (n : ℕ) : MvPolynomial.constantCoeff (dePoly n) = 1 := by
  rw [dePoly_def, auxP_eq]
  simp

@[simp, grind =]
lemma constantCoeff_nuPoly (n : ℕ) : MvPolynomial.constantCoeff (nuPoly n) = 1 := by
  rw [nuPoly_def, auxQ_eq]
  simp

private lemma support_sum_subset {σ R ι : Type*} [CommSemiring R] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion fun i ↦ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union Finset.Subset.rfl ih)

private lemma mem_support_X_mul_X_mul {n : ℕ} {a b : Fin n} {p : MvPolynomial (Fin n) ℤ}
    {d : Fin n →₀ ℕ} (hd : d ∈ (MvPolynomial.X b * MvPolynomial.X a * p).support) :
    ∃ v ∈ p.support, (∑ k : Fin n, d k) = 2 + ∑ k : Fin n, v k := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at huv
  have hu : (MvPolynomial.X b * MvPolynomial.X a : MvPolynomial (Fin n) ℤ).coeff u ≠ 0 :=
    left_ne_zero_of_mul hne
  have hv : v ∈ p.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial] at hu
  by_cases hu_eq : Finsupp.single b 1 + Finsupp.single a 1 = u
  · subst hu_eq
    refine ⟨v, hv, ?_⟩
    rw [← huv]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have hsb : (∑ k : Fin n, Finsupp.single b 1 k) = 1 := by simp
    have hsa : (∑ k : Fin n, Finsupp.single a 1 k) = 1 := by simp
    rw [hsb, hsa]
  · simp [hu_eq] at hu

private lemma auxP_support_even (n : ℕ) :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ), d ∈ (auxP n m).support → Even (∑ k : Fin n, d k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hd
    rw [auxP_eq] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) _ _ hd) with hd1 | hd2
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd1
      by_cases hd0 : (0 : Fin n →₀ ℕ) = d
      · subst hd0; simp
      · simp [hd0] at hd1
    · rcases Finset.mem_biUnion.mp (support_sum_subset _ _ hd2) with ⟨a, _, hda⟩
      rcases Finset.mem_biUnion.mp (support_sum_subset _ _ hda) with ⟨b, hb, hdb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨v, hv, hsum⟩ := mem_support_X_mul_X_mul hdb
      have ha_lt : a.val < m := lt_of_lt_of_le (Fin.lt_def.mp hb.1) hb.2
      rcases ih a.val ha_lt v hv with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

private lemma auxQ_support_odd (n : ℕ) :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ), d ∈ (auxQ n m).support → Odd (∑ k : Fin n, d k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hd
    rw [auxQ_eq] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) _ _ hd) with hd1 | hd2
    · rw [MvPolynomial.support_neg] at hd1
      rcases Finset.mem_biUnion.mp (support_sum_subset _ _ hd1) with ⟨j, _, hdj⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hdj
      by_cases hdj_eq : Finsupp.single j 1 = d
      · subst hdj_eq; exact ⟨0, by simp⟩
      · simp [hdj_eq] at hdj
    · rcases Finset.mem_biUnion.mp (support_sum_subset _ _ hd2) with ⟨a, _, hda⟩
      rcases Finset.mem_biUnion.mp (support_sum_subset _ _ hda) with ⟨b, hb, hdb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨v, hv, hsum⟩ := mem_support_X_mul_X_mul hdb
      have ha_lt : a.val < m := lt_of_lt_of_le (Fin.lt_def.mp hb.1) hb.2
      rcases ih a.val ha_lt v hv with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- Every monomial appearing in `nuPoly n - 1` has odd total degree. -/
theorem nuPoly_sub_one_support_odd {n : ℕ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (nuPoly n - 1).support) : Odd (∑ k : Fin n, d k) := by
  have hsub : nuPoly n - 1 = -auxQ n (n - 1) := by rw [nuPoly_def]; ring
  rw [hsub, MvPolynomial.support_neg] at hd
  exact auxQ_support_odd n (n - 1) d hd

/-- Every monomial appearing in `dePoly n` has even total degree. -/
theorem dePoly_support_even {n : ℕ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (dePoly n).support) : Even (∑ k : Fin n, d k) :=
  auxP_support_even n (n - 1) d hd

private lemma zero_notMem_vars_auxQ {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, (⟨0, hn⟩ : Fin n) ∉ (auxQ n m).vars := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [auxQ_eq]
    intro hmem
    let p₁ : MvPolynomial (Fin n) ℤ :=
      -(∑ j : Fin n with (0 < j.val ∧ j.val ≤ m), MvPolynomial.X j)
    let p₂ : MvPolynomial (Fin n) ℤ :=
      ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b.val ≤ m),
        MvPolynomial.X b * MvPolynomial.X a * auxQ n a.val
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := p₁) (q := p₂) hmem) with h1 | h2
    · rw [MvPolynomial.vars_neg] at h1
      rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h1) with ⟨j, hj, hjv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at hjv
      exact Nat.ne_of_gt hj.1 (congr_arg Fin.val hjv).symm
    · rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h2) with ⟨a, _, ha⟩
      rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ha) with ⟨b, hb, hbv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      by_cases ha0 : a.val = 0
      · simp [ha0, auxQ_zero] at hbv
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hbv) with hab | hq
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hab) with hvb | hva
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvb
            have : b.val = 0 := (congr_arg Fin.val hvb).symm
            have hlt := Fin.lt_def.mp hb.1
            omega
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hva
            exact ha0 (congr_arg Fin.val hva).symm
        · have ha_lt : a.val < m := lt_of_lt_of_le (Fin.lt_def.mp hb.1) hb.2
          exact ih a.val ha_lt hq

/-- The numerator polynomial `nuPoly n` does not involve the first variable `t_1` (`X 0`). -/
theorem degreeOf_zero_nuPoly {n : ℕ} (hn : 0 < n) :
    MvPolynomial.degreeOf ⟨0, hn⟩ (nuPoly n) = 0 := by
  by_contra hne
  have hmem : (⟨0, hn⟩ : Fin n) ∈ (nuPoly n).vars :=
    MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne
  rw [nuPoly_def] at hmem
  rcases Finset.mem_union.mp
      (MvPolynomial.vars_sub_subset (p := (1 : MvPolynomial (Fin n) ℤ))
        (q := auxQ n (n - 1)) hmem) with h1 | h2
  · rw [MvPolynomial.vars_one] at h1
    exact Finset.notMem_empty _ h1
  · exact zero_notMem_vars_auxQ hn (n - 1) h2

private lemma auxP_succ_eq (m : ℕ) :
    ∀ k : ℕ,
      auxP (m + 1) (k + 1) =
        MvPolynomial.rename Fin.succ (auxP m k) +
          MvPolynomial.X 0 * auxQ (m + 1) (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [auxP_eq (m + 1) (k + 1), auxP_eq m k, auxQ_eq (m + 1) (k + 1)]
    rw [Fin.sum_univ_succ]
    have ha0 :
        (∑ b : Fin (m + 1) with ((0 : Fin (m + 1)) < b ∧ b.val ≤ k + 1),
            MvPolynomial.X b * MvPolynomial.X 0 * auxP (m + 1) (0 : Fin (m + 1)).val) =
          MvPolynomial.X 0 *
            ∑ j : Fin (m + 1) with (0 < j.val ∧ j.val ≤ k + 1), MvPolynomial.X j := by
      simp only [Fin.val_zero, auxP_zero, mul_one, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun b _ ↦ mul_comm _ _
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr (by constructor <;> intro h <;> exact (by omega : 0 < b.val)) Iff.rfl
    have hq0 :
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1) with (a < b ∧ b.val ≤ k + 1),
            MvPolynomial.X b * MvPolynomial.X a * auxQ (m + 1) a.val) =
          ∑ a' : Fin m, ∑ b' : Fin m with (a' < b' ∧ b'.val ≤ k),
            MvPolynomial.X b'.succ * MvPolynomial.X a'.succ * auxQ (m + 1) (a'.val + 1) := by
      rw [Fin.sum_univ_succ]
      have hz : (∑ b : Fin (m + 1) with ((0 : Fin (m + 1)) < b ∧ b.val ≤ k + 1),
          MvPolynomial.X b * MvPolynomial.X 0 * auxQ (m + 1) (0 : Fin (m + 1)).val) = 0 := by
        simp [auxQ_zero]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp_rw [Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      have hb0 : ¬ (a'.succ < (0 : Fin (m + 1)) ∧ (0 : Fin (m + 1)).val ≤ k + 1) := by
        intro h; have := Fin.lt_def.mp h.1; simp at this
      rw [ite_eq_right hb0, zero_add]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have hcond : (a'.succ < b'.succ ∧ b'.succ.val ≤ k + 1) ↔ (a' < b' ∧ b'.val ≤ k) :=
        and_congr Fin.succ_lt_succ_iff (by simp [Fin.val_succ])
      by_cases h : a' < b' ∧ b'.val ≤ k
      · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, Fin.val_succ]
      · rw [ite_eq_right (fun h' ↦ h (hcond.mp h')), ite_eq_right h]
    have hasucc :
        (∑ a' : Fin m, ∑ b : Fin (m + 1) with (a'.succ < b ∧ b.val ≤ k + 1),
            MvPolynomial.X b * MvPolynomial.X a'.succ * auxP (m + 1) a'.succ.val) =
          MvPolynomial.rename Fin.succ
            (∑ a' : Fin m, ∑ b' : Fin m with (a' < b' ∧ b'.val ≤ k),
              MvPolynomial.X b' * MvPolynomial.X a' * auxP m a'.val) +
          MvPolynomial.X 0 *
            ∑ a' : Fin m, ∑ b' : Fin m with (a' < b' ∧ b'.val ≤ k),
              MvPolynomial.X b'.succ * MvPolynomial.X a'.succ * auxQ (m + 1) (a'.val + 1) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have inner_eq :
          (∑ b : Fin (m + 1) with (a'.succ < b ∧ b.val ≤ k + 1),
              MvPolynomial.X b * MvPolynomial.X a'.succ * auxP (m + 1) a'.succ.val) =
            ∑ b' : Fin m with (a' < b' ∧ b'.val ≤ k),
              MvPolynomial.X b'.succ * MvPolynomial.X a'.succ * auxP (m + 1) (a'.val + 1) := by
        simp_rw [Finset.sum_filter]
        rw [Fin.sum_univ_succ]
        have hb0 : ¬ (a'.succ < (0 : Fin (m + 1)) ∧ (0 : Fin (m + 1)).val ≤ k + 1) := by
          intro h; have := Fin.lt_def.mp h.1; simp at this
        rw [ite_eq_right hb0, zero_add]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hcond : (a'.succ < b'.succ ∧ b'.succ.val ≤ k + 1) ↔ (a' < b' ∧ b'.val ≤ k) :=
          and_congr Fin.succ_lt_succ_iff (by simp [Fin.val_succ])
        by_cases h : a' < b' ∧ b'.val ≤ k
        · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, Fin.val_succ]
        · rw [ite_eq_right (fun h' ↦ h (hcond.mp h')), ite_eq_right h]
      rw [inner_eq, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' hb' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      have ha'_lt : a'.val < k := lt_of_lt_of_le (Fin.lt_def.mp hb'.1) hb'.2
      rw [ih a'.val ha'_lt, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
      ring
    rw [ha0, hasucc, hq0, map_sub, map_one]
    ring

/-- Recursive variable-shift relation between `dePoly (m + 1)`, `dePoly m`, and `nuPoly (m + 1)`:
`de(D^{m+1}_1) = rename succ (de(D^m_1)) - t_1 (nu(D^{m+1}_1) - 1)` for `m ≥ 1`. -/
theorem dePoly_succ_eq {m : ℕ} (hm : 1 ≤ m) :
    dePoly (m + 1) =
      MvPolynomial.rename Fin.succ (dePoly m) -
        MvPolynomial.X 0 * (nuPoly (m + 1) - 1) := by
  have h := auxP_succ_eq m (m - 1)
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq] at h
  rw [dePoly_def, dePoly_def, nuPoly_def]
  have hm_sub : m + 1 - 1 = m := by omega
  rw [hm_sub, h]
  ring

/-- The polynomials `nuPoly n` and `dePoly n` are relatively prime in `ℤ[t_1, ..., t_n]`,
confirming that `nuPoly n` and `dePoly n` are the canonical reduced numerator and denominator of
`D^n_1`. -/
theorem isRelPrime_nuPoly_dePoly (n : ℕ) : IsRelPrime (nuPoly n) (dePoly n) := by
  rcases n with _ | m
  · intro d hd _; rw [nuPoly_zero] at hd; exact isUnit_of_dvd_one hd
  · by_cases hm : m = 0
    · subst hm; intro d hd _; rw [nuPoly_one] at hd; exact isUnit_of_dvd_one hd
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      intro d hd_nu hd_de
      have hnu_ne : nuPoly (m + 1) ≠ 0 := by
        intro h0
        have hc := constantCoeff_nuPoly (m + 1)
        rw [h0, map_zero] at hc
        omega
      obtain ⟨q, hq_eq⟩ := hd_nu
      have hd_ne : d ≠ 0 := by rintro rfl; rw [zero_mul] at hq_eq; exact hnu_ne hq_eq
      have hq_ne : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq_eq; exact hnu_ne hq_eq
      have hdeg0 : MvPolynomial.degreeOf (0 : Fin (m + 1)) d = 0 := by
        have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin (m + 1))) hd_ne hq_ne
        have hnu0 := degreeOf_zero_nuPoly (Nat.succ_pos m)
        change MvPolynomial.degreeOf (0 : Fin (m + 1)) (nuPoly (m + 1)) = 0 at hnu0
        rw [← hq_eq, hnu0] at hmul
        omega
      have hd_notMem : (0 : Fin (m + 1)) ∉ d.vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hdeg0
      let φ (r : ℤ) : MvPolynomial (Fin (m + 1)) ℤ →+* MvPolynomial (Fin (m + 1)) ℤ :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun k : Fin (m + 1) ↦ if k = 0 then MvPolynomial.C r else MvPolynomial.X k)
      have hfix : ∀ (p : MvPolynomial (Fin (m + 1)) ℤ), (0 : Fin (m + 1)) ∉ p.vars →
          ∀ r : ℤ, φ r p = p := by
        intro p hp r
        have hvars : ∀ k ∈ p.vars,
            (if k = (0 : Fin (m + 1)) then MvPolynomial.C r else MvPolynomial.X k) =
              MvPolynomial.X k := by
          intro k hk
          have hne : k ≠ (0 : Fin (m + 1)) := fun hk0 ↦ hp (hk0 ▸ hk)
          simp [hne]
        calc
          φ r p = MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X p :=
            MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ ↦ hvars k hk) rfl
          _ = p := MvPolynomial.eval₂_eta p
      have hsub_notMem : (0 : Fin (m + 1)) ∉ (nuPoly (m + 1) - 1).vars := by
        intro hmem
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := nuPoly (m + 1)) (q := 1)
            hmem) with h1 | h2
        · exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp h1
            (degreeOf_zero_nuPoly (Nat.succ_pos m))
        · rw [MvPolynomial.vars_one] at h2
          exact Finset.notMem_empty _ h2
      have hren_notMem : (0 : Fin (m + 1)) ∉ (MvPolynomial.rename Fin.succ (dePoly m)).vars := by
        intro hmem
        obtain ⟨j, _, hj⟩ := MvPolynomial.mem_vars_rename Fin.succ (dePoly m) hmem
        exact Fin.succ_ne_zero j hj
      have hφ0 : φ 0 (dePoly (m + 1)) = MvPolynomial.rename Fin.succ (dePoly m) := by
        rw [dePoly_succ_eq hm1, map_sub, map_mul, hfix _ hren_notMem 0, hfix _ hsub_notMem 0]
        have hx0 : φ 0 (MvPolynomial.X 0) = 0 := by simp [φ]
        rw [hx0, zero_mul, sub_zero]
      have hφ1 : φ 1 (dePoly (m + 1)) =
          MvPolynomial.rename Fin.succ (dePoly m) - (nuPoly (m + 1) - 1) := by
        rw [dePoly_succ_eq hm1, map_sub, map_mul, hfix _ hren_notMem 1, hfix _ hsub_notMem 1]
        have hx1 : φ 1 (MvPolynomial.X 0) = 1 := by simp [φ]
        rw [hx1, one_mul]
      have hdvd0 : d ∣ MvPolynomial.rename Fin.succ (dePoly m) := by
        have h := map_dvd (φ 0) hd_de
        rwa [hfix d hd_notMem 0, hφ0] at h
      have hdvd1 : d ∣ MvPolynomial.rename Fin.succ (dePoly m) - (nuPoly (m + 1) - 1) := by
        have h := map_dvd (φ 1) hd_de
        rwa [hfix d hd_notMem 1, hφ1] at h
      have hdvd_sub : d ∣ nuPoly (m + 1) - 1 := by
        have h := dvd_sub hdvd0 hdvd1
        have heq : MvPolynomial.rename Fin.succ (dePoly m) -
            (MvPolynomial.rename Fin.succ (dePoly m) - (nuPoly (m + 1) - 1)) =
            nuPoly (m + 1) - 1 := by ring
        rwa [heq] at h
      have hdvd_one : d ∣ 1 := by
        have h := dvd_sub ⟨q, hq_eq⟩ hdvd_sub
        have heq : nuPoly (m + 1) - (nuPoly (m + 1) - 1) = (1 : MvPolynomial (Fin (m + 1)) ℤ) :=
          by ring
        rwa [heq] at h
      exact isUnit_of_dvd_one hdvd_one

/-! ### Even-Part Generating Series Identity `e(D^n_1) · de(D^n_1) = 1` -/

private lemma evenSeries_mul_of_even {R : Type*} [CommSemiring R] {n : ℕ}
    (F G : MvPowerSeries (Fin n) R)
    (hG : ∀ d : Fin n →₀ ℕ, ¬ Even (∑ k : Fin n, d k) → MvPowerSeries.coeff d G = 0) :
    evenSeries (F * G) = evenSeries F * G := by
  classical
  ext d
  rw [coeff_evenSeries, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  split_ifs with he
  · refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_evenSeries]
    split_ifs with hu
    · rfl
    · have hv_odd : ¬ Even (∑ k : Fin n, v k) := by
        intro hv
        apply hu
        have hsum : (∑ k : Fin n, u k) + (∑ k : Fin n, v k) = ∑ k : Fin n, d k := by
          rw [← Finset.sum_add_distrib, ← huv]; rfl
        have hu_even : Even (∑ k : Fin n, u k) := (Nat.even_add.mp (hsum ▸ he)).mpr hv
        exact hu_even
      rw [hG v hv_odd, mul_zero, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_evenSeries]
    split_ifs with hu
    · have hv_odd : ¬ Even (∑ k : Fin n, v k) := by
        intro hv
        apply he
        have hsum : (∑ k : Fin n, u k) + (∑ k : Fin n, v k) = ∑ k : Fin n, d k := by
          rw [← Finset.sum_add_distrib, ← huv]; rfl
        rw [← hsum]
        exact hu.add hv
      rw [hG v hv_odd, mul_zero]
    · exact zero_mul _

private lemma evenSeries_nuPoly (n : ℕ) :
    evenSeries ((nuPoly n : MvPolynomial (Fin n) ℤ) : MvPowerSeries (Fin n) ℤ) = 1 := by
  classical
  ext d
  rw [coeff_evenSeries, MvPolynomial.coeff_coe, MvPowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : (nuPoly n).coeff 0 = 1 := constantCoeff_nuPoly n
    simp [h0]
  · rw [ite_eq_right hd0]
    split_ifs with he
    · by_contra hne
      have hmem : d ∈ (nuPoly n - 1).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one,
          ite_eq_right (Ne.symm hd0), sub_zero]
        exact hne
      rcases he with ⟨r, hr⟩
      rcases nuPoly_sub_one_support_odd hmem with ⟨s, hs⟩
      omega
    · rfl

/-- Fundamental even-part identity `e(D^n_1) · de(D^n_1) = 1` in `ℤ⟦t_1, ..., t_n⟧` for `n ≥ 1`. -/
theorem evenSeries_genSeries_mul_dePoly {n : ℕ} (hn : 1 ≤ n) :
    evenSeries (genSeries ℤ n ⟨0, hn⟩) * (dePoly n : MvPowerSeries (Fin n) ℤ) = 1 := by
  rw [← evenSeries_mul_of_even]
  · rw [mul_comm, dePoly_mul_genSeries hn, evenSeries_nuPoly]
  · intro d hd_not_even
    rw [MvPolynomial.coeff_coe]
    by_contra hne
    exact hd_not_even (dePoly_support_even (MvPolynomial.mem_support_iff.mpr hne))

end Papers.arxiv_2106_06864
