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

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants

import Papers.arxiv_2101_04298.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Sylvester Sums via Eulerian Polynomials and Two-Variable Formulas

This module formalizes Section 2 of Takao Komatsu and Yuan Zhang, *Weighted Sylvester sums on
the Frobenius set in more variables* (`arXiv:2101.04298`), under standard Lean axioms over
arbitrary fields `K` (and characteristic-zero fields where `2` or `a 0` appears in denominators).

Using the algebraic power-series relation between `AddSubmonoid.gapPolynomial` and
`AddSubmonoid.aperyPolynomial` together with the Hirzebruch–Eulerian generating identity from
`PaperLib.Combinatorics.Derangements.EulerianSeries`, all main theorems hold purely
algebraically without analytic convergence assumptions on the weight `lam : K`.

## Main declarations

- `Papers.arxiv_2101_04298.gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup`,
  `Papers.arxiv_2101_04298.th_hh`: general `μ`-th weighted Sylvester sum formula for a
  numerical semigroup and for a positive coprime generator tuple `a : Fin (k + 1) → ℕ` in terms
  of Eulerian numbers and Apéry residue minima modulo `a 0`.
- `Papers.arxiv_2101_04298.gapWeightedPowerSum_two_of_isNumericalSemigroup`,
  `Papers.arxiv_2101_04298.th_h2`: explicit quadratic (`μ = 2`) weighted Sylvester sum formula.
- `Papers.arxiv_2101_04298.gapWeightedPowerSum_one_of_isNumericalSemigroup`,
  `Papers.arxiv_2101_04298.th1`: explicit linear (`μ = 1`) weighted Sylvester sum formula when
  `lam ^ (a 0) ≠ 1`.
- `Papers.arxiv_2101_04298.gapWeightedPowerSum_one_of_pow_eq_one`,
  `Papers.arxiv_2101_04298.th1b`: explicit linear weighted Sylvester sum formula in characteristic
  zero when `lam ≠ 1` and `lam ^ (a 0) = 1`.
- `Papers.arxiv_2101_04298.cor1`,
  `Papers.arxiv_2101_04298.cor1_printed_counterexample`: alternating linear Sylvester sum
  (`lam = -1`) for odd `a 0` in characteristic zero, plus counterexample to the `i = 0` sum.
- `Papers.arxiv_2101_04298.weightedSylvesterSum_pair`,
  `Papers.arxiv_2101_04298.weightedSylvesterSum_pair_of_pow_eq_one`: closed-form two-variable
  weighted Sylvester sums for coprime positive generators `a` and `b` when `lam ^ b ≠ 1` and
  when `lam ^ b = 1` (`lam ≠ 1`).

## Source correspondence

Source file: `main.tex` (`arXiv:2101.04298v3`), Section 2.

- Theorem 1 (Section 2):
  `gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup`, `th_hh`.
- Theorem 2 (Section 2):
  `gapWeightedPowerSum_two_of_isNumericalSemigroup`, `th_h2`.
- Theorem 3 (Section 2):
  `gapWeightedPowerSum_one_of_isNumericalSemigroup`, `th1`.
- Theorem 4 (Section 2):
  `gapWeightedPowerSum_one_of_pow_eq_one`, `th1b`.
- Corollary 1 (Section 2): `cor1`, `cor1_printed_counterexample`. Note that `cor1` repairs the
  summation lower bound in the printed formula from `i = 0` to `Finset.Ico 1 (a 0)` (`i = 1`),
  since `m_0 = 0` contributes `1` to `(-1)^{m_i}` and is already absorbed into `(a_1 - 1) / 4`.
- Two-variable formulas (Section 2 and Eq. (3)):
  `weightedSylvesterSum_pair`, `weightedSylvesterSum_pair_of_pow_eq_one`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2101_04298

section PowerSeriesHelpers

private noncomputable def thetaOp {R : Type*} [CommRing R] (n : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun F := PowerSeries.mk fun r ↦ (r : R) ^ n * PowerSeries.coeff r F
  map_add' F G := by
    ext r
    simp [mul_add]
  map_smul' c F := by
    ext r
    simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

private lemma thetaOp_apply {R : Type*} [CommRing R] (n : ℕ) (F : R⟦X⟧) :
    thetaOp n F = PowerSeries.mk fun r ↦ (r : R) ^ n * PowerSeries.coeff r F := rfl

private lemma thetaOp_coeff {R : Type*} [CommRing R] (n r : ℕ) (F : R⟦X⟧) :
    PowerSeries.coeff r (thetaOp n F) = (r : R) ^ n * PowerSeries.coeff r F := by
  rw [thetaOp_apply, PowerSeries.coeff_mk]

private lemma thetaOp_C_mul {R : Type*} [CommRing R] (n : ℕ) (c : R) (F : R⟦X⟧) :
    thetaOp n (PowerSeries.C c * F) = PowerSeries.C c * thetaOp n F := by
  ext r
  simp [thetaOp_coeff]
  ring

private noncomputable def expandSeries {R : Type*} [CommRing R] (d : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun r ↦ if d ∣ r then PowerSeries.coeff (r / d) F else 0

private lemma expandSeries_coeff {R : Type*} [CommRing R] (d r : ℕ) (F : R⟦X⟧) :
    PowerSeries.coeff r (expandSeries d F) =
      if d ∣ r then PowerSeries.coeff (r / d) F else 0 :=
  PowerSeries.coeff_mk r _

private lemma expandSeries_one {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d) :
    expandSeries d (1 : R⟦X⟧) = 1 := by
  ext r
  rw [expandSeries_coeff, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Nat.zero_div]
  · have hr0 : r ≠ 0 := hr.ne'
    by_cases h1 : d ∣ r
    · have hdiv0 : r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hr h1) hd_pos).ne'
      simp [h1, hr0, hdiv0]
    · simp [h1, hr0]

private lemma expandSeries_add {R : Type*} [CommRing R] (d : ℕ) (F G : R⟦X⟧) :
    expandSeries d (F + G) = expandSeries d F + expandSeries d G := by
  ext r
  simp only [expandSeries_coeff, map_add]
  split_ifs <;> simp

private lemma ite_t {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs
  · rfl

private lemma ite_f {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split_ifs
  · rfl

private lemma expandSeries_mul {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d)
    (F G : R⟦X⟧) : expandSeries d (F * G) = expandSeries d F * expandSeries d G := by
  ext r
  rw [expandSeries_coeff]
  conv_rhs => rw [PowerSeries.coeff_mul]
  have hcongr : ∀ s : Finset (ℕ × ℕ),
      ∑ p ∈ s, PowerSeries.coeff p.1 (expandSeries d F) * PowerSeries.coeff p.2 (expandSeries d G) =
        ∑ p ∈ s, (if d ∣ p.1 then PowerSeries.coeff (p.1 / d) F else 0) *
          (if d ∣ p.2 then PowerSeries.coeff (p.2 / d) G else 0) := fun s ↦
    Finset.sum_congr rfl fun p _ ↦ by rw [expandSeries_coeff, expandSeries_coeff]
  rw [hcongr]
  by_cases hdvd : d ∣ r
  · rw [ite_t hdvd, PowerSeries.coeff_mul]
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k hd_pos]
    refine Finset.sum_of_injOn (fun p ↦ (d * p.1, d * p.2)) ?_ ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Nat.mul_left_cancel hd_pos heq.1) (Nat.mul_left_cancel hd_pos heq.2)
    · intro p hp
      rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      rw [← mul_add, hp]
    · intro q hq hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases h1 : d ∣ q.1 <;> by_cases h2 : d ∣ q.2
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        exfalso
        apply hnot
        refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
        rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
        apply Nat.mul_left_cancel hd_pos
        rw [mul_add, ← ha, ← hb, hq]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro p _
      simp [dvd_mul_right, Nat.mul_div_cancel_left _ hd_pos]
  · rw [ite_f hdvd]
    symm
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : d ∣ q.1
    · have h2 : ¬ d ∣ q.2 := fun h2 ↦ hdvd (hq ▸ dvd_add h1 h2)
      simp [h1, h2]
    · simp [h1]

private noncomputable def expandSeriesHom {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d) :
    R⟦X⟧ →+* R⟦X⟧ where
  toFun := expandSeries d
  map_one' := expandSeries_one hd_pos
  map_mul' := expandSeries_mul hd_pos
  map_zero' := by ext r; simp [expandSeries_coeff]
  map_add' := expandSeries_add d

private lemma expandSeriesHom_C {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d) (c : R) :
    expandSeriesHom hd_pos (PowerSeries.C c) = PowerSeries.C c := by
  ext r
  change PowerSeries.coeff r (expandSeries d (PowerSeries.C c)) =
    PowerSeries.coeff r (PowerSeries.C c)
  rw [expandSeries_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Nat.zero_div]
  · have hr0 : r ≠ 0 := hr.ne'
    by_cases h1 : d ∣ r
    · have hdiv0 : r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hr h1) hd_pos).ne'
      simp [h1, hr0, hdiv0]
    · simp [h1, hr0]

private lemma expandSeriesHom_X {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d) :
    expandSeriesHom hd_pos (PowerSeries.X : R⟦X⟧) = PowerSeries.X ^ d := by
  ext r
  change PowerSeries.coeff r (expandSeries d (PowerSeries.X : R⟦X⟧)) =
    PowerSeries.coeff r ((PowerSeries.X : R⟦X⟧) ^ d)
  rw [expandSeries_coeff, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hrd : r = d
  · subst hrd
    simp [Nat.div_self hd_pos]
  · have hrd_sym : d ≠ r := Ne.symm hrd
    rw [ite_eq_right (fun h ↦ absurd h hrd)]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨k, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left k hd_pos] at h2
      subst h2
      exact hrd_sym (mul_one d).symm
    · rfl
    · rfl

private lemma expandSeriesHom_coe_poly {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d)
    (P : R[X]) :
    expandSeriesHom hd_pos (P : R⟦X⟧) = ((P.comp (Polynomial.X ^ d) : R[X]) : R⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.coe_add, map_add, Polynomial.add_comp, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, expandSeriesHom_C,
      expandSeriesHom_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_pow,
      Polynomial.coe_X]

private lemma coe_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

private noncomputable def posTheta {R : Type*} [CommRing R] (n : ℕ) : R⟦X⟧ :=
  thetaOp n (PowerSeries.X * PowerSeries.mk 1)

private lemma posTheta_coeff {R : Type*} [CommRing R] (n r : ℕ) :
    PowerSeries.coeff r (posTheta n : R⟦X⟧) = if r = 0 then 0 else (r : R) ^ n := by
  rw [posTheta, thetaOp_coeff]
  cases r with
  | zero => simp
  | succ s => simp

private lemma expandSeriesHom_posTheta_coeff {R : Type*} [CommRing R] {d : ℕ} (hd_pos : 0 < d)
    (n r : ℕ) :
    PowerSeries.coeff r (expandSeriesHom hd_pos (posTheta n : R⟦X⟧)) =
      if d ∣ r ∧ r ≠ 0 then ((r / d : ℕ) : R) ^ n else 0 := by
  change PowerSeries.coeff r (expandSeries d (posTheta n : R⟦X⟧)) = _
  rw [expandSeries_coeff, posTheta_coeff]
  by_cases hdvd : d ∣ r
  · by_cases hr0 : r = 0
    · subst hr0; simp [Nat.zero_div]
    · have hpos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd) hd_pos
      simp [hdvd, hr0, hpos.ne']
  · simp [hdvd]

private noncomputable def posEulerianPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => Polynomial.X
  | n + 1 => Polynomial.X * Polynomial.hirzebruchEulerianPoly R (n + 1)

private lemma one_sub_X_mul_mk_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk 1 = 1 := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R 0
  have hmk : (PowerSeries.mk fun n : ℕ ↦ ((0 + n).choose 0 : R) : R⟦X⟧) = PowerSeries.mk 1 := by
    ext n
    simp
  rw [hmk, pow_one, mul_comm] at h
  exact h

private lemma one_sub_X_pow_mul_posTheta_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * posTheta n =
      ((Polynomial.X * Polynomial.hirzebruchEulerianPoly R n : R[X]) : R⟦X⟧) := by
  have hs : (posTheta n : R⟦X⟧) = PowerSeries.mk fun r : ℕ ↦ (r : R) ^ n := by
    ext r
    rw [posTheta_coeff, PowerSeries.coeff_mk]
    cases r with
    | zero => simp [zero_pow (Nat.ne_of_gt hn)]
    | succ s => simp
  rw [hs, PowerSeries.one_sub_X_pow_mul_sum_pow R hn, Polynomial.coe_mul, Polynomial.coe_X]

private lemma one_sub_X_pow_mul_posTheta (R : Type*) [CommRing R] (n : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * posTheta n = (posEulerianPoly R n : R⟦X⟧) := by
  rcases n with _ | m
  · have h0 : (posTheta 0 : R⟦X⟧) = PowerSeries.X * PowerSeries.mk 1 := by
      ext r
      rw [posTheta_coeff]
      cases r <;> simp
    rw [h0, zero_add, pow_one, posEulerianPoly, Polynomial.coe_X]
    calc
      (1 - PowerSeries.X : R⟦X⟧) * (PowerSeries.X * PowerSeries.mk 1)
        = PowerSeries.X * ((1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk 1) := by ring
      _ = PowerSeries.X := by rw [one_sub_X_mul_mk_one, mul_one]
  · rw [posEulerianPoly]
    exact one_sub_X_pow_mul_posTheta_of_pos R (Nat.succ_pos m)

private lemma pow_mul_eval_posEulerianPoly_inv {K : Type*} [Field K] {lam : K}
    (hlam0 : lam ≠ 0) (n : ℕ) :
    lam ^ (n + 1) * (posEulerianPoly K n).eval lam⁻¹ =
      ∑ j ∈ Finset.range (n + 1), (n.eulerianNumber (n - j) : K) * lam ^ j := by
  rcases n with _ | m
  · simp [posEulerianPoly, mul_inv_cancel₀ hlam0]
  · have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [posEulerianPoly, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.hirzebruchEulerianPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum,
      Finset.mul_sum]
    have hleft :
        ∑ k ∈ Finset.range (m + 1),
            lam ^ (m + 1 + 1) *
              (lam⁻¹ * (Polynomial.C ((m + 1).eulerianNumber k : K) *
                Polynomial.X ^ k).eval lam⁻¹) =
          ∑ k ∈ Finset.range (m + 1),
            ((m + 1).eulerianNumber k : K) * lam ^ (m + 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hpow : lam ^ (m + 1 + 1) * (lam⁻¹ * (lam⁻¹) ^ k) = lam ^ (m + 1 - k) := by
        rw [← pow_succ', inv_pow, ← pow_sub₀ lam hlam0 (by omega : k + 1 ≤ m + 1 + 1),
          show m + 1 + 1 - (k + 1) = m + 1 - k by omega]
      calc
        lam ^ (m + 1 + 1) * (lam⁻¹ * (((m + 1).eulerianNumber k : K) * (lam⁻¹) ^ k))
          = ((m + 1).eulerianNumber k : K) * (lam ^ (m + 1 + 1) * (lam⁻¹ * (lam⁻¹) ^ k)) := by
            ring
        _ = ((m + 1).eulerianNumber k : K) * lam ^ (m + 1 - k) := by rw [hpow]
    rw [hleft]
    symm
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.eulerianNumber_eq_zero_of_le hm le_rfl,
      Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect
      (fun k ↦ ((m + 1).eulerianNumber k : K) * lam ^ (m + 1 - k)) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m + 1 := Finset.mem_range.mp hk
    rw [show m + 1 - (k + 1) = m - k by omega, show m + 1 - 1 - k = m - k by omega,
      show m + 1 - (m - k) = k + 1 by omega]

private lemma gap_lt_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : d ∈ S) (hd_pos : 0 < d) {g : ℕ} (hg : g ∉ S) :
    g < S.aperyMin d (g % d) := by
  by_contra! hle
  have hmod : S.aperyMin d (g % d) % d = g % d := by
    have hm := AddSubmonoid.aperyMin_modEq hS hd_pos (g % d)
    simpa [Nat.ModEq, Nat.mod_mod] using hm
  let m := S.aperyMin d (g % d)
  have hdiv_le : m / d ≤ g / d := Nat.div_le_div_right hle
  have hdecomp : g = m + (g / d - m / d) * d := by
    have hg_eq := Nat.div_add_mod g d
    have hm_eq := Nat.div_add_mod m d
    nlinarith [Nat.sub_add_cancel hdiv_le]
  have hg_mem : g ∈ S := by
    rw [hdecomp]
    exact S.add_mem (AddSubmonoid.aperyMin_mem hS hd_pos _) (S.nsmul_mem hd _)
  exact hg hg_mem

private lemma aperyMin_eq_div_mul_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {d : ℕ} (hd_pos : 0 < d) {i : ℕ} (hi : i < d) :
    S.aperyMin d i / d * d + i = S.aperyMin d i := by
  have hm := AddSubmonoid.aperyMin_modEq hS hd_pos i
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at hm
  conv_lhs => rhs; rw [← hm]
  rw [mul_comm]
  exact Nat.div_add_mod (S.aperyMin d i) d

private lemma dvd_add_unique_mod {d u : ℕ} (hd_pos : 0 < d) (hu : 1 ≤ u) :
    d - 1 - (u - 1) % d < d ∧ d ∣ u + (d - 1 - (u - 1) % d) := by
  have hrem_lt : (u - 1) % d < d := Nat.mod_lt (u - 1) hd_pos
  refine ⟨by omega, ⟨(u - 1) / d + 1, ?_⟩⟩
  have hmod_eq := Nat.div_add_mod (u - 1) d
  rw [mul_add, mul_one]
  omega

private lemma unique_mod_shift_in_range {d u i : ℕ} (hd_pos : 0 < d) (hu : 1 ≤ u) (hi : i < d)
    (hdvd : d ∣ u + i) :
    i = d - 1 - (u - 1) % d := by
  have hi₀_lt : d - 1 - (u - 1) % d < d := (dvd_add_unique_mod hd_pos hu).1
  obtain ⟨k₁, hk₁⟩ := hdvd
  obtain ⟨k₀, hk₀⟩ := (dvd_add_unique_mod hd_pos hu).2
  have hdiff : (d : ℤ) * ((k₁ : ℤ) - (k₀ : ℤ)) =
      (i : ℤ) - ((d - 1 - (u - 1) % d : ℕ) : ℤ) := by
    zify at hk₁ hk₀
    linarith
  have hlt1 : -((d : ℤ)) < (i : ℤ) - ((d - 1 - (u - 1) % d : ℕ) : ℤ) := by omega
  have hlt2 : (i : ℤ) - ((d - 1 - (u - 1) % d : ℕ) : ℤ) < d := by omega
  have hk_zero : (k₁ : ℤ) - (k₀ : ℤ) = 0 := by nlinarith
  rw [hk_zero, mul_zero] at hdiff
  omega

end PowerSeriesHelpers

section GeneralWeightedSums

private lemma gapWeightedPowerSum_eq_eulerian_core {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) (hθ : (1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) * posTheta μ =
      (posEulerianPoly K μ : K⟦X⟧))
    {lam : K} (hlam0 : lam ≠ 0) (hlamd : lam ^ d ≠ 1) :
    S.gapWeightedPowerSum μ lam =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
          (∑ j ∈ Finset.range (n + 1),
            (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
          ∑ i ∈ Finset.range d,
            (S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)) +
        ((-1 : K) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1),
            (μ.eulerianNumber (μ - j) : K) * lam ^ j := by
  classical
  have hlam1 : lam ≠ 1 := fun h ↦ hlamd (by rw [h, one_pow])
  set y : K := lam⁻¹
  have hy_ne : y ≠ 0 := inv_ne_zero hlam0
  have hy1 : y ≠ 1 := fun h ↦ hlam1 (by simpa [y] using congrArg (·⁻¹) h)
  have hyd : y ^ d ≠ 1 := fun h ↦ hlamd (by
    have hyinv : (y ^ d)⁻¹ = 1⁻¹ := by rw [h, inv_one]
    rw [← inv_pow] at hyinv
    simpa [y] using hyinv)
  have h1_y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have h1_yd : 1 - y ^ d ≠ 0 := sub_ne_zero.mpr hyd.symm
  set M : ℕ := (Finset.range d).sup (S.aperyMin d)
  have hm_le_M : ∀ i ∈ Finset.range d, S.aperyMin d i ≤ M := fun i hi ↦ Finset.le_sup hi
  have hg_lt_M : ∀ g ∈ hS.finite_numericalGaps.toFinset, g < M := by
    intro g hg
    have hg_not : g ∉ S := by
      simpa [Set.Finite.mem_toFinset, AddSubmonoid.mem_numericalGaps] using hg
    have hlt := gap_lt_aperyMin hS hd hd_pos hg_not
    exact lt_of_lt_of_le hlt (hm_le_M _ (Finset.mem_range.mpr (Nat.mod_lt g hd_pos)))
  let Q : K[X] := ∑ g ∈ hS.finite_numericalGaps.toFinset,
    Polynomial.C ((g : K) ^ μ) * Polynomial.X ^ (M - g)
  let Fps : ℕ → K⟦X⟧ := fun i ↦ ∑ n ∈ Finset.range (μ + 1),
    PowerSeries.C ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
      ((PowerSeries.X : K⟦X⟧) ^ (M - S.aperyMin d i) * expandSeriesHom hd_pos (posTheta n))
  let Pps : ℕ → K⟦X⟧ := fun i ↦ ∑ q ∈ Finset.range (S.aperyMin d i / d),
    PowerSeries.C (((q * d + i : ℕ) : K) ^ μ) *
      (PowerSeries.X : K⟦X⟧) ^ (M - (q * d + i))
  have hQ_eq_sumP : (Q : K⟦X⟧) = ∑ i ∈ Finset.range d, Pps i := by
    rw [coe_sum_poly]
    have hterm : ∀ g : ℕ, ((Polynomial.C ((g : K) ^ μ) * Polynomial.X ^ (M - g) : K[X]) : K⟦X⟧) =
        PowerSeries.C ((g : K) ^ μ) * (PowerSeries.X : K⟦X⟧) ^ (M - g) := fun g ↦ by
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp_rw [hterm]
    exact AddSubmonoid.sum_numericalGaps_eq_sum_aperyMin hS hd hd_pos
      (fun g ↦ PowerSeries.C ((g : K) ^ μ) * (PowerSeries.X : K⟦X⟧) ^ (M - g))
  have hdiff_ps : (∑ i ∈ Finset.range d, Fps i) - (Q : K⟦X⟧) =
      (-1 : K) ^ μ • ((PowerSeries.X : K⟦X⟧) ^ M * posTheta μ) := by
    rw [hQ_eq_sumP, ← Finset.sum_sub_distrib]
    ext r
    rw [map_sum, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    have hcoeff_F : ∀ i ∈ Finset.range d, PowerSeries.coeff r (Fps i) =
        if M - S.aperyMin d i ≤ r ∧ d ∣ (r - (M - S.aperyMin d i)) ∧ r ≠ M - S.aperyMin d i
        then ((S.aperyMin d i : K) - (((r - (M - S.aperyMin d i)) / d : ℕ) : K) * (d : K)) ^ μ
        else 0 := by
      intro i _
      let m := S.aperyMin d i
      change PowerSeries.coeff r (∑ n ∈ Finset.range (μ + 1),
        PowerSeries.C ((μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n) *
          ((PowerSeries.X : K⟦X⟧) ^ (M - m) * expandSeriesHom hd_pos (posTheta n))) =
        if M - m ≤ r ∧ d ∣ (r - (M - m)) ∧ r ≠ M - m
        then ((m : K) - (((r - (M - m)) / d : ℕ) : K) * (d : K)) ^ μ else 0
      rw [map_sum]
      have hpow_mul : ∀ F : K⟦X⟧, PowerSeries.coeff r ((PowerSeries.X : K⟦X⟧) ^ (M - m) * F) =
          if M - m ≤ r then PowerSeries.coeff (r - (M - m)) F else 0 := fun F ↦ by
        rw [PowerSeries.coeff_X_pow_mul']
      simp_rw [PowerSeries.coeff_C_mul, hpow_mul]
      by_cases hle : M - m ≤ r
      · set t := r - (M - m)
        have hterm_n : ∀ n : ℕ, (μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n *
            (if M - m ≤ r then PowerSeries.coeff t (expandSeriesHom hd_pos (posTheta n)) else 0) =
            (μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n *
              (if d ∣ t ∧ t ≠ 0 then ((t / d : ℕ) : K) ^ n else 0) := fun n ↦ by
          rw [ite_t hle, expandSeriesHom_posTheta_coeff hd_pos]
        simp_rw [hterm_n]
        by_cases hcond : d ∣ t ∧ t ≠ 0
        · have hsub_eq :
              ∑ n ∈ Finset.range (μ + 1),
                  (μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n *
                    (if d ∣ t ∧ t ≠ 0 then ((t / d : ℕ) : K) ^ n else 0) =
                ((m : K) - ((t / d : ℕ) : K) * (d : K)) ^ μ := by
            have hbinom := add_pow (-(d : K) * ((t / d : ℕ) : K)) (m : K) μ
            rw [show -(d : K) * ((t / d : ℕ) : K) + (m : K) =
              (m : K) - ((t / d : ℕ) : K) * (d : K) by ring] at hbinom
            rw [hbinom]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [ite_t hcond, mul_pow]
            ring
          have hr_ne : r ≠ M - m := by omega
          rw [hsub_eq, ite_t ⟨hle, hcond.1, hr_ne⟩]
        · have hzero :
              ∑ n ∈ Finset.range (μ + 1),
                  (μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n *
                    (if d ∣ t ∧ t ≠ 0 then ((t / d : ℕ) : K) ^ n else 0) = 0 := by
            refine Finset.sum_eq_zero fun n _ ↦ ?_
            rw [ite_f hcond, mul_zero]
          have hnot : ¬ (M - m ≤ r ∧ d ∣ t ∧ r ≠ M - m) := by
            rintro ⟨_, hdvd, hne⟩
            exact hcond ⟨hdvd, by omega⟩
          rw [hzero, ite_f hnot]
      · have hzero : ∑ n ∈ Finset.range (μ + 1),
            (μ.choose n : K) * (m : K) ^ (μ - n) * (-(d : K)) ^ n *
              (if M - m ≤ r then PowerSeries.coeff (r - (M - m))
                (expandSeriesHom hd_pos (posTheta n)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [ite_f hle, mul_zero]
        have hnot : ¬ (M - m ≤ r ∧ d ∣ (r - (M - m)) ∧ r ≠ M - m) := fun h ↦ hle h.1
        rw [hzero, ite_f hnot]
    have hcoeff_P : ∀ i ∈ Finset.range d, PowerSeries.coeff r (Pps i) =
        if M - S.aperyMin d i ≤ r ∧ d ∣ (r - (M - S.aperyMin d i)) ∧
            r ≠ M - S.aperyMin d i ∧ (r - (M - S.aperyMin d i)) / d ≤ S.aperyMin d i / d
        then ((S.aperyMin d i : K) - (((r - (M - S.aperyMin d i)) / d : ℕ) : K) * (d : K)) ^ μ
        else 0 := by
      intro i hi
      have hi_lt : i < d := Finset.mem_range.mp hi
      let m := S.aperyMin d i
      let N := m / d
      have hm_eq : N * d + i = m := aperyMin_eq_div_mul_add hS hd_pos hi_lt
      have hm_le : m ≤ M := hm_le_M i hi
      change PowerSeries.coeff r (∑ q ∈ Finset.range N,
        PowerSeries.C (((q * d + i : ℕ) : K) ^ μ) * (PowerSeries.X : K⟦X⟧) ^ (M - (q * d + i))) =
        if M - m ≤ r ∧ d ∣ (r - (M - m)) ∧ r ≠ M - m ∧ (r - (M - m)) / d ≤ N
        then ((m : K) - (((r - (M - m)) / d : ℕ) : K) * (d : K)) ^ μ else 0
      rw [map_sum]
      simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hcond : M - m ≤ r ∧ d ∣ (r - (M - m)) ∧ r ≠ M - m ∧ (r - (M - m)) / d ≤ N
      · rcases hcond with ⟨hle, hdvd, hne, hj_le⟩
        set j := (r - (M - m)) / d
        have ht_pos : 0 < r - (M - m) := by omega
        have hj_pos : 0 < j := Nat.div_pos (Nat.le_of_dvd ht_pos hdvd) hd_pos
        have hj_mul : j * d = r - (M - m) := Nat.div_mul_cancel hdvd
        have hq_lt : N - j ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hsub_mul : (N - j) * d + j * d = N * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hj_le]
        have hnat : (N - j) * d + i + j * d = m := by omega
        have hr_eq : r = M - ((N - j) * d + i) := by omega
        rw [Finset.sum_eq_single (N - j)]
        · have hval : (((N - j) * d + i : ℕ) : K) = (m : K) - (j : K) * (d : K) := by
            rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, hnat]
          rw [ite_t hr_eq, mul_one, hval, ite_t ⟨hle, hdvd, hne, hj_le⟩]
        · intro q hq hq_ne
          have hq_lt' : q < N := Finset.mem_range.mp hq
          have hq_mul : (N - q) * d + q * d = N * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hq_lt')]
          have hr_ne : r ≠ M - (q * d + i) := by
            intro h
            apply hq_ne
            have h1 : (N - j) * d = q * d := by omega
            exact (Nat.mul_right_cancel hd_pos h1).symm
          rw [ite_f hr_ne, mul_zero]
        · intro hnot; exact absurd hq_lt hnot
      · rw [ite_f hcond]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hq_lt : q < N := Finset.mem_range.mp hq
        have hq_mul : (N - q) * d + q * d = N * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hq_lt)]
        have hpos_mul : 0 < (N - q) * d := Nat.mul_pos (Nat.sub_pos_of_lt hq_lt) hd_pos
        have hne_r : r ≠ M - (q * d + i) := by
          intro hr_eq
          apply hcond
          have hle1 : M - m ≤ M - (q * d + i) := by omega
          have hsub : M - (q * d + i) - (M - m) = (N - q) * d := by omega
          refine ⟨hr_eq ▸ hle1, ⟨N - q, ?_⟩, ?_, ?_⟩
          · rw [hr_eq, hsub, mul_comm]
          · omega
          · rw [hr_eq, hsub, Nat.mul_div_cancel _ hd_pos]; omega
        rw [ite_f hne_r, mul_zero]
    have hdiff_i : ∀ i ∈ Finset.range d,
        PowerSeries.coeff r (Fps i - Pps i) =
          if M - S.aperyMin d i ≤ r ∧ d ∣ (r - (M - S.aperyMin d i)) ∧
              S.aperyMin d i / d < (r - (M - S.aperyMin d i)) / d
          then ((S.aperyMin d i : K) - (((r - (M - S.aperyMin d i)) / d : ℕ) : K) * (d : K)) ^ μ
          else 0 := by
      intro i hi
      rw [map_sub, hcoeff_F i hi, hcoeff_P i hi]
      by_cases hA : M - S.aperyMin d i ≤ r ∧ d ∣ (r - (M - S.aperyMin d i))
      · by_cases hB : r = M - S.aperyMin d i
        · have hdiv0 : (r - (M - S.aperyMin d i)) / d = 0 := by rw [hB, Nat.sub_self, Nat.zero_div]
          rw [ite_f (fun h ↦ h.2.2 hB), ite_f (fun h ↦ h.2.2.1 hB),
            ite_f (fun h ↦ Nat.not_lt_zero _ (hdiv0 ▸ h.2.2)), sub_self]
        · by_cases hC : (r - (M - S.aperyMin d i)) / d ≤ S.aperyMin d i / d
          · rw [ite_t ⟨hA.1, hA.2, hB⟩, ite_t ⟨hA.1, hA.2, hB, hC⟩,
              ite_f (fun h ↦ absurd h.2.2 (not_lt.mpr hC)), sub_self]
          · rw [ite_t ⟨hA.1, hA.2, hB⟩, ite_f (fun h ↦ hC h.2.2.2),
              ite_t ⟨hA.1, hA.2, Nat.lt_of_not_ge hC⟩, sub_zero]
      · rw [ite_f (fun h ↦ hA ⟨h.1, h.2.1⟩), ite_f (fun h ↦ hA ⟨h.1, h.2.1⟩),
          ite_f (fun h ↦ hA ⟨h.1, h.2.1⟩), sub_self]
    rw [Finset.sum_congr rfl hdiff_i]
    by_cases hMr : M < r
    · set u := r - M
      have hu : 1 ≤ u := Nat.sub_pos_of_lt hMr
      have hu0 : u ≠ 0 := by omega
      have hM_le : M ≤ r := le_of_lt hMr
      rw [ite_t hM_le, posTheta_coeff, ite_f hu0]
      obtain ⟨hi₀_lt, hdvd₀⟩ := dvd_add_unique_mod hd_pos hu
      set i₀ := d - 1 - (u - 1) % d
      have hi₀_mem : i₀ ∈ Finset.range d := Finset.mem_range.mpr hi₀_lt
      rw [Finset.sum_eq_single i₀]
      · let m₀ := S.aperyMin d i₀
        let N₀ := m₀ / d
        have hm₀_le : m₀ ≤ M := hm_le_M i₀ hi₀_mem
        have hm₀_eq : N₀ * d + i₀ = m₀ := aperyMin_eq_div_mul_add hS hd_pos hi₀_lt
        have hr_sub : r - (M - m₀) = N₀ * d + (u + i₀) := by omega
        have hdvd_m : d ∣ (r - (M - m₀)) := by
          rw [hr_sub]
          exact dvd_add (dvd_mul_left d N₀) hdvd₀
        have hq_pos : 0 < (u + i₀) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₀) hd_pos
        have hdiv_eq : (r - (M - m₀)) / d = N₀ + (u + i₀) / d := by
          rw [hr_sub, mul_comm N₀ d, Nat.mul_add_div hd_pos]
        have hN₀_lt : N₀ < (r - (M - m₀)) / d := by omega
        have hcond0 : M - m₀ ≤ r ∧ d ∣ (r - (M - m₀)) ∧ N₀ < (r - (M - m₀)) / d :=
          ⟨by omega, hdvd_m, hN₀_lt⟩
        rw [ite_t hcond0]
        have hval : (m₀ : K) - (((r - (M - m₀)) / d : ℕ) : K) * (d : K) = -(u : K) := by
          have hmul : ((u + i₀) / d) * d = u + i₀ := Nat.div_mul_cancel hdvd₀
          have hnat : ((r - (M - m₀)) / d) * d = m₀ + u := by
            rw [hdiv_eq, add_mul, hmul]; omega
          have hcast : (((r - (M - m₀)) / d : ℕ) : K) * (d : K) = (m₀ : K) + (u : K) := by
            rw [← Nat.cast_mul, hnat, Nat.cast_add]
          rw [hcast]
          ring
        rw [hval, show (-(u : K)) = (-1 : K) * (u : K) by ring, mul_pow]
      · intro i hi hi_ne
        have hi_lt : i < d := Finset.mem_range.mp hi
        let m := S.aperyMin d i
        let N := m / d
        have hm_le : m ≤ M := hm_le_M i hi
        have hm_eq : N * d + i = m := aperyMin_eq_div_mul_add hS hd_pos hi_lt
        have hr_sub : r - (M - m) = N * d + (u + i) := by omega
        have hndvd : ¬ d ∣ (r - (M - m)) := by
          intro hdvd
          rw [hr_sub] at hdvd
          have hdvd' : d ∣ u + i := (Nat.dvd_add_right (dvd_mul_left d N)).mp hdvd
          exact hi_ne (unique_mod_shift_in_range hd_pos hu hi_lt hdvd')
        exact ite_f fun h ↦ absurd h.2.1 hndvd
      · intro hnot; exact absurd hi₀_mem hnot
    · have hr_le_M : r ≤ M := le_of_not_gt hMr
      have hpos_zero :
          (if M ≤ r then PowerSeries.coeff (r - M) (posTheta μ : K⟦X⟧) else 0) = 0 := by
        split_ifs with hle
        · have heq : r - M = 0 := by omega
          rw [heq, posTheta_coeff]
          simp
        · rfl
      rw [hpos_zero, mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      let m := S.aperyMin d i
      let N := m / d
      have hm_le : m ≤ M := hm_le_M i hi
      have hm_eq : N * d + i = m := aperyMin_eq_div_mul_add hS hd_pos hi_lt
      have hnot : ¬ (M - m ≤ r ∧ d ∣ (r - (M - m)) ∧ N < (r - (M - m)) / d) := by
        rintro ⟨hle, hdvd, hlt⟩
        have hmul_le : (N + 1) * d ≤ ((r - (M - m)) / d) * d := Nat.mul_le_mul_right d hlt
        rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul_le
        omega
      exact ite_f hnot
  have hcleared_ps :
      (((1 - Polynomial.X : K[X]) ^ (μ + 1) * (1 - Polynomial.X ^ d) ^ (μ + 1) * Q : K[X]) : K⟦X⟧) =
        ((∑ i ∈ Finset.range d, ∑ n ∈ Finset.range (μ + 1),
            (1 - Polynomial.X : K[X]) ^ (μ + 1) * (1 - Polynomial.X ^ d) ^ (μ - n) *
              Polynomial.C
                ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
              Polynomial.X ^ (M - S.aperyMin d i) *
              (posEulerianPoly K n).comp (Polynomial.X ^ d) -
          Polynomial.C ((-1 : K) ^ μ) * (1 - Polynomial.X ^ d) ^ (μ + 1) *
            Polynomial.X ^ M * posEulerianPoly K μ : K[X]) : K⟦X⟧) := by
    have hterm_expand : ∀ n ∈ Finset.range (μ + 1),
        (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) * expandSeriesHom hd_pos (posTheta n) =
          (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ - n) *
            (((posEulerianPoly K n).comp (Polynomial.X ^ d) : K[X]) : K⟦X⟧) := by
      intro n hn
      have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hpow_split : μ + 1 = (μ - n) + (n + 1) := by omega
      have hpow_eq : (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (n + 1) =
          expandSeriesHom hd_pos ((1 - PowerSeries.X : K⟦X⟧) ^ (n + 1)) := by
        simp only [map_pow, map_sub, map_one, expandSeriesHom_X]
      calc
        (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) * expandSeriesHom hd_pos (posTheta n)
          = (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ - n) *
              ((1 - PowerSeries.X ^ d : K⟦X⟧) ^ (n + 1) * expandSeriesHom hd_pos (posTheta n)) := by
            rw [hpow_split, pow_add, mul_assoc]
        _ = (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ - n) *
              expandSeriesHom hd_pos ((1 - PowerSeries.X : K⟦X⟧) ^ (n + 1) * posTheta n) := by
            rw [hpow_eq, map_mul]
        _ = (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ - n) *
              expandSeriesHom hd_pos (posEulerianPoly K n : K⟦X⟧) := by
            rw [one_sub_X_pow_mul_posTheta]
        _ = (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ - n) *
              (((posEulerianPoly K n).comp (Polynomial.X ^ d) : K[X]) : K⟦X⟧) := by
            rw [expandSeriesHom_coe_poly hd_pos]
    have hQ_solve : (Q : K⟦X⟧) = (∑ i ∈ Finset.range d, Fps i) -
        (-1 : K) ^ μ • ((PowerSeries.X : K⟦X⟧) ^ M * posTheta μ) := by
      rw [← hdiff_ps]
      ring
    calc
      (((1 - Polynomial.X : K[X]) ^ (μ + 1) * (1 - Polynomial.X ^ d) ^ (μ + 1) * Q : K[X]) : K⟦X⟧)
        = (1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) * (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) *
            (Q : K⟦X⟧) := by
          simp
      _ = (1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) * (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) *
            (∑ i ∈ Finset.range d, Fps i) -
          (1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) * (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) *
            ((-1 : K) ^ μ • ((PowerSeries.X : K⟦X⟧) ^ M * posTheta μ)) := by
          rw [hQ_solve, mul_sub]
      _ = ∑ i ∈ Finset.range d, ∑ n ∈ Finset.range (μ + 1),
            (1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) *
              PowerSeries.C
                ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
              (PowerSeries.X : K⟦X⟧) ^ (M - S.aperyMin d i) *
              ((1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) * expandSeriesHom hd_pos (posTheta n)) -
          PowerSeries.C ((-1 : K) ^ μ) * (1 - PowerSeries.X ^ d : K⟦X⟧) ^ (μ + 1) *
            (PowerSeries.X : K⟦X⟧) ^ M *
            ((1 - PowerSeries.X : K⟦X⟧) ^ (μ + 1) * posTheta μ) := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [Fps]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
          · rw [PowerSeries.smul_eq_C_mul]
            ring
      _ = ((∑ i ∈ Finset.range d, ∑ n ∈ Finset.range (μ + 1),
            (1 - Polynomial.X : K[X]) ^ (μ + 1) * (1 - Polynomial.X ^ d) ^ (μ - n) *
              Polynomial.C
                ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
              Polynomial.X ^ (M - S.aperyMin d i) *
              (posEulerianPoly K n).comp (Polynomial.X ^ d) -
          Polynomial.C ((-1 : K) ^ μ) * (1 - Polynomial.X ^ d) ^ (μ + 1) *
            Polynomial.X ^ M * posEulerianPoly K μ : K[X]) : K⟦X⟧) := by
          rw [hθ, Polynomial.coe_sub, coe_sum_poly]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [coe_sum_poly]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hterm_expand n hn]
            simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
              Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
            ring
          · simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
              Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
  have hpoly := Polynomial.coe_injective K hcleared_ps
  have heval := congrArg (Polynomial.eval y) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_comp] at heval
  have hQ_eval : lam ^ M * Q.eval y = S.gapWeightedPowerSum μ lam := by
    rw [Polynomial.eval_finsetSum, Finset.mul_sum, AddSubmonoid.gapWeightedPowerSum_eq_sum hS]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_lt : g < M := hg_lt_M g hg
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : lam ^ M * y ^ (M - g) = lam ^ g := by
      rw [show y = lam⁻¹ by rfl, inv_pow,
        ← pow_sub₀ lam hlam0 (Nat.sub_le M g), Nat.sub_sub_self (le_of_lt hg_lt)]
    calc
      lam ^ M * ((g : K) ^ μ * y ^ (M - g))
        = (lam ^ M * y ^ (M - g)) * (g : K) ^ μ := by ring
      _ = lam ^ g * (g : K) ^ μ := by rw [hpow]
  have hden_ne : (1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h1_y) (pow_ne_zero _ h1_yd)
  have hmul_eval := congrArg
    (fun z : K ↦ lam ^ M * z / ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1))) heval
  have hLHS : lam ^ M * ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1) * Q.eval y) /
      ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1)) = S.gapWeightedPowerSum μ lam := by
    rw [← hQ_eval]
    field_simp [hden_ne]
  rw [hLHS] at hmul_eval
  have hterm_i_n : ∀ i ∈ Finset.range d, ∀ n ∈ Finset.range (μ + 1),
      lam ^ M * ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ - n) *
          ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
          y ^ (M - S.aperyMin d i) * (posEulerianPoly K n).eval (y ^ d)) /
          ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1)) =
        ((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
          (∑ j ∈ Finset.range (n + 1), (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
          ((S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)) := by
    intro i hi n hn
    have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hm_le : S.aperyMin d i ≤ M := hm_le_M i hi
    have hpow_split : μ + 1 = (μ - n) + (n + 1) := by omega
    have hyd_split : (1 - y ^ d) ^ (μ + 1) = (1 - y ^ d) ^ (μ - n) * (1 - y ^ d) ^ (n + 1) := by
      rw [hpow_split, pow_add]
    have hlam_m : lam ^ M * y ^ (M - S.aperyMin d i) = lam ^ (S.aperyMin d i) := by
      rw [show y = lam⁻¹ by rfl, inv_pow,
        ← pow_sub₀ lam hlam0 (Nat.sub_le M (S.aperyMin d i)), Nat.sub_sub_self hm_le]
    have hlamd_ne : lam ^ d ≠ 0 := pow_ne_zero d hlam0
    have heul_d := pow_mul_eval_posEulerianPoly_inv hlamd_ne n
    have hy_d_eq : (y ^ d : K) = (lam ^ d)⁻¹ := by rw [show y = lam⁻¹ by rfl, inv_pow]
    have hden_d : (lam ^ d) ^ (n + 1) * (1 - y ^ d) ^ (n + 1) = (lam ^ d - 1) ^ (n + 1) := by
      rw [← mul_pow, hy_d_eq, mul_sub, mul_one, mul_inv_cancel₀ hlamd_ne]
    have h1y_pow : (1 - y) ^ (μ + 1) ≠ 0 := pow_ne_zero _ h1_y
    have h1yd_pow : (1 - y ^ d) ^ (μ - n) ≠ 0 := pow_ne_zero _ h1_yd
    have hlamd_pow_ne : (lam ^ d) ^ (n + 1) ≠ 0 := pow_ne_zero _ hlamd_ne
    have h1yd_n1 : (1 - y ^ d) ^ (n + 1) ≠ 0 := pow_ne_zero _ h1_yd
    calc
      lam ^ M * ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ - n) *
          ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
          y ^ (M - S.aperyMin d i) * (posEulerianPoly K n).eval (y ^ d)) /
          ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1))
        = (((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ - n)) *
            ((lam ^ M * y ^ (M - S.aperyMin d i)) *
              ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
              (posEulerianPoly K n).eval (y ^ d))) /
            (((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ - n)) * (1 - y ^ d) ^ (n + 1)) := by
          rw [hyd_split]; ring
      _ = (lam ^ (S.aperyMin d i) *
            ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
            (posEulerianPoly K n).eval (y ^ d)) / (1 - y ^ d) ^ (n + 1) := by
          rw [hlam_m, mul_div_mul_left _ _ (mul_ne_zero h1y_pow h1yd_pow)]
      _ = ((-(d : K)) ^ n * (μ.choose n : K) *
            ((lam ^ d) ^ (n + 1) * (posEulerianPoly K n).eval (lam ^ d)⁻¹) *
            ((S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i))) /
            ((lam ^ d) ^ (n + 1) * (1 - y ^ d) ^ (n + 1)) := by
          rw [hy_d_eq]
          field_simp [hlamd_pow_ne, h1yd_n1]
      _ = ((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
            (∑ j ∈ Finset.range (n + 1), (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
            ((S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)) := by
          rw [heul_d, hden_d]
          have hpow_j : ∀ j : ℕ, (lam ^ d) ^ j = lam ^ (j * d) := fun j ↦ by
            rw [← pow_mul, mul_comm d j]
          simp_rw [hpow_j]
          ring
  have hsum_eq :
      lam ^ M * (∑ i ∈ Finset.range d, ∑ n ∈ Finset.range (μ + 1),
          (1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ - n) *
            ((μ.choose n : K) * (S.aperyMin d i : K) ^ (μ - n) * (-(d : K)) ^ n) *
            y ^ (M - S.aperyMin d i) * (posEulerianPoly K n).eval (y ^ d)) /
          ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1)) =
        ∑ n ∈ Finset.range (μ + 1),
          (((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
            (∑ j ∈ Finset.range (n + 1),
              (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
            ∑ i ∈ Finset.range d,
              (S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    trans ∑ i ∈ Finset.range d, ∑ n ∈ Finset.range (μ + 1),
        (((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
          (∑ j ∈ Finset.range (n + 1),
            (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
          ((S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)))
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      exact hterm_i_n i hi n hn
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum]
  have htail_term :
      -(lam ^ M * ((-1 : K) ^ μ * (1 - y ^ d) ^ (μ + 1) * y ^ M * (posEulerianPoly K μ).eval y) /
          ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1))) =
        ((-1 : K) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1), (μ.eulerianNumber (μ - j) : K) * lam ^ j := by
    have hlam_y : lam ^ M * y ^ M = 1 := by
      rw [← mul_pow, show lam * y = 1 from mul_inv_cancel₀ hlam0, one_pow]
    have hden_lam : lam ^ (μ + 1) * (1 - y) ^ (μ + 1) = (lam - 1) ^ (μ + 1) := by
      rw [← mul_pow, mul_sub, mul_one, show lam * y = 1 from mul_inv_cancel₀ hlam0]
    have heul_lam := pow_mul_eval_posEulerianPoly_inv hlam0 μ
    have h1yd_ne : (1 - y ^ d) ^ (μ + 1) ≠ 0 := pow_ne_zero _ h1_yd
    have h1y_ne : (1 - y) ^ (μ + 1) ≠ 0 := pow_ne_zero _ h1_y
    have hlam_pow_ne : lam ^ (μ + 1) ≠ 0 := pow_ne_zero _ hlam0
    have hsign : -(-1 : K) ^ μ = (-1 : K) ^ (μ + 1) := by
      rw [pow_succ', neg_one_mul]
    calc
      -(lam ^ M * ((-1 : K) ^ μ * (1 - y ^ d) ^ (μ + 1) * y ^ M * (posEulerianPoly K μ).eval y) /
          ((1 - y) ^ (μ + 1) * (1 - y ^ d) ^ (μ + 1)))
        = (((1 - y ^ d) ^ (μ + 1) * (-((-1 : K) ^ μ * (lam ^ M * y ^ M) *
            (posEulerianPoly K μ).eval y))) / ((1 - y ^ d) ^ (μ + 1) * (1 - y) ^ (μ + 1))) := by
          ring
      _ = -((-1 : K) ^ μ * (posEulerianPoly K μ).eval y) / (1 - y) ^ (μ + 1) := by
          rw [hlam_y, mul_one, mul_div_mul_left _ _ h1yd_ne, neg_div]
      _ = (-(-1 : K) ^ μ * (lam ^ (μ + 1) * (posEulerianPoly K μ).eval lam⁻¹)) /
            (lam ^ (μ + 1) * (1 - y) ^ (μ + 1)) := by
          change _ = (-(-1 : K) ^ μ * (lam ^ (μ + 1) * (posEulerianPoly K μ).eval y)) / _
          field_simp [hlam_pow_ne, h1y_ne]
      _ = ((-1 : K) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
            ∑ j ∈ Finset.range (μ + 1), (μ.eulerianNumber (μ - j) : K) * lam ^ j := by
          rw [hsign, heul_lam, hden_lam]
          ring
  rw [hmul_eval, mul_sub, sub_div, sub_eq_add_neg, hsum_eq, htail_term]

/-- General Eulerian-number formula for the `μ`-th weighted gap power sum `G_μ(S; lam)` of a
numerical semigroup `S`, for any positive `d ∈ S`, any `μ : ℕ`, and any field element `lam : K`
satisfying `lam ^ d ≠ 1`. -/
theorem gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) {lam : K} (hlamd : lam ^ d ≠ 1) :
    S.gapWeightedPowerSum μ lam =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(d : K)) ^ n / (lam ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
          (∑ j ∈ Finset.range (n + 1),
            (n.eulerianNumber (n - j) : K) * lam ^ (j * d)) *
          ∑ i ∈ Finset.range d,
            (S.aperyMin d i : K) ^ (μ - n) * lam ^ (S.aperyMin d i)) +
        ((-1 : K) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1),
            (μ.eulerianNumber (μ - j) : K) * lam ^ j := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hLHS : S.gapWeightedPowerSum μ (0 : K) = 0 := by
      rw [AddSubmonoid.gapWeightedPowerSum_eq_sum hS]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hg_pos : g ≠ 0 := fun h0 ↦ by
        have hm := hS.finite_numericalGaps.mem_toFinset.mp hg
        rw [h0, AddSubmonoid.mem_numericalGaps] at hm; exact hm S.zero_mem
      rw [zero_pow hg_pos, zero_mul]
    have hi_sum : ∀ n, ∑ i ∈ Finset.range d,
        (S.aperyMin d i : K) ^ (μ - n) * (0 : K) ^ (S.aperyMin d i) = (0 : K) ^ (μ - n) := fun n ↦
      Finset.sum_eq_single 0
        (fun i hi hi0 ↦ by
          have hm := AddSubmonoid.aperyMin_modEq hS hd_pos i
          rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at hm
          have hne : S.aperyMin d i ≠ 0 := fun h0 ↦
            hi0 (by rw [h0, Nat.zero_mod] at hm; exact hm.symm)
          rw [zero_pow hne, mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hd_pos) h0)
        |>.trans (by simp [AddSubmonoid.aperyMin_zero_right])
    have hj_d_sum : ∀ n, ∑ j ∈ Finset.range (n + 1),
        (n.eulerianNumber (n - j) : K) * (0 : K) ^ (j * d) = (n.eulerianNumber n : K) := fun n ↦
      (Finset.sum_eq_single 0 (fun j _ hj0 ↦ by
        rw [zero_pow (mul_ne_zero hj0 hd_pos.ne'), mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)).trans (by simp)
    have hj_sum : ∑ j ∈ Finset.range (μ + 1),
        (μ.eulerianNumber (μ - j) : K) * (0 : K) ^ j = (μ.eulerianNumber μ : K) :=
      (Finset.sum_eq_single 0 (fun j _ hj0 ↦ by rw [zero_pow hj0, mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos μ)) h0)).trans (by simp)
    rw [hLHS]; simp_rw [hi_sum, hj_d_sum, hj_sum]
    rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
    · simp [zero_pow hd_pos.ne']
    · have heul : μ.eulerianNumber μ = 0 := Nat.eulerianNumber_eq_zero_of_le hμ_pos le_rfl
      have hfirst : ∑ n ∈ Finset.range (μ + 1),
          ((-(d : K)) ^ n / ((0 : K) ^ d - 1) ^ (n + 1)) * (μ.choose n : K) *
            (n.eulerianNumber n : K) * (0 : K) ^ (μ - n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) with hlt | rfl
          · rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
          · simp [heul]
      rw [hfirst, heul]; simp
  · exact gapWeightedPowerSum_eq_eulerian_core hS hd hd_pos μ
      (one_sub_X_pow_mul_posTheta K μ) hlam0 hlamd

/-- General quadratic (`μ = 2`) weighted gap power sum formula for a numerical semigroup `S`
with positive `d ∈ S` and field element `lam : K` satisfying `lam ^ d ≠ 1`. -/
theorem gapWeightedPowerSum_two_of_isNumericalSemigroup {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    {lam : K} (hlamd : lam ^ d ≠ 1) :
    S.gapWeightedPowerSum 2 lam =
      (lam ^ d - 1)⁻¹ *
          ∑ i ∈ Finset.range d, (S.aperyMin d i : K) ^ 2 * lam ^ (S.aperyMin d i) -
        (2 * (d : K) * lam ^ d / (lam ^ d - 1) ^ 2) *
          ∑ i ∈ Finset.range d, (S.aperyMin d i : K) * lam ^ (S.aperyMin d i) +
        ((d : K) ^ 2 * lam ^ d * (lam ^ d + 1) / (lam ^ d - 1) ^ 3) *
          ∑ i ∈ Finset.range d, lam ^ (S.aperyMin d i) -
        lam * (lam + 1) / (lam - 1) ^ 3 := by
  have h := gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup hS hd hd_pos 2 hlamd
  rw [h]
  simp only [Finset.sum_range_succ]
  have he11 : Nat.eulerianNumber 1 1 = 0 := Nat.eulerianNumber_eq_zero_of_le le_rfl le_rfl
  have he22 : Nat.eulerianNumber 2 2 = 0 := Nat.eulerianNumber_eq_zero_of_le (by omega) le_rfl
  have he21 : Nat.eulerianNumber 2 1 = 1 := Nat.eulerianNumber_pred (by omega)
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.eulerianNumber_zero_right, he11, he22, he21, show 2 - 1 = 1 by rfl]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  ring

/-- General linear (`μ = 1`) weighted gap power sum formula for a numerical semigroup `S`
with positive `d ∈ S` and field element `lam : K` satisfying `lam ^ d ≠ 1`. -/
theorem gapWeightedPowerSum_one_of_isNumericalSemigroup {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    {lam : K} (hlamd : lam ^ d ≠ 1) :
    S.gapWeightedPowerSum 1 lam =
      (lam ^ d - 1)⁻¹ *
          ∑ i ∈ Finset.range d, (S.aperyMin d i : K) * lam ^ (S.aperyMin d i) -
        ((d : K) * lam ^ d / (lam ^ d - 1) ^ 2) *
          ∑ i ∈ Finset.range d, lam ^ (S.aperyMin d i) +
        lam / (lam - 1) ^ 2 := by
  have h := gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup hS hd hd_pos 1 hlamd
  rw [h]
  simp only [Finset.sum_range_succ]
  have he11 : Nat.eulerianNumber 1 1 = 0 := Nat.eulerianNumber_eq_zero_of_le le_rfl le_rfl
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.eulerianNumber_zero_right, he11]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right]
  ring

private lemma sum_range_natCast {R : Type*} [CommRing R] (N : ℕ) :
    (2 : R) * ∑ q ∈ Finset.range N, (q : R) = (N : R) * ((N : R) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_geom_eq_zero {K : Type*} [Field K] {d : ℕ} {lam : K} (hlam1 : lam ≠ 1)
    (hlamd : lam ^ d = 1) :
    ∑ i ∈ Finset.range d, lam ^ i = 0 := by
  have h := mul_geom_sum lam d
  rw [hlamd, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hlam1)

private lemma sum_range_mul_pow_of_pow_eq_one {K : Type*} [Field K] {d : ℕ} {lam : K}
    (hlam1 : lam ≠ 1) (hlamd : lam ^ d = 1) :
    ∑ i ∈ Finset.range d, (i : K) * lam ^ i = (d : K) / (lam - 1) := by
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have htel : ∑ i ∈ Finset.range d, (((i + 1 : ℕ) : K) * lam ^ (i + 1) - (i : K) * lam ^ i) =
      (d : K) * lam ^ d - (0 : ℕ) * lam ^ 0 :=
    Finset.sum_range_sub (fun i ↦ (i : K) * lam ^ i) d
  rw [hlamd, mul_one, Nat.cast_zero, zero_mul, sub_zero] at htel
  have hsplit :
      ∑ i ∈ Finset.range d, (((i + 1 : ℕ) : K) * lam ^ (i + 1) - (i : K) * lam ^ i) =
        (lam - 1) * (∑ i ∈ Finset.range d, (i : K) * lam ^ i) +
          lam * ∑ i ∈ Finset.range d, lam ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hsplit, sum_range_geom_eq_zero hlam1 hlamd, mul_zero, add_zero] at htel
  field_simp [hlam_sub]
  linear_combination htel

private lemma sum_range_sq_mul_pow_of_pow_eq_one {K : Type*} [Field K] {d : ℕ} {lam : K}
    (hlam1 : lam ≠ 1) (hlamd : lam ^ d = 1) :
    ∑ i ∈ Finset.range d, (i : K) ^ 2 * lam ^ i =
      ((d : K) ^ 2 * (lam - 1) - 2 * (d : K) * lam) / (lam - 1) ^ 2 := by
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have htel : ∑ i ∈ Finset.range d,
      (((i + 1 : ℕ) : K) ^ 2 * lam ^ (i + 1) - (i : K) ^ 2 * lam ^ i) =
      (d : K) ^ 2 * lam ^ d - (0 : ℕ) ^ 2 * lam ^ 0 :=
    Finset.sum_range_sub (fun i ↦ (i : K) ^ 2 * lam ^ i) d
  rw [hlamd, mul_one, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at htel
  have hsplit :
      ∑ i ∈ Finset.range d,
          (((i + 1 : ℕ) : K) ^ 2 * lam ^ (i + 1) - (i : K) ^ 2 * lam ^ i) =
        (lam - 1) * (∑ i ∈ Finset.range d, (i : K) ^ 2 * lam ^ i) +
          2 * lam * (∑ i ∈ Finset.range d, (i : K) * lam ^ i) +
          lam * ∑ i ∈ Finset.range d, lam ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hsplit, sum_range_geom_eq_zero hlam1 hlamd, mul_zero, add_zero,
    sum_range_mul_pow_of_pow_eq_one hlam1 hlamd] at htel
  field_simp [hlam_sub] at htel ⊢
  linear_combination htel

/-- General linear (`μ = 1`) weighted gap power sum formula in characteristic zero for a
numerical semigroup `S` when `lam ≠ 0`, `lam ≠ 1`, and `lam ^ d = 1`. -/
theorem gapWeightedPowerSum_one_of_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    {lam : K} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hlamd : lam ^ d = 1) :
    S.gapWeightedPowerSum 1 lam =
      (2 * (d : K))⁻¹ * ∑ i ∈ Finset.Ico 1 d, (S.aperyMin d i : K) ^ 2 * lam ^ i -
        (2 : K)⁻¹ * ∑ i ∈ Finset.Ico 1 d, (S.aperyMin d i : K) * lam ^ i +
        lam / (lam - 1) ^ 2 := by
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum hS,
    AddSubmonoid.sum_numericalGaps_eq_sum_aperyMin hS hd hd_pos]
  have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d),
    AddSubmonoid.aperyMin_zero_right, Nat.zero_div, Finset.range_zero, Finset.sum_empty, zero_add]
  have hinner : ∀ i ∈ Finset.Ico 1 d,
      ∑ q ∈ Finset.range (S.aperyMin d i / d), lam ^ (q * d + i) * ((q * d + i : ℕ) : K) ^ 1 =
        (2 * (d : K))⁻¹ * ((S.aperyMin d i : K) ^ 2 * lam ^ i) -
          (2 : K)⁻¹ * ((S.aperyMin d i : K) * lam ^ i) -
          (2 * (d : K))⁻¹ * ((i : K) ^ 2 * lam ^ i) +
          (2 : K)⁻¹ * ((i : K) * lam ^ i) := by
    intro i hi
    have hi_lt : i < d := (Finset.mem_Ico.mp hi).2
    set N : ℕ := S.aperyMin d i / d
    have hmod : S.aperyMin d i % d = i := by
      have hm := AddSubmonoid.aperyMin_modEq hS hd_pos i
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt] at hm
    have hm_eq : (N : K) * (d : K) + (i : K) = (S.aperyMin d i : K) := by
      have hdiv := Nat.div_add_mod (S.aperyMin d i) d
      rw [mul_comm, hmod] at hdiv
      exact_mod_cast hdiv
    have hpow_q : ∀ q : ℕ, lam ^ (q * d + i) = lam ^ i := fun q ↦ by
      rw [pow_add, pow_mul', hlamd, one_pow, one_mul]
    have hsum_q :
        ∑ q ∈ Finset.range N, lam ^ (q * d + i) * ((q * d + i : ℕ) : K) ^ 1 =
          lam ^ i * ((d : K) * ∑ q ∈ Finset.range N, (q : K) + (N : K) * (i : K)) := by
      calc
        ∑ q ∈ Finset.range N, lam ^ (q * d + i) * ((q * d + i : ℕ) : K) ^ 1
          = ∑ q ∈ Finset.range N, lam ^ i * ((q : K) * (d : K) + (i : K)) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hpow_q q, pow_one]
            push_cast
            ring
        _ = lam ^ i * ∑ q ∈ Finset.range N, ((q : K) * (d : K) + (i : K)) :=
            (Finset.mul_sum _ _ _).symm
        _ = lam ^ i * ((d : K) * ∑ q ∈ Finset.range N, (q : K) + (N : K) * (i : K)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
            refine congrArg (lam ^ i * ·) (congrArg (· + (N : K) * (i : K)) ?_)
            refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    have hsum_id : ∑ q ∈ Finset.range N, (q : K) = (N : K) * ((N : K) - 1) / 2 := by
      have h2s := sum_range_natCast (R := K) N
      field_simp [h2]
      linear_combination h2s
    rw [hsum_q, hsum_id, ← hm_eq]
    field_simp [hd0, h2]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hico1 : ∑ i ∈ Finset.Ico 1 d, (i : K) * lam ^ i =
      ∑ i ∈ Finset.range d, (i : K) * lam ^ i := by
    rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d)]
    simp
  have hico2 : ∑ i ∈ Finset.Ico 1 d, (i : K) ^ 2 * lam ^ i =
      ∑ i ∈ Finset.range d, (i : K) ^ 2 * lam ^ i := by
    rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 d)]
    simp
  rw [hico1, hico2, sum_range_mul_pow_of_pow_eq_one hlam1 hlamd,
    sum_range_sq_mul_pow_of_pow_eq_one hlam1 hlamd]
  field_simp [hd0, h2, hlam_sub]
  ring

end GeneralWeightedSums

section MainTheorems

/-- General weighted Sylvester power-sum formula for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ` and exponent `1 ≤ μ`, assuming `lam ^ a 0 ≠ 1`. -/
theorem th_hh {K : Type*} [Field K] {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) {μ : ℕ} (hμ : 1 ≤ μ) {lam : K}
    (hlama : lam ^ a 0 ≠ 1) :
    (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum μ lam =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(a 0 : K)) ^ n / (lam ^ a 0 - 1) ^ (n + 1)) * (μ.choose n : K) *
          (∑ j ∈ Finset.range (n + 1),
            (n.eulerianNumber (n - j) : K) * lam ^ (j * a 0)) *
          ∑ i ∈ Finset.range (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) ^ (μ - n) *
              lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i)) +
        ((-1 : K) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1),
            (μ.eulerianNumber (μ - j) : K) * lam ^ j := by
  have _ := hμ
  exact gapWeightedPowerSum_eq_eulerian_of_isNumericalSemigroup
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0) μ hlama

/-- Quadratic (`μ = 2`) weighted Sylvester sum formula for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ`, assuming `lam ^ a 0 ≠ 1`. -/
theorem th_h2 {K : Type*} [Field K] {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) {lam : K} (hlama : lam ^ a 0 ≠ 1) :
    (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum 2 lam =
      (lam ^ a 0 - 1)⁻¹ *
          ∑ i ∈ Finset.range (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) ^ 2 *
              lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) -
        (2 * (a 0 : K) * lam ^ a 0 / (lam ^ a 0 - 1) ^ 2) *
          ∑ i ∈ Finset.range (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) *
              lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) +
        ((a 0 : K) ^ 2 * lam ^ a 0 * (lam ^ a 0 + 1) / (lam ^ a 0 - 1) ^ 3) *
          ∑ i ∈ Finset.range (a 0),
            lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) -
        lam * (lam + 1) / (lam - 1) ^ 3 :=
  gapWeightedPowerSum_two_of_isNumericalSemigroup
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0) hlama

/-- Linear (`μ = 1`) weighted Sylvester sum formula for a positive coprime generator tuple
`a : Fin (k + 1) → ℕ`, assuming `lam ^ a 0 ≠ 1`. -/
theorem th1 {K : Type*} [Field K] {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j)
    (hgcd : Nat.setGcd (Set.range a) = 1) {lam : K} (hlama : lam ^ a 0 ≠ 1) :
    (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum 1 lam =
      (lam ^ a 0 - 1)⁻¹ *
          ∑ i ∈ Finset.range (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) *
              lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) -
        ((a 0 : K) * lam ^ a 0 / (lam ^ a 0 - 1) ^ 2) *
          ∑ i ∈ Finset.range (a 0),
            lam ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) +
        lam / (lam - 1) ^ 2 :=
  gapWeightedPowerSum_one_of_isNumericalSemigroup
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0) hlama

/-- Linear (`μ = 1`) weighted Sylvester sum formula in characteristic zero for a positive coprime
generator tuple `a : Fin (k + 1) → ℕ` when `lam ≠ 0`, `lam ≠ 1`, and `lam ^ a 0 = 1`. -/
theorem th1b {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha : ∀ j, 0 < a j) (hgcd : Nat.setGcd (Set.range a) = 1) {lam : K}
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hlama : lam ^ a 0 = 1) :
    (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum 1 lam =
      (2 * (a 0 : K))⁻¹ *
          ∑ i ∈ Finset.Ico 1 (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) ^ 2 * lam ^ i -
        (2 : K)⁻¹ *
          ∑ i ∈ Finset.Ico 1 (a 0),
            ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) * lam ^ i +
        lam / (lam - 1) ^ 2 :=
  gapWeightedPowerSum_one_of_pow_eq_one
    (isNumericalSemigroup_closure_range hgcd) (mem_closure_range_self a 0) (ha 0)
    hlam0 hlam1 hlama

/-- Alternating linear Sylvester sum (`lam = -1`) in characteristic zero for a positive coprime
generator tuple `a : Fin (k + 1) → ℕ` with odd `a 0`. -/
theorem cor1 {K : Type*} [Field K] [CharZero K] {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha : ∀ j, 0 < a j) (hgcd : Nat.setGcd (Set.range a) = 1) (hodd : Odd (a 0)) :
    (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum 1 (-1 : K) =
      -(2 : K)⁻¹ *
          ∑ i ∈ Finset.Ico 1 (a 0),
            (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) *
              ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) +
        ((a 0 : K) / 4) *
          ∑ i ∈ Finset.Ico 1 (a 0),
            (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) +
        ((a 0 : K) - 1) / 4 := by
  have ha0 : 0 < a 0 := ha 0
  have hpow : (-1 : K) ^ (a 0) = -1 := Odd.neg_one_pow hodd
  have hpow_ne : (-1 : K) ^ (a 0) ≠ 1 := by
    rw [hpow]; intro h; exact two_ne_zero (by linear_combination -h : (2 : K) = 0)
  rw [th1 ha hgcd hpow_ne, hpow]
  have hrange : Finset.range (a 0) = insert 0 (Finset.Ico 1 (a 0)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum1 : ∑ i ∈ Finset.range (a 0),
      ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) *
        (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) =
      ∑ i ∈ Finset.Ico 1 (a 0),
        (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) *
          ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : K) := by
    rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 (a 0)),
      AddSubmonoid.aperyMin_zero_right, Nat.cast_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsum2 : ∑ i ∈ Finset.range (a 0),
      (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) =
      1 + ∑ i ∈ Finset.Ico 1 (a 0),
        (-1 : K) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) := by
    rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 (a 0)),
      AddSubmonoid.aperyMin_zero_right, pow_zero]
  rw [hsum1, hsum2]; norm_num; ring

/-- Counterexample to the literal `i = 0` lower bound in Corollary 1 (`main.tex:331`): for
`a = ![3, 4]`, `a 0 = 3` is odd and coprime, yet the `Finset.range (a 0)` sum overshoots
`cor1` by `a 0 / 4`. -/
theorem cor1_printed_counterexample :
    ∃ (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ j, 0 < a j) ∧ Nat.setGcd (Set.range a) = 1 ∧
      Odd (a 0) ∧
      (AddSubmonoid.closure (Set.range a)).gapWeightedPowerSum 1 (-1 : ℚ) ≠
        -(2 : ℚ)⁻¹ *
            ∑ i ∈ Finset.range (a 0),
              (-1 : ℚ) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) *
                ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i : ℚ) +
          ((a 0 : ℚ) / 4) *
            ∑ i ∈ Finset.range (a 0),
              (-1 : ℚ) ^ ((AddSubmonoid.closure (Set.range a)).aperyMin (a 0) i) +
          ((a 0 : ℚ) - 1) / 4 := by
  have ha : ∀ j : Fin 2, 0 < (![3, 4] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hgcd : Nat.setGcd (Set.range (![3, 4] : Fin 2 → ℕ)) = 1 := by
    have hr : Set.range (![3, 4] : Fin 2 → ℕ) = ({3, 4} : Set ℕ) := by ext x; simp; tauto
    rw [hr, ← AddSubmonoid.isNumericalSemigroup_closure_iff,
      AddSubmonoid.isNumericalSemigroup_closure_pair_iff]; decide
  refine ⟨1, ![3, 4], ha, hgcd, by decide, ?_⟩
  rw [cor1 (K := ℚ) ha hgcd (by decide), show (![3, 4] : Fin 2 → ℕ) 0 = 3 from rfl,
    show Finset.range 3 = insert 0 (Finset.Ico 1 3) by decide,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Ico 1 3),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Ico 1 3),
    AddSubmonoid.aperyMin_zero_right]
  intro heq
  norm_num at heq

end MainTheorems

section TwoVariableFormulas

private lemma sum_range_mul_geom {R : Type*} [CommRing R] (a : ℕ) (x : R) :
    (x - 1) ^ 2 * ∑ k ∈ Finset.range a, (k : R) * x ^ k =
      ((a : R) - 1) * x ^ (a + 1) - (a : R) * x ^ a + x := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma closure_pair_one_right (a : ℕ) :
    AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ :=
  eq_top_iff.mpr fun n _ ↦ by
    simpa using (AddSubmonoid.closure ({a, 1} : Set ℕ)).nsmul_mem
      (AddSubmonoid.subset_closure (by simp : (1 : ℕ) ∈ ({a, 1} : Set ℕ))) n

/-- Closed-form two-variable weighted Sylvester sum for positive coprime generators `a` and `b`
over any field `K` when `lam ^ a ≠ 1` and `lam ^ b ≠ 1`. -/
theorem weightedSylvesterSum_pair {K : Type*} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {lam : K} (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).gapWeightedPowerSum 1 lam =
      lam / (lam - 1) ^ 2 +
        ((a : K) * b * lam ^ (a * b)) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        ((lam ^ (a * b) - 1) *
            (((a : K) + b) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b)) /
          ((lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlama_sub : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hlamb_sub : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | _
  · rw [closure_pair_one_right, AddSubmonoid.gapWeightedPowerSum_top]
    simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, mul_one, pow_one] at *
    field_simp [hlam_sub, hlama_sub, hlamb_sub]
    rw [pow_add, pow_one]
    ring
  · have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab
    have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have h1 := gapWeightedPowerSum_one_of_isNumericalSemigroup hS ha_mem ha hlama
    have hsum_lin :
        ∑ i ∈ Finset.range a,
            ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i : K) *
              lam ^ ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) =
          (b : K) * ∑ k ∈ Finset.range a, (k : K) * (lam ^ b) ^ k := by
      rw [sum_aperyMin_closure_pair ha hab (fun m ↦ (m : K) * lam ^ m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_mul, mul_comm k b, pow_mul]
      ring
    have hsum_const :
        ∑ i ∈ Finset.range a,
            lam ^ ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) =
          ∑ k ∈ Finset.range a, (lam ^ b) ^ k := by
      rw [sum_aperyMin_closure_pair ha hab (fun m ↦ lam ^ m)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm k b, pow_mul]
    have hgeom : ∑ k ∈ Finset.range a, (lam ^ b) ^ k = (lam ^ (a * b) - 1) / (lam ^ b - 1) := by
      have h := geom_sum_mul (lam ^ b) a
      rw [← pow_mul, mul_comm b a] at h
      field_simp [hlamb_sub]
      linear_combination h
    have hmul_geom : ∑ k ∈ Finset.range a, (k : K) * (lam ^ b) ^ k =
        (((a : K) - 1) * (lam ^ b) ^ (a + 1) - (a : K) * (lam ^ b) ^ a + lam ^ b) /
          (lam ^ b - 1) ^ 2 := by
      have h := sum_range_mul_geom a (lam ^ b)
      field_simp [hlamb_sub]
      linear_combination h
    have hpow_ab : (lam ^ b) ^ a = lam ^ (a * b) := by
      rw [← pow_mul, mul_comm b a]
    have hpow_ab1 : (lam ^ b) ^ (a + 1) = lam ^ (a * b) * lam ^ b := by
      rw [pow_succ, hpow_ab]
    rw [h1, hsum_lin, hsum_const, hgeom, hmul_geom, hpow_ab1, hpow_ab]
    field_simp [hlam_sub, hlama_sub, hlamb_sub]
    have hpow_add : lam ^ (a + b) = lam ^ a * lam ^ b := pow_add lam a b
    rw [hpow_add]
    ring

/-- Closed-form two-variable weighted Sylvester sum in characteristic zero for positive coprime
generators `a` and `b` when `lam ≠ 1`, `lam ^ a ≠ 1`, and `lam ^ b = 1`. -/
theorem weightedSylvesterSum_pair_of_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {lam : K}
    (hlam1 : lam ≠ 1) (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b = 1) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).gapWeightedPowerSum 1 lam =
      lam / (lam - 1) ^ 2 +
        ((a : K) - 1) * (a : K) * (b : K) / (2 * (lam ^ a - 1)) -
        (a : K) ^ 2 * lam ^ a / (lam ^ a - 1) ^ 2 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | _
  · rw [pow_one] at hlamb
    exact absurd hlamb hlam1
  · have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
      (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab
    have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have h1 := gapWeightedPowerSum_one_of_isNumericalSemigroup hS ha_mem ha hlama
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    have hlama_sub : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
    have hsum_lin :
        ∑ i ∈ Finset.range a,
            ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i : K) *
              lam ^ ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) =
          (b : K) * ((a : K) * ((a : K) - 1) / 2) := by
      rw [sum_aperyMin_closure_pair ha hab (fun m ↦ (m : K) * lam ^ m)]
      have hsimpl : ∑ k ∈ Finset.range a, ((k * b : ℕ) : K) * lam ^ (k * b) =
          (b : K) * ∑ k ∈ Finset.range a, (k : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.cast_mul, mul_comm k b, pow_mul, hlamb, one_pow, mul_one]
        ring
      have hid : ∑ k ∈ Finset.range a, (k : K) = (a : K) * ((a : K) - 1) / 2 := by
        have h := sum_range_natCast (R := K) a
        field_simp [h2]
        linear_combination h
      rw [hsimpl, hid]
    have hsum_const :
        ∑ i ∈ Finset.range a,
            lam ^ ((AddSubmonoid.closure ({a, b} : Set ℕ)).aperyMin a i) = (a : K) := by
      rw [sum_aperyMin_closure_pair ha hab (fun m ↦ lam ^ m)]
      calc
        ∑ k ∈ Finset.range a, lam ^ (k * b)
          = ∑ k ∈ Finset.range a, (1 : K) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_comm k b, pow_mul, hlamb, one_pow]
        _ = (a : K) := by simp
    rw [h1, hsum_lin, hsum_const]
    field_simp [h2, hlam_sub, hlama_sub]
    ring

end TwoVariableFormulas

section Witnesses

/-- Joint non-vacuity witness on `a = ![3, 4, 5]` (`NR = {1, 2}`, `m_1 = 4`, `m_2 = 5`) over `ℚ`:
verifies `th_hh`, `th_h2`, `th1` (at `lam = 2` and `lam = 0`), and `cor1` (`lam = -1`, `Odd 3`),
plus `th1b` on `![2, 3]` (`lam = -1`), `weightedSylvesterSum_pair` on `⟨3, 5⟩` (`lam = 2` and
`lam = 0`), and `weightedSylvesterSum_pair_of_pow_eq_one` on `⟨3, 2⟩` (`lam = -1`). -/
example :
    (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 3 (2 : ℚ) = 34 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 2 (2 : ℚ) = 18 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 1 (2 : ℚ) = 10 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 1 (-1 : ℚ) = 1 ∧
      (AddSubmonoid.closure (Set.range ![2, 3])).gapWeightedPowerSum 1 (-1 : ℚ) = -1 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (2 : ℚ) = 970 ∧
      (AddSubmonoid.closure ({3, 2} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -1 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 1 (0 : ℚ) = 0 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 2 (0 : ℚ) = 0 ∧
      (AddSubmonoid.closure (Set.range ![3, 4, 5])).gapWeightedPowerSum 1 (0 : ℚ) = 0 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (0 : ℚ) = 0 := by
  let v : Fin 3 → ℕ := ![3, 4, 5]
  have hv0 : v 0 = 3 := rfl
  have hrange : Set.range v = ({3, 4, 5} : Set ℕ) := by ext x; simp [v]; tauto
  have hS345 : (AddSubmonoid.closure (Set.range v)).IsNumericalSemigroup :=
    hrange ▸ AddSubmonoid.isNumericalSemigroup_closure_three_four_five
  have hgcd : Nat.setGcd (Set.range v) = 1 :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff _).mp hS345
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hm0 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 3
  have hm1 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 1 = 4 := by
    rw [hrange]; refine (AddSubmonoid.aperyMin_eq_iff
      AddSubmonoid.isNumericalSemigroup_closure_three_four_five (by decide) 1 4).mpr
      ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, fun s ⟨hs, h⟩ ↦ by
        rw [AddSubmonoid.mem_closure_three_four_five_iff] at hs; have : s % 3 = 1 := h; omega⟩
  have hm2 : (AddSubmonoid.closure (Set.range v)).aperyMin 3 2 = 5 := by
    rw [hrange]; refine (AddSubmonoid.aperyMin_eq_iff
      AddSubmonoid.isNumericalSemigroup_closure_three_four_five (by decide) 2 5).mpr
      ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, fun s ⟨hs, h⟩ ↦ by
        rw [AddSubmonoid.mem_closure_three_four_five_iff] at hs; have : s % 3 = 2 := h; omega⟩
  let u : Fin 2 → ℕ := ![2, 3]
  have hu0 : u 0 = 2 := rfl
  have hrange23 : Set.range u = ({2, 3} : Set ℕ) := by ext x; simp [u]; tauto
  have hS23 : (AddSubmonoid.closure (Set.range u)).IsNumericalSemigroup :=
    hrange23 ▸ AddSubmonoid.isNumericalSemigroup_closure_two_three
  have hgcd23 : Nat.setGcd (Set.range u) = 1 :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff _).mp hS23
  have ha23 : ∀ j : Fin 2, 0 < u j := fun j ↦ by fin_cases j <;> decide
  have hm23 : (AddSubmonoid.closure (Set.range u)).aperyMin 2 1 = 3 := by
    rw [hrange23]; refine (AddSubmonoid.aperyMin_eq_iff
      AddSubmonoid.isNumericalSemigroup_closure_two_three (by decide) 1 3).mpr
      ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, fun s ⟨hs, h⟩ ↦ by
        rw [AddSubmonoid.mem_closure_two_three_iff] at hs; have : s % 2 = 1 := h; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [th_hh (K := ℚ) ha hgcd (μ := 3) (by omega) (by norm_num [hv0]), hv0]
    have he31 : Nat.eulerianNumber 3 1 = 4 := by
      rw [Nat.eulerianNumber_succ_succ, Nat.eulerianNumber_pred (by omega)]; simp
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hm0, hm1, hm2, Nat.eulerianNumber_zero_right,
      Nat.eulerianNumber_eq_zero_of_le (by omega : 1 ≤ 3) le_rfl,
      Nat.eulerianNumber_eq_zero_of_le (by omega : 1 ≤ 2) le_rfl,
      Nat.eulerianNumber_eq_zero_of_le (by omega : 1 ≤ 1) le_rfl,
      Nat.eulerianNumber_pred (by omega : 1 ≤ 3), Nat.eulerianNumber_pred (by omega : 1 ≤ 2),
      show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, he31]
    norm_num [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide]
  · rw [th_h2 (K := ℚ) ha hgcd (by norm_num [hv0]), hv0]
    simp [Finset.sum_range_succ, hm0, hm1, hm2]; norm_num
  · rw [th1 (K := ℚ) ha hgcd (by norm_num [hv0]), hv0]
    simp [Finset.sum_range_succ, hm0, hm1, hm2]; norm_num
  · rw [cor1 (K := ℚ) ha hgcd (by rw [hv0]; decide), hv0, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), hm1, hm2]; norm_num
  · rw [th1b (K := ℚ) ha23 hgcd23 (by norm_num) (by norm_num) (by rw [hu0]; norm_num), hu0,
      show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Finset.sum_singleton, hm23]
    norm_num
  · rw [weightedSylvesterSum_pair (K := ℚ) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)]; norm_num
  · rw [weightedSylvesterSum_pair_of_pow_eq_one (K := ℚ) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [th_hh (K := ℚ) ha hgcd (μ := 1) le_rfl (by norm_num [hv0]), hv0]
    simp [Finset.sum_range_succ, hm0, hm1, hm2, Nat.eulerianNumber_eq_zero_of_le le_rfl le_rfl]
  · rw [th_h2 (K := ℚ) ha hgcd (by norm_num [hv0]), hv0]
    simp [Finset.sum_range_succ, hm0, hm1, hm2]
  · rw [th1 (K := ℚ) ha hgcd (by norm_num [hv0]), hv0]
    simp [Finset.sum_range_succ, hm0, hm1, hm2]
  · rw [weightedSylvesterSum_pair (K := ℚ) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)]; norm_num
end Witnesses
end Papers.arxiv_2101_04298
