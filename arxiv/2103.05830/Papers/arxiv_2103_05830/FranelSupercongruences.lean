module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, "Three supercongruences for
   Apéry numbers or Franel numbers", arXiv:2103.05830, https://arxiv.org/abs/2103.05830. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05830.BinomialCongruences
public import Papers.arxiv_2103_05830.JacobsthalCongruence
public import Papers.arxiv_2103_05830.NewtonSymmetricCongruence
public import Papers.arxiv_2103_05830.Sequences

import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1.2: Z.-W. Sun's Supercongruence for Franel Numbers

This module formalizes Theorem 1.2 (`\label{th2}`, equation `\label{fangc3}`) from Section 3 of
Yong Zhang, *Three supercongruences for Apéry numbers or Franel numbers* (`arXiv:2103.05830`).

## Main declarations

- `Papers.«arxiv-2103.05830».franel_supercongruence`: for any prime $p$ and any positive integer
  $n \ge 1$,
  $$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(3k+2)(-1)^k f_k -
    p^2\sum_{k=0}^{n-1}(3k+2)(-1)^k f_k\right) \equiv 0 \pmod{p^3}.$$
- `Papers.«arxiv-2103.05830».franel_supercongruence_zmod`: equivalent statement in
  `ZMod (p ^ 3)` via `Rat.zmodOf`.
- `Papers.«arxiv-2103.05830».franel_supercongruence_p2_n1`,
  `Papers.«arxiv-2103.05830».franel_supercongruence_p3_n2`,
  `Papers.«arxiv-2103.05830».franel_supercongruence_p5_n1`: concrete non-vacuity checks at
  $(p, n) \in \{(2, 1), (3, 2), (5, 1)\}$.

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Theorem 1.2 (`\label{th2}`,
  `\label{fangc3}`, lines 135--139) and Section 3 (equations `\label{fangc7}`--`\label{fangc13}`,
  lines 390--436): `Papers.«arxiv-2103.05830».franel_supercongruence`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Private Binomial and Prime-Power Reduction Helpers -/

private noncomputable def franelTerm (N k : ℕ) : ℚ :=
  (((N - 1).choose (k - 1) : ℕ) : ℚ) ^ 3 *
    ((((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3)

private noncomputable def franelIntTerm (N k : ℕ) : ℚ :=
  ((N.choose k : ℕ) : ℚ) ^ 3 -
    4 * ((N.choose k : ℕ) : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ) ^ 2

private lemma isModIntegral_franelIntTerm (M N k : ℕ) :
    Rat.IsModIntegral M (franelIntTerm N k) :=
  ((Rat.isModIntegral_natCast M _).pow 3).sub
    (((Rat.isModIntegral_natCast M 4).mul (Rat.isModIntegral_natCast M _)).mul
      ((Rat.isModIntegral_natCast M _).pow 2))

private lemma natCast_mul_franelTerm_eq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (N : ℚ) * franelTerm N k = franelIntTerm N k := by
  dsimp only [franelTerm, franelIntTerm]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAbsNat : k * N.choose k = N * (N - 1).choose (k - 1) := by
    rcases N with _ | N'
    · omega
    · rcases k with _ | k'
      · omega
      · simpa [mul_comm] using (Nat.add_one_mul_choose_eq N' k').symm
  have hAbsQ : (k : ℚ) * ((N.choose k : ℕ) : ℚ) =
      (N : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ) := by
    exact_mod_cast hAbsNat
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hk0) (pow_ne_zero 2 hN0))
  have hCancelK :
      ((k : ℚ) ^ 3 * (N : ℚ) ^ 2) * ((N : ℚ) * ((((N - 1).choose (k - 1) : ℕ) : ℚ) ^ 3 *
        ((((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3))) =
      ((N : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ)) ^ 3 *
        (((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) := by
    field_simp [hk0]
  calc
    ((k : ℚ) ^ 3 * (N : ℚ) ^ 2) * ((N : ℚ) * ((((N - 1).choose (k - 1) : ℕ) : ℚ) ^ 3 *
        ((((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3))) =
      ((N : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ)) ^ 3 *
        (((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) := hCancelK
    _ = ((k : ℚ) * ((N.choose k : ℕ) : ℚ)) ^ 3 *
        (((N : ℚ) ^ 2) - 4 * (k : ℚ) ^ 2) := by
      rw [hAbsQ]
    _ = (k : ℚ) ^ 3 * ((N : ℚ) ^ 2 * (((N.choose k : ℕ) : ℚ) ^ 3) -
          4 * ((N.choose k : ℕ) : ℚ) * ((k : ℚ) * ((N.choose k : ℕ) : ℚ)) ^ 2) := by ring
    _ = (k : ℚ) ^ 3 * ((N : ℚ) ^ 2 * (((N.choose k : ℕ) : ℚ) ^ 3) -
          4 * ((N.choose k : ℕ) : ℚ) *
            ((N : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ)) ^ 2) := by
      rw [hAbsQ]
    _ = ((k : ℚ) ^ 3 * (N : ℚ) ^ 2) * (((N.choose k : ℕ) : ℚ) ^ 3 -
          4 * ((N.choose k : ℕ) : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ) ^ 2) := by
      ring

private lemma prime_pow_mul_franelTerm_eq {p r m k : ℕ}
    (hm : ¬ p ∣ m) (hk1 : 1 ≤ k) (hkN : k ≤ p ^ r * m) :
    (p : ℚ) ^ r * franelTerm (p ^ r * m) k = ((m : ℚ)⁻¹) * franelIntTerm (p ^ r * m) k := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 ↦ hm (h0 ▸ dvd_zero p))
  have hMul := natCast_mul_franelTerm_eq (N := p ^ r * m) hk1 hkN
  rw [Nat.cast_mul, Nat.cast_pow] at hMul
  calc
    (p : ℚ) ^ r * franelTerm (p ^ r * m) k =
        ((m : ℚ)⁻¹) * ((p : ℚ) ^ r * (m : ℚ) * franelTerm (p ^ r * m) k) := by
      field_simp [hm0]
    _ = ((m : ℚ)⁻¹) * franelIntTerm (p ^ r * m) k := by
      rw [hMul]

private lemma isModIntegral_inv_of_not_dvd {p c m : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    Rat.IsModIntegral (p ^ c) ((m : ℚ)⁻¹) := by
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hCop : m.Coprime (p ^ c) := (hp.out.coprime_iff_not_dvd.mpr hm).symm.pow_right c
  simpa using (Rat.isModIntegral_one (p ^ c)).div_natCast hm0 hCop

private lemma prime_pow_dvd_choose_of_not_dvd {p r m k : ℕ} [hp : Fact p.Prime]
    (hk1 : 1 ≤ k) (hkN : k ≤ p ^ r * m) (hk : ¬ p ∣ k) :
    p ^ r ∣ (p ^ r * m).choose k := by
  have hAbsNat : k * (p ^ r * m).choose k = (p ^ r * m) * (p ^ r * m - 1).choose (k - 1) := by
    rcases eq_or_ne (p ^ r * m) 0 with h0 | hNe0
    · omega
    · rcases k with _ | k'
      · omega
      · obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hNe0
        rw [hN']
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq N' k').symm
  have hDvdMul : p ^ r ∣ k * (p ^ r * m).choose k := by
    rw [hAbsNat]
    exact dvd_mul_of_dvd_left (dvd_mul_right (p ^ r) m) _
  have hCop : (p ^ r).Coprime k := (hp.out.coprime_iff_not_dvd.mpr hk).pow_left r
  exact hCop.dvd_of_dvd_mul_left hDvdMul

private lemma franelIntTerm_modEq_zero_of_not_dvd {p r m k : ℕ} [hp : Fact p.Prime]
    (hk1 : 1 ≤ k) (hkN : k ≤ p ^ r * m) (hk : ¬ p ∣ k) :
    Rat.QModEq (p ^ r) (franelIntTerm (p ^ r * m) k) 0 := by
  obtain ⟨q, hq⟩ := prime_pow_dvd_choose_of_not_dvd (p := p) (r := r) hk1 hkN hk
  have hCast : (((p ^ r * m).choose k : ℕ) : ℚ) = (p : ℚ) ^ r * (q : ℚ) := by exact_mod_cast hq
  have hRewrite : franelIntTerm (p ^ r * m) k =
      (p : ℚ) ^ r * ((q : ℚ) *
        ((((p ^ r * m).choose k : ℕ) : ℚ) ^ 2 -
          4 * (((p ^ r * m - 1).choose (k - 1) : ℕ) : ℚ) ^ 2)) := by
    dsimp only [franelIntTerm]
    rw [hCast]
    ring
  rw [hRewrite]
  have hInt : Rat.IsModIntegral p
      ((q : ℚ) *
        ((((p ^ r * m).choose k : ℕ) : ℚ) ^ 2 -
          4 * (((p ^ r * m - 1).choose (k - 1) : ℕ) : ℚ) ^ 2)) :=
    (Rat.isModIntegral_natCast p q).mul
      (((Rat.isModIntegral_natCast p _).pow 2).sub
        ((Rat.isModIntegral_natCast p 4).mul ((Rat.isModIntegral_natCast p _).pow 2)))
  exact Rat.qModEq_mul_prime_pow_zero hInt (le_refl r)

private lemma qModEq_of_prime_pow_pred_mul_modEq_zero {p r : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) {x : ℚ} (hx : Rat.QModEq (p ^ r) ((p : ℚ) ^ (r - 1) * x) 0) :
    Rat.QModEq p x 0 := by
  set y : ℚ := (p : ℚ) ^ (r - 1) * x
  have hySub : y - 0 = y := sub_zero y
  have hyInt : Rat.IsModIntegral p y := by
    rw [← hySub]
    exact hx.1.coprime_dvd_right (dvd_pow_self p (by omega))
  obtain ⟨k, hk⟩ := hx.2
  rw [hySub] at hk
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hyNumQ : (y.num : ℚ) = (p : ℚ) ^ (r - 1) * ((p : ℚ) * (k : ℚ)) := by
    have hkQ : (y.num : ℚ) = ((p ^ r : ℕ) : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hPowP : ((p ^ r : ℕ) : ℚ) = (p : ℚ) ^ (r - 1) * (p : ℚ) := by
      push_cast
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [hkQ, hPowP]
    ring
  have hxEq : x - 0 = (((p : ℤ) * k : ℤ) : ℚ) / (y.den : ℚ) := by
    rw [sub_zero, Int.cast_mul, Int.cast_natCast]
    apply mul_left_cancel₀ (pow_ne_zero (r - 1) hp0)
    calc (p : ℚ) ^ (r - 1) * x = y := rfl
      _ = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      _ = ((p : ℚ) ^ (r - 1) * ((p : ℚ) * (k : ℚ))) / (y.den : ℚ) := by rw [hyNumQ]
      _ = (p : ℚ) ^ (r - 1) * (((p : ℚ) * (k : ℚ)) / (y.den : ℚ)) := by ring
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div y.den_ne_zero hyInt hxEq
  exact ⟨hPair.1, hPair.2 (dvd_mul_right _ k)⟩

private lemma neg_one_pow_cube (n : ℕ) : ((-1 : ℚ) ^ n) ^ 3 = (-1 : ℚ) ^ n := by
  have hSq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((-1 : ℚ) ^ n) ^ 3 = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (-1 : ℚ) ^ n := by ring
    _ = (-1 : ℚ) ^ n := by rw [hSq, one_mul]

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

/-! ### 2. Termwise Binomial Congruences for Theorem 1.2 -/

private lemma beukers_choose_sub_one_sq_step_modEq {p r m l : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    Rat.QModEq (p ^ min (2 * r) (r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2))
      ((((p ^ r * m - 1).choose (p * l - 1) : ℕ) : ℚ) ^ 2)
      ((((p ^ (r - 1) * m - 1).choose (l - 1) : ℕ) : ℚ) ^ 2) := by
  set E := min (2 * r) (r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2)
  have hBeuk := beukers_choose_sub_one_modEq (p := p) (r := r) (n := m) (k := p * l - 1) hr hm
  have hDivPl : (p * l - 1) / p = l - 1 := by
    have hpPos : 1 ≤ p := hp.out.pos
    have hMul : (l - 1) * p = l * p - p := Nat.sub_one_mul l p
    have hComm : l * p = p * l := Nat.mul_comm l p
    have hPlGe : p ≤ p * l := Nat.le_mul_of_pos_right p hl
    have hEq : p * l - 1 = (p - 1) + (l - 1) * p := by omega
    rw [hEq, Nat.add_mul_div_right _ _ hp.out.pos,
      Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
  rw [hDivPl] at hBeuk
  set B : ℚ := (((p ^ (r - 1) * m - 1).choose (l - 1) : ℕ) : ℚ)
  set sg : ℚ := (-1 : ℚ) ^ (p * l - 1 - (l - 1))
  set S : ℚ := ∑ j ∈ (Finset.Icc 1 (p * l - 1)).filter (fun j ↦ ¬ p ∣ j), ((j : ℚ)⁻¹)
  have hBInt : Rat.IsModIntegral (p ^ (2 * r)) B := Rat.isModIntegral_natCast _ _
  have hSgSq : sg ^ 2 = 1 := neg_one_pow_sq _
  have hBeukSq : Rat.QModEq (p ^ (2 * r))
      ((((p ^ r * m - 1).choose (p * l - 1) : ℕ) : ℚ) ^ 2)
      (B ^ 2 * (1 - (m : ℚ) * (p : ℚ) ^ r * S) ^ 2) := by
    have hLInt : Rat.IsModIntegral (p ^ (2 * r))
        (((p ^ r * m - 1).choose (p * l - 1) : ℕ) : ℚ) := Rat.isModIntegral_natCast _ _
    refine (hBeuk.pow hLInt 2).congr rfl ?_
    calc
      (B * sg * (1 - (m : ℚ) * (p : ℚ) ^ r * S)) ^ 2 =
          B ^ 2 * sg ^ 2 * (1 - (m : ℚ) * (p : ℚ) ^ r * S) ^ 2 := by ring
      _ = B ^ 2 * (1 - (m : ℚ) * (p : ℚ) ^ r * S) ^ 2 := by rw [hSgSq]; ring
  have hSInt1 : Rat.IsModIntegral p S := by
    refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hCop : j.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm
    simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop
  rcases lt_trichotomy p 3 with hp2 | rfl | hp3Gt
  · have hpEq2 : p = 2 := by have := hp.out.two_le; omega
    subst hpEq2
    have hE : E = r := by
      dsimp only [E]
      have hd23 : kroneckerDelta 2 3 = 0 := by decide
      have hd22 : kroneckerDelta 2 2 = 1 := by decide
      rw [hd23, hd22]
      omega
    rw [hE]
    have hDrop := hBeukSq.of_dvd (pow_dvd_pow 2 (by omega : r ≤ 2 * r))
    have hTail : Rat.QModEq (2 ^ r)
        ((2 : ℚ) ^ r * ((m : ℚ) * S * (-2 + (m : ℚ) * (2 : ℚ) ^ r * S))) 0 :=
      Rat.qModEq_mul_prime_pow_zero
        ((Rat.isModIntegral_natCast 2 m).mul hSInt1 |>.mul
          ((Rat.isModIntegral_intCast 2 (-2)).add
            ((Rat.isModIntegral_natCast 2 m).mul ((Rat.isModIntegral_natCast 2 2).pow r)
              |>.mul hSInt1)))
        (le_refl r)
    have hB2Int : Rat.IsModIntegral (2 ^ r) (B ^ 2) := (Rat.isModIntegral_natCast (2 ^ r) _).pow 2
    have hFactor : Rat.QModEq (2 ^ r)
        (B ^ 2 * (1 - (m : ℚ) * (2 : ℚ) ^ r * S) ^ 2) (B ^ 2) := by
      have hMul := (hTail.mul_left hB2Int).congr rfl (mul_zero _)
      exact ((Rat.QModEq.refl (2 ^ r) (B ^ 2)).add hMul).congr (by ring) (add_zero _)
    exact hDrop.trans hFactor
  · have hE : E = r + 1 := by
      dsimp only [E]
      have hd33 : kroneckerDelta 3 3 = 1 := by decide
      have hd32 : kroneckerDelta 3 2 = 0 := by decide
      rw [hd33, hd32]
      omega
    rw [hE]
    have hDrop := hBeukSq.of_dvd (pow_dvd_pow 3 (by omega : r + 1 ≤ 2 * r))
    have hHarm1 : Rat.QModEq (3 ^ 1) S 0 := by
      have hH := sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_three (s := 1) (b := l) (le_refl 1)
      simpa [S, Nat.mul_comm 3 l] using hH
    have hHarmLift : Rat.QModEq (3 ^ (r + 1)) ((3 : ℚ) ^ r * S) 0 := by
      have hL := hHarm1.mul_prime_pow_modulus (p := 3) (k := r) (m := 1) (le_refl 1)
      exact hL.congr rfl (mul_zero _)
    have h2r0 : Rat.QModEq (3 ^ (r + 1)) ((3 : ℚ) ^ (2 * r) * ((m : ℚ) ^ 2 * S ^ 2)) 0 :=
      Rat.qModEq_mul_prime_pow_zero
        (((Rat.isModIntegral_natCast _ m).pow 2).mul (hSInt1.pow 2))
        (by omega : r + 1 ≤ 2 * r)
    have hBracket : Rat.QModEq (3 ^ (r + 1))
        ((1 - (m : ℚ) * (3 : ℚ) ^ r * S) ^ 2) 1 := by
      have hLin := hHarmLift.mul_left (Rat.isModIntegral_natCast (3 ^ (r + 1)) (2 * m))
      have hSub := (Rat.QModEq.refl (3 ^ (r + 1)) (1 : ℚ)).sub hLin
      have hTot := hSub.add h2r0
      refine hTot.congr ?_ (by ring)
      have hPow3 : (3 : ℚ) ^ (2 * r) = ((3 : ℚ) ^ r) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm r 2]
      rw [hPow3]
      push_cast
      ring
    have hBIntR1 : Rat.IsModIntegral (3 ^ (r + 1)) (B ^ 2) :=
      (Rat.isModIntegral_natCast (3 ^ (r + 1)) _).pow 2
    exact hDrop.trans ((hBracket.mul_left hBIntR1).congr rfl (mul_one _))
  · have hp5 : 5 ≤ p := by
      rcases eq_or_ne p 4 with rfl | _
      · exact absurd hp.out (by decide)
      · omega
    have hE : E = min (2 * r) (r + 2) := by
      dsimp only [E]
      have hdp3 : kroneckerDelta p 3 = 0 := kroneckerDelta_of_ne (by omega)
      have hdp2 : kroneckerDelta p 2 = 0 := kroneckerDelta_of_ne (by omega)
      rw [hdp3, hdp2]
      simp only [Nat.mul_zero, Nat.sub_zero]
    have hDrop : Rat.QModEq (p ^ E)
        ((((p ^ r * m - 1).choose (p * l - 1) : ℕ) : ℚ) ^ 2)
        (B ^ 2 * (1 - (m : ℚ) * (p : ℚ) ^ r * S) ^ 2) := by
      rw [hE]
      exact hBeukSq.of_dvd (pow_dvd_pow p (Nat.min_le_left (2 * r) (r + 2)))
    have hHarm2 : Rat.QModEq (p ^ 2) S 0 := by
      have hBi : S = ∑ u ∈ Finset.range l,
          ∑ j ∈ (Finset.Ico (u * p ^ 1) ((u + 1) * p ^ 1)).filter (fun j ↦ ¬ p ∣ j),
            ((j : ℚ)⁻¹) := by
        dsimp only [S]
        rw [Nat.mul_comm p l, show l * p = l * p ^ 1 by ring,
          sum_Icc_mul_prime_pow_pred_biUnion (p := p) (s := 1) l]
      rw [hBi, ← Finset.sum_const_zero]
      refine Rat.QModEq.sum _ fun u _ ↦ ?_
      simpa using sum_Ico_coprime_inv_modEq_zero (p := p) (r := 1) hp5 (le_refl 1) u
    have hHarmLift : Rat.QModEq (p ^ (r + 2)) ((p : ℚ) ^ r * S) 0 := by
      have hL := hHarm2.mul_prime_pow_modulus (p := p) (k := r) (m := 2) (by decide)
      exact hL.congr rfl (mul_zero _)
    have hHarmLiftE : Rat.QModEq (p ^ E) ((p : ℚ) ^ r * S) 0 :=
      hHarmLift.of_dvd (pow_dvd_pow p (by rw [hE]; exact Nat.min_le_right _ _))
    have h2r0 : Rat.QModEq (p ^ E) ((p : ℚ) ^ (2 * r) * ((m : ℚ) ^ 2 * S ^ 2)) 0 :=
      Rat.qModEq_mul_prime_pow_zero
        (((Rat.isModIntegral_natCast _ m).pow 2).mul (hSInt1.pow 2))
        (by rw [hE]; exact Nat.min_le_left _ _)
    have hBracket : Rat.QModEq (p ^ E)
        ((1 - (m : ℚ) * (p : ℚ) ^ r * S) ^ 2) 1 := by
      have hLin := hHarmLiftE.mul_left (Rat.isModIntegral_natCast (p ^ E) (2 * m))
      have hSub := (Rat.QModEq.refl (p ^ E) (1 : ℚ)).sub hLin
      have hTot := hSub.add h2r0
      refine hTot.congr ?_ (by ring)
      have hPowP : (p : ℚ) ^ (2 * r) = ((p : ℚ) ^ r) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm r 2]
      rw [hPowP]
      push_cast
      ring
    have hBIntRE : Rat.IsModIntegral (p ^ E) (B ^ 2) :=
      (Rat.isModIntegral_natCast (p ^ E) _).pow 2
    exact hDrop.trans ((hBracket.mul_left hBIntRE).congr rfl (mul_one _))

private lemma franelIntTerm_step_modEq {p r m l : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hl1 : 1 ≤ l) (hlM : l ≤ p ^ (r - 1) * m) :
    Rat.QModEq (p ^ min (2 * r) (r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2))
      (franelIntTerm (p ^ r * m) (p * l))
      ((-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm (p ^ (r - 1) * m) l) := by
  set E := min (2 * r) (r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2)
  have hmPos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | _
    · simp at hlM; omega
    · omega
  have hJac := jacobsthal_choose_div_modEq (p := p) (r := r) (s := 1) (a := m) (b := l)
    hr (le_refl 1) (by simpa using hlM)
  have hJacExp : r + 1 + min r 1 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2 =
      r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2 := by
    have hMin : min r 1 = 1 := min_eq_right hr
    rw [hMin]
  rw [hJacExp] at hJac
  have hJacE : Rat.QModEq (p ^ E)
      ((((p ^ r * m).choose (p ^ 1 * l) : ℕ) : ℚ) /
        (((p ^ (r - 1) * m).choose (p ^ (1 - 1) * l) : ℕ) : ℚ))
      ((-1 : ℚ) ^ ((p - 1) * (p ^ (1 - 1) * l))) :=
    hJac.of_dvd (pow_dvd_pow p (Nat.min_le_right _ _))
  have hDenPos : 0 < (p ^ (r - 1) * m).choose l := Nat.choose_pos hlM
  have hDen0 : (((p ^ (r - 1) * m).choose l : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDenPos)
  have hChooseMod : Rat.QModEq (p ^ E)
      (((p ^ r * m).choose (p * l) : ℕ) : ℚ)
      ((-1 : ℚ) ^ ((p - 1) * l) * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ)) := by
    have hMul := hJacE.mul_left
      (Rat.isModIntegral_natCast (p ^ E) ((p ^ (r - 1) * m).choose l))
    refine hMul.congr ?_ (by ring)
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
    field_simp [hDen0]
  have hSqMod := beukers_choose_sub_one_sq_step_modEq (p := p) (r := r) (m := m) (l := l)
    hr hmPos hl1
  have hCubeMod : Rat.QModEq (p ^ E)
      ((((p ^ r * m).choose (p * l) : ℕ) : ℚ) ^ 3)
      ((-1 : ℚ) ^ ((p - 1) * l) * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ) ^ 3) := by
    have hPow := hChooseMod.pow (Rat.isModIntegral_natCast (p ^ E) _) 3
    refine hPow.congr rfl ?_
    calc
      ((-1 : ℚ) ^ ((p - 1) * l) * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ)) ^ 3 =
          ((-1 : ℚ) ^ ((p - 1) * l)) ^ 3 * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ) ^ 3 := by ring
      _ = (-1 : ℚ) ^ ((p - 1) * l) * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ) ^ 3 := by
          rw [neg_one_pow_cube]
  have hCrossMod : Rat.QModEq (p ^ E)
      (4 * (((p ^ r * m).choose (p * l) : ℕ) : ℚ) *
        (((p ^ r * m - 1).choose (p * l - 1) : ℕ) : ℚ) ^ 2)
      ((-1 : ℚ) ^ ((p - 1) * l) *
        (4 * (((p ^ (r - 1) * m).choose l : ℕ) : ℚ) *
          (((p ^ (r - 1) * m - 1).choose (l - 1) : ℕ) : ℚ) ^ 2)) := by
    have hProd := hChooseMod.mul (Rat.isModIntegral_natCast (p ^ E) _)
      ((Rat.isModIntegral_natCast (p ^ E) _).pow 2) hSqMod
    exact (hProd.mul_left (Rat.isModIntegral_natCast (p ^ E) 4)).congr (by ring) (by ring)
  dsimp only [franelIntTerm]
  exact (hCubeMod.sub hCrossMod).congr rfl (by ring)

/-! ### 3. Case $r = 1$ and Case $r \ge 2$ of Theorem 1.2 -/

private lemma franel_case_r_one {p m : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p * m) * (p : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 (p * m), franelTerm (p * m) k +
        (((-1 : ℚ) ^ (p * m) - (-1 : ℚ) ^ m) * (p : ℚ) ^ 2 / (m : ℚ)) -
        (-1 : ℚ) ^ m * (p : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, franelTerm m k) 0 := by
  have hmPos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | _
    · exact absurd (dvd_zero p) hm
    · omega
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSplit :
      (∑ k ∈ Finset.Icc 1 (p * m), franelTerm (p * m) k) =
        (∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k ↦ p ∣ k), franelTerm (p * m) k) +
          (∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k ↦ ¬ p ∣ k), franelTerm (p * m) k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * m)) (fun k ↦ p ∣ k) _).symm
  have hDvdReindex :
      (∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k ↦ p ∣ k), franelTerm (p * m) k) =
        ∑ l ∈ Finset.Icc 1 m, franelTerm (p * m) (p * l) := by
    refine (Finset.sum_nbij' (fun l ↦ p * l) (fun k ↦ k / p) ?_ ?_ ?_ ?_ ?_).symm
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hp.out.pos hl.1, Nat.mul_le_mul_left p hl.2⟩, dvd_mul_right p l⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      obtain ⟨l, rfl⟩ := hk.2
      have hl1 : 1 ≤ l := by
        rcases eq_or_ne l 0 with rfl | _
        · simp at hk
        · omega
      rw [Nat.mul_div_cancel_left l hp.out.pos]
      exact ⟨hl1, Nat.le_of_mul_le_mul_left hk.1.2 hp.out.pos⟩
    · intro l _; exact Nat.mul_div_cancel_left l hp.out.pos
    · intro k hk; rw [Finset.mem_filter] at hk; exact Nat.mul_div_cancel' hk.2
    · intro _ _; rfl
  have hNotDvdZero : Rat.QModEq (p ^ 3)
      ((p : ℚ) ^ 3 *
        ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k ↦ ¬ p ∣ k), franelTerm (p * m) k) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkN' : k ≤ p ^ 1 * m := by simpa using hk.1.2
    have hEq := prime_pow_mul_franelTerm_eq (p := p) (r := 1) hm hk.1.1 hkN'
    simp only [pow_one] at hEq
    have hIntMod := franelIntTerm_modEq_zero_of_not_dvd (p := p) (r := 1) hk.1.1 hkN' hk.2
    simp only [pow_one] at hIntMod
    have hIntModPow : Rat.QModEq (p ^ 1) (franelIntTerm (p * m) k) 0 := by simpa using hIntMod
    have hLift := (hIntModPow.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (by decide)).congr
      rfl (mul_zero _)
    have hMulM := hLift.mul_left (isModIntegral_inv_of_not_dvd (c := 3) hm)
    refine hMulM.congr ?_ (mul_zero _)
    calc
      ((m : ℚ)⁻¹) * ((p : ℚ) ^ 2 * franelIntTerm (p * m) k) =
          (p : ℚ) ^ 2 * ((p : ℚ) * franelTerm (p * m) k) := by rw [hEq]; ring
      _ = (p : ℚ) ^ 3 * franelTerm (p * m) k := by ring
  have hDvdSumEq : (p : ℚ) ^ 3 * ∑ l ∈ Finset.Icc 1 m, franelTerm (p * m) (p * l) =
      (p : ℚ) ^ 2 * ((m : ℚ)⁻¹) * ∑ l ∈ Finset.Icc 1 m, franelIntTerm (p * m) (p * l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hlN' : p * l ≤ p ^ 1 * m := by simpa using Nat.mul_le_mul_left p hl.2
    have hEq := prime_pow_mul_franelTerm_eq (p := p) (r := 1) hm
      (Nat.mul_pos hp.out.pos hl.1) hlN'
    simp only [pow_one] at hEq
    calc
      (p : ℚ) ^ 3 * franelTerm (p * m) (p * l) =
          (p : ℚ) ^ 2 * ((p : ℚ) * franelTerm (p * m) (p * l)) := by ring
      _ = (p : ℚ) ^ 2 * (((m : ℚ)⁻¹) * franelIntTerm (p * m) (p * l)) := by rw [hEq]
      _ = (p : ℚ) ^ 2 * ((m : ℚ)⁻¹) * franelIntTerm (p * m) (p * l) := by ring
  have hSecondSumEq : (p : ℚ) ^ 2 * ∑ l ∈ Finset.Icc 1 m, franelTerm m l =
      (p : ℚ) ^ 2 * ((m : ℚ)⁻¹) * ∑ l ∈ Finset.Icc 1 m, franelIntTerm m l := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hMul := natCast_mul_franelTerm_eq (N := m) hl.1 hl.2
    calc
      (p : ℚ) ^ 2 * franelTerm m l =
          (p : ℚ) ^ 2 * ((m : ℚ)⁻¹) * ((m : ℚ) * franelTerm m l) := by field_simp [hm0]
      _ = (p : ℚ) ^ 2 * ((m : ℚ)⁻¹) * franelIntTerm m l := by rw [hMul]
  have hStepSum : Rat.QModEq p
      (∑ l ∈ Finset.Icc 1 m, franelIntTerm (p * m) (p * l))
      (∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l) := by
    refine Rat.QModEq.sum _ fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hSt := franelIntTerm_step_modEq (p := p) (r := 1) (m := m) (l := l)
      (le_refl 1) hl.1 (by simpa using hl.2)
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at hSt
    have hGe1 : 1 ≤ min (2 * 1) (1 + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2) := by
      rcases eq_or_ne p 2 with rfl | hpNe2
      · have hd23 : kroneckerDelta 2 3 = 0 := by decide
        have hd22 : kroneckerDelta 2 2 = 1 := by decide
        rw [hd23, hd22]
        omega
      · rcases eq_or_ne p 3 with rfl | hpNe3
        · have hd33 : kroneckerDelta 3 3 = 1 := by decide
          have hd32 : kroneckerDelta 3 2 = 0 := by decide
          rw [hd33, hd32]
          omega
        · rw [kroneckerDelta_of_ne hpNe3, kroneckerDelta_of_ne hpNe2]
          omega
    have hP1 : p ∣ p ^ min (2 * 1) (1 + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2) :=
      dvd_pow_self p (by omega)
    exact hSt.of_dvd hP1
  have hStepLift : Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 m, franelIntTerm (p * m) (p * l)))
      ((-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l)) := by
    have hStepSumPow : Rat.QModEq (p ^ 1)
        (∑ l ∈ Finset.Icc 1 m, franelIntTerm (p * m) (p * l))
        (∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l) := by
      simpa using hStepSum
    have hL := (hStepSumPow.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (by decide)).mul_left
      (((Rat.isModIntegral_one (p ^ 3)).neg.pow (p * m)).mul
        (isModIntegral_inv_of_not_dvd (c := 3) hm))
    exact hL.congr (by ring) (by ring)
  have hMainRed : Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p * m) * (p : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 (p * m), franelTerm (p * m) k)
      ((-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l)) := by
    rw [hSplit, hDvdReindex, mul_assoc ((-1 : ℚ) ^ (p * m)), mul_add, hDvdSumEq]
    have h0' : Rat.QModEq (p ^ 3)
        ((-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 3 *
          ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k ↦ ¬ p ∣ k), franelTerm (p * m) k)) 0 :=
      (hNotDvdZero.mul_left ((Rat.isModIntegral_one (p ^ 3)).neg.pow (p * m))).congr
        rfl (mul_zero _)
    exact ((hStepLift.add h0').congr (by ring) (add_zero _))
  have hTailMod : Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l) +
        (((-1 : ℚ) ^ (p * m) - (-1 : ℚ) ^ m) * (p : ℚ) ^ 2 / (m : ℚ)) -
        (-1 : ℚ) ^ m * (p : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, franelTerm m k) 0 := by
    rw [mul_assoc ((-1 : ℚ) ^ m), hSecondSumEq]
    rcases eq_or_ne p 2 with rfl | hpNe2
    · have hOddM : Odd m := Nat.odd_iff.mpr (by omega)
      have hSign2M : (-1 : ℚ) ^ (2 * m) = 1 := by
        rw [pow_mul, neg_one_sq, one_pow]
      have hSignM : (-1 : ℚ) ^ m = -1 := hOddM.neg_one_pow
      have hConst8 : Rat.QModEq (2 ^ 3)
          (((-1 : ℚ) ^ (2 * m) - (-1 : ℚ) ^ m) * (2 : ℚ) ^ 2 / (m : ℚ)) 0 := by
        rw [hSign2M, hSignM]
        have hEq8 : ((1 - (-1 : ℚ)) * (2 : ℚ) ^ 2 / (m : ℚ)) =
            (2 : ℚ) ^ 3 * ((m : ℚ)⁻¹) := by ring
        rw [hEq8]
        exact Rat.qModEq_mul_prime_pow_zero (isModIntegral_inv_of_not_dvd (c := 1) hm) (le_refl 3)
      have hSum8 : Rat.QModEq (2 ^ 3)
          ((-1 : ℚ) ^ (2 * m) * ((2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
            ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((2 - 1) * l) * franelIntTerm m l) -
            (-1 : ℚ) ^ m * ((2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
              ∑ l ∈ Finset.Icc 1 m, franelIntTerm m l)) 0 := by
        rw [hSign2M, hSignM]
        have hAlg : 1 * ((2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
              ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((2 - 1) * l) * franelIntTerm m l) -
            (-1) * ((2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
              ∑ l ∈ Finset.Icc 1 m, franelIntTerm m l) =
            (2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
              ∑ l ∈ Finset.Icc 1 m, ((-1 : ℚ) ^ l + 1) * franelIntTerm m l := by
          simp only [one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hAlg, Finset.mul_sum, ← Finset.sum_const_zero]
        refine Rat.QModEq.sum _ fun l _ ↦ ?_
        rcases Nat.even_or_odd l with hEvenL | hOddL
        · obtain ⟨u, rfl⟩ := hEvenL
          have hSignL : (-1 : ℚ) ^ (u + u) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hSignL]
          have hTerm8 : (2 : ℚ) ^ 2 * ((m : ℚ)⁻¹) * ((1 + 1) * franelIntTerm m (u + u)) =
              (2 : ℚ) ^ 3 * (((m : ℚ)⁻¹) * franelIntTerm m (u + u)) := by ring
          rw [hTerm8]
          exact Rat.qModEq_mul_prime_pow_zero
            ((isModIntegral_inv_of_not_dvd (c := 1) hm).mul (isModIntegral_franelIntTerm _ _ _))
            (le_refl 3)
        · rw [hOddL.neg_one_pow]
          simp [Rat.qModEq_iff]
      exact (hSum8.add hConst8).congr (by ring) (add_zero _)
    · have hOddP : Odd p := hp.out.odd_of_ne_two hpNe2
      have hEvenSub : Even (p - 1) := by
        obtain ⟨u, rfl⟩ := hOddP
        exact ⟨u, by omega⟩
      have hSignPM : (-1 : ℚ) ^ (p * m) = (-1 : ℚ) ^ m := by
        obtain ⟨u, rfl⟩ := hOddP
        have hExp : (2 * u + 1) * m = 2 * (u * m) + m := by ring
        rw [hExp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      have hSignPL : ∀ l : ℕ, (-1 : ℚ) ^ ((p - 1) * l) = 1 := fun l ↦
        (hEvenSub.mul_right l).neg_one_pow
      have hZeroExact :
          (-1 : ℚ) ^ (p * m) * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
            ∑ l ∈ Finset.Icc 1 m, (-1 : ℚ) ^ ((p - 1) * l) * franelIntTerm m l) +
            (((-1 : ℚ) ^ (p * m) - (-1 : ℚ) ^ m) * (p : ℚ) ^ 2 / (m : ℚ)) -
            (-1 : ℚ) ^ m * ((p : ℚ) ^ 2 * ((m : ℚ)⁻¹) *
              ∑ l ∈ Finset.Icc 1 m, franelIntTerm m l) = 0 := by
        rw [hSignPM]
        simp only [hSignPL, one_mul, sub_self, zero_mul, zero_div, add_zero]
      exact (Rat.QModEq.refl _ 0).congr hZeroExact.symm rfl
  have hSubSelf := hMainRed.sub (Rat.QModEq.refl (p ^ 3)
    ((-1 : ℚ) ^ m * (p : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, franelTerm m k -
      (((-1 : ℚ) ^ (p * m) - (-1 : ℚ) ^ m) * (p : ℚ) ^ 2 / (m : ℚ))))
  refine (hSubSelf.trans (hTailMod.congr (by ring) rfl)).congr (by ring) rfl

private lemma franel_case_r_ge_two {p r m : ℕ} [hp : Fact p.Prime]
    (hr : 2 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p ^ r * m) * (p : ℚ) ^ 3 *
          ∑ k ∈ Finset.Icc 1 (p ^ r * m), franelTerm (p ^ r * m) k -
        (-1 : ℚ) ^ (p ^ (r - 1) * m) * (p : ℚ) ^ 2 *
          ∑ k ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelTerm (p ^ (r - 1) * m) k) 0 := by
  have hSignSame : (-1 : ℚ) ^ (p ^ r * m) = (-1 : ℚ) ^ (p ^ (r - 1) * m) := by
    have hPr : p ^ r * m = p * (p ^ (r - 1) * m) := by
      rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      ring
    rw [hPr]
    rcases eq_or_ne p 2 with rfl | hpNe2
    · have hEven1 : Even (2 * (2 ^ (r - 1) * m)) := even_two_mul _
      have hEven2 : Even (2 ^ (r - 1) * m) :=
        Even.mul_right (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))) m
      rw [hEven1.neg_one_pow, hEven2.neg_one_pow]
    · obtain ⟨u, rfl⟩ := hp.out.odd_of_ne_two hpNe2
      have hExp : (2 * u + 1) * ((2 * u + 1) ^ (r - 1) * m) =
          2 * (u * ((2 * u + 1) ^ (r - 1) * m)) + ((2 * u + 1) ^ (r - 1) * m) := by ring
      rw [hExp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  set X : ℚ := (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p ^ r * m), franelTerm (p ^ r * m) k -
    ∑ k ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelTerm (p ^ (r - 1) * m) k
  have hStep1 : Rat.QModEq p X 0 := by
    apply qModEq_of_prime_pow_pred_mul_modEq_zero (p := p) (r := r) (by omega)
    have hPrMulX : (p : ℚ) ^ (r - 1) * X =
        ((m : ℚ)⁻¹) * (∑ k ∈ Finset.Icc 1 (p ^ r * m), franelIntTerm (p ^ r * m) k -
          ∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelIntTerm (p ^ (r - 1) * m) l) := by
      dsimp only [X]
      rw [mul_sub, ← mul_assoc,
        show (p : ℚ) ^ (r - 1) * (p : ℚ) = (p : ℚ) ^ r by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        Finset.mul_sum, Finset.mul_sum]
      have hS1 : ∑ k ∈ Finset.Icc 1 (p ^ r * m), (p : ℚ) ^ r * franelTerm (p ^ r * m) k =
          ((m : ℚ)⁻¹) * ∑ k ∈ Finset.Icc 1 (p ^ r * m), franelIntTerm (p ^ r * m) k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact prime_pow_mul_franelTerm_eq (p := p) (r := r) hm hk.1 hk.2
      have hS2 : ∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m),
            (p : ℚ) ^ (r - 1) * franelTerm (p ^ (r - 1) * m) l =
          ((m : ℚ)⁻¹) *
            ∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelIntTerm (p ^ (r - 1) * m) l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        exact prime_pow_mul_franelTerm_eq (p := p) (r := r - 1) hm hl.1 hl.2
      rw [hS1, hS2, mul_sub]
    rw [hPrMulX]
    have hSplit :
        (∑ k ∈ Finset.Icc 1 (p ^ r * m), franelIntTerm (p ^ r * m) k) =
          (∑ k ∈ (Finset.Icc 1 (p ^ r * m)).filter (fun k ↦ p ∣ k), franelIntTerm (p ^ r * m) k) +
            (∑ k ∈ (Finset.Icc 1 (p ^ r * m)).filter (fun k ↦ ¬ p ∣ k),
              franelIntTerm (p ^ r * m) k) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ r * m)) (fun k ↦ p ∣ k) _).symm
    have hDvdReindex :
        (∑ k ∈ (Finset.Icc 1 (p ^ r * m)).filter (fun k ↦ p ∣ k), franelIntTerm (p ^ r * m) k) =
          ∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelIntTerm (p ^ r * m) (p * l) := by
      have hPrEq : p ^ r * m = p * (p ^ (r - 1) * m) := by
        rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        ring
      refine (Finset.sum_nbij' (fun l ↦ p * l) (fun k ↦ k / p) ?_ ?_ ?_ ?_ ?_).symm
      · intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_filter, Finset.mem_Icc, hPrEq]
        exact ⟨⟨Nat.mul_pos hp.out.pos hl.1, Nat.mul_le_mul_left p hl.2⟩, dvd_mul_right p l⟩
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc, hPrEq] at hk
        rw [Finset.mem_Icc]
        obtain ⟨l, rfl⟩ := hk.2
        have hl1 : 1 ≤ l := by
          rcases eq_or_ne l 0 with rfl | _
          · simp at hk
          · omega
        rw [Nat.mul_div_cancel_left l hp.out.pos]
        exact ⟨hl1, Nat.le_of_mul_le_mul_left hk.1.2 hp.out.pos⟩
      · intro l _; exact Nat.mul_div_cancel_left l hp.out.pos
      · intro k hk; rw [Finset.mem_filter] at hk; exact Nat.mul_div_cancel' hk.2
      · intro _ _; rfl
    have hNotDvd0 : Rat.QModEq (p ^ r)
        (∑ k ∈ (Finset.Icc 1 (p ^ r * m)).filter (fun k ↦ ¬ p ∣ k),
          franelIntTerm (p ^ r * m) k) 0 := by
      rw [← Finset.sum_const_zero]
      refine Rat.QModEq.sum _ fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact franelIntTerm_modEq_zero_of_not_dvd (p := p) (r := r) hk.1.1 hk.1.2 hk.2
    have hDvdDiff0 : Rat.QModEq (p ^ r)
        (∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m),
          (franelIntTerm (p ^ r * m) (p * l) - franelIntTerm (p ^ (r - 1) * m) l)) 0 := by
      rw [← Finset.sum_const_zero]
      refine Rat.QModEq.sum _ fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      have hSt := franelIntTerm_step_modEq (p := p) (r := r) (m := m) (l := l)
        (by omega) hl.1 hl.2
      have hGeR : r ≤ min (2 * r) (r + 2 - kroneckerDelta p 3 - 2 * kroneckerDelta p 2) := by
        rcases eq_or_ne p 2 with rfl | hpNe2
        · have hd23 : kroneckerDelta 2 3 = 0 := by decide
          have hd22 : kroneckerDelta 2 2 = 1 := by decide
          rw [hd23, hd22]
          omega
        · rcases eq_or_ne p 3 with rfl | hpNe3
          · have hd33 : kroneckerDelta 3 3 = 1 := by decide
            have hd32 : kroneckerDelta 3 2 = 0 := by decide
            rw [hd33, hd32]
            omega
          · rw [kroneckerDelta_of_ne hpNe3, kroneckerDelta_of_ne hpNe2]
            omega
      have hStR := hSt.of_dvd (pow_dvd_pow p hGeR)
      rcases eq_or_ne p 2 with rfl | hpNe2
      · simp only [Nat.reduceSub, one_mul] at hStR
        rcases Nat.even_or_odd l with hEvenL | hOddL
        · rw [hEvenL.neg_one_pow, one_mul] at hStR
          exact (hStR.sub (Rat.QModEq.refl (2 ^ r) _)).congr rfl (sub_self _)
        · rw [hOddL.neg_one_pow] at hStR
          have h2r1 : 2 ^ (r - 1) ∣ (2 ^ (r - 1) * m).choose l :=
            prime_pow_dvd_choose_of_not_dvd (p := 2) (r := r - 1) hl.1 hl.2
              (fun hd ↦ by
                have hEv : Even l := even_iff_two_dvd.mpr hd
                exact (Nat.not_even_iff_odd.mpr hOddL) hEv)
          obtain ⟨q, hq⟩ := h2r1
          have hCast : (((2 ^ (r - 1) * m).choose l : ℕ) : ℚ) = (2 : ℚ) ^ (r - 1) * (q : ℚ) := by
            exact_mod_cast hq
          have hTwoTerm : Rat.QModEq (2 ^ r)
              ((-1 : ℚ) * franelIntTerm (2 ^ (r - 1) * m) l -
                franelIntTerm (2 ^ (r - 1) * m) l) 0 := by
            have hAlg : (-1 : ℚ) * franelIntTerm (2 ^ (r - 1) * m) l -
                franelIntTerm (2 ^ (r - 1) * m) l =
                (2 : ℚ) ^ r * (-(q : ℚ) *
                  ((((2 ^ (r - 1) * m).choose l : ℕ) : ℚ) ^ 2 -
                    4 * (((2 ^ (r - 1) * m - 1).choose (l - 1) : ℕ) : ℚ) ^ 2)) := by
              dsimp only [franelIntTerm]
              rw [hCast, show (2 : ℚ) ^ r = (2 : ℚ) * (2 : ℚ) ^ (r - 1) by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
              ring
            rw [hAlg]
            exact Rat.qModEq_mul_prime_pow_zero
              ((Rat.isModIntegral_natCast _ q).neg.mul
                (((Rat.isModIntegral_natCast _ _).pow 2).sub
                  ((Rat.isModIntegral_natCast _ 4).mul ((Rat.isModIntegral_natCast _ _).pow 2))))
              (le_refl r)
          exact ((hStR.sub (Rat.QModEq.refl (2 ^ r) _)).trans hTwoTerm)
      · have hOddP : Odd p := hp.out.odd_of_ne_two hpNe2
        have hEvenSub : Even ((p - 1) * l) := by
          obtain ⟨u, rfl⟩ := hOddP
          have hSub2 : 2 * u + 1 - 1 = 2 * u := by omega
          rw [hSub2]
          exact ⟨u * l, by ring⟩
        rw [hEvenSub.neg_one_pow, one_mul] at hStR
        exact (hStR.sub (Rat.QModEq.refl (p ^ r) _)).congr rfl (sub_self _)
    have hDiffTotal : Rat.QModEq (p ^ r)
        (∑ k ∈ Finset.Icc 1 (p ^ r * m), franelIntTerm (p ^ r * m) k -
          ∑ l ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelIntTerm (p ^ (r - 1) * m) l) 0 := by
      rw [hSplit, hDvdReindex, add_sub_right_comm, ← Finset.sum_sub_distrib]
      exact (hDvdDiff0.add hNotDvd0).congr rfl (add_zero _)
    exact (hDiffTotal.mul_left (isModIntegral_inv_of_not_dvd (c := r) hm)).congr rfl (mul_zero _)
  have hLift3 : Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (p ^ (r - 1) * m) * ((p : ℚ) ^ 2 * X)) 0 := by
    have hStep1Pow : Rat.QModEq (p ^ 1) X 0 := by simpa using hStep1
    have hL := (hStep1Pow.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (by decide)).mul_left
      ((Rat.isModIntegral_one (p ^ 3)).neg.pow (p ^ (r - 1) * m))
    exact hL.congr rfl (by ring)
  refine hLift3.congr ?_ rfl
  rw [hSignSame]
  dsimp only [X]
  ring

/-! ### 4. Theorem 1.2: Main Supercongruence for Franel Numbers -/

/-- **Theorem 1.2** (`\label{th2}`, `\label{fangc3}` in `arXiv:2103.05830`): for any prime $p$ and
any positive integer $n \ge 1$,
$$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(3k+2)(-1)^k f_k -
  p^2\sum_{k=0}^{n-1}(3k+2)(-1)^k f_k\right) \equiv 0 \pmod{p^3}.$$ -/
theorem franel_supercongruence {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) :
    Rat.QModEq (p ^ 3)
      ((1 / (n : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p * n),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (p : ℚ) ^ 2 *
            ∑ k ∈ Finset.range n,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)))
      0 := by
  have hn0 : n ≠ 0 := by omega
  set v := padicValNat p n
  set m := Nat.divMaxPow n p
  set r := v + 1
  have hnSplit : n = p ^ (r - 1) * m := by
    dsimp only [r, v, m]
    rw [Nat.add_sub_cancel, mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat p n).symm
  have hmNotDvd : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.out.one_lt hn0
  have hmPos : 1 ≤ m := by
    rcases eq_or_ne m 0 with hm0 | _
    · exact absurd (hm0 ▸ dvd_zero p) hmNotDvd
    · omega
  have hpnSplit : p * n = p ^ r * m := by
    rw [hnSplit]
    dsimp only [r]
    rw [Nat.add_sub_cancel, pow_succ', mul_assoc]
  have hGuoN :
      (∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) =
        (-1 : ℚ) ^ n * (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n, franelTerm n k +
          (-1 : ℚ) ^ n * (n : ℚ) ^ 2 := by
    have hId := neg_one_pow_div_sq_mul_sum_franelNumber_eq hn
    have hnQ0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hSignSq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← sq, neg_one_pow_sq]
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0))
      (pow_ne_zero 2 hnQ0))
    have hRhs :
        ((-1 : ℚ) ^ n / (n : ℚ) ^ 2) *
            ((-1 : ℚ) ^ n * (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n, franelTerm n k +
              (-1 : ℚ) ^ n * (n : ℚ) ^ 2) =
          (n : ℚ) * (∑ k ∈ Finset.Icc 1 n, franelTerm n k) + 1 := by
      calc
        ((-1 : ℚ) ^ n / (n : ℚ) ^ 2) *
            ((-1 : ℚ) ^ n * (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n, franelTerm n k +
              (-1 : ℚ) ^ n * (n : ℚ) ^ 2) =
          ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) *
            (((n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n, franelTerm n k + (n : ℚ) ^ 2) /
              (n : ℚ) ^ 2) := by ring
        _ = (n : ℚ) * (∑ k ∈ Finset.Icc 1 n, franelTerm n k) + 1 := by
            rw [hSignSq, one_mul]
            field_simp [hnQ0]
    exact hId.trans hRhs.symm
  have hGuoPN :
      (∑ k ∈ Finset.range (p * n),
          ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) =
        (-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 3 *
            ∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k +
          (-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 2 := by
    have hId := neg_one_pow_div_sq_mul_sum_franelNumber_eq (Nat.mul_pos hp.out.pos hn)
    have hpnQ0 : ((p * n : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp.out.ne_zero hn0)
    have hSignSq : (-1 : ℚ) ^ (p * n) * (-1 : ℚ) ^ (p * n) = 1 := by rw [← sq, neg_one_pow_sq]
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero (p * n) (by norm_num : (-1 : ℚ) ≠ 0))
      (pow_ne_zero 2 hpnQ0))
    have hRhs :
        ((-1 : ℚ) ^ (p * n) / ((p * n : ℕ) : ℚ) ^ 2) *
            ((-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 3 *
                ∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k +
              (-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 2) =
          ((p * n : ℕ) : ℚ) * (∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k) + 1 := by
      calc
        ((-1 : ℚ) ^ (p * n) / ((p * n : ℕ) : ℚ) ^ 2) *
            ((-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 3 *
                ∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k +
              (-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 2) =
          ((-1 : ℚ) ^ (p * n) * (-1 : ℚ) ^ (p * n)) *
            ((((p * n : ℕ) : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k +
              ((p * n : ℕ) : ℚ) ^ 2) / ((p * n : ℕ) : ℚ) ^ 2) := by ring
        _ = ((p * n : ℕ) : ℚ) * (∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k) + 1 := by
            rw [hSignSq, one_mul]
            field_simp [hpnQ0]
    exact hId.trans hRhs.symm
  rw [hGuoPN, hGuoN]
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmQ0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDiffDecomp :
      (1 / (n : ℚ) ^ 3) *
        (((-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 3 *
            ∑ k ∈ Finset.Icc 1 (p * n), franelTerm (p * n) k +
          (-1 : ℚ) ^ (p * n) * ((p * n : ℕ) : ℚ) ^ 2) -
        (p : ℚ) ^ 2 *
          ((-1 : ℚ) ^ n * (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n, franelTerm n k +
            (-1 : ℚ) ^ n * (n : ℚ) ^ 2)) =
      (-1 : ℚ) ^ (p ^ r * m) * (p : ℚ) ^ 3 *
          ∑ k ∈ Finset.Icc 1 (p ^ r * m), franelTerm (p ^ r * m) k +
        (((-1 : ℚ) ^ (p ^ r * m) - (-1 : ℚ) ^ (p ^ (r - 1) * m)) *
          (p : ℚ) ^ (3 - r) / (m : ℚ)) -
        (-1 : ℚ) ^ (p ^ (r - 1) * m) * (p : ℚ) ^ 2 *
          ∑ k ∈ Finset.Icc 1 (p ^ (r - 1) * m), franelTerm (p ^ (r - 1) * m) k := by
    rw [hpnSplit, hnSplit]
    push_cast
    rcases eq_or_ne r 1 with hr1 | hr2
    · rw [hr1]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one, show 3 - 1 = 2 by decide]
      field_simp [hpQ0, hmQ0]
      ring
    · have hrGe2 : 2 ≤ r := by
        dsimp only [r] at hr2 ⊢
        omega
      have hSignEq : (-1 : ℚ) ^ (p ^ r * m) = (-1 : ℚ) ^ (p ^ (r - 1) * m) := by
        have hPr : p ^ r * m = p * (p ^ (r - 1) * m) := by
          rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          ring
        rw [hPr]
        rcases eq_or_ne p 2 with rfl | hpNe2
        · have hEven1 : Even (2 * (2 ^ (r - 1) * m)) := even_two_mul _
          have hEven2 : Even (2 ^ (r - 1) * m) :=
            Even.mul_right (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))) m
          rw [hEven1.neg_one_pow, hEven2.neg_one_pow]
        · obtain ⟨u, rfl⟩ := hp.out.odd_of_ne_two hpNe2
          have hExp : (2 * u + 1) * ((2 * u + 1) ^ (r - 1) * m) =
              2 * (u * ((2 * u + 1) ^ (r - 1) * m)) + ((2 * u + 1) ^ (r - 1) * m) := by ring
          rw [hExp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hSignEq]
      simp only [sub_self, zero_mul, zero_div, add_zero]
      have hPrQ : (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hPrQ]
      field_simp [hpQ0, hmQ0]
      ring
  rw [hDiffDecomp]
  rcases eq_or_ne r 1 with hr1 | hr2
  · rw [hr1]
    simpa using franel_case_r_one hmNotDvd
  · have hrGe2 : 2 ≤ r := by
      dsimp only [r] at hr2 ⊢
      omega
    have hSignEq : (-1 : ℚ) ^ (p ^ r * m) = (-1 : ℚ) ^ (p ^ (r - 1) * m) := by
      have hPr : p ^ r * m = p * (p ^ (r - 1) * m) := by
        rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        ring
      rw [hPr]
      rcases eq_or_ne p 2 with rfl | hpNe2
      · have hEven1 : Even (2 * (2 ^ (r - 1) * m)) := even_two_mul _
        have hEven2 : Even (2 ^ (r - 1) * m) :=
          Even.mul_right (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))) m
        rw [hEven1.neg_one_pow, hEven2.neg_one_pow]
      · obtain ⟨u, rfl⟩ := hp.out.odd_of_ne_two hpNe2
        have hExp : (2 * u + 1) * ((2 * u + 1) ^ (r - 1) * m) =
            2 * (u * ((2 * u + 1) ^ (r - 1) * m)) + ((2 * u + 1) ^ (r - 1) * m) := by ring
        rw [hExp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hSignEq, sub_self, zero_mul, zero_div, add_zero]
    have hR2 := franel_case_r_ge_two (p := p) (r := r) (m := m) hrGe2 hmNotDvd
    rwa [hSignEq] at hR2

/-- `ZMod (p ^ 3)` formulation of Theorem 1.2 (`\label{fangc3}` in `arXiv:2103.05830`). -/
theorem franel_supercongruence_zmod {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) :
    Rat.zmodOf (p ^ 3)
      ((1 / (n : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p * n),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (p : ℚ) ^ 2 *
            ∑ k ∈ Finset.range n,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ))) =
      0 := by
  have hMod := franel_supercongruence (p := p) (n := n) hn
  have hxInt : Rat.IsModIntegral (p ^ 3)
      ((1 / (n : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p * n),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (p : ℚ) ^ 2 *
            ∑ k ∈ Finset.range n,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ))) := by
    simpa using hMod.1
  have hZ := (Rat.qModEq_iff_zmodOf_eq hxInt (Rat.isModIntegral_zero _)).mp hMod
  rw [show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero] at hZ
  exact hZ

/-! ### 5. Concrete Non-Vacuity Examples for Theorem 1.2 -/

/-- Non-vacuity check of `franel_supercongruence` at $p = 2$, $n = 1$:
$(2 f_0 - 5 f_1) - 4 (2 f_0) = -16 \equiv 0 \pmod{8}$. -/
theorem franel_supercongruence_p2_n1 :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Rat.QModEq (2 ^ 3)
      ((1 / (1 : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (2 * 1),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (2 : ℚ) ^ 2 *
            ∑ k ∈ Finset.range 1,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact franel_supercongruence (p := 2) (n := 1) (le_refl 1)

/-- Non-vacuity check of `franel_supercongruence` at $p = 3$, $n = 2$ (a composite $n$ with
$p \nmid n$). -/
theorem franel_supercongruence_p3_n2 :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    Rat.QModEq (3 ^ 3)
      ((1 / (2 : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (3 * 2),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (3 : ℚ) ^ 2 *
            ∑ k ∈ Finset.range 2,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact franel_supercongruence (p := 3) (n := 2) (by decide)

/-- Non-vacuity check of `franel_supercongruence` at $p = 5$, $n = 1$. -/
theorem franel_supercongruence_p5_n1 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Rat.QModEq (5 ^ 3)
      ((1 / (1 : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (5 * 1),
            ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) -
          (5 : ℚ) ^ 2 *
            ∑ k ∈ Finset.range 1,
              ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact franel_supercongruence (p := 5) (n := 1) (le_refl 1)

end Papers.arxiv_2103_05830
