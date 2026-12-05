module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.BellIdentities
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Bell Orthogonality and Inverse-Derivative Recurrence

This module proves the Lagrange–Bürmann power series inversion identity, the fundamental
orthogonality relation between `invDerivCoeff` ($r_j[s]$) and partial exponential Bell polynomials,
and the lower-triangular recurrence for $r_{k+1}[s]$.

## Main declarations

- `Papers.arxiv_2112_08496.sum_invDerivCoeff_mul_incompleteBellPoly`: the fundamental inversion
  orthogonality identity $\sum_{j=1}^n r_j[s] B_{n, j}(s) = \delta_{n, 1}$ for all $n \ge 1$
  and any sequence with $s_1 \ne 0$.
- `Papers.arxiv_2112_08496.invDerivCoeff_recurrence`: the explicit lower-triangular recurrence
  $r_1[s] = s_1^{-1}$ and $r_{k+1}[s] = -s_1^{-(k+1)} \sum_{j=1}^k r_j[s] B_{k+1, j}(s)$
  for all $k \ge 1$ and $s_1 \ne 0$.

## Source correspondence

Formalizes the Bell polynomial inversion identities underlying Section II.C (`\eqref{eq:III-4}`)
and Lemma 3 of `root.tex`
(`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Finset PowerSeries

/-! ### Lagrange-Bürmann power series inversion and Bell orthogonality identity -/

section BellOrthogonality

private lemma deriv_pow_mul_inv_eq_zero {R : Type*} [Field R]
    (U V : R⟦X⟧) (hUV : U * V = 1) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℕ) : R) • (V ^ (m + 1) * PowerSeries.derivative U) +
      PowerSeries.derivative (V ^ m) = 0 := by
  have h1 : PowerSeries.derivative (U ^ m * V ^ m) = 0 := by
    rw [← mul_pow, hUV, one_pow]
    exact Derivation.map_one_eq_zero _
  rw [(PowerSeries.derivative).leibniz] at h1
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  nth_rw 2 [PowerSeries.derivative_pow] at h1
  rw [Nat.add_sub_cancel] at h1
  have hmul := congrArg (fun f : R⟦X⟧ ↦ V ^ (m' + 1) * f) h1
  rw [mul_zero] at hmul
  have huv_pow : U ^ (m' + 1) * V ^ (m' + 1) = 1 := by rw [← mul_pow, hUV, one_pow]
  have hterm1 : V ^ (m' + 1) *
      ((U ^ (m' + 1) • PowerSeries.derivative (V ^ (m' + 1)) +
        V ^ (m' + 1) • (((m' + 1 : ℕ) : R⟦X⟧) * U ^ m' *
          PowerSeries.derivative U))) =
      ((m' + 1 : ℕ) : R) • (V ^ (m' + 1 + 1) * PowerSeries.derivative U) +
        PowerSeries.derivative (V ^ (m' + 1)) := by
    simp only [smul_eq_mul]
    have ht1 : V ^ (m' + 1) * (U ^ (m' + 1) * PowerSeries.derivative (V ^ (m' + 1))) =
        PowerSeries.derivative (V ^ (m' + 1)) := by
      calc
        V ^ (m' + 1) * (U ^ (m' + 1) * PowerSeries.derivative (V ^ (m' + 1)))
          = (U ^ (m' + 1) * V ^ (m' + 1)) * PowerSeries.derivative (V ^ (m' + 1)) := by ring
        _ = PowerSeries.derivative (V ^ (m' + 1)) := by rw [huv_pow, one_mul]
    have ht2 : V ^ (m' + 1) *
        (V ^ (m' + 1) * (((m' + 1 : ℕ) : R⟦X⟧) * U ^ m' * PowerSeries.derivative U)) =
        ((m' + 1 : ℕ) : R) • (V ^ (m' + 1 + 1) * PowerSeries.derivative U) := by
      rw [Algebra.smul_def, map_natCast]
      calc
        V ^ (m' + 1) *
            (V ^ (m' + 1) * (((m' + 1 : ℕ) : R⟦X⟧) * U ^ m' *
              PowerSeries.derivative U))
          = ((m' + 1 : ℕ) : R⟦X⟧) *
              (V ^ (m' + 1 + 1) * PowerSeries.derivative U * (U ^ m' * V ^ m')) := by ring
        _ = ((m' + 1 : ℕ) : R⟦X⟧) * (V ^ (m' + 1 + 1) * PowerSeries.derivative U) := by
            rw [← mul_pow, hUV, one_pow, mul_one]
    rw [mul_add, ht1, ht2, add_comm]
  rw [hterm1] at hmul
  exact hmul

private lemma coeff_deriv_X_mul_mul_inv_pow {R : Type*} [Field R] [CharZero R]
    (U V : R⟦X⟧) (hUV : U * V = 1) (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (PowerSeries.derivative (PowerSeries.X * U) * V ^ (m + 1)) = 0 := by
  have hdecomp : PowerSeries.derivative (PowerSeries.X * U) * V ^ (m + 1) =
      V ^ m + PowerSeries.X * (V ^ (m + 1) * PowerSeries.derivative U) := by
    rw [(PowerSeries.derivative).leibniz, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_one]
    calc
      (PowerSeries.X * PowerSeries.derivative U + U) * V ^ (m + 1)
        = (U * V) * V ^ m + PowerSeries.X * (V ^ (m + 1) * PowerSeries.derivative U) := by ring
      _ = V ^ m + PowerSeries.X * (V ^ (m + 1) * PowerSeries.derivative U) := by
          rw [hUV, one_mul]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [hdecomp, map_add, PowerSeries.coeff_succ_X_mul]
  have hcoeff := congrArg (PowerSeries.coeff m') (deriv_pow_mul_inv_eq_zero U V hUV (m' + 1) hm)
  rw [map_zero, map_add, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_derivative, Nat.cast_add_one] at hcoeff
  have hm0 : ((m' : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m'
  have hadd : ((m' : R) + 1) *
      (PowerSeries.coeff m' (V ^ (m' + 1 + 1) * PowerSeries.derivative U) +
        PowerSeries.coeff (m' + 1) (V ^ (m' + 1))) = 0 := by
    linear_combination hcoeff
  have hsum0 := (mul_eq_zero.mp hadd).resolve_left hm0
  linear_combination hsum0

private lemma coeff_zero_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff 0 (f ^ k) = (PowerSeries.coeff 0 f) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, PowerSeries.coeff_mul, ih]

private lemma remainder_coeff_eq_zero {R : Type*} [Field R] [CharZero R]
    (U V : R⟦X⟧) (hUV : U * V = 1) (hu0 : PowerSeries.coeff 0 U = 1) :
    ∀ p : ℕ, ∀ m < p,
      PowerSeries.coeff m
        (1 - PowerSeries.derivative (PowerSeries.X * U) *
          ∑ k ∈ Finset.range p, PowerSeries.coeff k (V ^ (k + 1)) • (PowerSeries.X ^ k * U ^ k)) =
      0 := by
  let Rseq : ℕ → R⟦X⟧ := fun p ↦
    1 - PowerSeries.derivative (PowerSeries.X * U) *
      ∑ k ∈ Finset.range p, PowerSeries.coeff k (V ^ (k + 1)) • (PowerSeries.X ^ k * U ^ k)
  change ∀ p : ℕ, ∀ m < p, PowerSeries.coeff m (Rseq p) = 0
  have hv0 : PowerSeries.coeff 0 V = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hUV
    simpa [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hu0] using h0
  intro p
  induction p with
  | zero =>
    intro m hm
    omega
  | succ p ih =>
    have hstep : Rseq (p + 1) =
        Rseq p - PowerSeries.coeff p (V ^ (p + 1)) •
          (PowerSeries.derivative (PowerSeries.X * U) * (PowerSeries.X ^ p * U ^ p)) := by
      simp only [Rseq, Finset.sum_range_succ, mul_add, mul_smul_comm]
      ring
    have hRp_coeff : PowerSeries.coeff p (Rseq p) = PowerSeries.coeff p (V ^ (p + 1)) := by
      have hmul_c : PowerSeries.coeff p (V ^ (p + 1) * Rseq p) =
          PowerSeries.coeff p (Rseq p) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (Finset.sum_eq_single 0 (fun b hb hbne ↦ ?_) (fun hnot ↦
          absurd (Finset.mem_range.mpr (Nat.succ_pos p)) hnot)).trans ?_
        · rw [Finset.mem_range] at hb
          have hb_lt : p - b < p := by omega
          rw [ih (p - b) hb_lt, mul_zero]
        · simp [coeff_zero_pow, hv0]
      have hmul_d : V ^ (p + 1) * Rseq p =
          V ^ (p + 1) -
            ∑ k ∈ Finset.range p, PowerSeries.coeff k (V ^ (k + 1)) •
              (PowerSeries.X ^ k *
                (PowerSeries.derivative (PowerSeries.X * U) * V ^ (p - k + 1))) := by
        simp only [Rseq, mul_sub, mul_one, Finset.mul_sum, mul_smul_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        congr 1
        have hp_eq : p + 1 = k + (p - k + 1) := by omega
        have huvk : V ^ k * U ^ k = 1 := by rw [← mul_pow, mul_comm V U, hUV, one_pow]
        calc
          V ^ (p + 1) * (PowerSeries.derivative (PowerSeries.X * U) * (PowerSeries.X ^ k * U ^ k))
            = PowerSeries.X ^ k * PowerSeries.derivative (PowerSeries.X * U) *
                (V ^ (p - k + 1) * (V ^ k * U ^ k)) := by
              rw [hp_eq, pow_add]; ring
          _ = PowerSeries.X ^ k *
                (PowerSeries.derivative (PowerSeries.X * U) * V ^ (p - k + 1)) := by
              rw [huvk, mul_one]; ring
      have hterm0 : ∀ k ∈ Finset.range p,
          PowerSeries.coeff p
            (PowerSeries.coeff k (V ^ (k + 1)) •
              (PowerSeries.X ^ k *
                (PowerSeries.derivative (PowerSeries.X * U) * V ^ (p - k + 1)))) =
          0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
          ite_eq_left (by omega),
          coeff_deriv_X_mul_mul_inv_pow U V hUV (p - k) (by omega), mul_zero]
      have hcoeff_rhs := congrArg (PowerSeries.coeff p) hmul_d
      rw [map_sub, map_sum, Finset.sum_eq_zero hterm0, sub_zero] at hcoeff_rhs
      exact hmul_c.symm.trans hcoeff_rhs
    have hp_term : PowerSeries.coeff p
        (PowerSeries.derivative (PowerSeries.X * U) * (PowerSeries.X ^ p * U ^ p)) = 1 := by
      rw [show PowerSeries.derivative (PowerSeries.X * U) * (PowerSeries.X ^ p * U ^ p) =
          PowerSeries.X ^ p * (PowerSeries.derivative (PowerSeries.X * U) * U ^ p) by ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        (PowerSeries.derivative).leibniz, PowerSeries.derivative_X]
      simp only [smul_eq_mul, mul_one]
      rw [show (PowerSeries.X * PowerSeries.derivative U + U) * U ^ p =
          PowerSeries.X * (PowerSeries.derivative U * U ^ p) + U ^ (p + 1) by ring,
        map_add, PowerSeries.coeff_zero_X_mul, zero_add, coeff_zero_pow, hu0, one_pow]
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [hstep, map_sub, ih m hlt, PowerSeries.coeff_smul, smul_eq_mul,
        show PowerSeries.derivative (PowerSeries.X * U) * (PowerSeries.X ^ p * U ^ p) =
          PowerSeries.X ^ p * (PowerSeries.derivative (PowerSeries.X * U) * U ^ p) by ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, sub_zero]
    · rw [hstep, map_sub, hRp_coeff, PowerSeries.coeff_smul, smul_eq_mul, hp_term, mul_one,
        sub_self]

private lemma lagrange_inversion_sum {R : Type*} [Field R] [CharZero R]
    (U V : R⟦X⟧) (hUV : U * V = 1) (hu0 : PowerSeries.coeff 0 U = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
        (((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j) *
          PowerSeries.coeff (n - j) (U ^ j) =
      if n = 1 then 1 else 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  let m := n' + 1
  let F : R⟦X⟧ := PowerSeries.X * U
  let P : R⟦X⟧ := ∑ j ∈ Finset.Icc 1 m,
    ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j)) • (PowerSeries.X ^ j * U ^ j)
  have hderivP : PowerSeries.derivative P =
      PowerSeries.derivative F *
        ∑ k ∈ Finset.range m, PowerSeries.coeff k (V ^ (k + 1)) • (PowerSeries.X ^ k * U ^ k) := by
    simp only [P, map_sum, Derivation.map_smul]
    have hshift :
        ∑ j ∈ Finset.Icc 1 m,
            ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j)) •
              PowerSeries.derivative (PowerSeries.X ^ j * U ^ j) =
          ∑ k ∈ Finset.range m,
            PowerSeries.coeff k (V ^ (k + 1)) •
              (PowerSeries.derivative F * (PowerSeries.X ^ k * U ^ k)) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩, rfl⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
        rw [Nat.add_sub_cancel]
        have hj0 : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hmul_pow : PowerSeries.X ^ (k + 1) * U ^ (k + 1) = F ^ (k + 1) := by
          simp [F, mul_pow]
        rw [hmul_pow, PowerSeries.derivative_pow, Nat.add_sub_cancel]
        have hF_pow : F ^ k = PowerSeries.X ^ k * U ^ k := by simp [F, mul_pow]
        rw [hF_pow, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
        calc
          PowerSeries.C (((((k + 1 : ℕ) : R)⁻¹) * PowerSeries.coeff k (V ^ (k + 1)))) *
              (PowerSeries.C ((k + 1 : ℕ) : R) * (PowerSeries.X ^ k * U ^ k) *
                PowerSeries.derivative F)
            = PowerSeries.C (PowerSeries.coeff k (V ^ (k + 1))) *
                ((PowerSeries.C (((k + 1 : ℕ) : R)⁻¹) * PowerSeries.C ((k + 1 : ℕ) : R)) *
                  (PowerSeries.derivative F * (PowerSeries.X ^ k * U ^ k))) := by
              rw [map_mul (PowerSeries.C)]; ring
          _ = PowerSeries.C (PowerSeries.coeff k (V ^ (k + 1))) *
                (PowerSeries.derivative F * (PowerSeries.X ^ k * U ^ k)) := by
              rw [← map_mul (PowerSeries.C), inv_mul_cancel₀ hj0, map_one, one_mul]
    rw [hshift, Finset.mul_sum]
    simp_rw [mul_smul_comm]
  have hrem := remainder_coeff_eq_zero U V hUV hu0 (n' + 1) n' (Nat.lt_succ_self n')
  rw [map_sub, sub_eq_zero, ← hderivP, PowerSeries.coeff_derivative, ← Nat.cast_add_one] at hrem
  have hcoeffP : PowerSeries.coeff (n' + 1) P =
      ∑ j ∈ Finset.Icc 1 (n' + 1),
        (((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j) *
          PowerSeries.coeff (n' + 1 - j) (U ^ j) := by
    simp only [P, map_sum, PowerSeries.coeff_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hj.2]
  rw [hcoeffP] at hrem
  have hn0 : ((n' + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
  apply mul_left_cancel₀ hn0
  rw [mul_comm, ← hrem, PowerSeries.coeff_one]
  by_cases hn1 : n' = 0
  · subst hn1; simp
  · simp [hn1]

private lemma coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero {R : Type*} [CommRing R]
    {Y : R⟦X⟧} (hY : PowerSeries.constantCoeff Y = 0) {k q : ℕ} (hlt : k < q) :
    PowerSeries.coeff k (Y ^ q) = 0 := by
  obtain ⟨Y0, hY0⟩ := PowerSeries.X_dvd_iff.mpr hY
  rw [hY0, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private lemma inv_one_sub_series_coeff {R : Type*} [Field R] [CharZero R]
    (Y V1 : R⟦X⟧) (hY : PowerSeries.constantCoeff Y = 0) (hV1 : (1 - Y) * V1 = 1) :
    ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ,
      PowerSeries.coeff k (V1 ^ j) =
        ∑ q ∈ Finset.range (k + 1),
          ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff k (Y ^ q) := by
  classical
  let W : ℕ → R⟦X⟧ := fun j ↦
    PowerSeries.mk fun k ↦ ∑ q ∈ Finset.range (k + 1),
      ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff k (Y ^ q)
  have hW1 : (1 - Y) * W 1 = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hY_mul :
        ∑ a ∈ Finset.range (k + 1), PowerSeries.coeff a Y * PowerSeries.coeff (k - a) (W 1) =
          ∑ q ∈ Finset.range k, PowerSeries.coeff k (Y ^ (q + 1)) := by
      have hW_inf : ∀ m ≤ k, PowerSeries.coeff m (W 1) =
          ∑ q ∈ Finset.range (k + 1), PowerSeries.coeff m (Y ^ q) := fun m hmk ↦ by
        simp only [W, PowerSeries.coeff_mk, Nat.add_sub_cancel_left, Nat.choose_self,
          Nat.cast_one, one_mul]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnot ↦ ?_
        rw [Finset.mem_range] at hq hnot
        exact coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero hY (by omega)
      have hcongr_a :
          ∑ a ∈ Finset.range (k + 1), PowerSeries.coeff a Y * PowerSeries.coeff (k - a) (W 1) =
            ∑ a ∈ Finset.range (k + 1),
              PowerSeries.coeff a Y *
                ∑ q ∈ Finset.range (k + 1), PowerSeries.coeff (k - a) (Y ^ q) :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [hW_inf (k - a) (by omega)]
      rw [hcongr_a]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm_pow : ∀ q ∈ Finset.range (k + 1),
          ∑ a ∈ Finset.range (k + 1), PowerSeries.coeff a Y * PowerSeries.coeff (k - a) (Y ^ q) =
            PowerSeries.coeff k (Y ^ (q + 1)) := fun q _ ↦ by
        rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_congr rfl hterm_pow, Finset.sum_range_succ,
        coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero hY (Nat.lt_succ_self k), add_zero]
    have hW1_k : PowerSeries.coeff k (W 1) =
        ∑ q ∈ Finset.range (k + 1), PowerSeries.coeff k (Y ^ q) := by
      simp [W]
    rw [hW1_k, hY_mul]
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ k' =>
      rw [Finset.sum_range_succ', pow_zero]
      simp
  have hV1W1 : V1 = W 1 := calc
    V1 = V1 * ((1 - Y) * W 1) := by rw [hW1, mul_one]
    _ = ((1 - Y) * V1) * W 1 := by ring
    _ = W 1 := by rw [hV1, one_mul]
  have hW_step : ∀ j : ℕ, 1 ≤ j → W (j + 1) = W j * W 1 := by
    intro j hj
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [W, PowerSeries.coeff_mk]
    have hfull : ∀ m ≤ k,
        ∑ q ∈ Finset.range (m + 1),
            ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff m (Y ^ q) =
          ∑ q ∈ Finset.range (k + 1),
            ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff m (Y ^ q) := by
      intro m hmk
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnot ↦ ?_
      rw [Finset.mem_range] at hq hnot
      rw [coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero hY (by omega), mul_zero]
    have hfull1 : ∀ m ≤ k,
        ∑ p ∈ Finset.range (m + 1), PowerSeries.coeff m (Y ^ p) =
          ∑ p ∈ Finset.range (k + 1), PowerSeries.coeff m (Y ^ p) := by
      intro m hmk
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun p hp hnot ↦ ?_
      rw [Finset.mem_range] at hp hnot
      exact coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero hY (by omega)
    have hstep1 :
        ∑ a ∈ Finset.range (k + 1),
            (∑ q ∈ Finset.range (a + 1),
                ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff a (Y ^ q)) *
              (∑ p ∈ Finset.range (k - a + 1),
                ((Nat.choose (1 + p - 1) p : ℕ) : R) * PowerSeries.coeff (k - a) (Y ^ p)) =
          ∑ a ∈ Finset.range (k + 1),
            (∑ q ∈ Finset.range (k + 1),
                ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff a (Y ^ q)) *
              (∑ p ∈ Finset.range (k + 1), PowerSeries.coeff (k - a) (Y ^ p)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      rw [hfull a (by omega)]
      congr 1
      have hs :
          ∑ p ∈ Finset.range (k - a + 1),
              ((Nat.choose (1 + p - 1) p : ℕ) : R) * PowerSeries.coeff (k - a) (Y ^ p) =
            ∑ p ∈ Finset.range (k - a + 1), PowerSeries.coeff (k - a) (Y ^ p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul]
      rw [hs, hfull1 (k - a) (by omega)]
    rw [hstep1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hpow_qp : ∀ q p : ℕ,
        ∑ a ∈ Finset.range (k + 1),
            ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff a (Y ^ q) *
              PowerSeries.coeff (k - a) (Y ^ p) =
          ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff k (Y ^ (q + p)) := fun q p ↦ by
      rw [pow_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hswap1 :
        ∑ a ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (k + 1),
            ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff a (Y ^ q) *
              PowerSeries.coeff (k - a) (Y ^ p) =
          ∑ q ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (k + 1),
            ((Nat.choose (j + q - 1) q : ℕ) : R) * PowerSeries.coeff k (Y ^ (q + p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ hpow_qp q p
    rw [hswap1, ← Finset.sum_product']
    let Tri : Finset (ℕ × ℕ) :=
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x ↦ x.1 + x.2 ≤ k)
    have hTri_sub :
        ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
            ((Nat.choose (j + x.1 - 1) x.1 : ℕ) : R) * PowerSeries.coeff k (Y ^ (x.1 + x.2)) =
          ∑ x ∈ Tri,
            ((Nat.choose (j + x.1 - 1) x.1 : ℕ) : R) * PowerSeries.coeff k (Y ^ (x.1 + x.2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hgt : k < x.1 + x.2 := Nat.lt_of_not_ge fun hle ↦ hnot ⟨hx, hle⟩
      rw [coeff_lt_pow_eq_zero_of_constantCoeff_eq_zero hY hgt, mul_zero]
    rw [hTri_sub]
    let Tri' : Finset (ℕ × ℕ) :=
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun y ↦ y.2 ≤ y.1)
    have hTri_bij :
        ∑ x ∈ Tri,
            ((Nat.choose (j + x.1 - 1) x.1 : ℕ) : R) * PowerSeries.coeff k (Y ^ (x.1 + x.2)) =
          ∑ y ∈ Tri',
            ((Nat.choose (j + y.2 - 1) y.2 : ℕ) : R) * PowerSeries.coeff k (Y ^ y.1) := by
      refine Finset.sum_bij'
        (fun x _ ↦ (x.1 + x.2, x.1))
        (fun y _ ↦ (y.2, y.1 - y.2))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hsum⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
            by omega⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy_prod, hle⟩
        rcases Finset.mem_product.mp hy_prod with ⟨hy1, hy2⟩
        rw [Finset.mem_range] at hy1 hy2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
            by omega⟩
      · intro x _
        exact Prod.ext rfl (Nat.add_sub_cancel_left x.1 x.2)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨_, hle⟩
        exact Prod.ext (Nat.add_sub_cancel' hle) rfl
      · intro _ _; rfl
    have hTri'_sum :
        ∑ y ∈ Tri',
            ((Nat.choose (j + y.2 - 1) y.2 : ℕ) : R) * PowerSeries.coeff k (Y ^ y.1) =
          ∑ s ∈ Finset.range (k + 1),
            (∑ q ∈ Finset.range (s + 1), ((Nat.choose (j + q - 1) q : ℕ) : R)) *
              PowerSeries.coeff k (Y ^ s) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [← Finset.sum_filter, Finset.sum_mul]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hTri_bij, hTri'_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    have hchoose_nat :
        ∑ q ∈ Finset.range (s + 1), Nat.choose (1 + j' + q - 1) q =
          Nat.choose (1 + j' + 1 + s - 1) s := by
      have h1 : ∀ q ∈ Finset.range (s + 1),
          Nat.choose (1 + j' + q - 1) q = Nat.choose (q + j') j' := fun q _ ↦ by
        rw [show 1 + j' + q - 1 = q + j' by omega, Nat.choose_symm_add]
      have h2 : s + j' + 1 = 1 + j' + 1 + s - 1 := by omega
      rw [Finset.sum_congr rfl h1, Nat.sum_range_add_choose, h2,
        (Nat.choose_symm (by omega : s ≤ 1 + j' + 1 + s - 1)).symm]
      congr 1; omega
    have hchooseR :
        ∑ q ∈ Finset.range (s + 1), ((Nat.choose (1 + j' + q - 1) q : ℕ) : R) =
          ((Nat.choose (1 + j' + 1 + s - 1) s : ℕ) : R) := by
      exact_mod_cast hchoose_nat
    rw [hchooseR]
  have hpow_eq : ∀ j : ℕ, 1 ≤ j → V1 ^ j = W j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simpa [pow_one] using hV1W1
    | succ k hk ihk => rw [pow_succ, ihk, hW_step k hk, hV1W1]
  intro j hj m
  simpa [W] using congrArg (PowerSeries.coeff m) (hpow_eq j hj)

private theorem sum_invDerivCoeff_mul_incompleteBellPoly_unit
    {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (hn : 1 ≤ n) (u : ℕ → R) (hu1 : u 1 = 1) :
    ∑ j ∈ Finset.Icc 1 n, invDerivCoeff j u * Combinatorics.incompleteBellPoly n j u =
      if n = 1 then 1 else 0 := by
  let U : R⟦X⟧ := PowerSeries.mk fun k ↦
    algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * u (k + 1)
  have hU_const : PowerSeries.constantCoeff U = ((1 : Rˣ) : R) := by
    simp [U, hu1]
  let V : R⟦X⟧ := PowerSeries.invOfUnit U 1
  have hUV : U * V = 1 := PowerSeries.mul_invOfUnit U 1 hU_const
  let F : R⟦X⟧ := PowerSeries.X * U
  have hF_eq : F = PowerSeries.expGenSeries u := by
    ext m
    cases m with
    | zero => simp [F]
    | succ k => simp [F, U]
  let Y : R⟦X⟧ := 1 - U
  have hY_const : PowerSeries.constantCoeff Y = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Y, U, hu1]
  have h1Y : 1 - Y = U := sub_sub_cancel 1 U
  have hXY_eq : PowerSeries.X * (-Y) = PowerSeries.expGenSeries (bellShift u) := by
    ext m
    cases m with
    | zero => simp [Y]
    | succ k =>
      cases k with
      | zero => simp [Y, U, hu1]
      | succ k' =>
        rw [mul_neg, map_neg, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one,
          ite_eq_right (Nat.succ_ne_zero k'), zero_sub, neg_neg, PowerSeries.coeff_mk,
          PowerSeries.coeff_expGenSeries_succ, bellShift_of_two_le u (by omega)]
  have hj_coeff : ∀ j ∈ Finset.Icc 1 n,
      invDerivCoeff j u = ((j.factorial : ℕ) : R) *
        ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
    have hV_k := inv_one_sub_series_coeff Y V hY_const (by rw [h1Y]; exact hUV) (k + 1)
      (Nat.succ_pos k) k
    have hj0 : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfront : (((k + 1).factorial : ℕ) : R) * (((k + 1 : ℕ) : R)⁻¹) =
        ((k.factorial : ℕ) : R) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ hj0, one_mul]
    rw [Nat.add_sub_cancel, ← mul_assoc, hfront, invDerivCoeff_def, hu1, inv_one]
    simp only [one_pow, one_mul, mul_one]
    rw [hV_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    rw [invDerivBlockPoly_eq_incompleteBellPoly]
    have hYq : PowerSeries.coeff k (Y ^ q) =
        (-1 : R) ^ q * algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly (k + q) q (bellShift u) := by
      have hXYq : (PowerSeries.X * (-Y)) ^ q = (-1 : R) ^ q • (PowerSeries.X ^ q * Y ^ q) := by
        rw [PowerSeries.smul_eq_C_mul]
        calc
          (PowerSeries.X * (-Y)) ^ q
            = (-1 : R⟦X⟧) ^ q * (PowerSeries.X ^ q * Y ^ q) := by
                rw [mul_neg, ← neg_one_mul]; ring_nf
          _ = PowerSeries.C ((-1 : R) ^ q) * (PowerSeries.X ^ q * Y ^ q) := by simp
      have hc1 := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow (k + q) q (bellShift u)
      rw [PowerSeries.coeff_smul, smul_eq_mul, ← hXY_eq, hXYq, PowerSeries.coeff_smul, smul_eq_mul,
        PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left q k), Nat.add_sub_cancel] at hc1
      have hq0 : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hmulq : ((q.factorial : ℕ) : R) *
          (algebraMap ℚ R ((q.factorial : ℚ)⁻¹) * ((-1 : R) ^ q * PowerSeries.coeff k (Y ^ q))) =
          ((q.factorial : ℕ) : R) *
            (algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹) *
              Combinatorics.incompleteBellPoly (k + q) q (bellShift u)) :=
        congrArg (fun a : R ↦ ((q.factorial : ℕ) : R) * a) hc1
      have hq_cancel : ((q.factorial : ℕ) : R) * algebraMap ℚ R ((q.factorial : ℚ)⁻¹) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hq0, map_one]
      have hneg : (-1 : R) ^ q * ((-1 : R) ^ q * PowerSeries.coeff k (Y ^ q)) =
          PowerSeries.coeff k (Y ^ q) := by
        rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [← mul_assoc, hq_cancel, one_mul] at hmulq
      calc
        PowerSeries.coeff k (Y ^ q)
          = (-1 : R) ^ q * ((-1 : R) ^ q * PowerSeries.coeff k (Y ^ q)) := hneg.symm
        _ = (-1 : R) ^ q * (((q.factorial : ℕ) : R) *
              (algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹) *
                Combinatorics.incompleteBellPoly (k + q) q (bellShift u))) := by rw [hmulq]
        _ = (-1 : R) ^ q * algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ)) *
              Combinatorics.incompleteBellPoly (k + q) q (bellShift u) := by
            rw [map_mul, map_natCast]; ring
    rw [hYq]
    have hch_q : ((k.factorial : ℕ) : R) * ((Nat.choose (k + 1 + q - 1) q : ℕ) : R) *
        algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ)) = 1 := by
      have hch_eq : Nat.choose (k + 1 + q - 1) q = Nat.choose (k + q) q := by congr 1; omega
      have hspec_nat : Nat.choose (k + q) q * q.factorial * k.factorial = (k + q).factorial := by
        have hadd : q + k = k + q := add_comm q k
        simpa [hadd, mul_assoc] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q k))
      have hspec_q :
          (k.factorial : ℚ) * (Nat.choose (k + 1 + q - 1) q : ℚ) *
            (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ)) = 1 := by
        have h1 : (Nat.choose (k + 1 + q - 1) q : ℚ) * (q.factorial : ℚ) * (k.factorial : ℚ) =
            ((k + q).factorial : ℚ) := by
          exact_mod_cast (hch_eq ▸ hspec_nat)
        have hkq0 : ((k + q).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + q))
        calc
          (k.factorial : ℚ) * (Nat.choose (k + 1 + q - 1) q : ℚ) *
              (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ))
            = ((Nat.choose (k + 1 + q - 1) q : ℚ) * (q.factorial : ℚ) * (k.factorial : ℚ)) *
                ((k + q).factorial : ℚ)⁻¹ := by ring
          _ = ((k + q).factorial : ℚ) * ((k + q).factorial : ℚ)⁻¹ := by rw [h1]
          _ = 1 := mul_inv_cancel₀ hkq0
      calc
        ((k.factorial : ℕ) : R) * ((Nat.choose (k + 1 + q - 1) q : ℕ) : R) *
            algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ))
          = algebraMap ℚ R ((k.factorial : ℚ) * (Nat.choose (k + 1 + q - 1) q : ℚ) *
              (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ))) := by
            simp only [map_mul, map_natCast]
        _ = 1 := by rw [hspec_q, map_one]
    symm
    calc
      ((k.factorial : ℕ) : R) * (((Nat.choose (k + 1 + q - 1) q : ℕ) : R) *
          ((-1 : R) ^ q * algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ)) *
            Combinatorics.incompleteBellPoly (k + q) q (bellShift u)))
        = (-1 : R) ^ q *
            (((k.factorial : ℕ) : R) * ((Nat.choose (k + 1 + q - 1) q : ℕ) : R) *
              algebraMap ℚ R (((k + q).factorial : ℚ)⁻¹ * (q.factorial : ℚ))) *
            Combinatorics.incompleteBellPoly (k + q) q (bellShift u) := by ring
      _ = (-1 : R) ^ q * Combinatorics.incompleteBellPoly (k + q) q (bellShift u) := by
          rw [hch_q, mul_one]
  have hbell_coeff : ∀ j ∈ Finset.Icc 1 n,
      Combinatorics.incompleteBellPoly n j u =
        ((n.factorial : ℕ) : R) * (((j.factorial : ℕ) : R)⁻¹) *
          PowerSeries.coeff (n - j) (U ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hc := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n j u
    rw [PowerSeries.coeff_smul, smul_eq_mul, ← hF_eq,
      show F ^ j = PowerSeries.X ^ j * U ^ j by simp [F, mul_pow],
      PowerSeries.coeff_X_pow_mul', ite_eq_left hj.2] at hc
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn_cancel : ((n.factorial : ℕ) : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hn0, map_one]
    have hmul' : (((n.factorial : ℕ) : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
        Combinatorics.incompleteBellPoly n j u =
        ((n.factorial : ℕ) : R) *
          (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * PowerSeries.coeff (n - j) (U ^ j)) := by
      rw [mul_assoc, hc]
    rw [hn_cancel, one_mul, map_inv₀ (algebraMap ℚ R), map_natCast (algebraMap ℚ R)] at hmul'
    rw [hmul']
    ring
  have hprod :
      ∑ j ∈ Finset.Icc 1 n, invDerivCoeff j u * Combinatorics.incompleteBellPoly n j u =
        ((n.factorial : ℕ) : R) *
          ∑ j ∈ Finset.Icc 1 n,
            (((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j) *
              PowerSeries.coeff (n - j) (U ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hj_coeff j hj, hbell_coeff j hj]
    have hjf0 : ((j.factorial : ℕ) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    calc
      ((j.factorial : ℕ) : R) * ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j)) *
          (((n.factorial : ℕ) : R) * (((j.factorial : ℕ) : R)⁻¹) *
            PowerSeries.coeff (n - j) (U ^ j))
        = ((n.factorial : ℕ) : R) *
            ((((j.factorial : ℕ) : R) * (((j.factorial : ℕ) : R)⁻¹)) *
              ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j) *
                PowerSeries.coeff (n - j) (U ^ j))) := by ring
      _ = ((n.factorial : ℕ) : R) *
            ((((j : ℕ) : R)⁻¹) * PowerSeries.coeff (j - 1) (V ^ j) *
              PowerSeries.coeff (n - j) (U ^ j)) := by
          rw [mul_inv_cancel₀ hjf0, one_mul]
  have hu0 : PowerSeries.coeff 0 U = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hU_const
  rw [hprod, lagrange_inversion_sum U V hUV hu0 n hn]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · simp [hn1]

/-- Fundamental inversion orthogonality identity between `invDerivCoeff` ($r_j[s]$) and
`Combinatorics.incompleteBellPoly` ($B_{n, j}(s)$): for all $n \ge 1$ and any sequence $s$ with
$s_1 \ne 0$,
$$\sum_{j = 1}^{n} r_j[s] \, B_{n, j}(s) = \begin{cases} 1 & n = 1, \\ 0 & n \ge 2. \end{cases}$$ -/
theorem sum_invDerivCoeff_mul_incompleteBellPoly
    {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (hn : 1 ≤ n) (s : ℕ → R) (hs1 : s 1 ≠ 0) :
    ∑ j ∈ Finset.Icc 1 n, invDerivCoeff j s * Combinatorics.incompleteBellPoly n j s =
      if n = 1 then 1 else 0 := by
  let u : ℕ → R := fun m ↦ (s 1)⁻¹ ^ m * s m
  have hu1 : u 1 = 1 := by simp [u, inv_mul_cancel₀ hs1]
  have hbell_u : ∀ j : ℕ,
      Combinatorics.incompleteBellPoly n j u =
        (s 1)⁻¹ ^ n * Combinatorics.incompleteBellPoly n j s := fun j ↦
    Combinatorics.incompleteBellPoly_pow_mul n j ((s 1)⁻¹) s
  have hshift_u : bellShift u = fun m ↦ (s 1)⁻¹ ^ m * bellShift s m := by
    ext m
    rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      simp
    · simp
    · rw [bellShift_of_two_le u hm2, bellShift_of_two_le s hm2]
  have hr_u : ∀ j : ℕ, invDerivCoeff j u = s 1 * invDerivCoeff j s := by
    intro j
    cases j with
    | zero => simp
    | succ k =>
      simp only [invDerivCoeff_def, hu1, inv_one, one_pow, one_mul, mul_one,
        invDerivBlockPoly_eq_incompleteBellPoly, hshift_u]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Combinatorics.incompleteBellPoly_pow_mul]
      have hpow : (s 1)⁻¹ ^ (k + m) = (s 1)⁻¹ ^ k * (s 1)⁻¹ ^ m := by
        rw [← pow_add]
      have hcancel : s 1 * ((s 1)⁻¹ ^ k * (s 1)⁻¹) = (s 1)⁻¹ ^ k := by
        calc
          s 1 * ((s 1)⁻¹ ^ k * (s 1)⁻¹) = (s 1 * (s 1)⁻¹) * (s 1)⁻¹ ^ k := by ring
          _ = (s 1)⁻¹ ^ k := by rw [mul_inv_cancel₀ hs1, one_mul]
      calc
        (-1 : R) ^ m * ((s 1)⁻¹ ^ (k + m) *
            Combinatorics.incompleteBellPoly (k + m) m (bellShift s))
          = (-1 : R) ^ m * (((s 1 * ((s 1)⁻¹ ^ k * (s 1)⁻¹)) * (s 1)⁻¹ ^ m) *
              Combinatorics.incompleteBellPoly (k + m) m (bellShift s)) := by rw [hpow, hcancel]
        _ = s 1 * ((s 1)⁻¹ ^ (k + 1) *
              ((-1 : R) ^ m * (s 1)⁻¹ ^ m *
                Combinatorics.incompleteBellPoly (k + m) m (bellShift s))) := by
            rw [pow_succ]; ring
  have hunit := sum_invDerivCoeff_mul_incompleteBellPoly_unit n hn u hu1
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hscale :
      ∑ j ∈ Finset.Icc 1 (n' + 1),
          invDerivCoeff j u * Combinatorics.incompleteBellPoly (n' + 1) j u =
        (s 1)⁻¹ ^ n' *
          ∑ j ∈ Finset.Icc 1 (n' + 1),
            invDerivCoeff j s * Combinatorics.incompleteBellPoly (n' + 1) j s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hr_u j, hbell_u j, pow_succ]
    calc
      s 1 * invDerivCoeff j s * ((s 1)⁻¹ ^ n' * (s 1)⁻¹ *
          Combinatorics.incompleteBellPoly (n' + 1) j s)
        = (s 1 * (s 1)⁻¹) * ((s 1)⁻¹ ^ n' *
            (invDerivCoeff j s * Combinatorics.incompleteBellPoly (n' + 1) j s)) := by ring
      _ = (s 1)⁻¹ ^ n' * (invDerivCoeff j s * Combinatorics.incompleteBellPoly (n' + 1) j s) := by
          rw [mul_inv_cancel₀ hs1, one_mul]
  rw [hscale] at hunit
  have hp_ne : (s 1)⁻¹ ^ n' ≠ 0 := pow_ne_zero _ (inv_ne_zero hs1)
  apply mul_left_cancel₀ hp_ne
  rw [hunit]
  by_cases hn1 : n' = 0
  · subst hn1; simp
  · simp [hn1]

/-- Lower-triangular recurrence for `invDerivCoeff`: $r_1[s] = s_1^{-1}$, and for all $k \ge 1$
and $s_1 \ne 0$,
$$r_{k+1}[s] = -\frac{1}{s_1^{k+1}} \sum_{j=1}^k r_j[s] \, B_{k+1, j}(s).$$ -/
theorem invDerivCoeff_recurrence {R : Type*} [Field R] [CharZero R]
    (s : ℕ → R) (hs1 : s 1 ≠ 0) :
    invDerivCoeff 1 s = (s 1)⁻¹ ∧
      ∀ k : ℕ, 1 ≤ k →
        invDerivCoeff (k + 1) s =
          -(s 1)⁻¹ ^ (k + 1) *
            ∑ j ∈ Finset.Icc 1 k,
              invDerivCoeff j s * Combinatorics.incompleteBellPoly (k + 1) j s := by
  refine ⟨?_, ?_⟩
  · have h1 := sum_invDerivCoeff_mul_incompleteBellPoly 1 le_rfl s hs1
    simp only [Finset.Icc_self, Finset.sum_singleton, Combinatorics.incompleteBellPoly_self,
      pow_one, ↓reduceIte] at h1
    exact mul_eq_one_iff_eq_inv₀ hs1 |>.mp h1
  · intro k hk
    have hsum := sum_invDerivCoeff_mul_incompleteBellPoly (k + 1) (by omega) s hs1
    rw [Finset.sum_Icc_succ_top (by omega), Combinatorics.incompleteBellPoly_self,
      ite_eq_right (by omega)] at hsum
    have hmul : (s 1) ^ (k + 1) * invDerivCoeff (k + 1) s =
        -∑ j ∈ Finset.Icc 1 k,
          invDerivCoeff j s * Combinatorics.incompleteBellPoly (k + 1) j s := by
      linear_combination hsum
    calc
      invDerivCoeff (k + 1) s
        = (s 1)⁻¹ ^ (k + 1) * ((s 1) ^ (k + 1) * invDerivCoeff (k + 1) s) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs1, one_pow, one_mul]
      _ = -(s 1)⁻¹ ^ (k + 1) *
            ∑ j ∈ Finset.Icc 1 k,
              invDerivCoeff j s * Combinatorics.incompleteBellPoly (k + 1) j s := by
          rw [hmul]; ring

end BellOrthogonality


end Papers.arxiv_2112_08496

end
