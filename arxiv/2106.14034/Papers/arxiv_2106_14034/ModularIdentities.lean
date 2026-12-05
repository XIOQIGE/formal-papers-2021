module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "An alternate circular
   summation formula of theta functions and its applications", arXiv:2106.14034,
   https://arxiv.org/abs/2106.14034. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14034.CircularSummation

/-!
# Special Cases of Alternate Circular Summation and Ramanujan Modular Identities

This module formalizes the special-case summation formulas and modular theta identities from
Sections 1 and 3 of Jun-Ming Zhu, *An alternate circular summation formula of theta functions and
its applications* (`arXiv:2106.14034v1`, lines 293--314 and 477--672), in Lean with standard
axioms: the $2n$-th power alternate circular summation for $\theta_3$ and its half-period shifted
circular summation for $\theta_1$, the parity-dependent evaluation of the two-variable coefficient
$H_{m,2}(y, -y \mid \tau)$ and the resulting two-factor alternate circular summation for $\theta_3$,
the two-term and four-term product identities for $\theta_3$ and $\theta_4$, and the six modular
identities for Ramanujan's $\varphi(q)$ and $\psi(q)$ both on the upper half-plane
$q = e^{2\pi i\tau}$ and across the open unit disk $\lVert q \rVert < 1$.

## Main declarations

- `Papers.«arxiv-2106.14034».theta3_pow_two_mul_alt_circular_sum`,
  `Papers.«arxiv-2106.14034».theta1_pow_two_mul_circular_sum`: $2n$-th power circular summation
  identities for $\theta_3$ and $\theta_1$.
- `Papers.«arxiv-2106.14034».altCircularCoeff_pair_odd`,
  `Papers.«arxiv-2106.14034».altCircularCoeff_pair_even`,
  `Papers.«arxiv-2106.14034».altCircularCoeff_pair`: closed-form evaluation of
  $H_{m,2}(y, -y \mid \tau)$ as $2m\,\theta_2(2y \mid 2\tau)$ for odd $m$ and
  $2m\,\theta_3(2y \mid 2\tau)$ for even $m$.
- `Papers.«arxiv-2106.14034».theta3_pair_alt_circular_sum_odd`,
  `Papers.«arxiv-2106.14034».theta3_pair_alt_circular_sum_even`,
  `Papers.«arxiv-2106.14034».theta3_pair_alt_circular_sum`: two-factor alternate circular summation
  formulas for $\theta_3(z + y + k\pi/(2m) \mid \tau)\,\theta_3(z - y + k\pi/(2m) \mid \tau)$.
- `Papers.«arxiv-2106.14034».theta3_mul_sub_theta4_mul`,
  `Papers.«arxiv-2106.14034».theta3_theta4_order_four`: two-term and four-term product identities
  for $\theta_3$ and $\theta_4$.
- `Papers.«arxiv-2106.14034».ramanujanPhi_mul_ramanujanPsi_sq`--
  `Papers.«arxiv-2106.14034».ramanujanPsi_sq_add_ramanujanPhi_neg_mul` (and `_nome` variants): six
  modular identities relating Ramanujan's $\varphi(\pm q)$, $\varphi(q^4)$, $\psi(q)$, $\psi(q^2)$,
  $\psi(q^4)$, and $\psi(q^8)$.
- `Papers.«arxiv-2106.14034».not_ramanujanPhi_sq_sub_neg_sq_literal`: concrete upper-half-plane
  witness at $\tau = i$ showing that $\varphi^2(q) - \varphi^2(-q) \neq 8q\psi^2(q^2)$.

## Source correspondence

- `main.tex`, Section 1 & Section 3: lines 293--299 and 484--486
  (`\label{gc}`, `\eqref{ar14}`, `theta3_pow_two_mul_alt_circular_sum`), lines 487--492
  (`\eqref{ar2}`, `theta1_pow_two_mul_circular_sum`), lines 301--310 and 497--512 (`\label{2m1}`,
  `\eqref{2m}`, `altCircularCoeff_pair`, `theta3_pair_alt_circular_sum`), lines 515--520
  (`theta3_mul_sub_theta4_mul`), lines 532--542 (`\label{4z}`, `\eqref{ord4}`,
  `theta3_theta4_order_four`), and lines 547--669 (`\label{mod}`, parts (a)--(f)).

## Formalization Notes

In part (d) of Corollary 3.3 (`main.tex`, line 558,
`arXiv:2106.14034v1`), the right-hand side is printed as $8q\psi^2(q^2)$ rather than
$8q\psi^2(q^4)$ (compare Entry 25(iv) of Chapter 16 in Berndt's *Ramanujan's Notebooks, Part III*,
cited on line 545). Multiplying parts (b) and (c) and applying part (a) at $q^4$ yields
$\varphi^2(q) - \varphi^2(-q) = 8q\psi^2(q^4)$, formalized in
`Papers.«arxiv-2106.14034».ramanujanPhi_sq_sub_neg_sq` and
`Papers.«arxiv-2106.14034».ramanujanPhi_sq_sub_neg_sq_nome`; the specialization $\tau = i$
($q = e^{-2\pi}$) witnessing that the printed expression $8q\psi^2(q^2)$ differs from the left-hand
side is formalized in `Papers.«arxiv-2106.14034».not_ramanujanPhi_sq_sub_neg_sq_literal`.
-/

@[expose] public section

namespace Papers.arxiv_2106_14034

/-! ### 1. Even-Power Circular Summation Formulas for $\theta_3$ and $\theta_1$ -/

/-- Alternate circular summation of $2n$-th powers of $\theta_3$: for $n > 0$ and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2n-1} (-1)^k \theta_3(z + k\pi/(2n) \mid \tau)^{2n}
= H_{1,2n}(\tau)\,\theta_2(2nz \mid 2n\tau)$. -/
theorem theta3_pow_two_mul_alt_circular_sum {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    (∑ k ∈ Finset.range (2 * n),
        (-1 : ℂ) ^ k * theta3 (z + k * Real.pi / (2 * n)) τ ^ (2 * n)) =
      altCircularCoeffZero 1 (2 * n) τ * theta2 (2 * n * z) (2 * n * τ) := by
  have h := theta3_alt_circular_sum_two_mul_right zero_lt_one hn (y := (0 : Fin (2 * n) → ℂ))
    (by simp) hτ z
  simp only [Nat.cast_one, mul_one, one_pow, Pi.zero_apply, add_zero, Finset.prod_const,
    Finset.card_fin, altCircularCoeff_zero_shift] at h
  exact h

/-- Circular summation of $2n$-th powers of $\theta_1$: for $n > 0$ and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2n-1} \theta_1(z + k\pi/(2n) \mid \tau)^{2n}
= H_{1,2n}(\tau)\,\theta_3(2nz \mid 2n\tau)$. -/
theorem theta1_pow_two_mul_circular_sum {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    (∑ k ∈ Finset.range (2 * n), theta1 (z + k * Real.pi / (2 * n)) τ ^ (2 * n)) =
      altCircularCoeffZero 1 (2 * n) τ * theta3 (2 * n * z) (2 * n * τ) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let z' : ℂ := z + (Real.pi + Real.pi * τ) / 2
  let C : ℂ := (-1 : ℂ) ^ n * nomePow τ (-(n : ℂ) / 4) * Complex.exp (-2 * (n : ℂ) * Complex.I * z)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
    (nomePow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hbase := theta3_pow_two_mul_alt_circular_sum hn hτ z'
  have hterm : ∀ k : ℕ,
      (-1 : ℂ) ^ k * theta3 (z' + k * Real.pi / (2 * n)) τ ^ (2 * n) =
        C * theta1 (z + k * Real.pi / (2 * n)) τ ^ (2 * n) := fun k ↦ by
    let wk : ℂ := z + k * Real.pi / (2 * n)
    have harg : z' + (k : ℂ) * Real.pi / (2 * (n : ℂ)) =
        (wk + Real.pi * τ / 2) + Real.pi / 2 := by simp only [z', wk]; ring
    rw [harg, theta3_add_pi_div_two, theta4_add_pi_mul_tau_div_two, mul_pow, mul_pow, mul_pow]
    have hI2n : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
      rw [pow_mul, Complex.I_sq]
    have hnome : nomePow τ (-1 / 8) ^ (2 * n) = nomePow τ (-(n : ℂ) / 4) := by
      rw [nomePow_def, nomePow_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hexp : (-1 : ℂ) ^ k * Complex.exp (-Complex.I * wk) ^ (2 * n) =
        Complex.exp (-2 * (n : ℂ) * Complex.I * z) := by
      have h1 : Complex.exp (-Complex.I * wk) ^ (2 * n) =
          Complex.exp (-2 * (n : ℂ) * Complex.I * z) * (-1 : ℂ) ^ k := by
        have hm1 : (-1 : ℂ) ^ k = Complex.exp (-(k : ℂ) * (Real.pi * Complex.I)) := by
          have hpiI : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
            rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
          rw [← hpiI, ← Complex.exp_nat_mul]; congr 1; ring
        rw [← Complex.exp_nat_mul, hm1, ← Complex.exp_add]
        congr 1
        simp only [wk]
        push_cast
        field_simp [hnc]
        ring
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, sq, neg_mul_neg, one_mul, one_pow]
      rw [h1]; linear_combination Complex.exp (-2 * (n : ℂ) * Complex.I * z) * hsq
    rw [hI2n, hnome]
    simp only [C, wk]
    linear_combination ((-1 : ℂ) ^ n * nomePow τ (-(n : ℂ) / 4) * theta1 wk τ ^ (2 * n)) * hexp
  have hrhs : theta2 (2 * (n : ℂ) * z') (2 * (n : ℂ) * τ) =
      C * theta3 (2 * (n : ℂ) * z) (2 * (n : ℂ) * τ) := by
    have harg : 2 * (n : ℂ) * z' =
        (2 * (n : ℂ) * z + Real.pi * (2 * (n : ℂ) * τ) / 2) + ((n : ℤ) : ℂ) * Real.pi := by
      simp only [z', Int.cast_natCast]; ring
    have hpow : (-1 : ℂ) ^ (n : ℤ) = (-1 : ℂ) ^ n := zpow_natCast (-1 : ℂ) n
    have hnome : nomePow (2 * (n : ℂ) * τ) (-1 / 8) = nomePow τ (-(n : ℂ) / 4) := by
      rw [nomePow_mul_left]; congr 1; ring
    rw [harg, theta2_add_int_mul_pi, hpow, theta2_add_pi_mul_tau_div_two, hnome,
      show -Complex.I * (2 * (n : ℂ) * z) = -2 * (n : ℂ) * Complex.I * z by ring]
    simp only [C]; ring
  simp_rw [hterm] at hbase
  rw [← Finset.mul_sum, hrhs,
    show altCircularCoeffZero 1 (2 * n) τ * (C * theta3 (2 * (n : ℂ) * z) (2 * (n : ℂ) * τ)) =
      C * (altCircularCoeffZero 1 (2 * n) τ * theta3 (2 * (n : ℂ) * z) (2 * (n : ℂ) * τ)) by
      ring] at hbase
  exact mul_left_cancel₀ hC hbase

/-! ### 2. Two-Variable Coefficient $H_{m,2}(y, -y \mid \tau)$ and Pair Circular Summation -/

/-- Shifted lattice parameterization $l \mapsto (r + 1 + l, r - l)$ of
$\{s : \mathrm{Fin}\,2 \to \mathbb{Z} \mid s_0 + s_1 = 2r + 1\}$. -/
private def oddPairSumEquiv (r : ℕ) :
    ℤ ≃ {s : Fin 2 → ℤ // ∑ j, s j = (((2 * r + 1) * 2 : ℕ) : ℤ) / 2} where
  toFun l := ⟨![(r : ℤ) + 1 + l, (r : ℤ) - l], by simp [Fin.sum_univ_two]; omega⟩
  invFun s := s.1 0 - (r : ℤ) - 1
  left_inv l := by simp; omega
  right_inv s := by
    have hs : s.1 0 + s.1 1 = 2 * (r : ℤ) + 1 := by
      have h := s.2
      simp only [Fin.sum_univ_two] at h
      omega
    ext j
    fin_cases j
    · simp
    · simp; omega

/-- Shifted lattice parameterization $l \mapsto (r + l, r - l)$ of
$\{s : \mathrm{Fin}\,2 \to \mathbb{Z} \mid s_0 + s_1 = 2r\}$. -/
private def evenPairSumEquiv (r : ℕ) :
    ℤ ≃ {s : Fin 2 → ℤ // ∑ j, s j = ((2 * r * 2 : ℕ) : ℤ) / 2} where
  toFun l := ⟨![(r : ℤ) + l, (r : ℤ) - l], by simp [Fin.sum_univ_two]; omega⟩
  invFun s := s.1 0 - (r : ℤ)
  left_inv l := by simp
  right_inv s := by
    have hs : s.1 0 + s.1 1 = 2 * (r : ℤ) := by
      have h := s.2
      simp only [Fin.sum_univ_two] at h
      omega
    ext j
    fin_cases j
    · simp
    · simp; omega

/-- For odd $m$ and $\mathrm{Im}\,\tau > 0$,
$H_{m,2}(y, -y \mid \tau) = 2m\,\theta_2(2y \mid 2\tau)$. -/
theorem altCircularCoeff_pair_odd {m : ℕ} (hm : Odd m) (y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    altCircularCoeff m 2 ![y, -y] τ = 2 * (m : ℂ) * theta2 (2 * y) (2 * τ) := by
  obtain ⟨r, rfl⟩ := hm
  have hτ2 : 0 < (2 * τ).im := by simp [hτ]
  have hhas : HasSum
      (fun l : ℤ ↦ nomePow (2 * τ) (1 / 8) *
        (nomePow (2 * τ) ((l : ℂ) * (l + 1) / 2) *
          Complex.exp ((2 * (l : ℂ) + 1) * Complex.I * (2 * y))))
      (theta2 (2 * y) (2 * τ)) := by
    rw [theta2_def]
    exact (summable_theta2_series hτ2 (2 * y)).hasSum.mul_left (nomePow (2 * τ) (1 / 8))
  have hterm : ∀ l : ℤ,
      nomePow τ (-(((2 * r + 1 : ℕ) : ℂ) ^ 2 * 2 / 8)) *
          (nomePow τ ((∑ j : Fin 2, (((oddPairSumEquiv r l).1 j : ℤ) : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I *
              ∑ j : Fin 2, (((oddPairSumEquiv r l).1 j : ℤ) : ℂ) * ![y, -y] j)) =
        nomePow (2 * τ) (1 / 8) *
          (nomePow (2 * τ) ((l : ℂ) * (l + 1) / 2) *
            Complex.exp ((2 * (l : ℂ) + 1) * Complex.I * (2 * y))) := fun l ↦ by
    simp only [oddPairSumEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    rw [← mul_assoc, ← nomePow_add,
      show -((2 * (r : ℂ) + 1) ^ 2 * 2 / 8) +
          (((r : ℂ) + 1 + l) ^ 2 + ((r : ℂ) - l) ^ 2) / 2 =
        2 * (1 / 8 + (l : ℂ) * ((l : ℂ) + 1) / 2) by ring,
      ← nomePow_mul_left 2 τ, nomePow_add,
      show 2 * Complex.I * (((r : ℂ) + 1 + l) * y + ((r : ℂ) - l) * -y) =
        (2 * (l : ℂ) + 1) * Complex.I * (2 * y) by ring]
    ring
  have hsub : HasSum
      (fun s : {s : Fin 2 → ℤ // ∑ j, s j = (((2 * r + 1) * 2 : ℕ) : ℤ) / 2} ↦
        nomePow τ (-(((2 * r + 1 : ℕ) : ℂ) ^ 2 * 2 / 8)) *
          (nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * ![y, -y] j)))
      (theta2 (2 * y) (2 * τ)) :=
    (oddPairSumEquiv r).hasSum_iff.mp (hhas.congr_fun fun l ↦ hterm l)
  rw [altCircularCoeff_def, mul_assoc, ← tsum_mul_left]
  simp only [Nat.cast_ofNat]
  rw [hsub.tsum_eq]
  push_cast; ring

/-- For even $m$ and $\mathrm{Im}\,\tau > 0$,
$H_{m,2}(y, -y \mid \tau) = 2m\,\theta_3(2y \mid 2\tau)$. -/
theorem altCircularCoeff_pair_even {m : ℕ} (hm : Even m) (y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    altCircularCoeff m 2 ![y, -y] τ = 2 * (m : ℂ) * theta3 (2 * y) (2 * τ) := by
  obtain ⟨r, hr⟩ := hm
  rw [← two_mul] at hr
  subst hr
  have hτ2 : 0 < (2 * τ).im := by simp [hτ]
  have hhas : HasSum
      (fun l : ℤ ↦ nomePow (2 * τ) ((l : ℂ) ^ 2 / 2) *
        Complex.exp (2 * (l : ℂ) * Complex.I * (2 * y)))
      (theta3 (2 * y) (2 * τ)) := by
    rw [theta3_def]
    exact (summable_theta3_series hτ2 (2 * y)).hasSum
  have hterm : ∀ l : ℤ,
      nomePow τ (-(((2 * r : ℕ) : ℂ) ^ 2 * 2 / 8)) *
          (nomePow τ ((∑ j : Fin 2, (((evenPairSumEquiv r l).1 j : ℤ) : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I *
              ∑ j : Fin 2, (((evenPairSumEquiv r l).1 j : ℤ) : ℂ) * ![y, -y] j)) =
        nomePow (2 * τ) ((l : ℂ) ^ 2 / 2) *
          Complex.exp (2 * (l : ℂ) * Complex.I * (2 * y)) := fun l ↦ by
    simp only [evenPairSumEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    rw [← mul_assoc, ← nomePow_add,
      show -((2 * (r : ℂ)) ^ 2 * 2 / 8) +
          (((r : ℂ) + l) ^ 2 + ((r : ℂ) - l) ^ 2) / 2 =
        2 * ((l : ℂ) ^ 2 / 2) by ring,
      ← nomePow_mul_left 2 τ,
      show 2 * Complex.I * (((r : ℂ) + l) * y + ((r : ℂ) - l) * -y) =
        2 * (l : ℂ) * Complex.I * (2 * y) by ring]
  have hsub : HasSum
      (fun s : {s : Fin 2 → ℤ // ∑ j, s j = ((2 * r * 2 : ℕ) : ℤ) / 2} ↦
        nomePow τ (-(((2 * r : ℕ) : ℂ) ^ 2 * 2 / 8)) *
          (nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * ![y, -y] j)))
      (theta3 (2 * y) (2 * τ)) :=
    (evenPairSumEquiv r).hasSum_iff.mp (hhas.congr_fun fun l ↦ hterm l)
  rw [altCircularCoeff_def, mul_assoc, ← tsum_mul_left]
  simp only [Nat.cast_ofNat]
  rw [hsub.tsum_eq]
  push_cast; ring

/-- Unified parity evaluation of $H_{m,2}(y, -y \mid \tau)$ for $\mathrm{Im}\,\tau > 0$:
$2m\,\theta_2(2y \mid 2\tau)$ when $m$ is odd and $2m\,\theta_3(2y \mid 2\tau)$ when $m$ is even. -/
theorem altCircularCoeff_pair (m : ℕ) (y : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    altCircularCoeff m 2 ![y, -y] τ =
      if Odd m then 2 * (m : ℂ) * theta2 (2 * y) (2 * τ)
      else 2 * (m : ℂ) * theta3 (2 * y) (2 * τ) := by
  split_ifs with hm
  · exact altCircularCoeff_pair_odd hm y hτ
  · exact altCircularCoeff_pair_even (Nat.not_odd_iff_even.mp hm) y hτ

/-- Two-factor alternate circular summation for $\theta_3$ at odd $m$: for odd $m$ and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2m-1} (-1)^k \theta_3(z + y + k\pi/(2m) \mid \tau)\,
\theta_3(z - y + k\pi/(2m) \mid \tau) =
2m\,\theta_2(2y \mid 2\tau)\,\theta_2(2mz \mid 2m^2\tau)$. -/
theorem theta3_pair_alt_circular_sum_odd {m : ℕ} (hm : Odd m) {τ : ℂ} (hτ : 0 < τ.im)
    (z y : ℂ) :
    (∑ k ∈ Finset.range (2 * m),
        (-1 : ℂ) ^ k *
          (theta3 (z + y + k * Real.pi / (2 * m)) τ *
            theta3 (z - y + k * Real.pi / (2 * m)) τ)) =
      2 * (m : ℂ) * theta2 (2 * y) (2 * τ) * theta2 (2 * m * z) (2 * (m : ℂ) ^ 2 * τ) := by
  have h := theta3_alt_circular_sum hm.pos two_pos ⟨m, by ring⟩ (y := ![y, -y])
    (by simp [Fin.sum_univ_two]) hτ z
  rw [mul_comm m 2, altCircularCoeff_pair_odd hm y hτ] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h
  convert h using 2
  · congr 1
    congr 1 <;> (congr 1; ring)
  · congr 1 <;> (congr 1; ring)

/-- Two-factor alternate circular summation for $\theta_3$ at positive even $m$: for $m > 0$ even
and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2m-1} (-1)^k \theta_3(z + y + k\pi/(2m) \mid \tau)\,
\theta_3(z - y + k\pi/(2m) \mid \tau) =
2m\,\theta_3(2y \mid 2\tau)\,\theta_2(2mz \mid 2m^2\tau)$. -/
theorem theta3_pair_alt_circular_sum_even {m : ℕ} (hm0 : 0 < m) (hm : Even m) {τ : ℂ}
    (hτ : 0 < τ.im) (z y : ℂ) :
    (∑ k ∈ Finset.range (2 * m),
        (-1 : ℂ) ^ k *
          (theta3 (z + y + k * Real.pi / (2 * m)) τ *
            theta3 (z - y + k * Real.pi / (2 * m)) τ)) =
      2 * (m : ℂ) * theta3 (2 * y) (2 * τ) * theta2 (2 * m * z) (2 * (m : ℂ) ^ 2 * τ) := by
  have h := theta3_alt_circular_sum hm0 two_pos ⟨m, by ring⟩ (y := ![y, -y])
    (by simp [Fin.sum_univ_two]) hτ z
  rw [mul_comm m 2, altCircularCoeff_pair_even hm y hτ] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h
  convert h using 2
  · congr 1
    congr 1 <;> (congr 1; ring)
  · congr 1 <;> (congr 1; ring)

/-- Unified two-factor alternate circular summation for $\theta_3$: for $m > 0$ and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2m-1} (-1)^k \theta_3(z + y + k\pi/(2m) \mid \tau)\,
\theta_3(z - y + k\pi/(2m) \mid \tau)$ equals
$2m\,\theta_2(2y \mid 2\tau)\,\theta_2(2mz \mid 2m^2\tau)$ when $m$ is odd and
$2m\,\theta_3(2y \mid 2\tau)\,\theta_2(2mz \mid 2m^2\tau)$ when $m$ is even. -/
theorem theta3_pair_alt_circular_sum {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z y : ℂ) :
    (∑ k ∈ Finset.range (2 * m),
        (-1 : ℂ) ^ k *
          (theta3 (z + y + k * Real.pi / (2 * m)) τ *
            theta3 (z - y + k * Real.pi / (2 * m)) τ)) =
      if Odd m then
        2 * (m : ℂ) * theta2 (2 * y) (2 * τ) * theta2 (2 * m * z) (2 * (m : ℂ) ^ 2 * τ)
      else
        2 * (m : ℂ) * theta3 (2 * y) (2 * τ) * theta2 (2 * m * z) (2 * (m : ℂ) ^ 2 * τ) := by
  split_ifs with hodd
  · exact theta3_pair_alt_circular_sum_odd hodd hτ z y
  · exact theta3_pair_alt_circular_sum_even hm (Nat.not_odd_iff_even.mp hodd) hτ z y

/-! ### 3. Two-Term and Four-Term Product Identities for $\theta_3$ and $\theta_4$ -/

/-- Two-term product difference identity for $\theta_3$ and $\theta_4$: for $\mathrm{Im}\,\tau > 0$,
$\theta_3(z + y \mid \tau)\,\theta_3(z - y \mid \tau) -
\theta_4(z + y \mid \tau)\,\theta_4(z - y \mid \tau) =
2\,\theta_2(2y \mid 2\tau)\,\theta_2(2z \mid 2\tau)$. -/
theorem theta3_mul_sub_theta4_mul {τ : ℂ} (hτ : 0 < τ.im) (z y : ℂ) :
    theta3 (z + y) τ * theta3 (z - y) τ - theta4 (z + y) τ * theta4 (z - y) τ =
      2 * theta2 (2 * y) (2 * τ) * theta2 (2 * z) (2 * τ) := by
  have h := theta3_pair_alt_circular_sum_odd odd_one hτ z y
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, pow_one, Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_one,
    one_pow] at h
  rw [theta3_add_pi_div_two, theta3_add_pi_div_two] at h
  linear_combination h

/-- Four-term order-four product identity for $\theta_3$ and $\theta_4$: for
$\mathrm{Im}\,\tau > 0$,
$\theta_3(z + y \mid \tau)\,\theta_3(z - y \mid \tau)
- \theta_3(z + y + \pi/4 \mid \tau)\,\theta_3(z - y + \pi/4 \mid \tau)
+ \theta_4(z + y \mid \tau)\,\theta_4(z - y \mid \tau)
- \theta_4(z + y + \pi/4 \mid \tau)\,\theta_4(z - y + \pi/4 \mid \tau)
= 4\,\theta_3(2y \mid 2\tau)\,\theta_2(4z \mid 8\tau)$. -/
theorem theta3_theta4_order_four {τ : ℂ} (hτ : 0 < τ.im) (z y : ℂ) :
    theta3 (z + y) τ * theta3 (z - y) τ -
        theta3 (z + y + Real.pi / 4) τ * theta3 (z - y + Real.pi / 4) τ +
        theta4 (z + y) τ * theta4 (z - y) τ -
        theta4 (z + y + Real.pi / 4) τ * theta4 (z - y + Real.pi / 4) τ =
      4 * theta3 (2 * y) (2 * τ) * theta2 (4 * z) (8 * τ) := by
  have h := theta3_pair_alt_circular_sum_even two_pos even_two hτ z y
  rw [show 2 * 2 = 4 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  push_cast at h
  rw [show (2 : ℂ) * 2 = 4 by norm_num,
    show z + y + 0 * (Real.pi : ℂ) / 4 = z + y by ring,
    show z - y + 0 * (Real.pi : ℂ) / 4 = z - y by ring,
    show z + y + 1 * (Real.pi : ℂ) / 4 = z + y + Real.pi / 4 by ring,
    show z - y + 1 * (Real.pi : ℂ) / 4 = z - y + Real.pi / 4 by ring,
    show z + y + 2 * (Real.pi : ℂ) / 4 = (z + y) + Real.pi / 2 by ring,
    show z - y + 2 * (Real.pi : ℂ) / 4 = (z - y) + Real.pi / 2 by ring,
    show z + y + 3 * (Real.pi : ℂ) / 4 = (z + y + Real.pi / 4) + Real.pi / 2 by ring,
    show z - y + 3 * (Real.pi : ℂ) / 4 = (z - y + Real.pi / 4) + Real.pi / 2 by ring,
    theta3_add_pi_div_two, theta3_add_pi_div_two, theta3_add_pi_div_two, theta3_add_pi_div_two,
    show (2 : ℂ) * 2 ^ 2 * τ = 8 * τ by ring] at h
  linear_combination h

/-! ### 4. Ramanujan Modular Identities on the Upper Half-Plane and Unit Disk -/

private lemma nome_nat_mul (k : ℕ) (τ : ℂ) : nome ((k : ℂ) * τ) = nome τ ^ k := by
  rw [← nomePow_one ((k : ℂ) * τ), nomePow_mul_left, mul_one, nomePow_natCast]

private lemma theta2_zero_eq_two_mul_ramanujanPsi {τ : ℂ} (hτ : 0 < τ.im) :
    theta2 0 τ = 2 * nomePow τ (1 / 8) * ramanujanPsi (nome τ) := by
  rw [ramanujanPsi_nome_eq_half_theta2 hτ]
  have hpow : nomePow τ (1 / 8) * nomePow τ (-1 / 8) = 1 := by
    rw [← nomePow_add, show (1 / 8 : ℂ) + (-1 / 8) = 0 by norm_num, nomePow_zero]
  linear_combination theta2 0 τ * hpow.symm

private lemma ramanujanPhi_zero : ramanujanPhi 0 = 1 := by
  rw [ramanujanPhi_eq_qPochhammerInf (by simp)]; simp

private lemma ramanujanPsi_zero : ramanujanPsi 0 = 1 := by
  rw [ramanujanPsi_eq_qPochhammerInf_triple (by simp)]; simp

/-- Every nonzero point $q$ in the open unit disk arises as `nome τ` for some $\tau$ in the upper
half-plane $\mathrm{Im}\,\tau > 0$. -/
private lemma exists_nome_eq_of_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ τ : ℂ, 0 < τ.im ∧ nome τ = q := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := (-Complex.I * Complex.log q) / ((2 * Real.pi : ℝ) : ℂ)
  refine ⟨τ, ?_, ?_⟩
  · simp only [τ, Complex.div_ofReal_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, zero_mul, neg_zero, neg_one_mul, zero_add, Complex.log_re]
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    exact div_pos (neg_pos.mpr hlog) (mul_pos two_pos Real.pi_pos)
  · rw [nome_def]
    have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * τ = Complex.log q := by
      simp only [τ, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi]
      linear_combination -Complex.log q * Complex.I_sq
    rw [hexp_arg, Complex.exp_log hq0]

/-- Ramanujan's identity $\varphi(q)\,\psi(q^2) = \psi(q)^2$ for $q = e^{2\pi i\tau}$ with
$\mathrm{Im}\,\tau > 0$, deduced directly from `theta3_theta4_order_four` at $y = 0$ and
$z = \pi\tau / 2$. -/
theorem ramanujanPhi_mul_ramanujanPsi_sq_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (nome τ) * ramanujanPsi (nome τ ^ 2) = ramanujanPsi (nome τ) ^ 2 := by
  have hord := theta3_theta4_order_four hτ (Real.pi * τ / 2) 0
  simp only [add_zero, sub_zero, mul_zero] at hord
  rw [show (Real.pi : ℂ) * τ / 2 = 0 + Real.pi * τ / 2 by ring,
    show 0 + (Real.pi : ℂ) * τ / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi * τ / 2 by ring,
    theta3_add_pi_mul_tau_div_two, theta3_add_pi_mul_tau_div_two,
    theta4_add_pi_mul_tau_div_two, theta4_add_pi_mul_tau_div_two] at hord
  have hth12 : theta1 (Real.pi / 4) τ = theta2 (Real.pi / 4) τ := by
    have h := theta1_add_pi_div_two (-Real.pi / 4) τ
    rw [show -(Real.pi : ℂ) / 4 + Real.pi / 2 = Real.pi / 4 by ring,
      show -(Real.pi : ℂ) / 4 = -((Real.pi : ℂ) / 4) by ring, theta2_neg] at h
    exact h
  simp only [theta1_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, hth12] at hord
  have hlhs :
      nomePow τ (-1 / 8) * theta2 0 τ * (nomePow τ (-1 / 8) * theta2 0 τ) -
          nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            theta2 (Real.pi / 4) τ *
            (nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
              theta2 (Real.pi / 4) τ) -
          Complex.I * nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
            theta2 (Real.pi / 4) τ *
            (Complex.I * nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
              theta2 (Real.pi / 4) τ) =
        4 * ramanujanPsi (nome τ) ^ 2 := by
    have hcancel :
        -(nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
              theta2 (Real.pi / 4) τ) ^ 2 -
            (Complex.I * nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
              theta2 (Real.pi / 4) τ) ^ 2 = 0 := by
      linear_combination -(nomePow τ (-1 / 8) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        theta2 (Real.pi / 4) τ) ^ 2 * Complex.I_sq
    have hlead : nomePow τ (-1 / 8) * theta2 0 τ = 2 * ramanujanPsi (nome τ) := by
      rw [ramanujanPsi_nome_eq_half_theta2 hτ]; ring
    linear_combination hcancel + (nomePow τ (-1 / 8) * theta2 0 τ + 2 * ramanujanPsi (nome τ)) *
      hlead
  have hrhs : 4 * theta3 0 (2 * τ) * theta2 (4 * (0 + Real.pi * τ / 2)) (8 * τ) =
      4 * (ramanujanPhi (nome τ) * ramanujanPsi (nome τ ^ 2)) := by
    have h2τ : 0 < (2 * τ).im := by simp [hτ]
    have hpsi2 : ramanujanPsi (nome τ ^ 2) = theta2 (2 * Real.pi * τ) (8 * τ) := by
      have h := ramanujanPsi_nome_eq_theta2_four h2τ
      rwa [show 2 * τ = ((2 : ℕ) : ℂ) * τ by norm_num, nome_nat_mul 2 τ,
        show (Real.pi : ℂ) * (((2 : ℕ) : ℂ) * τ) = 2 * Real.pi * τ by push_cast; ring,
        show 4 * (((2 : ℕ) : ℂ) * τ) = 8 * τ by push_cast; ring] at h
    rw [← ramanujanPhi_nome_eq_theta3 hτ,
      show 4 * (0 + (Real.pi : ℂ) * τ / 2) = 2 * Real.pi * τ by ring, ← hpsi2]; ring
  rw [hlhs, hrhs] at hord
  linear_combination -hord / 4

/-- Ramanujan's identity $\varphi(q)\,\psi(q^2) = \psi(q)^2$ across the open unit disk
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_mul_ramanujanPsi_sq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q * ramanujanPsi (q ^ 2) = ramanujanPsi q ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanPhi_zero, ramanujanPsi_zero]
  · obtain ⟨τ, hτ, rfl⟩ := exists_nome_eq_of_ne_zero hq0 hq
    exact ramanujanPhi_mul_ramanujanPsi_sq_nome hτ

/-- Ramanujan's identity $\varphi(q) - \varphi(-q) = 4q\,\psi(q^8)$ for $q = e^{2\pi i\tau}$ with
$\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPhi_sub_neg_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (nome τ) - ramanujanPhi (-nome τ) = 4 * nome τ * ramanujanPsi (nome τ ^ 8) := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have h8τ : 0 < (8 * τ).im := by simp [hτ]
  have hsingle := theta3_alt_circular_sum_single zero_lt_one h2τ 0
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, pow_one, Nat.cast_zero, zero_mul, zero_div, Nat.cast_one, one_pow,
    mul_zero] at hsingle
  rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, theta3_add_pi_div_two,
    ← ramanujanPhi_nome_eq_theta3 hτ, ← ramanujanPhi_neg_nome_eq_theta4 hτ,
    show (4 : ℂ) * (2 * τ) = 8 * τ by ring, theta2_zero_eq_two_mul_ramanujanPsi h8τ,
    show nomePow (8 * τ) (1 / 8) = nome τ by
      rw [nomePow_mul_left, show (8 : ℂ) * (1 / 8) = 1 by norm_num, nomePow_one],
    show nome (8 * τ) = nome τ ^ 8 by
      simpa using nome_nat_mul 8 τ] at hsingle
  linear_combination hsingle

/-- Ramanujan's identity $\varphi(q) - \varphi(-q) = 4q\,\psi(q^8)$ across the open unit disk
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_sub_neg {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q - ramanujanPhi (-q) = 4 * q * ramanujanPsi (q ^ 8) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanPhi_zero]
  · obtain ⟨τ, hτ, rfl⟩ := exists_nome_eq_of_ne_zero hq0 hq
    exact ramanujanPhi_sub_neg_nome hτ

/-- Ramanujan's identity $\varphi(q) + \varphi(-q) = 2\,\varphi(q^4)$ for $q = e^{2\pi i\tau}$ with
$\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPhi_add_neg_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (nome τ) + ramanujanPhi (-nome τ) = 2 * ramanujanPhi (nome τ ^ 4) := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have h4τ : 0 < (4 * τ).im := by simp [hτ]
  have hsingle := theta3_alt_circular_sum_single zero_lt_one h2τ (Real.pi * (2 * τ))
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, pow_one, Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_one,
    one_pow] at hsingle
  rw [theta3_add_pi_div_two,
    show (Real.pi : ℂ) * (2 * τ) = 0 + Real.pi * (2 * τ) by ring,
    theta3_add_pi_mul_tau, theta4_add_pi_mul_tau,
    show (2 : ℂ) * (0 + Real.pi * (2 * τ)) = 0 + Real.pi * (8 * τ) / 2 by ring,
    show (4 : ℂ) * (2 * τ) = 8 * τ by ring,
    theta2_add_pi_mul_tau_div_two,
    ← ramanujanPhi_nome_eq_theta3 hτ, ← ramanujanPhi_neg_nome_eq_theta4 hτ] at hsingle
  simp only [mul_zero, Complex.exp_zero, mul_one] at hsingle
  have hphi4 : theta3 0 (8 * τ) = ramanujanPhi (nome τ ^ 4) := by
    have h := (ramanujanPhi_nome_eq_theta3 h4τ).symm
    rwa [show 2 * (4 * τ) = 8 * τ by ring,
      show nome (4 * τ) = nome τ ^ 4 by simpa using nome_nat_mul 4 τ] at h
  have hpow2 : nomePow (2 * τ) (-1 / 2) = nomePow τ (-1) := by
    rw [nomePow_mul_left]; congr 1; norm_num
  have hpow8 : nomePow (8 * τ) (-1 / 8) = nomePow τ (-1) := by
    rw [nomePow_mul_left]; congr 1; norm_num
  rw [hphi4, hpow2, hpow8] at hsingle
  have hinv_ne : nomePow τ (-1) ≠ 0 := nomePow_ne_zero _ _
  refine mul_left_cancel₀ hinv_ne ?_
  linear_combination hsingle

/-- Ramanujan's identity $\varphi(q) + \varphi(-q) = 2\,\varphi(q^4)$ across the open unit disk
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_add_neg {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q + ramanujanPhi (-q) = 2 * ramanujanPhi (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0; norm_num [ramanujanPhi_zero]
  · obtain ⟨τ, hτ, rfl⟩ := exists_nome_eq_of_ne_zero hq0 hq
    exact ramanujanPhi_add_neg_nome hτ

/-- Ramanujan's identity $\varphi(q)^2 - \varphi(-q)^2 = 8q\,\psi(q^4)^2$ across the open unit disk
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_sq_sub_neg_sq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q ^ 2 - ramanujanPhi (-q) ^ 2 = 8 * q * ramanujanPsi (q ^ 4) ^ 2 := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have ha := ramanujanPhi_mul_ramanujanPsi_sq hq4
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at ha
  calc ramanujanPhi q ^ 2 - ramanujanPhi (-q) ^ 2
      = (ramanujanPhi q - ramanujanPhi (-q)) * (ramanujanPhi q + ramanujanPhi (-q)) := by ring
    _ = (4 * q * ramanujanPsi (q ^ 8)) * (2 * ramanujanPhi (q ^ 4)) := by
        rw [ramanujanPhi_sub_neg hq, ramanujanPhi_add_neg hq]
    _ = 8 * q * (ramanujanPhi (q ^ 4) * ramanujanPsi (q ^ 8)) := by ring
    _ = 8 * q * ramanujanPsi (q ^ 4) ^ 2 := by rw [ha]

/-- Ramanujan's identity $\varphi(q)^2 - \varphi(-q)^2 = 8q\,\psi(q^4)^2$ for $q = e^{2\pi i\tau}$
with $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPhi_sq_sub_neg_sq_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPhi (nome τ) ^ 2 - ramanujanPhi (-nome τ) ^ 2 =
      8 * nome τ * ramanujanPsi (nome τ ^ 4) ^ 2 :=
  ramanujanPhi_sq_sub_neg_sq (norm_nome_lt_one hτ)

private lemma summable_real_pow_tri {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ x ^ (n * (n + 1) / 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ pow_nonneg hx0 _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hx0 hx1)
  have hle : n ≤ n * (n + 1) / 2 := by
    have h2 : 2 * n ≤ n * (n + 1) :=
      calc 2 * n = n + n := two_mul n
        _ ≤ n * n + n := Nat.add_le_add_right (Nat.le_mul_self n) n
        _ = n * (n + 1) := by ring
    omega
  exact pow_le_pow_of_le_one hx0 hx1.le hle

private lemma ramanujanPsi_ofReal_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ramanujanPsi (x : ℂ) = ((∑' n : ℕ, x ^ (n * (n + 1) / 2) : ℝ) : ℂ) := by
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]
    exact hx1
  rw [ramanujanPsi_eq_tsum_nat hnorm, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ (Complex.ofReal_pow x _).symm

/-- Concrete upper-half-plane counterexample at $\tau = i$ ($q = e^{-2\pi}$) showing that
$\varphi(q)^2 - \varphi(-q)^2 \neq 8q\,\psi(q^2)^2$. -/
theorem not_ramanujanPhi_sq_sub_neg_sq_literal :
    0 < Complex.I.im ∧ ‖nome Complex.I‖ < 1 ∧
      ramanujanPhi (nome Complex.I) ^ 2 - ramanujanPhi (-nome Complex.I) ^ 2 ≠
        8 * nome Complex.I * ramanujanPsi (nome Complex.I ^ 2) ^ 2 := by
  have hI : 0 < Complex.I.im := by simp
  have hq_norm : ‖nome Complex.I‖ < 1 := norm_nome_lt_one hI
  refine ⟨hI, hq_norm, ?_⟩
  rw [ramanujanPhi_sq_sub_neg_sq_nome hI]
  intro heq
  have h8q_ne : 8 * nome Complex.I ≠ 0 := mul_ne_zero (by norm_num) (nome_ne_zero _)
  have hsq_eq : ramanujanPsi (nome Complex.I ^ 4) ^ 2 = ramanujanPsi (nome Complex.I ^ 2) ^ 2 :=
    mul_left_cancel₀ h8q_ne heq
  let q₀ : ℝ := Real.exp (-2 * Real.pi)
  have hq0_eq : nome Complex.I = (q₀ : ℂ) := by
    rw [nome_def, show 2 * (Real.pi : ℂ) * Complex.I * Complex.I =
      ((-2 * Real.pi : ℝ) : ℂ) by push_cast; linear_combination 2 * (Real.pi : ℂ) * Complex.I_sq,
      Complex.ofReal_exp]
  have hq0_pos : 0 < q₀ := Real.exp_pos _
  have hq0_lt : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq2_nonneg : 0 ≤ q₀ ^ 2 := sq_nonneg q₀
  have hq4_nonneg : 0 ≤ q₀ ^ 4 := by positivity
  have hq2_lt : q₀ ^ 2 < 1 := pow_lt_one₀ hq0_pos.le hq0_lt (by decide)
  have hq4_lt : q₀ ^ 4 < 1 := pow_lt_one₀ hq0_pos.le hq0_lt (by decide)
  have hq4_lt_q2 : q₀ ^ 4 < q₀ ^ 2 := by
    have hdiff : 0 < q₀ ^ 2 * (1 - q₀ ^ 2) := mul_pos (pow_pos hq0_pos 2) (sub_pos.mpr hq2_lt)
    nlinarith
  let P4 : ℝ := ∑' n : ℕ, (q₀ ^ 4) ^ (n * (n + 1) / 2)
  let P2 : ℝ := ∑' n : ℕ, (q₀ ^ 2) ^ (n * (n + 1) / 2)
  have hsum4 := summable_real_pow_tri hq4_nonneg hq4_lt
  have hsum2 := summable_real_pow_tri hq2_nonneg hq2_lt
  have hP4_pos : 0 < P4 := by
    have h1 : (q₀ ^ 4) ^ (0 * (0 + 1) / 2) ≤ P4 :=
      hsum4.le_tsum 0 (fun k _ ↦ pow_nonneg hq4_nonneg _)
    norm_num at h1
    linarith
  have hP4_lt_P2 : P4 < P2 := by
    have hsub_sum : P2 - P4 =
        ∑' n : ℕ, ((q₀ ^ 2) ^ (n * (n + 1) / 2) - (q₀ ^ 4) ^ (n * (n + 1) / 2)) :=
      (hsum2.tsum_sub hsum4).symm
    have hterm_nonneg : ∀ k : ℕ,
        0 ≤ (q₀ ^ 2) ^ (k * (k + 1) / 2) - (q₀ ^ 4) ^ (k * (k + 1) / 2) := fun k ↦
      sub_nonneg.mpr (pow_le_pow_left₀ hq4_nonneg hq4_lt_q2.le _)
    have h1 : (q₀ ^ 2) ^ (1 * (1 + 1) / 2) - (q₀ ^ 4) ^ (1 * (1 + 1) / 2) ≤ P2 - P4 := by
      rw [hsub_sum]
      exact (hsum2.sub hsum4).le_tsum 1 (fun k _ ↦ hterm_nonneg k)
    norm_num at h1
    linarith
  have hpsi4 : ramanujanPsi (nome Complex.I ^ 4) = (P4 : ℂ) := by
    rw [hq0_eq, ← Complex.ofReal_pow, ramanujanPsi_ofReal_eq hq4_nonneg hq4_lt]
  have hpsi2 : ramanujanPsi (nome Complex.I ^ 2) = (P2 : ℂ) := by
    rw [hq0_eq, ← Complex.ofReal_pow, ramanujanPsi_ofReal_eq hq2_nonneg hq2_lt]
  rw [hpsi4, hpsi2, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hsq_eq
  have hreal_eq : P4 ^ 2 = P2 ^ 2 := Complex.ofReal_injective hsq_eq
  nlinarith

/-- Modular identity $\psi(q)^2 - \varphi(-q)\,\psi(q^2) = 4q\,\psi(q^2)\,\psi(q^8)$ across the
open unit disk $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_sq_sub_ramanujanPhi_neg_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q ^ 2 - ramanujanPhi (-q) * ramanujanPsi (q ^ 2) =
      4 * q * ramanujanPsi (q ^ 2) * ramanujanPsi (q ^ 8) := by
  rw [← ramanujanPhi_mul_ramanujanPsi_sq hq, ← sub_mul, ramanujanPhi_sub_neg hq]
  ring

/-- Modular identity $\psi(q)^2 - \varphi(-q)\,\psi(q^2) = 4q\,\psi(q^2)\,\psi(q^8)$ for
$q = e^{2\pi i\tau}$ with $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_sq_sub_ramanujanPhi_neg_mul_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (nome τ) ^ 2 - ramanujanPhi (-nome τ) * ramanujanPsi (nome τ ^ 2) =
      4 * nome τ * ramanujanPsi (nome τ ^ 2) * ramanujanPsi (nome τ ^ 8) :=
  ramanujanPsi_sq_sub_ramanujanPhi_neg_mul (norm_nome_lt_one hτ)

/-- Modular identity $\psi(q)^2 + \varphi(-q)\,\psi(q^2) = 2\,\psi(q^2)\,\varphi(q^4)$ across the
open unit disk $\lVert q \rVert < 1$. -/
theorem ramanujanPsi_sq_add_ramanujanPhi_neg_mul {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi q ^ 2 + ramanujanPhi (-q) * ramanujanPsi (q ^ 2) =
      2 * ramanujanPsi (q ^ 2) * ramanujanPhi (q ^ 4) := by
  rw [← ramanujanPhi_mul_ramanujanPsi_sq hq, ← add_mul, ramanujanPhi_add_neg hq]
  ring

/-- Modular identity $\psi(q)^2 + \varphi(-q)\,\psi(q^2) = 2\,\psi(q^2)\,\varphi(q^4)$ for
$q = e^{2\pi i\tau}$ with $\mathrm{Im}\,\tau > 0$. -/
theorem ramanujanPsi_sq_add_ramanujanPhi_neg_mul_nome {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanPsi (nome τ) ^ 2 + ramanujanPhi (-nome τ) * ramanujanPsi (nome τ ^ 2) =
      2 * ramanujanPsi (nome τ ^ 2) * ramanujanPhi (nome τ ^ 4) :=
  ramanujanPsi_sq_add_ramanujanPhi_neg_mul (norm_nome_lt_one hτ)

end Papers.arxiv_2106_14034
