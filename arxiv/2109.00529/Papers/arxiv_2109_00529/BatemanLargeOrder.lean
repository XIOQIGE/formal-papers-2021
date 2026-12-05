module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00529.SaddleQuadraticBridge

/-!
# Large-Order Asymptotics of the Bateman Function $k_{ax}(x)$ for `arXiv:2109.00529v1`

This module formalizes Section 2 of R. B. Paris, *The asymptotic expansion of the Bateman and
Havelock functions of large order and argument* (`arXiv:2109.00529v1`), establishing the asymptotic
expansions of $k_\nu(x)$ as $x \to +\infty$ with $\nu = a x$ ($a > 0$) across all three regimes:

1. **Section 2.1, Theorem 1 ($a > 1$, ``, ``)**:
   `batemanK_large_order_gt_one_isBigO` and `batemanK_large_order_gt_one_prefactor_eq`.
2. **Section 2.2, Theorem 2 ($0 < a < 1$, ``)**:
   `hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one` and
   `hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one_gamma`.
3. **Section 2.3, Theorem 3 ($a = 1$, ``, ``) and Case-1 Erratum**:
   `hasAllOrdersPoincareExpansion_batemanK_equal_order`, explicit real-part coefficient formulas
   `coeffB_zero_re` through `coeffB_seven_re`, the five-term order-8 expansion
   `batemanK_equal_order_five_term_isBigO`, and the erratum verification
   `not_batemanK_equal_order_printed_49771_isBigO` showing that the misprinted numerator `49771`
   in Eq. (2.13) (``) fails to yield an $O(\nu^{-17/3})$ remainder.
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### 1. Section 2.1: Theorem 1 ($a > 1$, ``, ``) -/

/-- Left-shift identity $(1/2)_{n+1} = \frac{1}{2} (3/2)_n$ for the rising Pochhammer symbol. -/
theorem pochhammerReal_half_succ (n : ℕ) :
    pochhammerReal (1 / 2) (n + 1) = (1 / 2 : ℝ) * pochhammerReal (3 / 2) n := by
  induction n with
  | zero =>
    rw [pochhammerReal_succ, pochhammerReal_zero, pochhammerReal_zero]
    norm_num
  | succ n ih =>
    rw [pochhammerReal_succ, ih, pochhammerReal_succ]
    push_cast
    ring

/-- Odd-index Pochhammer shift $(1/2)_{2k+1} = \frac{1}{2} (3/2)_{2k}$ used to match
the sine series of Theorem 1 (``). -/
theorem pochhammerReal_half_two_mul_add_one (k : ℕ) :
    pochhammerReal (1 / 2) (2 * k + 1) = (1 / 2 : ℝ) * pochhammerReal (3 / 2) (2 * k) :=
  pochhammerReal_half_succ (2 * k)

/-- Splitting a complex alternating sum $\sum_{m=0}^{2N-1} i^m f(m)$ with real coefficients
$f : \mathbb{N} \to \mathbb{R}$ into its real (even-index) and imaginary (odd-index) parts. -/
theorem sum_range_two_mul_I_pow (N : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (2 * N), Complex.I ^ m * (f m : ℂ)) =
      ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * f (2 * k) : ℝ) : ℂ) +
        Complex.I * ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * f (2 * k + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hpow_even : Complex.I ^ (2 * n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [pow_mul, Complex.I_sq]
      push_cast
      rfl
    have hpow_odd : Complex.I ^ (2 * n + 1) = Complex.I * (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [pow_succ, hpow_even, mul_comm]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, hpow_even, hpow_odd]
    push_cast
    ring

/-- **Theorem 1 (Section 2.1, Eq. 2.5, ``, ``).** For $a > 1$ and every
truncation order $N \in \mathbb{N}$, as $x \to +\infty$,
$k_{ax}(x) - \frac{2}{\sqrt{\pi a \sqrt{a-1}}} \bigl(\cos\Phi(a,x) \sum_{k=0}^{N-1}
(-1)^k (1/2)_{2k} A_{4k}(a) x^{-(4k+1)/2} - \frac{1}{2}\sin\Phi(a,x) \sum_{k=0}^{N-1}
(-1)^k (3/2)_{2k} A_{4k+2}(a) x^{-(4k+3)/2}\bigr) = O(x^{-(4N+1)/2})$. -/
theorem batemanK_large_order_gt_one_isBigO {a : ℝ} (ha : 1 < a) (N : ℕ) :
    (fun x : ℝ ↦
      batemanK (a * x) x -
        (2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1))) *
          (Real.cos (saddlePhasePhi a x) *
              ∑ k ∈ Finset.range N,
                (-1 : ℝ) ^ k * pochhammerReal (1 / 2) (2 * k) * coeffA a (2 * k) *
                  x ^ (-(((4 * k + 1 : ℕ) : ℝ) / 2)) -
            (1 / 2 : ℝ) * Real.sin (saddlePhasePhi a x) *
              ∑ k ∈ Finset.range N,
                (-1 : ℝ) ^ k * pochhammerReal (3 / 2) (2 * k) * coeffA a (2 * k + 1) *
                  x ^ (-(((4 * k + 3 : ℕ) : ℝ) / 2)))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((4 * N + 1 : ℕ) : ℝ) / 2))) := by
  have hmaster := integral_exp_batemanPsi_gt_one_sub_isBigO ha N
  have hre := (Complex.reCLM.isBigO_comp _ _).trans hmaster
  refine hre.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  change (((2 / Real.pi : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
    (((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
        ∑ m ∈ Finset.range (2 * N),
          Complex.I ^ m *
            ((pochhammerReal (1 / 2) m * coeffA a m *
              x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) -
      Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          ((((2 * k).factorial : ℝ) * coeffC a k /
            ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ))).re = _
  set f : ℕ → ℝ := fun m ↦
    pochhammerReal (1 / 2) m * coeffA a m * x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2))
  set C_pref : ℝ := 2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1))
  set S_even : ℝ := ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * f (2 * k)
  set S_odd : ℝ := ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * f (2 * k + 1)
  have hsum_split :
      (∑ m ∈ Finset.range (2 * N), Complex.I ^ m * (f m : ℂ)) =
        (S_even : ℂ) + Complex.I * (S_odd : ℂ) :=
    sum_range_two_mul_I_pow N f
  have hre_first :
      (((2 / Real.pi : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ)))).re =
        batemanK (a * x) x := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      batemanK_mul_eq_re_integral_exp_batemanPsi]
  have hre_imag_sum :
      (Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          ((((2 * k).factorial : ℝ) * coeffC a k /
            ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)).re = 0 := by
    rw [← Complex.ofReal_sum, mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self]
  have hre_saddle :
      ((C_pref : ℂ) * Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
        ((S_even : ℂ) + Complex.I * (S_odd : ℂ))).re =
        C_pref * (Real.cos (saddlePhasePhi a x) * S_even -
          Real.sin (saddlePhasePhi a x) * S_odd) := by
    rw [mul_comm Complex.I (saddlePhasePhi a x : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hS_even :
      S_even =
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * pochhammerReal (1 / 2) (2 * k) * coeffA a (2 * k) *
            x ^ (-(((4 * k + 1 : ℕ) : ℝ) / 2)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega]
    ring
  have hS_odd :
      S_odd =
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ k * pochhammerReal (3 / 2) (2 * k) * coeffA a (2 * k + 1) *
              x ^ (-(((4 * k + 3 : ℕ) : ℝ) / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [pochhammerReal_half_two_mul_add_one k, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
    ring
  rw [Complex.sub_re, Complex.sub_re, hre_first, hre_imag_sum, sub_zero, hsum_split,
    hre_saddle, hS_even, hS_odd]
  ring

/-- Equivalence between the printed Theorem 1 prefactor
$\frac{2(a-1)^{-1/4}}{\sqrt{\pi a x}}$ in Eq. (2.5) (``) and the factored form
$\frac{2}{\sqrt{\pi a \sqrt{a-1}}} x^{-1/2}$ used in `batemanK_large_order_gt_one_isBigO`. -/
theorem batemanK_large_order_gt_one_prefactor_eq {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    2 * (a - 1) ^ (-(1 / 4 : ℝ)) / Real.sqrt (Real.pi * a * x) =
      (2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1))) * x ^ (-(1 / 2 : ℝ)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hpi_a : 0 < Real.pi * a := mul_pos Real.pi_pos ha0
  have hsqrt_x : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have hsqrt_a1 : (a - 1) ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt (a - 1)))⁻¹ := by
    rw [Real.rpow_neg ha1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha1.le]
    norm_num
  rw [hsqrt_x, hsqrt_a1, Real.sqrt_mul hpi_a.le x, Real.sqrt_mul hpi_a.le (Real.sqrt (a - 1))]
  have hne1 : Real.sqrt (Real.pi * a) ≠ 0 := (Real.sqrt_pos.mpr hpi_a).ne'
  have hne2 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hne3 : Real.sqrt (Real.sqrt (a - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha1)).ne'
  field_simp [hne1, hne2, hne3]

/-! ### 2. Section 2.2: Theorem 2 ($0 < a < 1$, ``) -/

/-- **Theorem 2 (Section 2.2, Eq. 2.9, ``, Pochhammer form).** For $0 < a < 1$, as
$x \to +\infty$, $\mathrm{e}^{x\Psi(a)} k_{ax}(x)$ has the all-orders Poincaré asymptotic
expansion along $x^{-(2k+1)/2}$ with coefficients
$k \mapsto \frac{1}{\sqrt{\pi a \sqrt{1-a}}} \left(\frac{1}{2}\right)_k \hat{A}_{2k}(a)$. -/
theorem hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
      (fun x : ℝ ↦ Real.exp (x * saddlePsi a) * batemanK (a * x) x)
      (fun k : ℕ ↦
        (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
          pochhammerReal (1 / 2) k * coeffAhatEven a k) := by
  have h := (hasAllOrdersPoincareExpansion_saddle_lt_one ha0 ha1).1
  have hfun :
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          ((2 / Real.pi) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                ((saddleImU0 a : ℂ) * Complex.I)).re)) =
        (fun x : ℝ ↦ Real.exp (x * saddlePsi a) * batemanK (a * x) x) := by
    ext x
    rw [Complex.sub_re, radialPrimitive_exp_mul_batemanPsi_mul_I_re, sub_zero,
      batemanK_mul_eq_re_integral_exp_batemanPsi]
  rwa [hfun] at h

/-- **Theorem 2 (Section 2.2, Eq. 2.9, ``, Gamma-ratio form).** Equivalent statement
of `hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one` written with
$\Gamma(k + 1/2) / \Gamma(1/2)$ matching the printed Eq. (2.9). -/
theorem hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one_gamma {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
      (fun x : ℝ ↦ Real.exp (x * saddlePsi a) * batemanK (a * x) x)
      (fun k : ℕ ↦
        (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
          (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) * coeffAhatEven a k) := by
  have h := hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one ha0 ha1
  have hcoeff :
      (fun k : ℕ ↦
        (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
          pochhammerReal (1 / 2) k * coeffAhatEven a k) =
        (fun k : ℕ ↦
          (1 / Real.sqrt (Real.pi * a * Real.sqrt (1 - a))) *
            (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) * coeffAhatEven a k) := by
    ext k
    rw [pochhammerReal_eq_gamma_div (by positivity : (0 : ℝ) < 1 / 2) k,
      add_comm (1 / 2 : ℝ) (k : ℝ)]
  rwa [hcoeff] at h

/-! ### 3. Section 2.3: Theorem 3 ($a = 1$, ``, ``) and Case-1 Erratum -/

/-- **Theorem 3 (Section 2.3, Eq. 2.12, ``).** As $\nu \to +\infty$, the equal-order
Bateman function $k_\nu(\nu)$ has the all-orders Poincaré asymptotic expansion along
$\nu^{-(2k+1)/3}$ with coefficients
$k \mapsto \frac{2}{3\pi} \Re(B_k)\,\Gamma\left(\frac{2k+1}{3}\right)$, where every term with
$k \equiv 1 \pmod 3$ vanishes by `coeffB_three_mul_add_one_re`. -/
theorem hasAllOrdersPoincareExpansion_batemanK_equal_order :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (ν : ℝ) ↦ ν ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3)))
      (fun ν : ℝ ↦ batemanK ν ν)
      (fun k : ℕ ↦
        (2 / (3 * Real.pi)) * (coeffB k).re * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
  intro N
  have hN :=
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp
      hasAllOrdersPoincareExpansion_integral_exp_batemanPsi_one) N
  rw [Asymptotics.hasPoincareExpansion_iff] at hN ⊢
  have hre := ((Complex.reCLM.isBigO_comp _ _).trans hN).const_mul_left (2 / Real.pi)
  refine hre.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  change (2 / Real.pi) *
      ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((ν : ℂ) * batemanPsi 1 (u : ℂ))) -
        ∑ k ∈ Finset.range N,
          (ν ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3))) •
            ((((1 / 3 : ℝ) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) : ℝ) • coeffB k)).re = _
  rw [Complex.sub_re, mul_sub]
  have hleft :
      (2 / Real.pi) *
        (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((ν : ℂ) * batemanPsi 1 (u : ℂ))).re =
        batemanK ν ν := by
    have hb := batemanK_mul_eq_re_integral_exp_batemanPsi 1 ν
    simpa only [one_mul] using hb.symm
  rw [hleft, Complex.re_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, smul_eq_mul]
  ring

/-- Explicit real part $\Re(B_0) = 3^{1/3}\frac{\sqrt{3}}{2}$ (Section 2.3, Eq. 2.10). -/
theorem coeffB_zero_re :
    (coeffB 0).re = (3 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2) := by
  rw [coeffB_zero, saddleMu_re]

/-- Explicit real part $\Re(B_1) = 0$ (Section 2.3, Eq. 2.10). -/
theorem coeffB_one_re : (coeffB 1).re = 0 := by
  simpa using coeffB_three_mul_add_one_re 0

/-- Explicit real part $\Re(B_2) = -\frac{27}{35} 3^{-1/3} \frac{\sqrt{3}}{2}$
(Section 2.3, Eq. 2.10). -/
theorem coeffB_two_re :
    (coeffB 2).re = -(27 / 35 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.sqrt 3 / 2) := by
  rw [coeffB_two]
  have hmul : (-(27 / 35 : ℂ) * saddleMu⁻¹).re = -(27 / 35 : ℝ) * (saddleMu⁻¹).re := by
    have hcast : (-(27 / 35 : ℂ)) = ((-(27 / 35 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hmul, inv_saddleMu_re]
  ring

/-- Explicit real part $\Re(B_3) = \frac{2}{25} 3^{1/3} \frac{\sqrt{3}}{2}$
(Section 2.3, Eq. 2.10). -/
theorem coeffB_three_re :
    (coeffB 3).re = (2 / 25 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2) := by
  rw [coeffB_three]
  have hmul : ((2 / 25 : ℂ) * saddleMu).re = (2 / 25 : ℝ) * saddleMu.re := by
    have hcast : ((2 / 25 : ℂ)) = (((2 / 25 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hmul, saddleMu_re]
  ring

/-- Explicit real part $\Re(B_4) = 0$ (Section 2.3, Eq. 2.10). -/
theorem coeffB_four_re : (coeffB 4).re = 0 := by
  simpa using coeffB_three_mul_add_one_re 1

/-- Explicit real part $\Re(B_5) = \frac{9774}{284375} 3^{-1/3} \frac{\sqrt{3}}{2}$
(Section 2.3, Eq. 2.10). -/
theorem coeffB_five_re :
    (coeffB 5).re = (9774 / 284375 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.sqrt 3 / 2) := by
  rw [coeffB_five]
  have hmul : ((9774 / 284375 : ℂ) * saddleMu⁻¹).re = (9774 / 284375 : ℝ) * (saddleMu⁻¹).re := by
    have hcast : ((9774 / 284375 : ℂ)) = (((9774 / 284375 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hmul, inv_saddleMu_re]
  ring

/-- Explicit real part $\Re(B_6) = -\frac{49711}{11790625} 3^{1/3} \frac{\sqrt{3}}{2}$
(Section 2.3, Eq. 2.10). -/
theorem coeffB_six_re :
    (coeffB 6).re = -(49711 / 11790625 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2) := by
  rw [coeffB_six]
  have hmul : (-(49711 / 11790625 : ℂ) * saddleMu).re =
      -(49711 / 11790625 : ℝ) * saddleMu.re := by
    have hcast : (-(49711 / 11790625 : ℂ)) = ((-(49711 / 11790625 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hmul, saddleMu_re]
  ring

/-- Explicit real part $\Re(B_7) = 0$ (Section 2.3, Eq. 2.10). -/
theorem coeffB_seven_re : (coeffB 7).re = 0 := by
  simpa using coeffB_three_mul_add_one_re 2

private theorem three_rpow_prefactor_pos_mu :
    (2 / (3 * Real.pi)) * ((3 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2)) =
      (3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hrpow :
      (3 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3 / 3 = (3 : ℝ) ^ (-(1 / 6 : ℝ)) := by
    calc (3 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3 / 3
        = (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) / (3 : ℝ) ^ (1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = (3 : ℝ) ^ ((1 / 3 : ℝ) + (1 / 2 : ℝ) - (1 : ℝ)) := by
          rw [← Real.rpow_add h3, ← Real.rpow_sub h3]
      _ = (3 : ℝ) ^ (-(1 / 6 : ℝ)) := by congr 1; norm_num
  calc (2 / (3 * Real.pi)) * ((3 : ℝ) ^ (1 / 3 : ℝ) * (Real.sqrt 3 / 2))
      = ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt 3 / 3) / Real.pi := by ring
    _ = (3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi := by rw [hrpow]

private theorem three_rpow_prefactor_inv_mu :
    (2 / (3 * Real.pi)) * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.sqrt 3 / 2)) =
      ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi) * ((3 : ℝ) ^ (1 / 3 : ℝ) / 3) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hrpow :
      (3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 3 =
        (3 : ℝ) ^ (-(1 / 6 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h3, ← Real.rpow_add h3]
    congr 1
    norm_num
  calc (2 / (3 * Real.pi)) * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.sqrt 3 / 2))
      = ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 3) / (3 * Real.pi) := by ring
    _ = ((3 : ℝ) ^ (-(1 / 6 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ)) / (3 * Real.pi) := by rw [hrpow]
    _ = ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi) * ((3 : ℝ) ^ (1 / 3 : ℝ) / 3) := by ring

/-- **Explicit five-term expansion of Theorem 3 (Section 2.3, Eq. 2.13, ``, repaired).**
Retaining the $k = 0, 2, 3, 5, 6$ terms (with $k = 1, 4, 7$ vanishing) yields an $O(\nu^{-17/3})$
remainder as $\nu \to +\infty$, with the corrected numerator `49711` in the $\nu^{-13/3}$ term
(the printed Eq. 2.13 contains the typo `49771`; see `not_batemanK_equal_order_printed_49771_isBigO`
and `README.md#formalization-notes`). -/
theorem batemanK_equal_order_five_term_isBigO :
    (fun ν : ℝ ↦
      batemanK ν ν -
        ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi) *
          (Real.Gamma (1 / 3) * ν ^ (-(1 / 3 : ℝ)) -
            (9 * (3 : ℝ) ^ (1 / 3 : ℝ) / 35) * Real.Gamma (5 / 3) * ν ^ (-(5 / 3 : ℝ)) +
            (2 / 25) * Real.Gamma (7 / 3) * ν ^ (-(7 / 3 : ℝ)) +
            (3258 * (3 : ℝ) ^ (1 / 3 : ℝ) / 284375) *
              Real.Gamma (11 / 3) * ν ^ (-(11 / 3 : ℝ)) -
            (49711 / 11790625) * Real.Gamma (13 / 3) * ν ^ (-(13 / 3 : ℝ)))) =O[atTop]
      (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ))) := by
  have h8 :=
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp
      hasAllOrdersPoincareExpansion_batemanK_equal_order) 8
  rw [Asymptotics.hasPoincareExpansion_iff] at h8
  refine h8.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun ν ↦ ?_)
  · dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [smul_eq_mul, coeffB_zero_re, coeffB_one_re, coeffB_two_re, coeffB_three_re,
      coeffB_four_re, coeffB_five_re, coeffB_six_re, coeffB_seven_re, mul_zero, zero_mul, add_zero]
    have he0 : -(((0 + 1 : ℕ) : ℝ) / 3) = -(1 / 3 : ℝ) := by norm_num
    have he2 : -(((2 * 2 + 1 : ℕ) : ℝ) / 3) = -(5 / 3 : ℝ) := by norm_num
    have he3 : -(((2 * 3 + 1 : ℕ) : ℝ) / 3) = -(7 / 3 : ℝ) := by norm_num
    have he5 : -(((2 * 5 + 1 : ℕ) : ℝ) / 3) = -(11 / 3 : ℝ) := by norm_num
    have he6 : -(((2 * 6 + 1 : ℕ) : ℝ) / 3) = -(13 / 3 : ℝ) := by norm_num
    have hg0 : ((0 + 1 : ℕ) : ℝ) / 3 = (1 / 3 : ℝ) := by norm_num
    have hg2 : ((2 * 2 + 1 : ℕ) : ℝ) / 3 = (5 / 3 : ℝ) := by norm_num
    have hg3 : ((2 * 3 + 1 : ℕ) : ℝ) / 3 = (7 / 3 : ℝ) := by norm_num
    have hg5 : ((2 * 5 + 1 : ℕ) : ℝ) / 3 = (11 / 3 : ℝ) := by norm_num
    have hg6 : ((2 * 6 + 1 : ℕ) : ℝ) / 3 = (13 / 3 : ℝ) := by norm_num
    rw [he0, he2, he3, he5, he6, hg0, hg2, hg3, hg5, hg6]
    have hp := three_rpow_prefactor_pos_mu
    have hi := three_rpow_prefactor_inv_mu
    linear_combination
      -(Real.Gamma (1 / 3) * ν ^ (-(1 / 3 : ℝ))) * hp
      - (-(27 / 35 : ℝ) * Real.Gamma (5 / 3) * ν ^ (-(5 / 3 : ℝ))) * hi
      - ((2 / 25 : ℝ) * Real.Gamma (7 / 3) * ν ^ (-(7 / 3 : ℝ))) * hp
      - ((9774 / 284375 : ℝ) * Real.Gamma (11 / 3) * ν ^ (-(11 / 3 : ℝ))) * hi
      - (-(49711 / 11790625 : ℝ) * Real.Gamma (13 / 3) * ν ^ (-(13 / 3 : ℝ))) * hp
  · exact congrArg (ν ^ ·) (by norm_num)

/-- **Case-1 Erratum Verification (Section 2.3, Eq. 2.13, ``).** Replacing the true
coefficient numerator `49711` (from `coeffB_six`) by the misprinted `49771` in Eq. (2.13)
(`BatemanHavelockFns.tex:264`, `arXiv:2109.00529v1`) fails to yield an $O(\nu^{-17/3})$ remainder
as $\nu \to +\infty$, because the discrepancy $\frac{60 \cdot 3^{-1/6}}{11790625\pi}
\Gamma(13/3)\,\nu^{-13/3}$ strictly dominates $\nu^{-17/3}$. -/
theorem not_batemanK_equal_order_printed_49771_isBigO :
    ¬ ((fun ν : ℝ ↦
      batemanK ν ν -
        ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi) *
          (Real.Gamma (1 / 3) * ν ^ (-(1 / 3 : ℝ)) -
            (9 * (3 : ℝ) ^ (1 / 3 : ℝ) / 35) * Real.Gamma (5 / 3) * ν ^ (-(5 / 3 : ℝ)) +
            (2 / 25) * Real.Gamma (7 / 3) * ν ^ (-(7 / 3 : ℝ)) +
            (3258 * (3 : ℝ) ^ (1 / 3 : ℝ) / 284375) *
              Real.Gamma (11 / 3) * ν ^ (-(11 / 3 : ℝ)) -
            (49771 / 11790625) * Real.Gamma (13 / 3) * ν ^ (-(13 / 3 : ℝ)))) =O[atTop]
      (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ)))) := by
  intro hbad
  have hgood := batemanK_equal_order_five_term_isBigO
  have hdiff := hbad.sub hgood
  set c : ℝ :=
    ((3 : ℝ) ^ (-(1 / 6 : ℝ)) / Real.pi) * ((60 / 11790625 : ℝ) * Real.Gamma (13 / 3))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hG : (0 : ℝ) < Real.Gamma (13 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hdiff' :
      (fun ν : ℝ ↦ c * ν ^ (-(13 / 3 : ℝ))) =O[atTop] (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ))) := by
    refine hdiff.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [c]
    ring
  rw [Asymptotics.isBigO_iff] at hdiff'
  obtain ⟨C, hC⟩ := hdiff'
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
  let ν : ℝ := max (max M 1) (|C| / c + 1)
  have hν_ge_M : M ≤ ν := (le_max_left M 1).trans (le_max_left _ _)
  have hν_ge_one : (1 : ℝ) ≤ ν := (le_max_right M 1).trans (le_max_left _ _)
  have hν_pos : (0 : ℝ) < ν := zero_lt_one.trans_le hν_ge_one
  have hν_gt : |C| / c < ν := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hbound := hM ν hν_ge_M
  have hpow13_pos : (0 : ℝ) < ν ^ (-(13 / 3 : ℝ)) := Real.rpow_pos_of_pos hν_pos _
  have hpow17_pos : (0 : ℝ) < ν ^ (-(17 / 3 : ℝ)) := Real.rpow_pos_of_pos hν_pos _
  rw [Real.norm_of_nonneg (mul_pos hc_pos hpow13_pos).le,
    Real.norm_of_nonneg hpow17_pos.le] at hbound
  have hsplit : ν ^ (-(13 / 3 : ℝ)) = ν ^ (4 / 3 : ℝ) * ν ^ (-(17 / 3 : ℝ)) := by
    rw [← Real.rpow_add hν_pos]
    congr 1
    norm_num
  rw [hsplit, ← mul_assoc] at hbound
  have hle : c * ν ^ (4 / 3 : ℝ) ≤ C := le_of_mul_le_mul_right hbound hpow17_pos
  have hpow_ge : ν ≤ ν ^ (4 / 3 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hν_ge_one (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hstrict : |C| < c * ν := by
    have := (div_lt_iff₀ hc_pos).mp hν_gt
    linarith only [this]
  have hC_le : C ≤ |C| := le_abs_self C
  have hmul_le : c * ν ≤ c * ν ^ (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
  linarith only [hle, hstrict, hC_le, hmul_le]

end Papers.arxiv_2109_00529

end
