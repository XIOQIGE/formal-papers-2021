module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.FresnelSector
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Sqrt

/-!
# Special Functions for the Pöschl–Teller Green's Function

This module defines the complex-analytic special functions entering the Green's function of the
Pöschl–Teller potential $V(t, x) = -l(l+1)/\cosh^2(x)$ ($l \in \mathbb{N}$) in Section 5 (`EXAMP`,
paragraph (IV)) of Aharonov, Behrndt, Colombo, and Schlosser (`arXiv:2102.11795`):

* `poschlTellerDomain`: $\mathbb{C} \setminus \{z \in \mathbb{C} \mid \cosh z = 0\} =
  \mathbb{C} \setminus i\pi(\mathbb{Z} + \frac{1}{2})$.
* `poschlTellerSectorDomain`: The open strip-sector neighborhood
  $\Omega_\alpha = \{z \in \mathbb{C} \mid |\mathrm{Im}\, z| < \tan(\alpha)|\mathrm{Re}\, z|
  + \pi / 4\}$ containing $S_\alpha$ and maintaining a uniform positive distance to the poles
  of $1 / \cosh z$.
* `poschlTellerQ`: The holomorphic continuation $Q_l^m(z) = P_l^m(\tanh z)$ to
  `poschlTellerDomain`, its second-order ODE
  $(Q_l^m)''(z) + (l(l+1)/\cosh^2(z) - m^2) Q_l^m(z) = 0$, and its exponential bound on
  $\Omega_\alpha$.
* `poschlTellerR`: The auxiliary entire kernel
  $R(t, z) = e^z \Lambda(\frac{z}{2\sqrt{it}} - \sqrt{it}) -
  e^{-z} \Lambda(\frac{z}{2\sqrt{it}} + \sqrt{it})$ and its exact $z$-derivative.

## Source correspondence

* `Eq_R` (`main.tex:1064`): `poschlTellerR`.
* `Eq_Q_Differential_equation` (`main.tex:1068`): `poschlTellerQ_ode`.
* `Eq_Qlm_explicit` (`main.tex:1076`): `poschlTellerQ`.
* `Eq_R_derivatives` (`main.tex:1081`): `hasDerivAt_poschlTellerR_z`.
* `Omega_alpha` (`main.tex:1099`): `poschlTellerSectorDomain`.
* `Eq_Q_bound` (`main.tex:1107`): `norm_poschlTellerQ_le`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Polynomial

/-- The complement of the zeros of $\cosh z$, i.e. $\mathbb{C} \setminus i\pi(\mathbb{Z} + 1/2)$. -/
@[expose] def poschlTellerDomain : Set ℂ :=
  {z : ℂ | Complex.cosh z ≠ 0}

lemma isOpen_poschlTellerDomain : IsOpen poschlTellerDomain :=
  isOpen_ne.preimage Complex.continuous_cosh

lemma ofReal_mem_poschlTellerDomain (x : ℝ) : (x : ℂ) ∈ poschlTellerDomain := by
  simp only [poschlTellerDomain, mem_ofPred_eq, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
  exact (Real.cosh_pos x).ne'

/-- The open domain $\Omega_\alpha = \{z \in \mathbb{C} \mid |\mathrm{Im}\, z| <
\tan(\alpha)|\mathrm{Re}\, z| + \pi/4\}$ for $\alpha \in (0, \pi/2)$. -/
@[expose] def poschlTellerSectorDomain (α : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < Real.tan α * |z.re| + Real.pi / 4}

lemma isOpen_poschlTellerSectorDomain (α : ℝ) : IsOpen (poschlTellerSectorDomain α) := by
  refine isOpen_lt ?_ ?_
  · exact continuous_abs.comp Complex.continuous_im
  · exact (continuous_const.mul (continuous_abs.comp Complex.continuous_re)).add continuous_const

lemma doubleSector_subset_poschlTellerSectorDomain {α : ℝ} (hα₀ : 0 < α)
    (hαπ : α < Real.pi / 2) :
    doubleSector α ⊆ poschlTellerSectorDomain α := by
  intro z hz
  have hpi : 0 < Real.pi / 4 := by positivity
  rw [mem_doubleSector_iff] at hz
  rcases hz with hz | hz
  · rw [mem_sectorPlus_iff_re_im hα₀.le hαπ] at hz
    simp only [poschlTellerSectorDomain, mem_ofPred_eq, abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]
    linarith [hz.2.2]
  · rw [mem_sectorPlus_iff_re_im hα₀.le hαπ] at hz
    simp only [neg_re, neg_im] at hz
    have hre : |z.re| = -z.re := abs_of_nonpos (by linarith [hz.1])
    have him : |z.im| = -z.im := abs_of_nonpos (by linarith [hz.2.1])
    simp only [poschlTellerSectorDomain, mem_ofPred_eq, hre, him]
    linarith [hz.2.2]

private lemma norm_cosh_sq (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    simp [Complex.cosh, Complex.exp_re, Real.cosh_eq]
    ring
  have him : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
    simp [Complex.cosh, Complex.exp_im, Real.sinh_eq]
    ring
  rw [hre, him]
  have hs := Real.sin_sq_add_cos_sq z.im
  have h1 : (Real.cosh z.re * Real.cos z.im) * (Real.cosh z.re * Real.cos z.im) +
      (Real.sinh z.re * Real.sin z.im) * (Real.sinh z.re * Real.sin z.im) =
      Real.cosh z.re ^ 2 * Real.cos z.im ^ 2 +
        Real.sinh z.re ^ 2 * (1 - Real.cos z.im ^ 2) := by
    calc
      (Real.cosh z.re * Real.cos z.im) * (Real.cosh z.re * Real.cos z.im) +
          (Real.sinh z.re * Real.sin z.im) * (Real.sinh z.re * Real.sin z.im)
        = Real.cosh z.re ^ 2 * Real.cos z.im ^ 2 +
            Real.sinh z.re ^ 2 * Real.sin z.im ^ 2 := by ring
      _ = Real.cosh z.re ^ 2 * Real.cos z.im ^ 2 +
            Real.sinh z.re ^ 2 * (1 - Real.cos z.im ^ 2) := by
          rw [show Real.sin z.im ^ 2 = 1 - Real.cos z.im ^ 2 by linarith]
  rw [h1]
  have hch : Real.cosh z.re ^ 2 - Real.sinh z.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.re
  linear_combination Real.cos z.im ^ 2 * hch

/-- Uniform positive lower bound on `‖Complex.cosh z‖` across `poschlTellerSectorDomain α`. -/
lemma exists_cosh_lower_bound_on_poschlTellerSectorDomain {α : ℝ} (hα₀ : 0 < α)
    (hαπ : α < Real.pi / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ poschlTellerSectorDomain α, c ≤ ‖Complex.cosh z‖ := by
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
  let c₁ : ℝ := Real.cos (3 * Real.pi / 8)
  let c₂ : ℝ := Real.sinh (Real.pi / (8 * Real.tan α))
  have hc₁ : 0 < c₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc₂ : 0 < c₂ := Real.sinh_pos_iff.mpr (by positivity)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun z hz => ?_⟩
  have hnorm_sq := norm_cosh_sq z
  by_cases him : |z.im| ≤ 3 * Real.pi / 8
  · have hcos_ge : c₁ ≤ Real.cos z.im := by
      rw [← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
    have hsq_ge : (min c₁ c₂) ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
      have hmin : min c₁ c₂ ≤ Real.cos z.im := (min_le_left _ _).trans hcos_ge
      nlinarith [sq_nonneg (Real.sinh z.re), lt_min hc₁ hc₂]
    nlinarith [norm_nonneg (Complex.cosh z), lt_min hc₁ hc₂]
  · push Not at him
    simp only [poschlTellerSectorDomain, mem_ofPred_eq] at hz
    have hre_gt : Real.pi / (8 * Real.tan α) < |z.re| := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsinh_ge : c₂ ≤ |Real.sinh z.re| := by
      have habs_eq : |Real.sinh z.re| = Real.sinh |z.re| := by
        rcases le_total 0 z.re with hre0 | hre0
        · rw [abs_of_nonneg hre0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hre0)]
        · rw [abs_of_nonpos hre0, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hre0), Real.sinh_neg]
      rw [habs_eq]
      exact Real.sinh_le_sinh.mpr hre_gt.le
    have hsq_ge : (min c₁ c₂) ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
      have hmin : min c₁ c₂ ≤ |Real.sinh z.re| := (min_le_right _ _).trans hsinh_ge
      have habs_sq : |Real.sinh z.re| ^ 2 = Real.sinh z.re ^ 2 := sq_abs _
      nlinarith [sq_nonneg (Real.cos z.im), lt_min hc₁ hc₂]
    nlinarith [norm_nonneg (Complex.cosh z), lt_min hc₁ hc₂]

lemma poschlTellerSectorDomain_subset_poschlTellerDomain {α : ℝ} (hα₀ : 0 < α)
    (hαπ : α < Real.pi / 2) :
    poschlTellerSectorDomain α ⊆ poschlTellerDomain := by
  obtain ⟨c, hc, hbound⟩ := exists_cosh_lower_bound_on_poschlTellerSectorDomain hα₀ hαπ
  intro z hz h0
  have h1 := hbound z hz
  rw [h0, norm_zero] at h1
  linarith

/-- Holomorphic continuation of $Q_l^m(z) = P_l^m(\tanh z)$ (`Eq_Qlm_explicit`, `main.tex:1076`)
to `poschlTellerDomain`:
$$Q_l^m(z) = (-1)^m \cosh^{-m}(z) \, P_l^{(m)}(\tanh z).$$ -/
@[expose] noncomputable def poschlTellerQ (l m : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * (Complex.cosh z) ^ (-(m : ℤ)) *
    Polynomial.aeval (Complex.tanh z)
      ((Polynomial.derivative^[m]) (Polynomial.legendre l))

lemma poschlTellerQ_ofReal (l m : ℕ) (x : ℝ) :
    poschlTellerQ l m (x : ℂ) = (Real.assocLegendre l (m : ℤ) (Real.tanh x) : ℂ) := by
  rw [poschlTellerQ, Real.assocLegendre_natCast, ← Complex.ofReal_cosh, ← Complex.ofReal_tanh]
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1_sub : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_pos.ne']
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have hrpow : (1 - Real.tanh x ^ 2) ^ ((m : ℝ) / 2) = Real.cosh x ^ (-(m : ℤ)) := by
    rw [h1_sub, ← Real.rpow_natCast (Real.cosh x)⁻¹ 2,
      ← Real.rpow_mul (inv_nonneg.mpr hcosh_pos.le),
      show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by ring,
      Real.rpow_natCast, inv_pow, zpow_neg, zpow_natCast]
  rw [hrpow]
  have haeval_real : Polynomial.aeval (algebraMap ℝ ℂ (Real.tanh x))
      ((Polynomial.derivative^[m]) (Polynomial.legendre l)) =
      algebraMap ℝ ℂ (((Polynomial.derivative^[m]) (Polynomial.legendre l)).eval (Real.tanh x)) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (Real.tanh x) _
  simp only [Complex.coe_algebraMap] at haeval_real
  rw [haeval_real]
  push_cast
  ring

private lemma hasDerivAt_tanh_of_cosh_ne_zero {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh (Complex.cosh z ^ (-(2 : ℤ))) z := by
  have heq : Complex.tanh = fun w : ℂ => Complex.sinh w / Complex.cosh w :=
    funext Complex.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hz).congr_deriv ?_
  have hid : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
  rw [zpow_neg, zpow_ofNat]
  field_simp [hz]
  linear_combination hid

private lemma hasDerivAt_aeval_complex (P : ℝ[X]) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Polynomial.aeval w P)
      (Polynomial.aeval z (Polynomial.derivative P)) z := by
  have hsum : ∀ n : ℕ, HasDerivAt
      (fun w : ℂ => ∑ k ∈ Finset.range n, (P.coeff k : ℂ) * w ^ k)
      (∑ k ∈ Finset.range n, (P.coeff k : ℂ) * ((k : ℂ) * z ^ (k - 1))) z := by
    intro n
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((hasDerivAt_pow k z).const_mul (P.coeff k : ℂ))
  have h1 := hsum (P.natDegree + 1)
  have heq1 : (fun w : ℂ => ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * w ^ k) =
      fun w : ℂ => Polynomial.aeval w P := by
    ext w
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [heq1] at h1
  refine h1.congr_deriv ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg_pos
  · rw [Polynomial.natDegree_eq_zero] at hdeg0
    obtain ⟨c, rfl⟩ := hdeg0
    simp
  · have hdeg_der : (Polynomial.derivative P).natDegree + 1 ≤ P.natDegree := by
      have := Polynomial.natDegree_derivative_lt hdeg_pos.ne'
      omega
    have hsum_eq : ∑ k ∈ Finset.range (P.natDegree + 1),
        (P.coeff k : ℂ) * ((k : ℂ) * z ^ (k - 1)) =
        ∑ k ∈ Finset.range P.natDegree,
          ((Polynomial.derivative P).coeff k : ℂ) * z ^ k := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hsum_eq]
    symm
    refine Finset.sum_subset (Finset.range_mono hdeg_der) fun k _ hk_not => ?_
    rw [Finset.mem_range, not_lt] at hk_not
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_not]

/-- First complex derivative of $Q_l^m(z)$ on `poschlTellerDomain`. -/
lemma hasDerivAt_poschlTellerQ (l m : ℕ) {z : ℂ} (hz : z ∈ poschlTellerDomain) :
    HasDerivAt (poschlTellerQ l m)
      ((-1 : ℂ) ^ m * (Complex.cosh z) ^ (-(m : ℤ)) *
        (-(m : ℂ) * Complex.tanh z *
            Polynomial.aeval (Complex.tanh z)
              ((Polynomial.derivative^[m]) (Polynomial.legendre l)) +
          (Complex.cosh z) ^ (-(2 : ℤ)) *
            Polynomial.aeval (Complex.tanh z)
              ((Polynomial.derivative^[m + 1]) (Polynomial.legendre l)))) z := by
  have hcosh : Complex.cosh z ≠ 0 := hz
  let P_m : ℝ[X] := (Polynomial.derivative^[m]) (Polynomial.legendre l)
  have hd_cosh_pow : HasDerivAt (fun w : ℂ => (Complex.cosh w) ^ (-(m : ℤ)))
      ((-(m : ℂ)) * (Complex.cosh z) ^ (-(m : ℤ) - 1) * Complex.sinh z) z := by
    have h := (hasDerivAt_zpow (-(m : ℤ)) (Complex.cosh z) (Or.inl hcosh)).comp z
      (Complex.hasDerivAt_cosh z)
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast] using h
  have hd_poly : HasDerivAt (fun w : ℂ => Polynomial.aeval (Complex.tanh w) P_m)
      (Polynomial.aeval (Complex.tanh z) (Polynomial.derivative P_m) *
        (Complex.cosh z) ^ (-(2 : ℤ))) z :=
    (hasDerivAt_aeval_complex P_m (Complex.tanh z)).comp z (hasDerivAt_tanh_of_cosh_ne_zero hcosh)
  have heq_q : poschlTellerQ l m = fun y : ℂ =>
      (-1 : ℂ) ^ m * ((Complex.cosh y) ^ (-(m : ℤ)) * Polynomial.aeval (Complex.tanh y) P_m) := by
    ext y; simp [poschlTellerQ, P_m, mul_assoc]
  rw [heq_q]
  refine ((hd_cosh_pow.fun_mul hd_poly).const_mul ((-1 : ℂ) ^ m)).congr_deriv ?_
  have hderiv_succ : Polynomial.derivative P_m =
      (Polynomial.derivative^[m + 1]) (Polynomial.legendre l) :=
    (Function.iterate_succ_apply' Polynomial.derivative m (Polynomial.legendre l)).symm
  rw [hderiv_succ]
  have hzpow1 : (Complex.cosh z) ^ (-(m : ℤ) - 1) * Complex.sinh z =
      (Complex.cosh z) ^ (-(m : ℤ)) * Complex.tanh z := by
    rw [zpow_sub₀ hcosh, zpow_one, Complex.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
  linear_combination (-1 : ℂ) ^ m * (-(m : ℂ)) *
    Polynomial.aeval (Complex.tanh z) P_m * hzpow1

lemma differentiableOn_poschlTellerQ (l m : ℕ) :
    DifferentiableOn ℂ (poschlTellerQ l m) poschlTellerDomain :=
  fun _ hz => (hasDerivAt_poschlTellerQ l m hz).differentiableAt.differentiableWithinAt

/-- Second-order ODE satisfied by $Q_l^m(z)$ on `poschlTellerDomain` (`Eq_Q_Differential_equation`,
`main.tex:1068`):
$$(Q_l^m)''(z) + \Big(\frac{l(l+1)}{\cosh^2(z)} - m^2\Big) Q_l^m(z) = 0.$$ -/
theorem poschlTellerQ_ode (l m : ℕ) {z : ℂ} (hz : z ∈ poschlTellerDomain) :
    deriv (deriv (poschlTellerQ l m)) z +
      (((l : ℂ) * (l + 1)) / Complex.cosh z ^ 2 - (m : ℂ) ^ 2) * poschlTellerQ l m z = 0 := by
  have hcosh : Complex.cosh z ≠ 0 := hz
  have hev_deriv : deriv (poschlTellerQ l m) =ᶠ[𝓝 z] fun w : ℂ =>
      -(m : ℂ) * Complex.tanh w * poschlTellerQ l m w -
        (Complex.cosh w) ^ (-(1 : ℤ)) * poschlTellerQ l (m + 1) w := by
    filter_upwards [isOpen_poschlTellerDomain.mem_nhds hz] with w hw
    rw [(hasDerivAt_poschlTellerQ l m hw).deriv]
    dsimp only [poschlTellerQ]
    have hpow_cosh : Complex.cosh w ^ (-(1 : ℤ)) * Complex.cosh w ^ (-((m + 1 : ℕ) : ℤ)) =
        Complex.cosh w ^ (-(m : ℤ)) * Complex.cosh w ^ (-(2 : ℤ)) := by
      rw [← zpow_add₀ hw, ← zpow_add₀ hw]
      congr 1
      omega
    rw [pow_succ (-1 : ℂ) m]
    linear_combination (-1 : ℂ) ^ m * (-1 : ℂ) *
      Polynomial.aeval (Complex.tanh w)
        ((Polynomial.derivative^[m + 1]) (Polynomial.legendre l)) * hpow_cosh
  have hd_tanh : HasDerivAt (fun w : ℂ => -(m : ℂ) * Complex.tanh w * poschlTellerQ l m w)
      (-(m : ℂ) * (Complex.cosh z) ^ (-(2 : ℤ)) * poschlTellerQ l m z +
        (-(m : ℂ) * Complex.tanh z) * deriv (poschlTellerQ l m) z) z := by
    have h1 : HasDerivAt (fun w : ℂ => -(m : ℂ) * Complex.tanh w * poschlTellerQ l m w) _ z :=
      ((hasDerivAt_tanh_of_cosh_ne_zero hcosh).const_mul (-(m : ℂ))).fun_mul
        (hasDerivAt_poschlTellerQ l m hz)
    rwa [← (hasDerivAt_poschlTellerQ l m hz).deriv] at h1
  have hd_cosh_q : HasDerivAt
      (fun w : ℂ => (Complex.cosh w) ^ (-(1 : ℤ)) * poschlTellerQ l (m + 1) w)
      ((-(1 : ℂ) * (Complex.cosh z) ^ (-(1 : ℤ) - 1) * Complex.sinh z) *
          poschlTellerQ l (m + 1) z +
        (Complex.cosh z) ^ (-(1 : ℤ)) * deriv (poschlTellerQ l (m + 1)) z) z := by
    have h1 : HasDerivAt (fun w : ℂ => (Complex.cosh w) ^ (-(1 : ℤ)) * poschlTellerQ l (m + 1) w)
        _ z :=
      ((hasDerivAt_zpow (-(1 : ℤ)) (Complex.cosh z) (Or.inl hcosh)).comp z
        (Complex.hasDerivAt_cosh z)).fun_mul (hasDerivAt_poschlTellerQ l (m + 1) hz)
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_one,
      (hasDerivAt_poschlTellerQ l (m + 1) hz).deriv] using h1
  have hd2 : HasDerivAt (deriv (poschlTellerQ l m))
      ((-(m : ℂ) * (Complex.cosh z) ^ (-(2 : ℤ)) * poschlTellerQ l m z +
        (-(m : ℂ) * Complex.tanh z) * deriv (poschlTellerQ l m) z) -
        ((-(1 : ℂ) * (Complex.cosh z) ^ (-(1 : ℤ) - 1) * Complex.sinh z) *
            poschlTellerQ l (m + 1) z +
          (Complex.cosh z) ^ (-(1 : ℤ)) * deriv (poschlTellerQ l (m + 1)) z)) z := by
    have hsub : HasDerivAt (fun w : ℂ => -(m : ℂ) * Complex.tanh w * poschlTellerQ l m w -
        (Complex.cosh w) ^ (-(1 : ℤ)) * poschlTellerQ l (m + 1) w) _ z :=
      hd_tanh.sub hd_cosh_q
    exact hsub.congr_of_eventuallyEq hev_deriv
  rw [hd2.deriv, (hasDerivAt_poschlTellerQ l m hz).deriv,
    (hasDerivAt_poschlTellerQ l (m + 1) hz).deriv]
  have h1_tanh : 1 - Complex.tanh z ^ 2 = (Complex.cosh z) ^ (-(2 : ℤ)) := by
    rw [Complex.tanh_eq_sinh_div_cosh, zpow_neg, zpow_ofNat]
    have hid : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
    field_simp [hcosh]
    linear_combination hid
  have h_tanh_def : Complex.tanh z = Complex.sinh z * (Complex.cosh z)⁻¹ := by
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  have h_sinh_sq : Complex.sinh z ^ 2 = Complex.cosh z ^ 2 - 1 := by
    linear_combination -(Complex.cosh_sq_sub_sinh_sq z)
  have hodeC : (1 - Complex.tanh z ^ 2) *
        Polynomial.aeval (Complex.tanh z)
          ((Polynomial.derivative^[m + 2]) (Polynomial.legendre l)) -
      2 * ((m : ℂ) + 1) * Complex.tanh z *
        Polynomial.aeval (Complex.tanh z)
          ((Polynomial.derivative^[m + 1]) (Polynomial.legendre l)) +
      (((l : ℂ) - m) * ((l : ℂ) + m + 1)) *
        Polynomial.aeval (Complex.tanh z)
          ((Polynomial.derivative^[m]) (Polynomial.legendre l)) = 0 := by
    have hpoly := congr_arg (Polynomial.aeval (Complex.tanh z))
      (Polynomial.iterate_derivative_legendre_ode l m)
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
      Polynomial.aeval_C, map_zero, Complex.coe_algebraMap, Int.cast_natCast,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one] using hpoly
  rw [h1_tanh] at hodeC
  dsimp only [poschlTellerQ]
  rw [pow_succ (-1 : ℂ) m, show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega,
    show (-(1 : ℤ) - 1 : ℤ) = -(2 : ℤ) by omega, Nat.cast_add, Nat.cast_one,
    zpow_sub₀ hcosh, zpow_one, zpow_neg, zpow_ofNat, h_tanh_def] at *
  set f₀ := Polynomial.aeval (Complex.sinh z * (Complex.cosh z)⁻¹)
    ((Polynomial.derivative^[m]) (Polynomial.legendre l))
  set f₁ := Polynomial.aeval (Complex.sinh z * (Complex.cosh z)⁻¹)
    ((Polynomial.derivative^[m + 1]) (Polynomial.legendre l))
  set f₂ := Polynomial.aeval (Complex.sinh z * (Complex.cosh z)⁻¹)
    ((Polynomial.derivative^[m + 2]) (Polynomial.legendre l))
  rw [zpow_neg_one] at *
  field_simp [hcosh] at hodeC ⊢
  linear_combination (-1 : ℂ) ^ m * (Complex.cosh z) ^ (-(m : ℤ)) * hodeC +
    (-1 : ℂ) ^ m * (Complex.cosh z) ^ (-(m : ℤ)) * Complex.cosh z ^ 2 * (m : ℂ) ^ 2 * f₀ *
      h_sinh_sq

/-- Exponential growth bound `Eq_Q_bound` (`main.tex:1107`) for $Q_l^m$ on
`poschlTellerSectorDomain α`. -/
theorem norm_poschlTellerQ_le (l m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ poschlTellerSectorDomain α,
      ‖poschlTellerQ l m z‖ ≤ A * Real.exp (B * ‖z‖) := by
  obtain ⟨c, hc, hcosh_lb⟩ := exists_cosh_lower_bound_on_poschlTellerSectorDomain hα₀ hαπ
  let P_m : ℝ[X] := (Polynomial.derivative^[m]) (Polynomial.legendre l)
  let M_poly : ℝ := ∑ k ∈ Finset.range (P_m.natDegree + 1), |P_m.coeff k|
  have hsinh_ub : ∀ z : ℂ, ‖Complex.sinh z‖ ≤ Real.exp ‖z‖ := by
    intro z
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    have h1 : ‖Complex.exp z - Complex.exp (-z)‖ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ :=
      norm_sub_le _ _
    rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h1
    have hre1 : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
    have hre2 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    have he1 : Real.exp z.re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre1
    have he2 : Real.exp (-z.re) ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre2
    linarith
  let K : ℝ := max 1 c⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have htanh_ub : ∀ z ∈ poschlTellerSectorDomain α, ‖Complex.tanh z‖ ≤ K * Real.exp ‖z‖ := by
    intro z hz
    rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
    have hcl := hcosh_lb z hz
    have h1 : ‖Complex.sinh z‖ / ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ / c :=
      div_le_div₀ (Real.exp_nonneg _) (hsinh_ub z) hc hcl
    have h2 : Real.exp ‖z‖ / c = c⁻¹ * Real.exp ‖z‖ := by ring
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  let d : ℕ := P_m.natDegree
  refine ⟨c⁻¹ ^ m * (M_poly * K ^ d), (d : ℝ), by positivity, by positivity, fun z hz => ?_⟩
  rw [poschlTellerQ, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    zpow_neg, zpow_natCast, norm_inv, norm_pow]
  have hinv_cosh : (‖Complex.cosh z‖ ^ m)⁻¹ ≤ c⁻¹ ^ m := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hc (hcosh_lb z hz)) m
  have haeval_ub : ‖Polynomial.aeval (Complex.tanh z) P_m‖ ≤
      M_poly * K ^ d * Real.exp ((d : ℝ) * ‖z‖) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    calc
      ‖∑ k ∈ Finset.range (d + 1), algebraMap ℝ ℂ (P_m.coeff k) * Complex.tanh z ^ k‖
        ≤ ∑ k ∈ Finset.range (d + 1),
            ‖algebraMap ℝ ℂ (P_m.coeff k) * Complex.tanh z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            |P_m.coeff k| * (K ^ d * Real.exp ((d : ℝ) * ‖z‖)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
          have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow1 : ‖Complex.tanh z‖ ^ k ≤ (K * Real.exp ‖z‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) (htanh_ub z hz) k
          have hpow2 : (K * Real.exp ‖z‖) ^ k = K ^ k * Real.exp ((k : ℝ) * ‖z‖) := by
            rw [mul_pow, ← Real.exp_nat_mul]
          have hK_pow : K ^ k ≤ K ^ d := pow_le_pow_right₀ hK hk_le
          have hexp_le : Real.exp ((k : ℝ) * ‖z‖) ≤ Real.exp ((d : ℝ) * ‖z‖) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (norm_nonneg _)
          have hterm : ‖Complex.tanh z‖ ^ k ≤ K ^ d * Real.exp ((d : ℝ) * ‖z‖) := by
            rw [hpow2] at hpow1
            exact hpow1.trans (mul_le_mul hK_pow hexp_le (Real.exp_nonneg _) (by positivity))
          exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
      _ = M_poly * K ^ d * Real.exp ((d : ℝ) * ‖z‖) := by
          rw [← Finset.sum_mul]; ring
  calc
    (‖Complex.cosh z‖ ^ m)⁻¹ *
        ‖Polynomial.aeval (Complex.tanh z)
          ((Polynomial.derivative^[m]) (Polynomial.legendre l))‖
      ≤ c⁻¹ ^ m * (M_poly * K ^ d * Real.exp ((d : ℝ) * ‖z‖)) :=
        mul_le_mul hinv_cosh haeval_ub (norm_nonneg _) (by positivity)
    _ = c⁻¹ ^ m * (M_poly * K ^ d) * Real.exp ((d : ℝ) * ‖z‖) := by ring

/-- The auxiliary kernel $R(t, z)$ (`Eq_R`, `main.tex:1064`) for the Pöschl–Teller Green's
function:
$$R(t, z) \coloneqq e^z \Lambda\!\left(\frac{z}{2\sqrt{it}} - \sqrt{it}\right) -
e^{-z} \Lambda\!\left(\frac{z}{2\sqrt{it}} + \sqrt{it}\right)$$
for $t > 0$ and $z \in \mathbb{C}$. -/
@[expose] noncomputable def poschlTellerR (t : ℝ) (z : ℂ) : ℂ :=
  let s : ℂ := Complex.sqrt (Complex.I * (t : ℂ))
  Complex.exp z * erfcModified (z / (2 * s) - s) -
    Complex.exp (-z) * erfcModified (z / (2 * s) + s)

/-- Defining equation for `poschlTellerR`. -/
theorem poschlTellerR_def (t : ℝ) (z : ℂ) :
    poschlTellerR t z =
      Complex.exp z * erfcModified (z / (2 * Complex.sqrt (Complex.I * (t : ℂ))) -
          Complex.sqrt (Complex.I * (t : ℂ))) -
        Complex.exp (-z) * erfcModified (z / (2 * Complex.sqrt (Complex.I * (t : ℂ))) +
          Complex.sqrt (Complex.I * (t : ℂ))) :=
  rfl

private lemma sqrt_I_mul_sq (t : ℝ) :
    Complex.sqrt (Complex.I * (t : ℂ)) ^ 2 = Complex.I * (t : ℂ) :=
  Complex.sq_sqrt _

private lemma sqrt_I_mul_ne_zero {t : ℝ} (ht : 0 < t) :
    Complex.sqrt (Complex.I * (t : ℂ)) ≠ 0 := by
  intro h0
  have hsq := sqrt_I_mul_sq t
  rw [h0, zero_pow two_ne_zero] at hsq
  have hne : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  exact hne hsq.symm

/-- Exact $z$-derivative of `poschlTellerR t z` (`Eq_R_derivatives`, `main.tex:1081`):
$$\frac{\partial}{\partial z} R(t, z) = \frac{z}{2it} R(t, z) -
\frac{2}{\sqrt{i\pi t}} \sinh(z).$$ -/
theorem hasDerivAt_poschlTellerR_z {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w : ℂ => poschlTellerR t w)
      (z / (2 * Complex.I * (t : ℂ)) * poschlTellerR t z -
        (2 / (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) *
          Complex.sinh z) z := by
  set s : ℂ := Complex.sqrt (Complex.I * (t : ℂ))
  have hs : s ≠ 0 := sqrt_I_mul_ne_zero ht
  have hs_sq : s ^ 2 = Complex.I * (t : ℂ) := sqrt_I_mul_sq t
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd_arg1 : HasDerivAt (fun w : ℂ => w / (2 * s) - s) ((2 * s)⁻¹) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (2 * s)).sub_const s
  have hd_arg2 : HasDerivAt (fun w : ℂ => w / (2 * s) + s) ((2 * s)⁻¹) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (2 * s)).add_const s
  have hd1 := (Complex.hasDerivAt_exp z).fun_mul
    ((hasDerivAt_erfcModified (z / (2 * s) - s)).comp z hd_arg1)
  have hd2 := ((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).fun_mul
    ((hasDerivAt_erfcModified (z / (2 * s) + s)).comp z hd_arg2)
  refine (hd1.sub hd2).congr_deriv ?_
  dsimp only [poschlTellerR, Function.comp_def]
  rw [Complex.sinh]
  have h1 : Complex.exp z * erfcModified (z / (2 * s) - s) +
      Complex.exp z * ((2 * (z / (2 * s) - s) * erfcModified (z / (2 * s) - s) -
        (2 / Real.sqrt Real.pi : ℂ)) * (2 * s)⁻¹) =
      z / (2 * s ^ 2) * (Complex.exp z * erfcModified (z / (2 * s) - s)) -
        Complex.exp z / (s * (Real.sqrt Real.pi : ℂ)) := by
    field_simp [hs, hpi]
    ring
  have h2 : Complex.exp (-z) * (-1) * erfcModified (z / (2 * s) + s) +
      Complex.exp (-z) * ((2 * (z / (2 * s) + s) * erfcModified (z / (2 * s) + s) -
        (2 / Real.sqrt Real.pi : ℂ)) * (2 * s)⁻¹) =
      z / (2 * s ^ 2) * (Complex.exp (-z) * erfcModified (z / (2 * s) + s)) -
        Complex.exp (-z) / (s * (Real.sqrt Real.pi : ℂ)) := by
    field_simp [hs, hpi]
    ring
  have hdiff : Complex.exp z * erfcModified (z / (2 * s) - s) +
      Complex.exp z * ((2 * (z / (2 * s) - s) * erfcModified (z / (2 * s) - s) -
        (2 / Real.sqrt Real.pi : ℂ)) * (2 * s)⁻¹) -
      (Complex.exp (-z) * (-1) * erfcModified (z / (2 * s) + s) +
        Complex.exp (-z) * ((2 * (z / (2 * s) + s) * erfcModified (z / (2 * s) + s) -
          (2 / Real.sqrt Real.pi : ℂ)) * (2 * s)⁻¹)) =
      z / (2 * s ^ 2) *
          (Complex.exp z * erfcModified (z / (2 * s) - s) -
            Complex.exp (-z) * erfcModified (z / (2 * s) + s)) -
        2 / (s * (Real.sqrt Real.pi : ℂ)) *
          ((Complex.exp z - Complex.exp (-z)) / 2) := by
    linear_combination h1 - h2
  rw [hdiff, hs_sq]
  ring

end Papers.arxiv_2102_11795
