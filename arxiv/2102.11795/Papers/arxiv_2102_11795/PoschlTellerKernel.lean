module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.PoschlTellerSpecial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Complex.Sqrt

/-!
# Analytical Identities and Bounds for the Pöschl–Teller Auxiliary Kernel

This module establishes the analytical identities and uniform estimates for the auxiliary kernel
$R(t, z)$ and the modified error function $\Lambda(w)$ required in Section 5 (`EXAMP`,
paragraph (IV)) of Aharonov, Behrndt, Colombo, and Schlosser (`arXiv:2102.11795`):

* `erfcModified_neg_add` and `poschlTellerR_neg`: Reflection formula for $\Lambda(w)$ and even
  symmetry $R(t, -z) = R(t, z)$ for $t > 0$.
* `sqrt_I_mul_ofReal_right`, `hasDerivAt_sqrt_I_mul`, and `hasDerivAt_poschlTellerR_t`: Exact
  $t$-derivative of $R(t, z)$ (`Eq_R_derivatives`, `main.tex:1082`).
* `erfcModified_eq_integral`, `norm_erfcModified_le_ofReal_re`, `erfcModified_real_anti`, and
  `norm_poschlTellerR_le`: Integral representation, modulus bound, real monotonicity of
  $\Lambda(w)$, and the uniform complex bound
  $|R(t, z)| \le 2 \Lambda(-\sqrt{t}/\sqrt{2}) e^{|\mathrm{Re}\, z|}$ (`Eq_R_bound`,
  `main.tex:1111`).

## Source correspondence

* `Eq_R_derivatives` (`main.tex:1082`): `hasDerivAt_poschlTellerR_t`.
* `Eq_R_bound` (`main.tex:1111`): `norm_poschlTellerR_le`.
* Even symmetry (`main.tex:1113`): `poschlTellerR_neg`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology

/-! ### Even symmetry, $t$-derivative, and uniform bound for $R(t, z)$ -/

lemma erfcModified_neg_add (w : ℂ) :
    erfcModified (-w) + erfcModified w = 2 * Complex.exp (w ^ 2) := by
  rw [erfcModified_def, erfcModified_def, neg_sq, Complex.erf_neg]
  ring

/-- Even symmetry $R(t, -z) = R(t, z)$ for $t \ne 0$ (`main.tex:1113`). -/
theorem poschlTellerR_neg {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    poschlTellerR t (-z) = poschlTellerR t z := by
  rw [poschlTellerR_def, poschlTellerR_def]
  set s : ℂ := Complex.sqrt (Complex.I * (t : ℂ))
  have hs : s ≠ 0 := by
    intro h0
    have hsq : s ^ 2 = Complex.I * (t : ℂ) := Complex.sq_sqrt _
    rw [h0, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht) hsq.symm
  have hu1 : -z / (2 * s) - s = -(z / (2 * s) + s) := by ring
  have hu2 : -z / (2 * s) + s = -(z / (2 * s) - s) := by ring
  rw [neg_neg, hu1, hu2]
  have h1 := erfcModified_neg_add (z / (2 * s) + s)
  have h2 := erfcModified_neg_add (z / (2 * s) - s)
  have hexp_eq : Complex.exp (-z) * Complex.exp ((z / (2 * s) + s) ^ 2) =
      Complex.exp z * Complex.exp ((z / (2 * s) - s) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hs]
    ring
  linear_combination Complex.exp (-z) * h1 - Complex.exp z * h2 + 2 * hexp_eq

/-- Explicit representation $\sqrt{it} = \sqrt{i}\sqrt{t} = \frac{1+i}{\sqrt{2}}\sqrt{t}$ for
$t \ge 0$. -/
lemma sqrt_I_mul_ofReal_right {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (Complex.I * (t : ℂ)) = Complex.sqrt Complex.I * (Real.sqrt t : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_I]
    have hnorm : ‖Complex.I * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
    have him : (Complex.I * (t : ℂ)).im = t := by simp
    rw [hnorm, hre, him]
    simp only [ht_pos.le, ↓reduceIte, add_zero, sub_zero]
    have hdiv : Real.sqrt (t / 2) = Real.sqrt (2⁻¹) * Real.sqrt t := by
      rw [div_eq_mul_inv, Real.sqrt_mul ht_pos.le, mul_comm]
    rw [hdiv]
    push_cast
    ring

lemma hasDerivAt_sqrt_I_mul {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => Complex.sqrt (Complex.I * (τ : ℂ)))
      (Complex.sqrt (Complex.I * (t : ℂ)) / (2 * (t : ℂ))) t := by
  have hev : (fun τ : ℝ => Complex.sqrt (Complex.I * (τ : ℂ))) =ᶠ[𝓝 t]
      fun τ : ℝ => Complex.sqrt Complex.I * (Real.sqrt τ : ℂ) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact sqrt_I_mul_ofReal_right hτ.le
  have hd : HasDerivAt (fun τ : ℝ => Complex.sqrt Complex.I * (Real.sqrt τ : ℂ))
      (Complex.sqrt Complex.I * (((1 / (2 * Real.sqrt t) : ℝ) : ℂ))) t :=
    ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp).const_mul (Complex.sqrt Complex.I)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sqrt_I_mul_ofReal_right ht.le]
  have hsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht.le
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [hs_ne, ht_ne]
  rw [hsq]

/-- Exact $t$-derivative of `poschlTellerR t z` (`Eq_R_derivatives`, `main.tex:1082`):
$$\frac{\partial}{\partial t} R(t, z) =
  i\Big(1 + \frac{z^2}{4t^2}\Big) R(t, z) +
  \frac{z \sinh(z)}{t \sqrt{i\pi t}} + \frac{2i \cosh(z)}{\sqrt{i\pi t}}.$$ -/
theorem hasDerivAt_poschlTellerR_t {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun τ : ℝ => poschlTellerR τ z)
      (Complex.I * (1 + z ^ 2 / (4 * (t : ℂ) ^ 2)) * poschlTellerR t z +
        z * Complex.sinh z /
          ((t : ℂ) * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
        2 * Complex.I * Complex.cosh z /
          (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) t := by
  let Sfn : ℝ → ℂ := fun τ => Complex.sqrt (Complex.I * (τ : ℂ))
  set s : ℂ := Sfn t
  have hs_sq : s ^ 2 = Complex.I * (t : ℂ) := Complex.sq_sqrt _
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs_ne : s ≠ 0 := by
    intro h0
    have := hs_sq
    rw [h0, zero_pow two_ne_zero] at this
    exact mul_ne_zero Complex.I_ne_zero ht_ne this.symm
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd_s : HasDerivAt Sfn (s / (2 * (t : ℂ))) t := hasDerivAt_sqrt_I_mul ht
  have hd_inv : HasDerivAt (fun τ : ℝ => z / (2 * Sfn τ)) (-z / (4 * (t : ℂ) * s)) t := by
    have h2s : HasDerivAt (fun τ : ℝ => 2 * Sfn τ) (s / (t : ℂ)) t :=
      (hd_s.const_mul 2).congr_deriv (by field_simp [ht_ne])
    refine ((hasDerivAt_const t z).div h2s (mul_ne_zero two_ne_zero hs_ne)).congr_deriv ?_
    change (0 * (2 * s) - z * (s / (t : ℂ))) / (2 * s) ^ 2 = -z / (4 * (t : ℂ) * s)
    field_simp [ht_ne, hs_ne]
    ring
  have hd_u1 : HasDerivAt (fun τ : ℝ => z / (2 * Sfn τ) - Sfn τ)
      (-z / (4 * (t : ℂ) * s) - s / (2 * (t : ℂ))) t := hd_inv.sub hd_s
  have hd_u2 : HasDerivAt (fun τ : ℝ => z / (2 * Sfn τ) + Sfn τ)
      (-z / (4 * (t : ℂ) * s) + s / (2 * (t : ℂ))) t := hd_inv.add hd_s
  have hd1 := ((hasDerivAt_erfcModified (z / (2 * s) - s)).comp t hd_u1).const_mul (Complex.exp z)
  have hd2 := ((hasDerivAt_erfcModified (z / (2 * s) + s)).comp t hd_u2).const_mul
    (Complex.exp (-z))
  refine (hd1.sub hd2).congr_deriv ?_
  rw [poschlTellerR_def]
  change Complex.exp z *
        ((2 * (z / (2 * s) - s) * erfcModified (z / (2 * s) - s) -
          (2 / Real.sqrt Real.pi : ℂ)) * (-z / (4 * (t : ℂ) * s) - s / (2 * (t : ℂ)))) -
      Complex.exp (-z) *
        ((2 * (z / (2 * s) + s) * erfcModified (z / (2 * s) + s) -
          (2 / Real.sqrt Real.pi : ℂ)) * (-z / (4 * (t : ℂ) * s) + s / (2 * (t : ℂ)))) =
    Complex.I * (1 + z ^ 2 / (4 * (t : ℂ) ^ 2)) *
        (Complex.exp z * erfcModified (z / (2 * s) - s) -
          Complex.exp (-z) * erfcModified (z / (2 * s) + s)) +
      z * Complex.sinh z / ((t : ℂ) * (s * (Real.sqrt Real.pi : ℂ))) +
      2 * Complex.I * Complex.cosh z / (s * (Real.sqrt Real.pi : ℂ))
  set L1 : ℂ := erfcModified (z / (2 * s) - s)
  set L2 : ℂ := erfcModified (z / (2 * s) + s)
  rw [Complex.sinh, Complex.cosh]
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs3 : s ^ 3 = Complex.I * (t : ℂ) * s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = Complex.I * (t : ℂ) * s := by rw [hs_sq]
  have hs4 : s ^ 4 = -(t : ℂ) ^ 2 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Complex.I * (t : ℂ)) ^ 2 := by rw [hs_sq]
      _ = -(t : ℂ) ^ 2 := by linear_combination (t : ℂ) ^ 2 * hIsq
  field_simp [ht_ne, hs_ne, hpi_ne]
  linear_combination
    -2 * z ^ 2 * Complex.I * (Real.sqrt Real.pi : ℂ) *
        (Complex.exp z * L1 - Complex.exp (-z) * L2) * hs_sq -
    2 * (t : ℂ) * z ^ 2 * (Real.sqrt Real.pi : ℂ) *
        (Complex.exp z * L1 - Complex.exp (-z) * L2) * hIsq -
    8 * (t : ℂ) ^ 2 * (Real.sqrt Real.pi : ℂ) *
        (Complex.exp z * L1 - Complex.exp (-z) * L2) * Complex.I * hs_sq +
    8 * (t : ℂ) * (Complex.exp z + Complex.exp (-z)) * hs3 -
    8 * (t : ℂ) ^ 3 * (Real.sqrt Real.pi : ℂ) *
        (Complex.exp z * L1 - Complex.exp (-z) * L2) * hIsq +
    8 * (t : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Complex.exp z * L1 - Complex.exp (-z) * L2) * hs4

private lemma integrableOn_exp_neg_sq_add_lin (R : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2 + 2 * R * u)) (Ioi 0) := by
  have heq : (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2 + 2 * R * u)) =
      fun u : ℝ => Real.exp (2 * R ^ 2) * Real.exp (-(1 / 2 : ℝ) * (u - 2 * R) ^ 2) := by
    ext u
    rw [← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
    (2 * R)).const_mul (Real.exp (2 * R ^ 2))).integrableOn

private lemma integrableOn_two_mul_exp_neg_sq_add_lin (R : ℝ) :
    IntegrableOn (fun u : ℝ => (2 * u) * Real.exp (-u ^ 2 + 2 * R * u)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_sq_add_lin R).const_mul 4).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h2u : 2 * u ≤ 4 * Real.exp ((1 / 2 : ℝ) * u ^ 2) := by
    have hexp := Real.add_one_le_exp ((1 / 2 : ℝ) * u ^ 2)
    have hquad : 2 * u ≤ 4 * ((1 / 2 : ℝ) * u ^ 2 + 1) := by
      nlinarith [sq_nonneg (u - 1 / 2)]
    linarith
  calc
    2 * u * Real.exp (-u ^ 2 + 2 * R * u)
      ≤ 4 * Real.exp ((1 / 2 : ℝ) * u ^ 2) * Real.exp (-u ^ 2 + 2 * R * u) :=
        mul_le_mul_of_nonneg_right h2u (Real.exp_nonneg _)
    _ = 4 * (Real.exp ((1 / 2 : ℝ) * u ^ 2) * Real.exp (-u ^ 2 + 2 * R * u)) := by ring
    _ = 4 * Real.exp (-(1 / 2 : ℝ) * u ^ 2 + 2 * R * u) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma ofReal_setIntegral_Ioi_eq (f : ℝ → ℝ) :
    ((∫ u in Ioi (0 : ℝ), f u : ℝ) : ℂ) = ∫ u in Ioi (0 : ℝ), (f u : ℂ) :=
  (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := f)).symm

/-- Integral representation $\Lambda(w) = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-u^2 - 2uw}\,du$
for every $w \in \mathbb{C}$. -/
theorem erfcModified_eq_integral (w : ℂ) :
    erfcModified w =
      (2 / Real.sqrt Real.pi : ℂ) *
        ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * w) := by
  let J : ℂ → ℂ := fun z =>
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * z)
  have hJ_int : ∀ z : ℂ,
      IntegrableOn (fun u : ℝ => Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * z)) (Ioi 0) := by
    intro z
    refine (integrableOn_exp_neg_sq_add_lin ‖z‖).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * z).re = -u ^ 2 - 2 * u * z.re := by
      simp [sq]
    rw [hre]
    have hzre : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    nlinarith [sq_nonneg u]
  have hJ_holo : Differentiable ℂ J := by
    intro z
    let R : ℝ := ‖z‖ + 1
    have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simp [R])
    let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
      (F := fun ζ (u : ℝ) => Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * ζ))
      (F' := fun ζ (u : ℝ) => (-2 * (u : ℂ)) * Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * ζ))
      (bound := fun u : ℝ => (2 * u) * Real.exp (-u ^ 2 + 2 * R * u))
      hball
      (Eventually.of_forall fun _ => by fun_prop)
      (hJ_int z)
      (by fun_prop)
      ?_
      (integrableOn_two_mul_exp_neg_sq_add_lin R)
      ?_).2
    · exact hd.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu ζ hζ
      have hu_pos : 0 < u := hu
      have hζ_norm : ‖ζ‖ < R := by simpa [Metric.mem_ball] using hζ
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hu_pos.le, Complex.norm_exp]
      gcongr
      have hre : (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * ζ).re = -u ^ 2 - 2 * u * ζ.re := by
        simp [sq]
      rw [hre]
      have hζre : -ζ.re ≤ R := ((neg_le_abs _).trans (Complex.abs_re_le_norm ζ)).trans hζ_norm.le
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ ζ _
      have hlin : HasDerivAt (fun ξ : ℂ => -(u : ℂ) ^ 2 - 2 * (u : ℂ) * ξ) (-2 * (u : ℂ)) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (2 * (u : ℂ))).const_sub (-(u : ℂ) ^ 2)
      exact hlin.cexp.congr_deriv (by ring)
  let G : ℂ → ℂ := fun z => (2 / Real.sqrt Real.pi : ℂ) * J z
  have hG_holo : Differentiable ℂ G := hJ_holo.const_mul _
  have hreal : ∀ x : ℝ, erfcModified (x : ℂ) = G (x : ℂ) := by
    intro x
    have hint := integral_exp_neg_quad_add_lin zero_lt_one (-2 * x)
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hcast : ((∫ y in Ioi (0 : ℝ), Real.exp (-1 * y ^ 2 + (-2 * x) * y) : ℝ) : ℂ) =
        J (x : ℂ) := by
      dsimp only [J]
      rw [ofReal_setIntegral_Ioi_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hcast, Real.sqrt_one, mul_one, show -(-2 * x) / 2 = x by ring, ofReal_one] at hint
    dsimp only [G]
    rw [hint]
    field_simp [hpi_ne]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), erfcModified z = G z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hr_sub ?_, ?_⟩, hreal (r / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · simp [hr_pos.ne']
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (differentiable_erfcModified.differentiableOn.analyticOnNhd isOpen_univ)
    (hG_holo.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (mem_univ 0) hfreq (mem_univ w)

/-- Pointwise modulus bound $|\Lambda(w)| \le \Lambda(\mathrm{Re}\, w)$ on $\mathbb{C}$
(cited from `[ABCS20, Lemma 2.1]`). -/
theorem norm_erfcModified_le_ofReal_re (w : ℂ) :
    ‖erfcModified w‖ ≤ Real.exp (w.re ^ 2) * TauCeti.Real.erfc w.re := by
  have hpos_rhs : 0 ≤ Real.exp (w.re ^ 2) * TauCeti.Real.erfc w.re :=
    mul_nonneg (Real.exp_nonneg _) (TauCeti.Real.erfc_pos w.re).le
  have hrhs_eq : Real.exp (w.re ^ 2) * TauCeti.Real.erfc w.re =
      ‖erfcModified (w.re : ℂ)‖ := by
    rw [erfcModified_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos_rhs]
  rw [hrhs_eq, erfcModified_eq_integral w, erfcModified_eq_integral (w.re : ℂ),
    norm_mul, norm_mul]
  gcongr
  have heq_re : (∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * (w.re : ℂ))) =
      ((∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - 2 * u * w.re) : ℝ) : ℂ) := by
    rw [ofReal_setIntegral_Ioi_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [heq_re, Complex.norm_real,
    Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun u _ => Real.exp_nonneg _)]
  calc
    ‖∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * w)‖
      ≤ ∫ u in Ioi (0 : ℝ), ‖Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * w)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - 2 * u * w.re) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        rw [Complex.norm_exp]
        congr 1
        simp [sq]

/-- Monotonicity: $x \mapsto e^{x^2} \mathrm{erfc}(x)$ is antitone on $\mathbb{R}$. -/
theorem erfcModified_real_anti :
    Antitone (fun x : ℝ => Real.exp (x ^ 2) * TauCeti.Real.erfc x) := by
  intro x y hxy
  dsimp only
  have hcast : ∀ r : ℝ,
      Real.exp (r ^ 2) * TauCeti.Real.erfc r =
        (2 / Real.sqrt Real.pi) * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - 2 * u * r) := by
    intro r
    have hc := erfcModified_eq_integral (r : ℂ)
    rw [erfcModified_ofReal] at hc
    have heq : (∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) ^ 2 - 2 * (u : ℂ) * (r : ℂ))) =
        ((∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - 2 * u * r) : ℝ) : ℂ) := by
      rw [ofReal_setIntegral_Ioi_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [heq] at hc
    exact Complex.ofReal_injective (by simpa using hc)
  rw [hcast x, hcast y]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : ∀ r : ℝ, IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 - 2 * u * r)) (Ioi 0) := by
    intro r
    refine (integrableOn_exp_neg_sq_add_lin |r|).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have : -r ≤ |r| := neg_le_abs _
    nlinarith [sq_nonneg u]
  refine setIntegral_mono_on (hint y) (hint x) measurableSet_Ioi fun u hu => ?_
  have hu_pos : 0 < u := hu
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Uniform exponential bound on `poschlTellerR` (`Eq_R_bound`, `main.tex:1111`):
$$|R(t, z)| \le 2 \Lambda\!\left(-\frac{\sqrt{t}}{\sqrt{2}}\right) e^{|\mathrm{Re}\, z|},
  \qquad t > 0,\; z \in \mathbb{C}.$$ -/
theorem norm_poschlTellerR_le {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖poschlTellerR t z‖ ≤
      2 * (Real.exp ((-Real.sqrt t / Real.sqrt 2) ^ 2) *
        TauCeti.Real.erfc (-Real.sqrt t / Real.sqrt 2)) * Real.exp |z.re| := by
  have hmain : ∀ w : ℂ, 0 ≤ w.re + w.im →
      ‖poschlTellerR t w‖ ≤
        2 * (Real.exp ((-Real.sqrt t / Real.sqrt 2) ^ 2) *
          TauCeti.Real.erfc (-Real.sqrt t / Real.sqrt 2)) * Real.exp |w.re| := by
    intro w hw
    rw [poschlTellerR_def]
    set s : ℂ := Complex.sqrt (Complex.I * (t : ℂ))
    have hs_eq : s = ((Real.sqrt 2)⁻¹ * Real.sqrt t : ℝ) +
        Complex.I * ((Real.sqrt 2)⁻¹ * Real.sqrt t : ℝ) := by
      have h1 : s = Complex.sqrt Complex.I * (Real.sqrt t : ℂ) := sqrt_I_mul_ofReal_right ht.le
      rw [h1, Complex.sqrt_I, Real.sqrt_inv]
      push_cast; ring
    have hs_re : s.re = Real.sqrt t / Real.sqrt 2 := by
      rw [hs_eq]
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, sub_zero,
        add_zero]
      ring
    have hdiv : w / (2 * s) =
        ((w.re + w.im) / (2 * Real.sqrt (2 * t)) : ℝ) +
          Complex.I * ((w.im - w.re) / (2 * Real.sqrt (2 * t)) : ℝ) := by
      have ht2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hst_ne : (Real.sqrt t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      have hsqrt_mul : Real.sqrt (2 * t) = Real.sqrt 2 * Real.sqrt t :=
        Real.sqrt_mul zero_le_two t
      have hw_split : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im w).symm
      rw [hsqrt_mul, hs_eq]
      conv_lhs => rw [hw_split]
      push_cast
      have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
        intro h0
        have := congr_arg Complex.im h0
        simp at this
      field_simp [ht2_ne, hst_ne, h1I_ne]
      linear_combination
        ((w.re : ℂ) + Complex.I * (w.im : ℂ)) * hsq2 +
        ((w.re : ℂ) - (w.im : ℂ)) * hIsq
    have hre1 : -Real.sqrt t / Real.sqrt 2 ≤ (w / (2 * s) - s).re := by
      rw [sub_re, hdiv, hs_re]
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, sub_zero,
        add_zero]
      have hnonneg : 0 ≤ (w.re + w.im) / (2 * Real.sqrt (2 * t)) :=
        div_nonneg hw (by positivity)
      have heq_neg : -Real.sqrt t / Real.sqrt 2 = -(Real.sqrt t / Real.sqrt 2) := neg_div _ _
      linarith
    have hre2 : -Real.sqrt t / Real.sqrt 2 ≤ (w / (2 * s) + s).re := by
      rw [add_re, hdiv, hs_re]
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, sub_zero,
        add_zero]
      have hnonneg : 0 ≤ (w.re + w.im) / (2 * Real.sqrt (2 * t)) :=
        div_nonneg hw (by positivity)
      have hpos_s : 0 ≤ Real.sqrt t / Real.sqrt 2 := by positivity
      have heq_neg : -Real.sqrt t / Real.sqrt 2 = -(Real.sqrt t / Real.sqrt 2) := neg_div _ _
      linarith
    let M : ℝ := Real.exp ((-Real.sqrt t / Real.sqrt 2) ^ 2) *
      TauCeti.Real.erfc (-Real.sqrt t / Real.sqrt 2)
    have hL1 : ‖erfcModified (w / (2 * s) - s)‖ ≤ M :=
      (norm_erfcModified_le_ofReal_re _).trans (erfcModified_real_anti hre1)
    have hL2 : ‖erfcModified (w / (2 * s) + s)‖ ≤ M :=
      (norm_erfcModified_le_ofReal_re _).trans (erfcModified_real_anti hre2)
    have he1 : ‖Complex.exp w‖ ≤ Real.exp |w.re| := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (le_abs_self w.re)
    have he2 : ‖Complex.exp (-w)‖ ≤ Real.exp |w.re| := by
      rw [Complex.norm_exp, neg_re]
      exact Real.exp_le_exp.mpr (neg_le_abs w.re)
    calc
      ‖Complex.exp w * erfcModified (w / (2 * s) - s) -
          Complex.exp (-w) * erfcModified (w / (2 * s) + s)‖
        ≤ ‖Complex.exp w * erfcModified (w / (2 * s) - s)‖ +
            ‖Complex.exp (-w) * erfcModified (w / (2 * s) + s)‖ := norm_sub_le _ _
      _ = ‖Complex.exp w‖ * ‖erfcModified (w / (2 * s) - s)‖ +
            ‖Complex.exp (-w)‖ * ‖erfcModified (w / (2 * s) + s)‖ := by rw [norm_mul, norm_mul]
      _ ≤ Real.exp |w.re| * M + Real.exp |w.re| * M :=
          add_le_add (mul_le_mul he1 hL1 (norm_nonneg _) (Real.exp_nonneg _))
            (mul_le_mul he2 hL2 (norm_nonneg _) (Real.exp_nonneg _))
      _ = 2 * M * Real.exp |w.re| := by ring
  rcases le_total 0 (z.re + z.im) with hz | hz
  · exact hmain z hz
  · rw [← poschlTellerR_neg ht.ne' z, ← abs_neg z.re]
    simpa [neg_re] using hmain (-z) (by simp; linarith)

end Papers.arxiv_2102_11795
