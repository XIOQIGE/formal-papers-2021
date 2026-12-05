module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.HardyStrip
public import Papers.arxiv_2107_05860.OperatorSpectral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Single-Exponential Trapezoidal Quadrature and Operator Error Bounds

Formalization of the Section 2 Hardy-strip quadrature theorems (``, ``)
and Section 3 single-exponential (SE) transform analysis of Lidia Aceto and Paolo Novati,
*"Exponentially convergent trapezoidal rules to approximate fractional powers of operators"*
(`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `discretizationError_re_le_of_memHardyStrip`, `leftTruncError_le_of_exp_decay`,
  `rightTruncError_le_of_exp_decay`, `quadError_re_le_of_memHardyStrip_exp_decay`: Section 2
  discretization, tail truncation, and combined trapezoidal error bounds on `MemHardyStrip`.
* `seTransform`, `seIntegrand`, `seIntegrandComplex`, `one_add_exp_mul_eq_zero_iff`,
  `differentiableOn_seIntegrandComplex_openStrip`: SE substitution $\psi_{\mathrm{SE}}(x) = e^x$,
  poles $x_k = -\frac{1}{2}\log\lambda - i(2k+1)\frac{\pi}{2}$, and holomorphicity on
  $\mathcal{D}_{\pi/2}$.
* `norm_one_add_mul_exp_two_mul_I_sq`, `norm_seDenom_inv_le_pi_div_four`,
  `norm_seDenom_inv_le_of_lt_pi_div_two`, `memHardyStrip_seIntegrandComplex_pi_div_four`,
  `hardyStripNorm_seIntegrandComplex_le_pi_div_four`, `memHardyStrip_seIntegrandComplex`,
  `hardyStripNorm_seIntegrandComplex_le`: denominator identity, pointwise bounds, and Hardy-strip
  norms on $0 < d \le \pi/4$ and $0 < d < \pi/2$.
* `quadError_seIntegrand_le_pi_div_four`, `quadError_seIntegrand_le`,
  `quadError_seIntegrand_balanced_le_pi_div_four`, `quadError_seIntegrand_balanced_le`,
  `opFracError_seTransform_balanced_le_pi_div_four`, `opFracError_seTransform_balanced_le`,
  `opFracError_seTransform_budget_le`, `opFracError_benchmarkOp_seTransform_le`,
  `opFracError_unboundedSeqOp_seTransform_le`: repaired scalar and operator error bounds.

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L256–289 (``, ``, ``,
  ``, ``): Section 2 discretization, tail, and combined error bounds.
* `Aceto_Novati_ArXiv2021.tex` L362–478 (``, ``, ``,
  ``, ``): SE transform, poles, strip bounds, and operator estimates.

## Formalization Notes

Refutations of the paper's literal $d = \pi/2$ claims (L385, ``, L403–414,
``, ``) are formalized in
`Papers.arxiv_2107_05860.SingleExponentialErrata`. This module proves the literal bounds on
$0 < d \le \pi/4$ and the repaired $(\cos d)^{-1}$ bounds on every $0 < d < \pi/2$.
-/

public section

namespace Papers.arxiv_2107_05860

open Complex Filter MeasureTheory Quadrature Set
open scoped Topology

/-! ### Section 2: Hardy-strip discretization and truncation error bounds -/

/-- **Theorem 1** (``, ``, L256–262): for $f \in B(\mathcal{D}_d)$ and
$h > 0$,
$\mathcal{E}_D \le \frac{\mathcal{N}(f, d)}{2\sinh(\pi d / h)} e^{-\pi d / h}$. -/
theorem discretizationError_re_le_of_memHardyStrip {f : ℂ → ℂ} {d h : ℝ}
    (hf : MemHardyStrip f d) (hh : 0 < h) :
    discretizationError h (fun x : ℝ ↦ (f x).re) ≤
      (hardyStripNorm f d / (2 * Real.sinh (Real.pi * d / h))) *
        Real.exp (-Real.pi * d / h) := by
  rw [discretizationError_def]
  exact (abs_integral_re_sub_sincQuadInf_le_of_memHardyStrip hf hh).trans_eq (by ring)

private lemma mul_tsum_exp_tail_le {a : ℕ → ℝ} {C β h : ℝ} (K : ℕ)
    (hβ : 0 < β) (hC : 0 ≤ C) (hh : 0 < h)
    (ha : ∀ k : ℕ, |a k| ≤ (C * Real.exp (-β * K * h)) * Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h)) :
    h * ∑' k : ℕ, |a k| ≤ (C / β) * Real.exp (-β * K * h) := by
  set r : ℝ := Real.exp (-β * h)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hterm : ∀ k : ℕ, Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h) = r * r ^ k := fun k ↦ by
    rw [show r * r ^ k = r ^ (k + 1) by ring, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsumm : Summable (fun k : ℕ ↦
      (C * Real.exp (-β * K * h)) * Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h)) :=
    (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
      (C * Real.exp (-β * K * h))).congr fun k ↦ by rw [← hterm k]
  have htsum_le : (∑' k : ℕ, |a k|) ≤
      (C * Real.exp (-β * K * h)) * ∑' k : ℕ, Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum ha
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ha hsumm) hsumm
  have hgeom_le : h * ∑' k : ℕ, Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h) ≤ β⁻¹ := by
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hr_eq : r * (1 - r)⁻¹ = (Real.exp (β * h) - 1)⁻¹ := by
      have h1 : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      have h2 : Real.exp (β * h) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hh))).ne'
      have h3 : r * Real.exp (β * h) = 1 := by
        dsimp [r]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      field_simp [h1, h2]; linarith
    rw [hr_eq]
    have hlin : β * h ≤ Real.exp (β * h) - 1 := by linarith [Real.add_one_le_exp (β * h)]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hβ hh) hlin) hh.le).trans_eq
      (by field_simp [hβ.ne', hh.ne'])
  calc h * ∑' k : ℕ, |a k|
      ≤ (C * Real.exp (-β * K * h)) *
          (h * ∑' k : ℕ, Real.exp (-β * ((k + 1 : ℕ) : ℝ) * h)) := by
        linarith [mul_le_mul_of_nonneg_left htsum_le hh.le]
    _ ≤ (C * Real.exp (-β * K * h)) * β⁻¹ := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ = (C / β) * Real.exp (-β * K * h) := by ring

/-- Left truncation error bound (L282–287): $\mathcal{E}_{T_L} \le \frac{C}{\beta} e^{-\beta M h}$
when $|g(x)| \le C e^{-\beta |x|}$ for $x < 0$. -/
theorem leftTruncError_le_of_exp_decay {g : ℝ → ℝ} {C β h : ℝ} (M : ℕ)
    (hβ : 0 < β) (hC : 0 ≤ C) (hh : 0 < h)
    (hg : ∀ x : ℝ, x < 0 → |g x| ≤ C * Real.exp (-β * |x|)) :
    leftTruncError M h g ≤ (C / β) * Real.exp (-β * M * h) := by
  rw [leftTruncError_def]
  refine mul_tsum_exp_tail_le M hβ hC hh fun k ↦ ?_
  have hx_neg : (-((M + 1 + k : ℕ) : ℤ) : ℝ) * h < 0 := by
    have hpos : (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) := by positivity
    rw [show ((-((M + 1 + k : ℕ) : ℤ) : ℝ)) = -((M + 1 + k : ℕ) : ℝ) by push_cast; rfl]
    nlinarith
  refine (hg _ hx_neg).trans_eq ?_
  rw [abs_of_neg hx_neg, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Right truncation error bound (L282–287):
$\mathcal{E}_{T_R} \le \frac{C}{\gamma} e^{-\gamma N h}$ when $|g(x)| \le C e^{-\gamma |x|}$ for
$x \ge 0$. -/
theorem rightTruncError_le_of_exp_decay {g : ℝ → ℝ} {C γ h : ℝ} (N : ℕ)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hh : 0 < h)
    (hg : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C * Real.exp (-γ * |x|)) :
    rightTruncError N h g ≤ (C / γ) * Real.exp (-γ * N * h) := by
  rw [rightTruncError_def]
  refine mul_tsum_exp_tail_le N hγ hC hh fun k ↦ ?_
  have hx_nn : 0 ≤ ((N + 1 + k : ℕ) : ℝ) * h := by positivity
  refine (hg _ hx_nn).trans_eq ?_
  rw [abs_of_nonneg hx_nn, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- **Theorem 2** (``, ``, ``, L264–289): for
$f \in B(\mathcal{D}_d)$ with bilateral real-axis exponential decay,
$\mathcal{E}_{M,N,h}(\mathrm{Re}\,f) \le \frac{\mathcal{N}(f, d)}{2\sinh(\pi d / h)}
e^{-\pi d / h} + \frac{C}{\beta} e^{-\beta M h} + \frac{C}{\gamma} e^{-\gamma N h}$. -/
theorem quadError_re_le_of_memHardyStrip_exp_decay {f : ℂ → ℂ} {d β γ C h : ℝ} (M N : ℕ)
    (hf : MemHardyStrip f d) (hβ : 0 < β) (hγ : 0 < γ) (hC : 0 ≤ C) (hh : 0 < h)
    (hneg : ∀ x : ℝ, x < 0 → |(f x).re| ≤ C * Real.exp (-β * |x|))
    (hpos : ∀ x : ℝ, 0 ≤ x → |(f x).re| ≤ C * Real.exp (-γ * |x|)) :
    quadError M N h (fun x : ℝ ↦ (f x).re) ≤
      (hardyStripNorm f d / (2 * Real.sinh (Real.pi * d / h))) * Real.exp (-Real.pi * d / h) +
        (C / β) * Real.exp (-β * M * h) + (C / γ) * Real.exp (-γ * N * h) := by
  have hsumm : Summable (fun ℓ : ℤ ↦ (fun x : ℝ ↦ (f x).re) ((ℓ : ℝ) * h)) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using hf.summable_re_sample hh
  linarith [quadError_le_discretizationError_add_trunc M N hh.le (f := fun x : ℝ ↦ (f x).re) hsumm,
    discretizationError_re_le_of_memHardyStrip hf hh,
    leftTruncError_le_of_exp_decay M hβ hC hh hneg,
    rightTruncError_le_of_exp_decay N hγ hC hh hpos]

/-! ### Section 3: Single-exponential transform, poles, and holomorphicity -/

/-- Single-exponential substitution $\psi_{\mathrm{SE}}(x) = e^x$ (``, L364). -/
noncomputable def seTransform (x : ℝ) : ℝ := Real.exp x

theorem seTransform_def : seTransform = Real.exp := by rfl

@[simp, grind =] theorem seTransform_apply (x : ℝ) : seTransform x = Real.exp x := by rfl

/-- Real SE transformed resolvent integrand
$g_{\lambda,\psi_{\mathrm{SE}}}(x) = e^{2\alpha x} (1 + e^{2x} \lambda)^{-1}$ (L368). -/
noncomputable def seIntegrand (α lam x : ℝ) : ℝ :=
  Real.exp (2 * α * x) * (1 + Real.exp (2 * x) * lam)⁻¹

theorem seIntegrand_def (α lam : ℝ) :
    seIntegrand α lam = fun x ↦ Real.exp (2 * α * x) * (1 + Real.exp (2 * x) * lam)⁻¹ := by rfl

@[simp, grind =] theorem seIntegrand_apply (α lam x : ℝ) :
    seIntegrand α lam x = Real.exp (2 * α * x) * (1 + Real.exp (2 * x) * lam)⁻¹ := by rfl

/-- Complex analytic continuation of the SE integrand
$g_{\lambda,\psi_{\mathrm{SE}}}(z) = e^{2\alpha z} (1 + e^{2z} \lambda)^{-1}$. -/
noncomputable def seIntegrandComplex (α lam : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (α : ℂ) * z) * (1 + Complex.exp (2 * z) * (lam : ℂ))⁻¹

theorem seIntegrandComplex_def (α lam : ℝ) :
    seIntegrandComplex α lam =
      fun z ↦ Complex.exp (2 * (α : ℂ) * z) * (1 + Complex.exp (2 * z) * (lam : ℂ))⁻¹ := by rfl

@[simp, grind =] theorem seIntegrandComplex_apply (α lam : ℝ) (z : ℂ) :
    seIntegrandComplex α lam z =
      Complex.exp (2 * (α : ℂ) * z) * (1 + Complex.exp (2 * z) * (lam : ℂ))⁻¹ := by rfl

theorem seIntegrandComplex_ofReal (α lam x : ℝ) :
    seIntegrandComplex α lam (x : ℂ) = ((seIntegrand α lam x : ℝ) : ℂ) := by
  rw [seIntegrandComplex_apply, seIntegrand_apply]; push_cast
  rw [show (2 : ℂ) * (α : ℂ) * (x : ℂ) = ((2 * α * x : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp]

theorem re_seIntegrandComplex_ofReal (α lam x : ℝ) :
    (seIntegrandComplex α lam (x : ℂ)).re = seIntegrand α lam x := by
  rw [seIntegrandComplex_ofReal, Complex.ofReal_re]

theorem seTransform_pos (x : ℝ) : 0 < seTransform x := Real.exp_pos x

theorem hasDerivAt_seTransform (x : ℝ) : HasDerivAt seTransform (Real.exp x) x :=
  Real.hasDerivAt_exp x

theorem differentiable_seTransform : Differentiable ℝ seTransform :=
  fun x ↦ (hasDerivAt_seTransform x).differentiableAt

@[simp] theorem deriv_seTransform (x : ℝ) : deriv seTransform x = Real.exp x :=
  (hasDerivAt_seTransform x).deriv

theorem deriv_seTransform_pos (x : ℝ) : 0 < deriv seTransform x := by
  rw [deriv_seTransform]; exact Real.exp_pos x

theorem tendsto_seTransform_atBot : Tendsto seTransform atBot (𝓝 0) := Real.tendsto_exp_atBot

theorem tendsto_seTransform_atTop : Tendsto seTransform atTop atTop := Real.tendsto_exp_atTop

/-- Pointwise change-of-variable identity $g_{\lambda,\psi_{\mathrm{SE}}}(x) =
e^{2\alpha x}(1 + e^{2x}\lambda)^{-1}$ (L368). -/
theorem transformedIntegrand_seTransform (α lam x : ℝ) :
    transformedIntegrand (scalarResolventIntegrand α lam) seTransform x =
      seIntegrand α lam x := by
  rw [transformedIntegrand_apply, scalarResolventIntegrand_apply, seTransform_apply,
    deriv_seTransform, seIntegrand_apply, ← Real.exp_mul, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * x = 2 * x by push_cast; ring]
  have h1 : Real.exp (x * (2 * α - 1)) * Real.exp x = Real.exp (2 * α * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_right_comm, h1]

/-- Exact integral identity:
$\frac{2\sin(\alpha\pi)}{\pi} \int_{\mathbb{R}} g_{\lambda,\psi_{\mathrm{SE}}}(x)\,\mathrm{d}x =
\lambda^{-\alpha}$ for $\alpha \in (0, 1)$, $\lambda > 0$. -/
theorem integral_seIntegrand {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    (2 * Real.sin (α * Real.pi) / Real.pi) * (∫ x : ℝ, seIntegrand α lam x) = lam ^ (-α) := by
  rw [show seIntegrand α lam =
      transformedIntegrand (scalarResolventIntegrand α lam) seTransform from
      funext fun x ↦ (transformedIntegrand_seTransform α lam x).symm,
    integral_transformedIntegrand_Ioi differentiable_seTransform deriv_seTransform_pos
      tendsto_seTransform_atBot tendsto_seTransform_atTop]
  exact integral_scalarResolventIntegrand hα0 hα1 hlam

/-- Scalar error identity $E_{M,N,h}(\lambda) =
\frac{2\sin(\alpha\pi)}{\pi} \mathcal{E}_{M,N,h}(g_{\lambda,\psi_{\mathrm{SE}}})$. -/
theorem scalarFracError_seIntegrand {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    (M N : ℕ) (h : ℝ) :
    scalarFracError α M N h (seIntegrand α lam) lam =
      (2 * Real.sin (α * Real.pi) / Real.pi) * quadError M N h (seIntegrand α lam) :=
  scalarFracError_eq_mul_quadError hα0 hα1 M N h (integral_seIntegrand hα0 hα1 hlam)

/-- Exact pole characterization (L372): for $\lambda > 0$, $1 + e^{2z}\lambda = 0$ iff
$z = -\frac{1}{2}\log\lambda - i(2k + 1)\frac{\pi}{2}$ for some $k \in \mathbb{Z}$. -/
theorem one_add_exp_mul_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    1 + Complex.exp (2 * z) * (lam : ℂ) = 0 ↔
      ∃ k : ℤ, z = ((-1 / 2 * Real.log lam : ℝ) : ℂ) -
        (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) * I := by
  have hlam_eq : (lam : ℂ) = Complex.exp (Real.log lam : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hlam]
  have hneg_one : (-1 : ℂ) = Complex.exp (-(Real.pi : ℂ) * I) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [add_comm (1 : ℂ), add_eq_zero_iff_eq_neg, hlam_eq, ← Complex.exp_add, hneg_one,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨-n, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      (by push_cast; linear_combination hn)⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by rw [hk]; push_cast; ring⟩⟩

/-- Nonvanishing of $1 + e^{2z}\lambda$ on $\mathcal{D}_{\pi/2}$ for $\lambda > 0$. -/
theorem one_add_exp_mul_ne_zero_of_mem_openStrip {lam : ℝ} (hlam : 0 < lam) {z : ℂ}
    (hz : z ∈ openStrip (Real.pi / 2)) :
    1 + Complex.exp (2 * z) * (lam : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨k, rfl⟩ := (one_add_exp_mul_eq_zero_iff hlam z).mp h0
  rw [mem_openStrip_iff] at hz
  have him : (((-1 / 2 * Real.log lam : ℝ) : ℂ) -
      (((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) * I).im =
      -(((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by simp
  rw [him, abs_neg, abs_mul, abs_of_pos (half_pos Real.pi_pos)] at hz
  have hodd : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (2 * k + 1 : ℤ) ≠ 0 by omega)
  nlinarith [Real.pi_pos]

/-- Holomorphicity of $g_{\lambda,\psi_{\mathrm{SE}}}$ on $\mathcal{D}_{\pi/2}$ for $\lambda > 0$
(L374–378). -/
theorem differentiableOn_seIntegrandComplex_openStrip (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℂ (seIntegrandComplex α lam) (openStrip (Real.pi / 2)) := fun _ hz ↦
  (((differentiableAt_id.const_mul (2 * (α : ℂ))).cexp).mul
    (((differentiableAt_const (1 : ℂ)).add
      (((differentiableAt_id.const_mul (2 : ℂ)).cexp).mul_const (lam : ℂ))).inv
      (one_add_exp_mul_ne_zero_of_mem_openStrip hlam hz))).differentiableWithinAt

/-- Continuity of $g_{\lambda,\psi_{\mathrm{SE}}}$ on $\overline{\mathcal{D}_d}$ for
$d < \pi/2$ and $\lambda > 0$. -/
theorem continuousOn_seIntegrandComplex_closedStrip (α : ℝ) {lam d : ℝ} (hlam : 0 < lam)
    (hd : d < Real.pi / 2) :
    ContinuousOn (seIntegrandComplex α lam) (closedStrip d) :=
  (differentiableOn_seIntegrandComplex_openStrip α hlam).continuousOn.mono fun _ hz ↦
    (mem_closedStrip_iff.mp hz).trans_lt hd

/-! ### Exact denominator identity and strip bounds ($0 < d \le \pi/4$ and $0 < d < \pi/2$) -/

/-- Exact cosine-double-angle identity
$\|1 + u e^{2 i \eta}\|^2 = 1 + 2 u \cos(2\eta) + u^2$. -/
theorem norm_one_add_mul_exp_two_mul_I_sq_cos_two (u η : ℝ) :
    ‖(1 : ℂ) + (u : ℂ) * Complex.exp (2 * (η : ℂ) * I)‖ ^ 2 =
      1 + 2 * u * Real.cos (2 * η) + u ^ 2 := by
  have hexp : Complex.exp (2 * (η : ℂ) * I) =
      ((Real.cos (2 * η) : ℝ) : ℂ) + ((Real.sin (2 * η) : ℝ) : ℂ) * I := by
    rw [show 2 * (η : ℂ) * I = ((2 * η : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) + (u : ℂ) * (((Real.cos (2 * η) : ℝ) : ℂ) +
      ((Real.sin (2 * η) : ℝ) : ℂ) * I)).re = 1 + u * Real.cos (2 * η) := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_mul]
  have him : ((1 : ℂ) + (u : ℂ) * (((Real.cos (2 * η) : ℝ) : ℂ) +
      ((Real.sin (2 * η) : ℝ) : ℂ) * I)).im = u * Real.sin (2 * η) := by
    simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      add_zero, zero_mul, zero_add]
  rw [hre, him]; nlinarith [Real.cos_sq_add_sin_sq (2 * η)]

/-- Exact denominator identity $\|1 + u e^{2 i \eta}\|^2 = (1 - u)^2 + 4 u \cos^2 \eta$. -/
theorem norm_one_add_mul_exp_two_mul_I_sq (u η : ℝ) :
    ‖(1 : ℂ) + (u : ℂ) * Complex.exp (2 * (η : ℂ) * I)‖ ^ 2 =
      (1 - u) ^ 2 + 4 * u * Real.cos η ^ 2 := by
  rw [norm_one_add_mul_exp_two_mul_I_sq_cos_two, Real.cos_two_mul]; ring

private lemma seDenom_eq_one_add_mul_exp (lam x η : ℝ) :
    (1 : ℂ) + Complex.exp (2 * ((x : ℂ) + (η : ℂ) * I)) * (lam : ℂ) =
      (1 : ℂ) + ((Real.exp (2 * x) * lam : ℝ) : ℂ) * Complex.exp (2 * (η : ℂ) * I) := by
  rw [mul_add, Complex.exp_add, show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * ((η : ℂ) * I) = 2 * (η : ℂ) * I by ring,
    ← Complex.ofReal_exp, Complex.ofReal_mul]; ring

private lemma sq_le_one_sub_sq_add_four_mul {u c : ℝ} (hu : 0 ≤ u) (hc1 : c ^ 2 ≤ 1) :
    c ^ 2 ≤ (1 - u) ^ 2 + 4 * u * c ^ 2 ∧ c ^ 2 * u ^ 2 ≤ (1 - u) ^ 2 + 4 * u * c ^ 2 := by
  rcases le_or_gt (1 / 2 : ℝ) (c ^ 2) with hc | hc
  · rw [show (1 - u) ^ 2 + 4 * u * c ^ 2 = 1 + 2 * u * (2 * c ^ 2 - 1) + u ^ 2 by ring]
    exact ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
  · exact ⟨by nlinarith [sq_nonneg (u + 2 * c ^ 2 - 1), sq_nonneg c],
      by nlinarith [sq_nonneg (1 + (2 * c ^ 2 - 1) * u), sq_nonneg (c * u)]⟩

/-- Exact literal denominator bound (L385) on $|\eta| \le \pi/4$ for $\lambda \ge 1$. -/
theorem norm_seDenom_inv_le_pi_div_four {lam x η : ℝ} (hlam : 1 ≤ lam)
    (hη : |η| ≤ Real.pi / 4) :
    ‖(1 + Complex.exp (2 * ((x : ℂ) + (η : ℂ) * I)) * (lam : ℂ))⁻¹‖ ≤
      if x < 0 then 1 else Real.exp (-2 * x) := by
  rw [seDenom_eq_one_add_mul_exp, norm_inv]
  set u : ℝ := Real.exp (2 * x) * lam
  have hu_pos : 0 < u := by positivity
  have hcos : 0 ≤ Real.cos (2 * η) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp hη).1], by linarith [(abs_le.mp hη).2]⟩
  have hsq : 1 + u ^ 2 ≤ ‖(1 : ℂ) + (u : ℂ) * Complex.exp (2 * (η : ℂ) * I)‖ ^ 2 := by
    rw [norm_one_add_mul_exp_two_mul_I_sq_cos_two]; nlinarith
  have hN0 := norm_nonneg ((1 : ℂ) + (u : ℂ) * Complex.exp (2 * (η : ℂ) * I))
  split_ifs with hx
  · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
  · rw [show Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ by rw [neg_mul, Real.exp_neg]]
    exact inv_anti₀ (Real.exp_pos (2 * x))
      ((show Real.exp (2 * x) ≤ u by dsimp [u]; nlinarith [Real.exp_pos (2 * x)]).trans
        (by nlinarith))

/-- Exact literal integrand bound (``, L394) on $|\eta| \le \pi/4$ for $\lambda \ge 1$. -/
theorem norm_seIntegrandComplex_le_pi_div_four {α lam x η : ℝ} (hlam : 1 ≤ lam)
    (hη : |η| ≤ Real.pi / 4) :
    ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ ≤
      if x < 0 then Real.exp (2 * α * x) else Real.exp (-2 * (1 - α) * x) := by
  rw [seIntegrandComplex_apply, norm_mul, Complex.norm_exp,
    show (2 * (α : ℂ) * ((x : ℂ) + (η : ℂ) * I)).re = 2 * α * x by simp]
  have hden := norm_seDenom_inv_le_pi_div_four (x := x) hlam hη
  split_ifs at hden ⊢ with hx
  · exact (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le).trans_eq (mul_one _)
  · exact (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)

/-- Repaired denominator bound on any closed substrip $|\eta| \le d < \pi/2$ for $\lambda \ge 1$. -/
theorem norm_seDenom_inv_le_of_lt_pi_div_two {lam d x η : ℝ} (hlam : 1 ≤ lam)
    (hd : d < Real.pi / 2) (hη : |η| ≤ d) :
    ‖(1 + Complex.exp (2 * ((x : ℂ) + (η : ℂ) * I)) * (lam : ℂ))⁻¹‖ ≤
      (Real.cos d)⁻¹ * (if x < 0 then 1 else Real.exp (-2 * x)) := by
  rw [seDenom_eq_one_add_mul_exp, norm_inv]
  set u : ℝ := Real.exp (2 * x) * lam
  have hu_pos : 0 < u := by positivity
  have hcos_d_pos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg η], hd⟩
  have hcos_le : Real.cos d ≤ Real.cos η := by
    rw [← Real.cos_abs η]
    exact Real.antitoneOn_cos ⟨abs_nonneg η, hη.trans (by linarith [Real.pi_pos])⟩
      ⟨(abs_nonneg η).trans hη, by linarith [Real.pi_pos]⟩ hη
  have hcos_η_pos : 0 < Real.cos η := hcos_d_pos.trans_le hcos_le
  have hboth := sq_le_one_sub_sq_add_four_mul hu_pos.le
    (show Real.cos η ^ 2 ≤ 1 by nlinarith [Real.cos_sq_add_sin_sq η, sq_nonneg (Real.sin η)])
  rw [← norm_one_add_mul_exp_two_mul_I_sq u η] at hboth
  set N := ‖(1 : ℂ) + (u : ℂ) * Complex.exp (2 * (η : ℂ) * I)‖
  have hN0 : 0 ≤ N := norm_nonneg _
  split_ifs with hx
  · rw [mul_one]; exact inv_anti₀ hcos_d_pos (hcos_le.trans (by nlinarith [hboth.1]))
  · have hcdu_le_N : Real.cos d * u ≤ N := (mul_le_mul_of_nonneg_right hcos_le hu_pos.le).trans
      (by have : (Real.cos η * u) ^ 2 ≤ N ^ 2 := by rw [mul_pow]; exact hboth.2
          nlinarith [mul_pos hcos_η_pos hu_pos])
    rw [show (Real.cos d)⁻¹ * Real.exp (-2 * x) = (Real.cos d * Real.exp (2 * x))⁻¹ by
      rw [neg_mul, Real.exp_neg, mul_inv]]
    exact inv_anti₀ (mul_pos hcos_d_pos (Real.exp_pos (2 * x)))
      ((mul_le_mul_of_nonneg_left (by dsimp [u]; nlinarith [Real.exp_pos (2 * x)])
        hcos_d_pos.le).trans hcdu_le_N)

/-- Repaired integrand bound on $|\eta| \le d < \pi/2$ for $\lambda \ge 1$. -/
theorem norm_seIntegrandComplex_le_of_lt_pi_div_two {α lam d x η : ℝ} (hlam : 1 ≤ lam)
    (hd : d < Real.pi / 2) (hη : |η| ≤ d) :
    ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ ≤
      (Real.cos d)⁻¹ * (if x < 0 then Real.exp (2 * α * x) else Real.exp (-2 * (1 - α) * x)) := by
  rw [seIntegrandComplex_apply, norm_mul, Complex.norm_exp,
    show (2 * (α : ℂ) * ((x : ℂ) + (η : ℂ) * I)).re = 2 * α * x by simp]
  have hden := norm_seDenom_inv_le_of_lt_pi_div_two (x := x) hlam hd hη
  split_ifs at hden ⊢ with hx
  · exact (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le).trans_eq (by
      rw [show Real.exp (2 * α * x) * ((Real.cos d)⁻¹ * Real.exp (-2 * x)) =
        (Real.cos d)⁻¹ * (Real.exp (2 * α * x) * Real.exp (-2 * x)) by ring, ← Real.exp_add]
      congr 2; ring)

/-- Real-axis exponential decay of `seIntegrand α lam` with constant $C = 1$ for $\lambda \ge 1$. -/
theorem abs_seIntegrand_le_real {α lam x : ℝ} (hlam : 1 ≤ lam) :
    |seIntegrand α lam x| ≤
      if x < 0 then Real.exp (2 * α * x) else Real.exp (-2 * (1 - α) * x) := by
  simpa only [ofReal_zero, zero_mul, add_zero, seIntegrandComplex_ofReal, Complex.norm_real,
    Real.norm_eq_abs] using norm_seIntegrandComplex_le_pi_div_four (α := α) (x := x) (η := 0) hlam
      (by rw [abs_zero]; positivity)

private lemma hasBiExpStripDecay_seIntegrandComplex_of_bound {α lam d C : ℝ}
    (hlam : 1 ≤ lam) (hd : d < Real.pi / 2)
    (hbd : ∀ x η : ℝ, |η| ≤ d → ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ ≤
      C * (if x < 0 then Real.exp (2 * α * x) else Real.exp (-2 * (1 - α) * x))) :
    HasBiExpStripDecay (seIntegrandComplex α lam) d (2 * α) (2 * (1 - α)) C := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  rw [hasBiExpStripDecay_iff]
  refine ⟨(differentiableOn_seIntegrandComplex_openStrip α hlam0).mono
      (fun _ hz ↦ (mem_openStrip_iff.mp hz).trans hd),
    continuousOn_seIntegrandComplex_closedStrip α hlam0 hd, fun z hz hzre ↦ ?_, fun z hz hzre ↦ ?_⟩
  · have h := hbd z.re z.im (mem_closedStrip_iff.mp hz); rw [Complex.re_add_im] at h
    split_ifs at h with hlt
    · exact h
    · simpa [le_antisymm hzre (not_lt.mp hlt)] using h
  · have h := hbd z.re z.im (mem_closedStrip_iff.mp hz)
    rw [Complex.re_add_im, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hzre)] at h
    simpa [neg_mul] using h

/-- Bi-exponential strip decay with $C = 1$ on $0 < d \le \pi/4$. -/
theorem hasBiExpStripDecay_seIntegrandComplex_pi_div_four {α lam d : ℝ}
    (hlam : 1 ≤ lam) (hd : d ≤ Real.pi / 4) :
    HasBiExpStripDecay (seIntegrandComplex α lam) d (2 * α) (2 * (1 - α)) 1 :=
  hasBiExpStripDecay_seIntegrandComplex_of_bound hlam
    (hd.trans_lt (by linarith [Real.pi_pos])) fun _ _ hη ↦ by
      rw [one_mul]; exact norm_seIntegrandComplex_le_pi_div_four hlam (hη.trans hd)

/-- `MemHardyStrip` membership on $0 < d \le \pi/4$ for $\alpha \in (0, 1)$ and $\lambda \ge 1$. -/
theorem memHardyStrip_seIntegrandComplex_pi_div_four {α lam d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4) :
    MemHardyStrip (seIntegrandComplex α lam) d :=
  (hasBiExpStripDecay_seIntegrandComplex_pi_div_four hlam hd).memHardyStrip hd0
    (by linarith) (by linarith) zero_le_one

/-- Literal Hardy strip norm bound (L407) on $0 < d \le \pi/4$:
$\mathcal{N}(g_{\lambda,\psi_{\mathrm{SE}}}, d) \le \frac{1}{\alpha(1 - \alpha)}$. -/
theorem hardyStripNorm_seIntegrandComplex_le_pi_div_four {α lam d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4) :
    hardyStripNorm (seIntegrandComplex α lam) d ≤ 1 / (α * (1 - α)) := by
  have hbi := hasBiExpStripDecay_seIntegrandComplex_pi_div_four (α := α) hlam hd
  rw [hbi.hardyStripNorm_eq hd0 (by linarith) (by linarith)]
  exact (hbi.stripBoundaryL1_le hd0.le (by linarith) (by linarith)).trans_eq
    (by have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr hα1.ne'; field_simp [hα0.ne', h1]; ring)

/-- Bi-exponential strip decay with constant $(\cos d)^{-1}$ on any substrip $0 < d < \pi/2$. -/
theorem hasBiExpStripDecay_seIntegrandComplex {α lam d : ℝ}
    (hlam : 1 ≤ lam) (hd : d < Real.pi / 2) :
    HasBiExpStripDecay (seIntegrandComplex α lam) d (2 * α) (2 * (1 - α)) (Real.cos d)⁻¹ :=
  hasBiExpStripDecay_seIntegrandComplex_of_bound hlam hd fun _ _ hη ↦
    norm_seIntegrandComplex_le_of_lt_pi_div_two hlam hd hη

/-- `MemHardyStrip` membership on any substrip $0 < d < \pi/2$ for $\alpha \in (0, 1)$,
$\lambda \ge 1$. -/
theorem memHardyStrip_seIntegrandComplex {α lam d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    MemHardyStrip (seIntegrandComplex α lam) d :=
  (hasBiExpStripDecay_seIntegrandComplex hlam hd).memHardyStrip hd0 (by linarith) (by linarith)
    (inv_nonneg.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩).le)

/-- Repaired Hardy strip norm bound on $0 < d < \pi/2$:
$\mathcal{N}(g_{\lambda,\psi_{\mathrm{SE}}}, d) \le \frac{(\cos d)^{-1}}{\alpha(1 - \alpha)}$. -/
theorem hardyStripNorm_seIntegrandComplex_le {α lam d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    hardyStripNorm (seIntegrandComplex α lam) d ≤ (Real.cos d)⁻¹ / (α * (1 - α)) := by
  have hbi := hasBiExpStripDecay_seIntegrandComplex (α := α) hlam hd
  rw [hbi.hardyStripNorm_eq hd0 (by linarith) (by linarith)]
  exact (hbi.stripBoundaryL1_le hd0.le (by linarith) (by linarith)).trans_eq
    (by have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr hα1.ne'; field_simp [hα0.ne', h1]; ring)

/-! ### Valid corrected `` and `` scalar and operator bounds -/

/-- Exact identity $\frac{e^{-t}}{2\sinh t} = \frac{e^{-2t}}{1 - e^{-2t}}$ for all
$t \in \mathbb{R}$. -/
theorem exp_neg_div_two_sinh (t : ℝ) :
    Real.exp (-t) / (2 * Real.sinh t) = (1 - Real.exp (-2 * t))⁻¹ * Real.exp (-2 * t) := by
  have hsinh : 2 * Real.sinh t = Real.exp t * (1 - Real.exp (-2 * t)) := by
    rw [Real.sinh_eq]
    have hmul : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show 2 * ((Real.exp t - Real.exp (-t)) / 2) = Real.exp t - Real.exp (-t) by ring]
  have hsq : Real.exp (-t) * (Real.exp t)⁻¹ = Real.exp (-2 * t) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hsinh, div_eq_mul_inv, mul_inv, mul_comm (Real.exp t)⁻¹, ← mul_assoc,
    mul_comm (Real.exp (-t)), mul_assoc, hsq]

private lemma quadError_seIntegrand_le_of_norm_bound {α lam d h C_d : ℝ} (M N : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hh : 0 < h) (hN : hardyStripNorm (seIntegrandComplex α lam) d ≤ C_d / (α * (1 - α))) :
    quadError M N h (seIntegrand α lam) ≤
      (C_d / (α * (1 - α))) * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ *
        Real.exp (-2 * Real.pi * d / h) +
        (1 / (2 * α)) * Real.exp (-2 * α * M * h) +
        (1 / (2 * (1 - α))) * Real.exp (-2 * (1 - α) * N * h) := by
  have hq := quadError_re_le_of_memHardyStrip_exp_decay M N
    (memHardyStrip_seIntegrandComplex hα0 hα1 hlam hd0 hd) (by linarith : 0 < 2 * α)
    (by linarith : 0 < 2 * (1 - α)) zero_le_one hh
    (fun x hx ↦ by
      rw [re_seIntegrandComplex_ofReal, one_mul, abs_of_neg hx]
      have h := abs_seIntegrand_le_real (α := α) (x := x) hlam
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hx h'] at h; exact h.trans_eq (by congr 1; ring))
    (fun x hx ↦ by
      rw [re_seIntegrandComplex_ofReal, one_mul, abs_of_nonneg hx]
      have h := abs_seIntegrand_le_real (α := α) (x := x) hlam
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hx)] at h
      exact h.trans_eq (by congr 1; ring))
  rw [show (fun x : ℝ ↦ (seIntegrandComplex α lam (x : ℂ)).re) = seIntegrand α lam from
    funext (re_seIntegrandComplex_ofReal α lam)] at hq
  have ht : 0 < Real.pi * d / h := by positivity
  have hsinh : 0 < 2 * Real.sinh (Real.pi * d / h) := by
    have := Real.sinh_pos_iff.mpr ht; positivity
  have hD_le : (hardyStripNorm (seIntegrandComplex α lam) d /
      (2 * Real.sinh (Real.pi * d / h))) * Real.exp (-Real.pi * d / h) ≤
      (C_d / (α * (1 - α))) * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ *
        Real.exp (-2 * Real.pi * d / h) := by
    rw [show (hardyStripNorm (seIntegrandComplex α lam) d /
        (2 * Real.sinh (Real.pi * d / h))) * Real.exp (-Real.pi * d / h) =
        hardyStripNorm (seIntegrandComplex α lam) d *
          (Real.exp (-(Real.pi * d / h)) / (2 * Real.sinh (Real.pi * d / h))) by
        rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring]; ring]
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq ?_
    rw [exp_neg_div_two_sinh, show -2 * (Real.pi * d / h) = -2 * Real.pi * d / h by ring]; ring
  rw [show -(2 * α) * M * h = -2 * α * M * h by ring,
    show -(2 * (1 - α)) * N * h = -2 * (1 - α) * N * h by ring] at hq
  linarith

/-- Corrected `` (L434) on the Bonito–Pasciak regime $0 < d \le \pi/4$. -/
theorem quadError_seIntegrand_le_pi_div_four {α lam d h : ℝ} (M N : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4)
    (hh : 0 < h) :
    quadError M N h (seIntegrand α lam) ≤
      (1 / (α * (1 - α))) * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ *
        Real.exp (-2 * Real.pi * d / h) +
        (1 / (2 * α)) * Real.exp (-2 * α * M * h) +
        (1 / (2 * (1 - α))) * Real.exp (-2 * (1 - α) * N * h) :=
  quadError_seIntegrand_le_of_norm_bound M N hα0 hα1 hlam hd0
    (hd.trans_lt (by linarith [Real.pi_pos])) hh
    (hardyStripNorm_seIntegrandComplex_le_pi_div_four hα0 hα1 hlam hd0 hd)

/-- Corrected `` (L434) on any substrip $0 < d < \pi/2$. -/
theorem quadError_seIntegrand_le {α lam d h : ℝ} (M N : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hh : 0 < h) :
    quadError M N h (seIntegrand α lam) ≤
      ((Real.cos d)⁻¹ / (α * (1 - α))) * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ *
        Real.exp (-2 * Real.pi * d / h) +
        (1 / (2 * α)) * Real.exp (-2 * α * M * h) +
        (1 / (2 * (1 - α))) * Real.exp (-2 * (1 - α) * N * h) :=
  quadError_seIntegrand_le_of_norm_bound M N hα0 hα1 hlam hd0 hd hh
    (hardyStripNorm_seIntegrandComplex_le hα0 hα1 hlam hd0 hd)

private lemma balanced_se_exp_le {α d h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d)
    (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    Real.exp (-2 * α * M * h) ≤ Real.exp (-2 * Real.pi * d / h) ∧
    Real.exp (-2 * (1 - α) * N * h) ≤ Real.exp (-2 * Real.pi * d / h) ∧
    Real.exp (-2 * Real.pi * d / h) ≤
      Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
        Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ)) := by
  intro M N; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.pi * d / (α * h ^ 2)))
      (show 0 ≤ 2 * α * h by positivity)
    have h2 : 2 * α * h * (Real.pi * d / (α * h ^ 2)) = 2 * Real.pi * d / h := by
      field_simp [hα0.ne', hh.ne']
    nlinarith [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
      show -2 * α * (M : ℝ) * h = -(2 * α * h * (M : ℝ)) by ring]
  · have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.pi * d / ((1 - α) * h ^ 2)))
      (show 0 ≤ 2 * (1 - α) * h by positivity)
    have h2 : 2 * (1 - α) * h * (Real.pi * d / ((1 - α) * h ^ 2)) = 2 * Real.pi * d / h := by
      field_simp [h1α.ne', hh.ne']
    nlinarith [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
      show -2 * (1 - α) * (N : ℝ) * h = -(2 * (1 - α) * h * (N : ℝ)) by ring]
  · set S : ℝ := Real.pi * d / (α * (1 - α) * h ^ 2)
    have hS0 : 0 ≤ S := by positivity
    have hM_lt : (M : ℝ) < Real.pi * d / (α * h ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_lt : (N : ℝ) < Real.pi * d / ((1 - α) * h ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsum_eq : Real.pi * d / (α * h ^ 2) + Real.pi * d / ((1 - α) * h ^ 2) = S := by
      dsimp [S]; field_simp [hα0.ne', h1α.ne', hh.ne']; ring
    have hsqrt_le : Real.sqrt (M + N + 1 : ℝ) ≤ Real.sqrt S + Real.sqrt 3 := by
      refine (Real.sqrt_le_sqrt (by linarith : (M + N + 1 : ℝ) ≤ S + 3)).trans ?_
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt S + Real.sqrt 3)]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      exact Real.sqrt_le_sqrt (by
        nlinarith [Real.sq_sqrt hS0, mul_nonneg (Real.sqrt_nonneg S) (Real.sqrt_nonneg 3)])
    have hprod_S : 2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt S =
        2 * Real.pi * d / h := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity),
        show Real.pi * d * α * (1 - α) * S = (Real.pi * d / h) ^ 2 by
          dsimp [S]; field_simp [hα0.ne', h1α.ne', hh.ne'], Real.sqrt_sq (by positivity)]; ring
    have hprod_3 : 2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt 3 =
        2 * Real.sqrt (3 * Real.pi * d * α * (1 - α)) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (show 0 ≤ 2 * Real.sqrt (Real.pi * d * α * (1 - α)) by positivity)
    nlinarith [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
      show -2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ) =
        -(2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ)) by ring]

private lemma quadError_seIntegrand_balanced_h_of_norm {α lam d h C_d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hh : 0 < h) (hN_bd : hardyStripNorm (seIntegrandComplex α lam) d ≤ C_d / (α * (1 - α))) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    quadError M N h (seIntegrand α lam) ≤
      ((C_d * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
        Real.exp (-2 * Real.pi * d / h) := by
  intro M N; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hq := quadError_seIntegrand_le_of_norm_bound M N hα0 hα1 hlam hd0 hd hh hN_bd
  obtain ⟨hM_e, hN_e, _⟩ := balanced_se_exp_le hα0 hα1 hd0 hh
  have hfac : 1 / (2 * α) + 1 / (2 * (1 - α)) = (1 / 2) / (α * (1 - α)) := by
    field_simp [hα0.ne', h1α.ne']; ring
  have hle : quadError M N h (seIntegrand α lam) ≤
      (C_d / (α * (1 - α))) * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ *
        Real.exp (-2 * Real.pi * d / h) + (1 / (2 * α)) * Real.exp (-2 * Real.pi * d / h) +
        (1 / (2 * (1 - α))) * Real.exp (-2 * Real.pi * d / h) := by
    linarith [mul_le_mul_of_nonneg_left hM_e (show 0 ≤ 1 / (2 * α) by positivity),
      mul_le_mul_of_nonneg_left hN_e (show 0 ≤ 1 / (2 * (1 - α)) by positivity)]
  refine hle.trans_eq ?_
  rw [add_assoc, show (1 / (2 * α)) * Real.exp (-2 * Real.pi * d / h) +
      (1 / (2 * (1 - α))) * Real.exp (-2 * Real.pi * d / h) =
      (1 / (2 * α) + 1 / (2 * (1 - α))) * Real.exp (-2 * Real.pi * d / h) by ring, hfac]; ring

private lemma quadError_seIntegrand_balanced_of_norm {α lam d h C_d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hh : 0 < h) (hC_d : 0 ≤ C_d)
    (hN_bd : hardyStripNorm (seIntegrandComplex α lam) d ≤ C_d / (α * (1 - α))) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    quadError M N h (seIntegrand α lam) ≤
      ((C_d * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
        Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
        Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ)) := by
  intro M N; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1 : 0 < 1 - Real.exp (-2 * Real.pi * d / h) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring]
      linarith [show 0 < 2 * Real.pi * d / h by positivity]))
  obtain ⟨_, _, hS_e⟩ := balanced_se_exp_le hα0 hα1 hd0 hh
  exact ((quadError_seIntegrand_balanced_h_of_norm hα0 hα1 hlam hd0 hd hh hN_bd).trans
    (mul_le_mul_of_nonneg_left hS_e (by positivity))).trans_eq (by ring)

/-- Balanced scalar SE bound (L444–455) on $0 < d \le \pi/4$ in terms of $n = M + N + 1$. -/
theorem quadError_seIntegrand_balanced_le_pi_div_four {α lam d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4)
    (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    quadError M N h (seIntegrand α lam) ≤
      (((1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
        Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
        Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ)) := by
  simpa only [one_mul] using quadError_seIntegrand_balanced_of_norm hα0 hα1 hlam hd0
    (hd.trans_lt (by linarith [Real.pi_pos])) hh zero_le_one
    (hardyStripNorm_seIntegrandComplex_le_pi_div_four hα0 hα1 hlam hd0 hd)

/-- Balanced scalar SE bound (L444–455) on any substrip $0 < d < \pi/2$ in terms of
$n = M + N + 1$. -/
theorem quadError_seIntegrand_balanced_le {α lam d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 1 ≤ lam) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    quadError M N h (seIntegrand α lam) ≤
      (((Real.cos d)⁻¹ * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
        Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
        Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ)) :=
  quadError_seIntegrand_balanced_of_norm hα0 hα1 hlam hd0 hd hh
    (inv_nonneg.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩).le)
    (hardyStripNorm_seIntegrandComplex_le hα0 hα1 hlam hd0 hd)

/-- **Uniform Operator SE Bound ($0 < d \le \pi/4$, Bonito–Pasciak regime)**:
for any self-adjoint $\mathcal{L}$ with $\sigma(\mathcal{L}) \subseteq [1, +\infty)$,
$E_{M,N,h}(\mathcal{L})$ decays like $\exp(-2\sqrt{\pi d \alpha(1-\alpha)}\sqrt{n})$. -/
theorem opFracError_seTransform_balanced_le_pi_div_four
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1)
    {α d h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError L hL hL_lb α M N h seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_le_mul_of_quadError_le hL hL_lb hα0 hα1 _ _ h differentiable_seTransform
    deriv_seTransform_pos tendsto_seTransform_atBot tendsto_seTransform_atTop fun lam hlam ↦ by
      rw [show transformedIntegrand (scalarResolventIntegrand α lam) seTransform =
          seIntegrand α lam from funext (transformedIntegrand_seTransform α lam)]
      exact quadError_seIntegrand_balanced_le_pi_div_four hα0 hα1 hlam hd0 hd hh

/-- **Uniform Operator SE Bound (Repaired ``, $0 < d < \pi/2$)**:
for any self-adjoint $\mathcal{L}$ with $\sigma(\mathcal{L}) \subseteq [1, +\infty)$,
$E_{M,N,h}(\mathcal{L})$ decays like $\exp(-2\sqrt{\pi d \alpha(1-\alpha)}\sqrt{n})$ with
explicit $(\cos d)^{-1}$ prefactor. -/
theorem opFracError_seTransform_balanced_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1)
    {α d h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d < Real.pi / 2) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError L hL hL_lb α M N h seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((Real.cos d)⁻¹ * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_le_mul_of_quadError_le hL hL_lb hα0 hα1 _ _ h differentiable_seTransform
    deriv_seTransform_pos tendsto_seTransform_atBot tendsto_seTransform_atTop fun lam hlam ↦ by
      rw [show transformedIntegrand (scalarResolventIntegrand α lam) seTransform =
          seIntegrand α lam from funext (transformedIntegrand_seTransform α lam)]
      exact quadError_seIntegrand_balanced_le hα0 hα1 hlam hd0 hd hh

/-- Target-budget specialization: $h = \sqrt{\pi d / (\alpha(1-\alpha) n_0)}$ ($n_0 \ge 1$) yields
$M + N + 1 \le n_0 + 3$ and the exact exponent $\exp(-2\sqrt{\pi d \alpha(1-\alpha)}\sqrt{n_0})$. -/
theorem opFracError_seTransform_budget_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1)
    {α d : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    let h := Real.sqrt (Real.pi * d / (α * (1 - α) * (n₀ : ℝ)))
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    M + N + 1 ≤ n₀ + 3 ∧
      opFracError L hL hL_lb α M N h seTransform ≤
        (2 * Real.sin (α * Real.pi) / Real.pi) *
          (((Real.cos d)⁻¹ *
              (1 - Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt n₀))⁻¹ +
              1 / 2) / (α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt n₀) := by
  intro h M N; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₀)
  have hh_sq : h ^ 2 = Real.pi * d / (α * (1 - α) * (n₀ : ℝ)) := Real.sq_sqrt (by positivity)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have h2pid : 2 * Real.pi * d / h =
      2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (n₀ : ℝ) := by
    have h1 : Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (n₀ : ℝ) * h = Real.pi * d := by
      dsimp [h]
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        show Real.pi * d * α * (1 - α) * (n₀ : ℝ) *
          (Real.pi * d / (α * (1 - α) * (n₀ : ℝ))) = (Real.pi * d) ^ 2 by
            field_simp [hα0.ne', h1α.ne', hn₀_pos.ne'], Real.sqrt_sq (by positivity)]
    rw [div_eq_iff hh_pos.ne']; linarith
  have hsum : Real.pi * d / (α * h ^ 2) + Real.pi * d / ((1 - α) * h ^ 2) = (n₀ : ℝ) := by
    rw [hh_sq]; field_simp [hα0.ne', h1α.ne', hn₀_pos.ne', Real.pi_pos.ne', hd0.ne']; ring
  refine ⟨?_, ?_⟩
  · have hM_lt : (M : ℝ) < Real.pi * d / (α * h ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_lt : (N : ℝ) < Real.pi * d / ((1 - α) * h ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    exact le_of_lt (Nat.cast_lt.mp (show ((M + N + 1 : ℕ) : ℝ) < ((n₀ + 3 : ℕ) : ℝ) by
      push_cast; linarith))
  · rw [mul_assoc]
    refine opFracError_le_mul_of_quadError_le hL hL_lb hα0 hα1 M N h differentiable_seTransform
      deriv_seTransform_pos tendsto_seTransform_atBot tendsto_seTransform_atTop fun lam hlam ↦ ?_
    rw [show transformedIntegrand (scalarResolventIntegrand α lam) seTransform =
        seIntegrand α lam from funext (transformedIntegrand_seTransform α lam)]
    have hexp_eq : -2 * Real.pi * d / h =
        -2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (n₀ : ℝ) := by
      rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring, h2pid]; ring
    simpa only [hexp_eq] using quadError_seIntegrand_balanced_h_of_norm hα0 hα1 hlam hd0 hd hh_pos
      (hardyStripNorm_seIntegrandComplex_le hα0 hα1 hlam hd0 hd)

/-- SE operator bound on `benchmarkOp` (``, L476) for $0 < d \le \pi/4$. -/
theorem opFracError_benchmarkOp_seTransform_le_pi_div_four {α d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError benchmarkOp isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp α M N h
        seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_seTransform_balanced_le_pi_div_four isSelfAdjoint_benchmarkOp
    hasLowerBound_benchmarkOp hα0 hα1 hd0 hd hh

/-- SE operator bound on `benchmarkOp` (``, L476) for $0 < d < \pi/2$. -/
theorem opFracError_benchmarkOp_seTransform_le {α d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d < Real.pi / 2) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError benchmarkOp isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp α M N h
        seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((Real.cos d)⁻¹ * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_seTransform_balanced_le isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp
    hα0 hα1 hd0 hd hh

/-- SE operator bound on `unboundedSeqOp` ($\ell^2(\mathbb{N}, \mathbb{C})$) for
$0 < d \le \pi/4$. -/
theorem opFracError_unboundedSeqOp_seTransform_le_pi_div_four {α d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d ≤ Real.pi / 4) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError unboundedSeqOp isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp α M N h
        seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_seTransform_balanced_le_pi_div_four isSelfAdjoint_unboundedSeqOp
    hasLowerBound_unboundedSeqOp hα0 hα1 hd0 hd hh

/-- SE operator bound on `unboundedSeqOp` ($\ell^2(\mathbb{N}, \mathbb{C})$) for
$0 < d < \pi/2$. -/
theorem opFracError_unboundedSeqOp_seTransform_le {α d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd0 : 0 < d) (hd : d < Real.pi / 2) (hh : 0 < h) :
    let M := Nat.ceil (Real.pi * d / (α * h ^ 2))
    let N := Nat.ceil (Real.pi * d / ((1 - α) * h ^ 2))
    opFracError unboundedSeqOp isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp α M N h
        seTransform ≤
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        ((((Real.cos d)⁻¹ * (1 - Real.exp (-2 * Real.pi * d / h))⁻¹ + 1 / 2) / (α * (1 - α))) *
          Real.exp (2 * Real.sqrt (3 * Real.pi * d * α * (1 - α))) *
          Real.exp (-2 * Real.sqrt (Real.pi * d * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) :=
  opFracError_seTransform_balanced_le isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp
    hα0 hα1 hd0 hd hh

end Papers.arxiv_2107_05860
