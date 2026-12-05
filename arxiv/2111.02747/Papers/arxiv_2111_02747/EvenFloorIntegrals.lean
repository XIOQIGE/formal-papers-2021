module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Half-Line Mellin Integrals for Even-Floor Exponents

Analytic infrastructure for non-integer exponents $\alpha > 2$ with $\lfloor \alpha \rfloor$ even
(equivalently $2m < \alpha < 2m + 1$ for an integer $m \ge 1$):

1. **Even-floor characterization, denominator positivity, and half-line integrability**:
   characterizes the standing condition $2 < \alpha \notin \mathbb{N}$ with $\lfloor \alpha \rfloor$
   even as $\exists m > 0,\; 2m < \alpha < 2m + 1$, establishes $\sin(\alpha \pi) > 0$ and
   positivity of $D_\alpha(s) = s^{2\alpha} - 2 s^\alpha \cos(\alpha \pi) + 1$ on $[0, \infty)$,
   and proves integrability of $s^\alpha / D_\alpha(s)$ (for $\alpha > 1$) and
   $s^{\alpha - 1} / D_\alpha(s)$ (for $\alpha > 0$) on $(0, \infty)$.
2. **Exact half-line Mellin integrals (Lemma 6.2)**: evaluates $\int_0^\infty s^{\alpha - 1} /
   D_\alpha(s)\,ds$ via an explicit $\arctan$ antiderivative and
   $\int_0^\infty s^\alpha / D_\alpha(s)\,ds$ via Cauchy--Goursat rectangle contour integration on
   $[-M, M] \times [-\pi, \pi]$ after subtracting $2\pi i$-periodic simple-pole kernels at
   $\pm i (\lfloor \alpha \rfloor + 1 - \alpha)\pi$.

## Main declarations

* `evenFloorCond_iff`: equivalence between $2 < \alpha \notin \mathbb{N}$ with `Even ⌊α⌋₊` and
  $\exists m : \mathbb{N},\; 0 < m \wedge 2m < \alpha < 2m + 1$.
* `sin_mul_pi_pos_of_even_natFloor`: $\sin(\alpha \pi) > 0$ when $\alpha > 0$ is not a natural
  number and `Even ⌊α⌋₊`.
* `evenFloorDenom`, `evenFloorDenom_def`, `evenFloorDenom_pos`: the denominator
  $s^{2\alpha} - 2 s^\alpha \cos(\alpha \pi) + 1$ and its positivity for $s \ge 0$.
* `integrableOn_rpow_div_evenFloorDenom`, `integrableOn_rpow_sub_one_div_evenFloorDenom`:
  integrability on $(0, \infty)$.
* `integral_rpow_sub_one_div_evenFloorDenom`, `integral_rpow_div_evenFloorDenom`: exact
  closed-form half-line integrals.

## Source correspondence

* `mittag-leffler06.tex`, Section 6 (`\label{se:even}`):
  - `\eqref{eq:alpha2}`: `evenFloorCond_iff`, `sin_mul_pi_pos_of_even_natFloor`, `evenFloorDenom`,
    `evenFloorDenom_def`, `evenFloorDenom_pos`, `integrableOn_rpow_div_evenFloorDenom`,
    `integrableOn_rpow_sub_one_div_evenFloorDenom`.
  - Lemma 6.2 (`\label{le:int}`, `\eqref{eq:int1}`, `\eqref{eq:int2}`):
    `integral_rpow_div_evenFloorDenom`, `integral_rpow_sub_one_div_evenFloorDenom`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Even-floor parameter regime, denominator positivity, and integrability -/

private lemma exists_nat_two_mul_lt_of_even_natFloor {α : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    ∃ m : ℕ, 2 * (m : ℝ) < α ∧ α < 2 * (m : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
  have hlt : ((⌊α⌋₊ : ℕ) : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα.le) (hnotint ⌊α⌋₊).symm
  have hhi : α < ((⌊α⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one α
  rw [hm, Nat.cast_mul, Nat.cast_ofNat] at hlt hhi
  exact ⟨m, hlt, hhi⟩

private lemma intFloor_eq_two_mul_of_bounds {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    ⌊α⌋ = 2 * (m : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma intCeil_eq_two_mul_add_one_of_bounds {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    ⌈α⌉ = 2 * (m : ℤ) + 1 :=
  Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- A real number $\alpha$ satisfies $2 < \alpha$, $\alpha \notin \mathbb{N}$, and
$\lfloor \alpha \rfloor_+$ even if and only if $2m < \alpha < 2m + 1$ for some positive natural
number $m$. -/
theorem evenFloorCond_iff {α : ℝ} :
    (2 < α ∧ (∀ n : ℕ, α ≠ n) ∧ Even ⌊α⌋₊) ↔
      ∃ m : ℕ, 0 < m ∧ (2 * m : ℝ) < α ∧ α < 2 * m + 1 := by
  constructor
  · rintro ⟨hα, hnotint, heven⟩
    obtain ⟨m, hlo, hhi⟩ := exists_nat_two_mul_lt_of_even_natFloor (by linarith) hnotint heven
    refine ⟨m, ?_, hlo, hhi⟩
    by_contra! hm0
    interval_cases m
    simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hhi
    linarith
  · rintro ⟨m, hm0, hlo, hhi⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    refine ⟨by linarith, fun n hn ↦ ?_, ?_⟩
    · subst hn
      have h1 : 2 * m < n := by exact_mod_cast hlo
      have h2 : n < 2 * m + 1 := by exact_mod_cast hhi
      omega
    · have hfl : ⌊α⌋₊ = 2 * m :=
        (Nat.floor_eq_iff (by linarith : 0 ≤ α)).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl]
      exact even_two_mul m

/-- For $\alpha > 0$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$\sin(\alpha \pi) > 0$. -/
theorem sin_mul_pi_pos_of_even_natFloor {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (heven : Even ⌊α⌋₊) :
    0 < Real.sin (α * Real.pi) := by
  obtain ⟨m, hlo, hhi⟩ := exists_nat_two_mul_lt_of_even_natFloor hα hnotint heven
  set φ : ℝ := (α - 2 * (m : ℝ)) * Real.pi
  rw [show α * Real.pi = φ + (m : ℝ) * (2 * Real.pi) by dsimp only [φ]; ring,
    Real.sin_periodic.nat_mul m φ]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) Real.pi_pos)
    (by nlinarith [Real.pi_pos])

private lemma abs_cos_mul_pi_lt_one {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (heven : Even ⌊α⌋₊) :
    -1 < Real.cos (α * Real.pi) ∧ Real.cos (α * Real.pi) < 1 := by
  have hsin := sin_mul_pi_pos_of_even_natFloor hα hnotint heven
  have hsq : Real.cos (α * Real.pi) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (α * Real.pi), sq_pos_of_pos hsin]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The branch-cut denominator $s^{2\alpha} - 2 s^\alpha \cos(\alpha \pi) + 1$ appearing in the
positive half-line integral representations for even-floor exponents $\alpha$. -/
noncomputable def evenFloorDenom (α s : ℝ) : ℝ :=
  s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1

/-- Explicit formula for `evenFloorDenom`. -/
theorem evenFloorDenom_def (α s : ℝ) :
    evenFloorDenom α s = s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1 := by
  unfold evenFloorDenom; rfl

private lemma evenFloorDenom_eq_add_sq {α s : ℝ} (hs : 0 ≤ s) :
    evenFloorDenom α s =
      (s ^ α - Real.cos (α * Real.pi)) ^ 2 + Real.sin (α * Real.pi) ^ 2 := by
  rw [evenFloorDenom_def, mul_comm 2 α, Real.rpow_mul hs, Real.rpow_two]
  linear_combination -Real.sin_sq_add_cos_sq (α * Real.pi)

private lemma half_one_sub_cos_mul_sq_le_evenFloorDenom {α s : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hs : 0 ≤ s) :
    (1 - Real.cos (α * Real.pi)) / 2 * (s ^ α + 1) ^ 2 ≤ evenFloorDenom α s := by
  have hc := abs_cos_mul_pi_lt_one hα hnotint heven
  have hid : evenFloorDenom α s - (1 - Real.cos (α * Real.pi)) / 2 * (s ^ α + 1) ^ 2 =
      (1 + Real.cos (α * Real.pi)) / 2 * (s ^ α - 1) ^ 2 := by
    rw [evenFloorDenom_def, mul_comm 2 α, Real.rpow_mul hs, Real.rpow_two]; ring
  nlinarith [sq_nonneg (s ^ α - 1)]

/-- For $\alpha > 0$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, the
denominator `evenFloorDenom α s` is strictly positive for every $s \ge 0$. -/
theorem evenFloorDenom_pos {α s : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (heven : Even ⌊α⌋₊) (hs : 0 ≤ s) :
    0 < evenFloorDenom α s := by
  rw [evenFloorDenom_eq_add_sq hs]
  have hsin := sin_mul_pi_pos_of_even_natFloor hα hnotint heven
  positivity

/-- Continuity of $s \mapsto D_\alpha(s)$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_evenFloorDenom_Ici {α : ℝ} (hα : 0 < α) :
    ContinuousOn (evenFloorDenom α) (Ici 0) := fun s _ ↦
  (((continuousWithinAt_id.rpow_const (Or.inr (by positivity))).sub
    ((continuousWithinAt_const.mul (continuousWithinAt_id.rpow_const (Or.inr hα.le))).mul
      continuousWithinAt_const)).add continuousWithinAt_const)

private lemma integrableOn_rpow_div_evenFloorDenom_of_lt {α β : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hβ_lo : -1 < β) (hβ_hi : β - 2 * α < -1) :
    IntegrableOn (fun s : ℝ ↦ s ^ β / evenFloorDenom α s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hcont : ContinuousOn (fun s : ℝ ↦ (evenFloorDenom α s)⁻¹) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_evenFloorDenom_Ici hα |>.mono Icc_subset_Ici_self).inv₀
        fun s hs ↦ (evenFloorDenom_pos hα hnotint heven hs.1).ne'
    simpa only [div_eq_mul_inv] using
      (intervalIntegral.intervalIntegrable_rpow' hβ_lo).mul_continuousOn hcont
  · set c : ℝ := (1 - Real.cos (α * Real.pi)) / 2
    have hc_pos : 0 < c := by
      have := abs_cos_mul_pi_lt_one hα hnotint heven; dsimp only [c]; linarith
    have hcont_f : ContinuousOn (fun s : ℝ ↦ s ^ β / evenFloorDenom α s) (Ioi 1) := fun s hs ↦ by
      have hs0 : 0 < s := zero_lt_one.trans hs
      exact ((continuousAt_id.rpow_const (Or.inl hs0.ne')).continuousWithinAt).div
        ((continuousOn_evenFloorDenom_Ici hα s hs0.le).mono (Ioi_subset_Ici zero_le_one))
        (evenFloorDenom_pos hα hnotint heven hs0.le).ne'
    refine ((integrableOn_Ioi_rpow_of_lt hβ_hi zero_lt_one).const_mul c⁻¹).mono'
      (hcont_f.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hden_pos := evenFloorDenom_pos hα hnotint heven hs0.le
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le β) hden_pos.le)]
    have hsq_ge : s ^ (2 * α) ≤ (s ^ α + 1) ^ 2 := by
      rw [mul_comm 2 α, Real.rpow_mul hs0.le, Real.rpow_two]
      nlinarith [Real.rpow_nonneg hs0.le α]
    have hden_ge : c * s ^ (2 * α) ≤ evenFloorDenom α s :=
      (mul_le_mul_of_nonneg_left hsq_ge hc_pos.le).trans
        (half_one_sub_cos_mul_sq_le_evenFloorDenom hα hnotint heven hs0.le)
    calc s ^ β / evenFloorDenom α s
        ≤ s ^ β / (c * s ^ (2 * α)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le β)
            (mul_pos hc_pos (Real.rpow_pos_of_pos hs0 (2 * α))) hden_ge
      _ = c⁻¹ * (s ^ β / s ^ (2 * α)) := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      _ = c⁻¹ * s ^ (β - 2 * α) := by rw [Real.rpow_sub hs0]

/-- For $\alpha > 1$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, the
function $s \mapsto s^\alpha / D_\alpha(s)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_div_evenFloorDenom {α : ℝ} (hα : 1 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    IntegrableOn (fun s : ℝ ↦ s ^ α / evenFloorDenom α s) (Ioi 0) :=
  integrableOn_rpow_div_evenFloorDenom_of_lt (by linarith) hnotint heven (by linarith) (by linarith)

/-- For $\alpha > 0$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, the
function $s \mapsto s^{\alpha - 1} / D_\alpha(s)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_sub_one_div_evenFloorDenom {α : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / evenFloorDenom α s) (Ioi 0) :=
  integrableOn_rpow_div_evenFloorDenom_of_lt hα hnotint heven (by linarith) (by linarith)

/-! ### Exact half-line integrals via antiderivatives and rectangle contour integration -/

/-- Exact evaluation of $\int_0^\infty s^{\alpha - 1} / (s^{2\alpha} - 2 s^\alpha \cos(\alpha \pi)
+ 1)\,ds$ for $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even. -/
theorem integral_rpow_sub_one_div_evenFloorDenom {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    (∫ s in Ioi (0 : ℝ),
        s ^ (α - 1) / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)) =
      Real.pi * ((⌈α⌉ : ℝ) - α) / (α * Real.sin (α * Real.pi)) := by
  obtain ⟨m, _, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hα0 : 0 < α := by linarith
  set φ : ℝ := (α - 2 * (m : ℝ)) * Real.pi
  have hφ0 : 0 < φ := mul_pos (by linarith) Real.pi_pos
  have hφpi : φ < Real.pi := by nlinarith [Real.pi_pos]
  have hsinφ : Real.sin (α * Real.pi) = Real.sin φ := by
    rw [show α * Real.pi = φ + (m : ℝ) * (2 * Real.pi) by dsimp only [φ]; ring]
    exact Real.sin_periodic.nat_mul m φ
  have hcosφ : Real.cos (α * Real.pi) = Real.cos φ := by
    rw [show α * Real.pi = φ + (m : ℝ) * (2 * Real.pi) by dsimp only [φ]; ring]
    exact Real.cos_periodic.nat_mul m φ
  have hspos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  let F : ℝ → ℝ := fun s ↦
    (α * Real.sin φ)⁻¹ * Real.arctan ((s ^ α - Real.cos φ) / Real.sin φ)
  have hcontF : ContinuousWithinAt F (Ici 0) 0 :=
    continuousWithinAt_const.mul (Real.continuous_arctan.continuousAt.comp_continuousWithinAt
      (((continuousWithinAt_id.rpow_const (Or.inr hα0.le)).sub
        continuousWithinAt_const).div_const (Real.sin φ)))
  have hderivF : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F
      (s ^ (α - 1) / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)) s := by
    intro s hs
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * s ^ (α - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')
    have harc := (Real.hasDerivAt_arctan ((s ^ α - Real.cos φ) / Real.sin φ)).comp s
      ((hrp.sub_const (Real.cos φ)).div_const (Real.sin φ))
    refine (harc.const_mul (α * Real.sin φ)⁻¹).congr_deriv ?_
    have hden := evenFloorDenom_eq_add_sq hs.le (α := α)
    rw [evenFloorDenom_def, hcosφ, hsinφ] at hden
    rw [hcosφ, hden]; field_simp [hα0.ne', hspos.ne']; ring
  have hint : IntegrableOn
      (fun s : ℝ ↦ s ^ (α - 1) / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1))
      (Ioi 0) := by
    simpa only [evenFloorDenom_def] using
      integrableOn_rpow_sub_one_div_evenFloorDenom hα0 hnotint heven
  have htend : Tendsto F atTop (𝓝 ((α * Real.sin φ)⁻¹ * (Real.pi / 2))) :=
    tendsto_const_nhds.mul ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (((tendsto_rpow_atTop hα0).atTop_add tendsto_const_nhds).atTop_mul_const
        (inv_pos.mpr hspos)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcontF hderivF hint htend
  have hF0 : F 0 = (α * Real.sin φ)⁻¹ * (φ - Real.pi / 2) := by
    dsimp only [F]
    rw [Real.zero_rpow hα0.ne', zero_sub,
      show -Real.cos φ / Real.sin φ = Real.tan (φ - Real.pi / 2) by
        rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_two,
          Real.cos_pi_div_two]; ring,
      Real.arctan_tan (by linarith) (by linarith)]
  have hceil : (⌈α⌉ : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [intCeil_eq_two_mul_add_one_of_bounds hlo hhi]; push_cast; ring
  rw [hftc, hF0, hsinφ, hceil]
  have hφ_sub : Real.pi / 2 - (φ - Real.pi / 2) = Real.pi * (2 * (m : ℝ) + 1 - α) := by
    dsimp only [φ]; ring
  field_simp [hα0.ne', hspos.ne']; linarith

private lemma cexp_sub_cexp_I_ne_zero {ψ : ℝ} (hψ : |ψ| < Real.pi) {z : ℂ}
    (hz : |z.im| ≤ Real.pi) (hne : z ≠ (ψ : ℂ) * Complex.I) :
    Complex.exp z - Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero, zero_add] at him
  have hk0 : k = 0 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have habs : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      calc |(k : ℝ)| * (2 * Real.pi)
          = |(k : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos h2pi]
        _ = |z.im - ψ| := by rw [show (k : ℝ) * (2 * Real.pi) = z.im - ψ by linarith]
        _ ≤ |z.im| + |ψ| := abs_sub _ _
        _ < 2 * Real.pi := by linarith
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hne hk

private lemma tendsto_div_of_hasDerivAt_zero {N D : ℂ → ℂ} {N' D' z₀ : ℂ}
    (hdN : HasDerivAt N N' z₀) (hdD : HasDerivAt D D' z₀)
    (hN0 : N z₀ = 0) (hD0 : D z₀ = 0) (hD' : D' ≠ 0) :
    Tendsto (fun z : ℂ ↦ N z / D z) (𝓝[≠] z₀) (𝓝 (N' / D')) := by
  have hNs : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ * N z) (𝓝[≠] z₀) (𝓝 N') :=
    (hasDerivAt_iff_tendsto_slope.mp hdN).congr fun z ↦ by
      rw [slope_def_field, hN0, sub_zero, div_eq_inv_mul]
  have hDs : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ * D z) (𝓝[≠] z₀) (𝓝 D') :=
    (hasDerivAt_iff_tendsto_slope.mp hdD).congr fun z ↦ by
      rw [slope_def_field, hD0, sub_zero, div_eq_inv_mul]
  refine (hNs.div hDs hD').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  dsimp only [Pi.div_apply]
  field_simp [sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hz)]

private noncomputable def mellinPoleRes (p ψ : ℝ) : ℂ :=
  Complex.exp ((p : ℂ) * ((ψ : ℂ) * Complex.I)) /
    (Complex.exp ((ψ : ℂ) * Complex.I) *
      (Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp (-((ψ : ℂ) * Complex.I))))

private noncomputable def mellinPoleLim (p ψ : ℝ) : ℂ :=
  let u := Complex.exp ((ψ : ℂ) * Complex.I)
  let u' := Complex.exp (-((ψ : ℂ) * Complex.I))
  let ep := Complex.exp ((p : ℂ) * ((ψ : ℂ) * Complex.I))
  (((p : ℂ) * ep * (u - u') - ep * u) / (u - u') ^ 2) / u -
    mellinPoleRes p (-ψ) * u' / (u - u')

private noncomputable def mellinStripRaw (p θ : ℝ) (z : ℂ) : ℂ :=
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let u' := Complex.exp (-((θ : ℂ) * Complex.I))
  Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
    mellinPoleRes p θ * u / (Complex.exp z - u) -
    mellinPoleRes p (-θ) * u' / (Complex.exp z - u')

private noncomputable def mellinStripKernel (p θ : ℝ) (z : ℂ) : ℂ :=
  if z = (θ : ℂ) * Complex.I then
    mellinPoleLim p θ
  else if z = -((θ : ℂ) * Complex.I) then
    mellinPoleLim p (-θ)
  else
    mellinStripRaw p θ z

private lemma mellinStripRaw_neg (p θ : ℝ) (z : ℂ) :
    mellinStripRaw p (-θ) z = mellinStripRaw p θ z := by
  dsimp only [mellinStripRaw]
  have h1 : ((-θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, neg_neg, neg_neg]; ring

private lemma cexp_I_sub_neg_ne_zero {ψ : ℝ} (hψ0 : ψ ≠ 0) (hψpi : |ψ| < Real.pi) :
    Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp (-((ψ : ℂ) * Complex.I)) ≠ 0 := by
  rw [show -((ψ : ℂ) * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  refine cexp_sub_cexp_I_ne_zero (by rwa [abs_neg]) (by simp [hψpi.le]) fun h ↦ hψ0 ?_
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero] at him
  linarith

private lemma mellinStripRaw_tendsto_pole {p ψ : ℝ} (hψ0 : ψ ≠ 0) (hψpi : |ψ| < Real.pi) :
    Tendsto (mellinStripRaw p ψ) (𝓝[≠] ((ψ : ℂ) * Complex.I)) (𝓝 (mellinPoleLim p ψ)) := by
  set z₀ : ℂ := (ψ : ℂ) * Complex.I
  set u : ℂ := Complex.exp z₀
  set u' : ℂ := Complex.exp (-z₀)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero z₀
  have hdiff_ne : u - u' ≠ 0 := cexp_I_sub_neg_ne_zero hψ0 hψpi
  let N : ℂ → ℂ := fun z ↦ Complex.exp ((p : ℂ) * z) / (Complex.exp z - u') - mellinPoleRes p ψ * u
  let D : ℂ → ℂ := fun z ↦ Complex.exp z - u
  have hd_ep : HasDerivAt (fun z : ℂ ↦ Complex.exp ((p : ℂ) * z))
      ((p : ℂ) * Complex.exp ((p : ℂ) * z₀)) z₀ := by
    have hm : HasDerivAt (fun z : ℂ ↦ (p : ℂ) * z) (p : ℂ) z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (p : ℂ)
    exact ((Complex.hasDerivAt_exp ((p : ℂ) * z₀)).comp z₀ hm).congr_deriv (mul_comm _ _)
  have hdN : HasDerivAt N
      (((p : ℂ) * Complex.exp ((p : ℂ) * z₀) * (u - u') -
        Complex.exp ((p : ℂ) * z₀) * u) / (u - u') ^ 2) z₀ :=
    (hd_ep.div ((Complex.hasDerivAt_exp z₀).sub_const u') hdiff_ne).sub_const _
  have hN0 : N z₀ = 0 := by
    dsimp only [N, mellinPoleRes, z₀, u, u']; field_simp [hu_ne, hdiff_ne]; ring
  have hQ := tendsto_div_of_hasDerivAt_zero hdN ((Complex.hasDerivAt_exp z₀).sub_const u)
    hN0 (sub_self u) hu_ne
  have hrem : Tendsto (fun z : ℂ ↦ mellinPoleRes p (-ψ) * u' / (Complex.exp z - u'))
      (𝓝[≠] z₀) (𝓝 (mellinPoleRes p (-ψ) * u' / (u - u'))) :=
    (continuousAt_const.div (Complex.continuous_exp.continuousAt.sub continuousAt_const)
      hdiff_ne).tendsto.mono_left nhdsWithin_le_nhds
  refine (hQ.sub hrem).congr fun z ↦ ?_
  dsimp only [N, D, mellinStripRaw, u, u', z₀]
  rw [sub_div, div_div, mul_comm (Complex.exp z - Complex.exp (-((ψ : ℂ) * Complex.I)))]

private lemma pole_ne_neg_pole {θ : ℝ} (hθ0 : 0 < θ) :
    (θ : ℂ) * Complex.I ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.neg_im] at him
  linarith

private lemma mellinStripKernel_continuousAt_pos {p θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ContinuousAt (mellinStripKernel p θ) ((θ : ℂ) * Complex.I) := by
  set z₀ : ℂ := (θ : ℂ) * Complex.I
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [show mellinStripKernel p θ z₀ = mellinPoleLim p θ by simp [mellinStripKernel, z₀]]
  refine (mellinStripRaw_tendsto_pole (p := p) hθ0.ne'
    (abs_lt.mpr ⟨by linarith, hθpi⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (pole_ne_neg_pole hθ0))] with z hz1 hz2
  have hne1 : z ≠ z₀ := Set.mem_compl_singleton_iff.mp hz1
  dsimp only [mellinStripKernel, z₀]
  rw [ite_eq_right hne1, ite_eq_right hz2]

private lemma mellinStripKernel_continuousAt_neg {p θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ContinuousAt (mellinStripKernel p θ) (-((θ : ℂ) * Complex.I)) := by
  set z₀ : ℂ := -((θ : ℂ) * Complex.I)
  have hne_poles : z₀ ≠ (θ : ℂ) * Complex.I := (pole_ne_neg_pole hθ0).symm
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [show mellinStripKernel p θ z₀ = mellinPoleLim p (-θ) by
    dsimp only [mellinStripKernel]; rw [ite_eq_right hne_poles]; simp [z₀]]
  have ht := mellinStripRaw_tendsto_pole (p := p) (ψ := -θ) (by linarith)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [show ((-θ : ℝ) : ℂ) * Complex.I = z₀ by dsimp only [z₀]; push_cast; ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne_poles)] with z hz1 hz2
  have hne1 : z ≠ z₀ := Set.mem_compl_singleton_iff.mp hz1
  dsimp only [mellinStripKernel, z₀]
  rw [ite_eq_right hz2, ite_eq_right hne1, mellinStripRaw_neg]

private lemma mellinStripKernel_differentiableAt {p θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    {z : ℂ} (hz : |z.im| ≤ Real.pi) (hne1 : z ≠ (θ : ℂ) * Complex.I)
    (hne2 : z ≠ -((θ : ℂ) * Complex.I)) :
    DifferentiableAt ℂ (mellinStripKernel p θ) z := by
  have hneg_eq : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hu_ne : Complex.exp z - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    cexp_sub_cexp_I_ne_zero (abs_lt.mpr ⟨by linarith, hθpi⟩) hz hne1
  have hu'_ne : Complex.exp z - Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
    rw [hneg_eq]
    exact cexp_sub_cexp_I_ne_zero (abs_lt.mpr ⟨by linarith, by linarith⟩) hz (hneg_eq ▸ hne2)
  have hd_ep : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp ((p : ℂ) * w)) z :=
    Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.const_mul (p : ℂ))
  have hd_u : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp w - Complex.exp ((θ : ℂ) * Complex.I)) z :=
    Complex.differentiable_exp.differentiableAt.sub_const _
  have hd_u' : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp w - Complex.exp (-((θ : ℂ) * Complex.I))) z :=
    Complex.differentiable_exp.differentiableAt.sub_const _
  have hraw : DifferentiableAt ℂ (mellinStripRaw p θ) z :=
    ((hd_ep.div (hd_u.mul hd_u') (mul_ne_zero hu_ne hu'_ne)).sub
      ((differentiableAt_const _).div hd_u hu_ne)).sub
      ((differentiableAt_const _).div hd_u' hu'_ne)
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne1, isOpen_ne.mem_nhds hne2] with w hw1 hw2
  dsimp only [mellinStripKernel]
  rw [ite_eq_right hw1, ite_eq_right hw2]

private lemma mellinStripKernel_horiz_diff {p θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (x : ℝ) :
    mellinStripKernel p θ ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) -
        mellinStripKernel p θ ((x : ℂ) + (Real.pi : ℝ) * Complex.I) =
      -2 * Complex.I * (Real.sin (Real.pi * p) : ℂ) *
        ((Real.exp (p * x) / (Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1) : ℝ) : ℂ) := by
  set z₁ : ℂ := (x : ℂ) + (-Real.pi : ℝ) * Complex.I
  set z₂ : ℂ := (x : ℂ) + (Real.pi : ℝ) * Complex.I
  have h1a : z₁ ≠ (θ : ℂ) * Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp [z₁] at this; linarith
  have h1b : z₁ ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
    have := congrArg Complex.im h; simp [z₁] at this; linarith
  have h2a : z₂ ≠ (θ : ℂ) * Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp [z₂] at this; linarith
  have h2b : z₂ ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
    have := congrArg Complex.im h; simp [z₂] at this; linarith
  dsimp only [mellinStripKernel]
  rw [ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h2a, ite_eq_right h2b]
  dsimp only [mellinStripRaw]
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set u' : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hex1 : Complex.exp z₁ = -(Real.exp x : ℂ) := by
    dsimp only [z₁]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp z₂ = -(Real.exp x : ℂ) := by
    dsimp only [z₂]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hpx1 : Complex.exp ((p : ℂ) * z₁) =
      (Real.exp (p * x) : ℂ) * Complex.exp (-(((Real.pi * p : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [z₁]; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hpx2 : Complex.exp ((p : ℂ) * z₂) =
      (Real.exp (p * x) : ℂ) * Complex.exp (((Real.pi * p : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z₂]; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hprod : (-(Real.exp x : ℂ) - u) * (-(Real.exp x : ℂ) - u') =
      ((Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1 : ℝ) : ℂ) := by
    have hu_inv : u * u' = 1 := by
      dsimp only [u, u']; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcos : u + u' = 2 * (Real.cos θ : ℂ) := by
      dsimp only [u, u']; rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    have hsq : (Real.exp x : ℂ) * (Real.exp x : ℂ) = (Real.exp (2 * x) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    change (-(Real.exp x : ℂ) - u) * (-(Real.exp x : ℂ) - u') =
      (Real.exp (2 * x) : ℂ) + 2 * (Real.exp x : ℂ) * (Real.cos θ : ℂ) + 1
    linear_combination hu_inv + (Real.exp x : ℂ) * hcos + hsq
  have hsin : Complex.exp (-(((Real.pi * p : ℝ) : ℂ) * Complex.I)) -
      Complex.exp (((Real.pi * p : ℝ) : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin (Real.pi * p) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination (Complex.exp (-((Real.pi * p : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * p : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  rw [hex1, hex2, hpx1, hpx2, hprod, Complex.ofReal_div]
  set D : ℂ := ((Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1 : ℝ) : ℂ)
  calc ((Real.exp (p * x) : ℂ) * Complex.exp (-(((Real.pi * p : ℝ) : ℂ) * Complex.I)) / D -
          mellinPoleRes p θ * u / (-(Real.exp x : ℂ) - u) -
          mellinPoleRes p (-θ) * u' / (-(Real.exp x : ℂ) - u')) -
        ((Real.exp (p * x) : ℂ) * Complex.exp (((Real.pi * p : ℝ) : ℂ) * Complex.I) / D -
          mellinPoleRes p θ * u / (-(Real.exp x : ℂ) - u) -
          mellinPoleRes p (-θ) * u' / (-(Real.exp x : ℂ) - u'))
      = (Real.exp (p * x) : ℂ) *
          (Complex.exp (-(((Real.pi * p : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * p : ℝ) : ℂ) * Complex.I)) / D := by ring
    _ = -2 * Complex.I * (Real.sin (Real.pi * p) : ℂ) * ((Real.exp (p * x) : ℂ) / D) := by
          rw [hsin]; ring

private lemma tendsto_mellinStripKernel_edges {p θ : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Tendsto (fun M : ℝ ↦
        Complex.I •
          ∫ y : ℝ in (-Real.pi)..Real.pi, mellinStripKernel p θ ((M : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ ↦
        Complex.I •
          ∫ y : ℝ in (-Real.pi)..Real.pi,
            mellinStripKernel p θ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (mellinPoleRes p θ + mellinPoleRes p (-θ)))) := by
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set u' : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  set R₁ : ℂ := mellinPoleRes p θ
  set R₂ : ℂ := mellinPoleRes p (-θ)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu'_norm : ‖u'‖ = 1 := by
    dsimp only [u']; rw [Complex.norm_exp]; simp
  constructor
  · rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
    refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hdom : Tendsto (fun M : ℝ ↦
        (4 * Real.exp ((p - 2) * M) + 2 * (‖R₁‖ + ‖R₂‖) * Real.exp (-M)) * (2 * Real.pi))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : p - 2 < 0))).const_mul 4
      have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * (‖R₁‖ + ‖R₂‖))
      simpa using (h1.add h2).mul_const (2 * Real.pi)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 (Real.log 2))] with M hM
    have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
    have heM : 2 ≤ Real.exp M := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hM)
    rw [norm_norm]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mellinStripKernel p θ ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -Real.pi) (b := Real.pi)
      (C := 4 * Real.exp ((p - 2) * M) + 2 * (‖R₁‖ + ‖R₂‖) * Real.exp (-M)) fun y _ ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
        show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
    · set z : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
      have hne1 : z ≠ (θ : ℂ) * Complex.I := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have hne2 : z ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith
      dsimp only [mellinStripKernel]; rw [ite_eq_right hne1, ite_eq_right hne2]
      change ‖Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
          R₁ * u / (Complex.exp z - u) - R₂ * u' / (Complex.exp z - u')‖ ≤ _
      have hDu : Real.exp M / 2 ≤ ‖Complex.exp z - u‖ := by
        have htri := norm_sub_norm_le (Complex.exp z) u
        rw [Complex.norm_exp, show z.re = M by simp [z], hu_norm] at htri; linarith
      have hDu' : Real.exp M / 2 ≤ ‖Complex.exp z - u'‖ := by
        have htri := norm_sub_norm_le (Complex.exp z) u'
        rw [Complex.norm_exp, show z.re = M by simp [z], hu'_norm] at htri; linarith
      have hpz : ((p : ℂ) * z).re = p * M := by simp [z]
      have hterm1 : ‖Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u'))‖ ≤
          4 * Real.exp ((p - 2) * M) := by
        rw [norm_div, norm_mul, Complex.norm_exp, hpz]
        calc Real.exp (p * M) / (‖Complex.exp z - u‖ * ‖Complex.exp z - u'‖)
            ≤ Real.exp (p * M) / ((Real.exp M / 2) * (Real.exp M / 2)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (mul_le_mul hDu hDu' (by positivity) (norm_nonneg _))
          _ = 4 * Real.exp ((p - 2) * M) := by
              rw [sub_mul, Real.exp_sub, show 2 * M = M + M by ring, Real.exp_add]
              field_simp [(Real.exp_pos M).ne']; ring
      have hterm2 : ‖R₁ * u / (Complex.exp z - u)‖ ≤ 2 * ‖R₁‖ * Real.exp (-M) := by
        rw [norm_div, norm_mul, hu_norm, mul_one]
        calc ‖R₁‖ / ‖Complex.exp z - u‖ ≤ ‖R₁‖ / (Real.exp M / 2) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hDu
          _ = 2 * ‖R₁‖ * Real.exp (-M) := by rw [Real.exp_neg]; field_simp
      have hterm3 : ‖R₂ * u' / (Complex.exp z - u')‖ ≤ 2 * ‖R₂‖ * Real.exp (-M) := by
        rw [norm_div, norm_mul, hu'_norm, mul_one]
        calc ‖R₂‖ / ‖Complex.exp z - u'‖ ≤ ‖R₂‖ / (Real.exp M / 2) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hDu'
          _ = 2 * ‖R₂‖ * Real.exp (-M) := by rw [Real.exp_neg]; field_simp
      have htri1 := norm_sub_le
        (Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
          R₁ * u / (Complex.exp z - u)) (R₂ * u' / (Complex.exp z - u'))
      have htri2 := norm_sub_le
        (Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')))
        (R₁ * u / (Complex.exp z - u))
      linarith
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * (R₁ + R₂) =
        Complex.I • ∫ _y : ℝ in (-Real.pi)..Real.pi, (R₁ + R₂) by
      simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]; push_cast; ring]
    refine tendsto_const_nhds.smul ?_
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun M : ℝ ↦
        (4 * Real.exp (-(p * M)) + 2 * (‖R₁‖ + ‖R₂‖) * Real.exp (-M)) * (2 * Real.pi))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp0))).const_mul 4
      have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * (‖R₁‖ + ‖R₂‖))
      simpa using (h1.add h2).mul_const (2 * Real.pi)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 (Real.log 2))] with M hM
    have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
    have heM : Real.exp (-M) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos M)]
      have hle : 2 ≤ Real.exp M := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hM)
      linarith
    have hint_q : IntervalIntegrable
        (fun y : ℝ ↦ mellinStripKernel p θ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := by
      have hline : Continuous (fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hy
      have hne1 : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ (θ : ℂ) * Complex.I := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hne2 : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      exact (ContinuousAt.comp (g := mellinStripKernel p θ)
        (f := fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (mellinStripKernel_differentiableAt hθ0 hθpi (by simpa using abs_le.mpr hy)
          hne1 hne2).continuousAt hline.continuousAt).continuousWithinAt
    rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mellinStripKernel p θ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (R₁ + R₂))
      (a := -Real.pi) (b := Real.pi)
      (C := 4 * Real.exp (-(p * M)) + 2 * (‖R₁‖ + ‖R₂‖) * Real.exp (-M)) fun y _ ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
        show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
    · set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hne1 : z ≠ (θ : ℂ) * Complex.I := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have hne2 : z ≠ -((θ : ℂ) * Complex.I) := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have hDu : 1 / 2 ≤ ‖Complex.exp z - u‖ := by
        have htri := norm_sub_norm_le u (Complex.exp z)
        rw [norm_sub_rev, hu_norm, Complex.norm_exp, show z.re = -M by simp [z]] at htri
        linarith
      have hDu' : 1 / 2 ≤ ‖Complex.exp z - u'‖ := by
        have htri := norm_sub_norm_le u' (Complex.exp z)
        rw [norm_sub_rev, hu'_norm, Complex.norm_exp, show z.re = -M by simp [z]] at htri
        linarith
      have hDu_ne : Complex.exp z - u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hDu)
      have hDu'_ne : Complex.exp z - u' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hDu')
      have hsplit : mellinStripKernel p θ z - (R₁ + R₂) =
          Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
            R₁ * Complex.exp z / (Complex.exp z - u) -
            R₂ * Complex.exp z / (Complex.exp z - u') := by
        dsimp only [mellinStripKernel]; rw [ite_eq_right hne1, ite_eq_right hne2]
        change Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
          R₁ * u / (Complex.exp z - u) - R₂ * u' / (Complex.exp z - u') - (R₁ + R₂) = _
        field_simp [hDu_ne, hDu'_ne]; ring
      rw [hsplit]
      have hpz : ((p : ℂ) * z).re = -(p * M) := by simp [z, mul_neg]
      have hzre : z.re = -M := by simp [z]
      have hterm1 : ‖Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u'))‖ ≤
          4 * Real.exp (-(p * M)) := by
        rw [norm_div, norm_mul, Complex.norm_exp, hpz]
        calc Real.exp (-(p * M)) / (‖Complex.exp z - u‖ * ‖Complex.exp z - u'‖)
            ≤ Real.exp (-(p * M)) / ((1 / 2) * (1 / 2)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (mul_le_mul hDu hDu' (by positivity) (norm_nonneg _))
          _ = 4 * Real.exp (-(p * M)) := by ring
      have hterm2 : ‖R₁ * Complex.exp z / (Complex.exp z - u)‖ ≤ 2 * ‖R₁‖ * Real.exp (-M) := by
        rw [norm_div, norm_mul, Complex.norm_exp, hzre]
        calc ‖R₁‖ * Real.exp (-M) / ‖Complex.exp z - u‖ ≤ ‖R₁‖ * Real.exp (-M) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hDu
          _ = 2 * ‖R₁‖ * Real.exp (-M) := by ring
      have hterm3 : ‖R₂ * Complex.exp z / (Complex.exp z - u')‖ ≤ 2 * ‖R₂‖ * Real.exp (-M) := by
        rw [norm_div, norm_mul, Complex.norm_exp, hzre]
        calc ‖R₂‖ * Real.exp (-M) / ‖Complex.exp z - u'‖ ≤ ‖R₂‖ * Real.exp (-M) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hDu'
          _ = 2 * ‖R₂‖ * Real.exp (-M) := by ring
      have htri1 := norm_sub_le
        (Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')) -
          R₁ * Complex.exp z / (Complex.exp z - u)) (R₂ * Complex.exp z / (Complex.exp z - u'))
      have htri2 := norm_sub_le
        (Complex.exp ((p : ℂ) * z) / ((Complex.exp z - u) * (Complex.exp z - u')))
        (R₁ * Complex.exp z / (Complex.exp z - u))
      linarith

private lemma mellinPoleRes_add_neg {p θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    mellinPoleRes p θ + mellinPoleRes p (-θ) =
      ((Real.sin ((p - 1) * θ) / Real.sin θ : ℝ) : ℂ) := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set u' : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have h1 : ((-θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by push_cast; ring
  dsimp only [mellinPoleRes]
  rw [h1, neg_neg]
  change Complex.exp ((p : ℂ) * ((θ : ℂ) * Complex.I)) / (u * (u - u')) +
    Complex.exp ((p : ℂ) * -((θ : ℂ) * Complex.I)) / (u' * (u' - u)) = _
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu'_ne : u' ≠ 0 := Complex.exp_ne_zero _
  have hdiff : u - u' = 2 * Complex.I * (Real.sin θ : ℂ) := by
    dsimp only [u, u']; rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination -(Complex.exp (-((θ : ℂ) * Complex.I)) -
      Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_sq
  have hdiff_ne : u - u' ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have hep1 : Complex.exp ((p : ℂ) * ((θ : ℂ) * Complex.I)) =
      u * Complex.exp ((((p - 1) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hep2 : Complex.exp ((p : ℂ) * -((θ : ℂ) * Complex.I)) =
      u' * Complex.exp (-((((p - 1) * θ : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [u']; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hnum : Complex.exp ((((p - 1) * θ : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((p - 1) * θ : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin ((p - 1) * θ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination -(Complex.exp (-((((p - 1) * θ : ℝ) : ℂ) * Complex.I)) -
      Complex.exp ((((p - 1) * θ : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  rw [hep1, hep2, show u' - u = -(u - u') by ring, Complex.ofReal_div]
  have hsimp : u * Complex.exp ((((p - 1) * θ : ℝ) : ℂ) * Complex.I) / (u * (u - u')) +
      u' * Complex.exp (-((((p - 1) * θ : ℝ) : ℂ) * Complex.I)) / (u' * -(u - u')) =
      (Complex.exp ((((p - 1) * θ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((p - 1) * θ : ℝ) : ℂ) * Complex.I))) / (u - u') := by
    field_simp [hu_ne, hu'_ne, hdiff_ne]; ring
  rw [hsimp, hnum, hdiff]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hs_pos.ne']

private lemma integral_exp_div_add_cos {p θ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hint : Integrable (fun x : ℝ ↦
      Real.exp (p * x) / (Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1))) :
    (∫ x : ℝ, Real.exp (p * x) / (Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1)) =
      -Real.pi * Real.sin ((p - 1) * θ) / (Real.sin (Real.pi * p) * Real.sin θ) := by
  let h : ℝ → ℝ := fun x ↦
    Real.exp (p * x) / (Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1)
  set S : Set ℂ := {(θ : ℂ) * Complex.I, -((θ : ℂ) * Complex.I)}
  have hS_cnt : S.Countable := (Set.finite_singleton _ |>.insert _).countable
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, mellinStripKernel p θ ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, mellinStripKernel p θ ((x : ℂ) + (Real.pi : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        mellinStripKernel p θ ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        mellinStripKernel p θ (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun M ↦ by
    refine Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (mellinStripKernel p θ) ⟨-M, -Real.pi⟩ ⟨M, Real.pi⟩ S hS_cnt (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · rw [Complex.mem_reProdIm, uIcc_of_le hpi_le] at hw
      by_cases heq1 : w = (θ : ℂ) * Complex.I
      · subst heq1; exact (mellinStripKernel_continuousAt_pos hθ0 hθpi).continuousWithinAt
      · by_cases heq2 : w = -((θ : ℂ) * Complex.I)
        · subst heq2; exact (mellinStripKernel_continuousAt_neg hθ0 hθpi).continuousWithinAt
        · exact (mellinStripKernel_differentiableAt hθ0 hθpi (abs_le.mpr hw.2) heq1
            heq2).continuousAt.continuousWithinAt
    · have h2 := hw.1.2
      rw [min_eq_left hpi_le, max_eq_right hpi_le] at h2
      have hnotS : w ∉ S := hw.2
      simp only [S, mem_insert_iff, mem_singleton_iff, not_or] at hnotS
      exact mellinStripKernel_differentiableAt hθ0 hθpi (abs_le.mpr ⟨h2.1.le, h2.2.le⟩)
        hnotS.1 hnotS.2
  have hhoriz : Tendsto (fun M : ℝ ↦
      (∫ x : ℝ in (-M)..M, mellinStripKernel p θ ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, mellinStripKernel p θ ((x : ℂ) + (Real.pi : ℝ) * Complex.I)))
      atTop (𝓝 (-2 * Complex.I * (Real.sin (Real.pi * p) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    have ht := (tendsto_const_nhds (x := -2 * Complex.I * (Real.sin (Real.pi * p) : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id))
    refine ht.congr fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, |c| = Real.pi →
        IntervalIntegrable (fun x : ℝ ↦ mellinStripKernel p θ ((x : ℂ) + (c : ℂ) * Complex.I))
          volume (-M) M := fun c hc ↦ by
      have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
      have hne1 : (x : ℂ) + (c : ℂ) * Complex.I ≠ (θ : ℂ) * Complex.I := fun heq ↦ by
        have him := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
        rw [him, abs_of_pos hθ0] at hc; linarith
      have hne2 : (x : ℂ) + (c : ℂ) * Complex.I ≠ -((θ : ℂ) * Complex.I) := fun heq ↦ by
        have him := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.neg_im] at him
        rw [him, abs_neg, abs_of_pos hθ0] at hc; linarith
      exact (ContinuousAt.comp (g := mellinStripKernel p θ)
        (f := fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I)
        (mellinStripKernel_differentiableAt hθ0 hθpi (by simp [hc]) hne1 hne2).continuousAt
        hline.continuousAt).continuousWithinAt
    rw [← intervalIntegral.integral_sub
        (hc_edge (-Real.pi) (by simp [abs_of_pos Real.pi_pos]))
        (hc_edge Real.pi (by simp [abs_of_pos Real.pi_pos]))]
    simp_rw [mellinStripKernel_horiz_diff hθ0 hθpi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    rfl
  obtain ⟨hright, hleft⟩ := tendsto_mellinStripKernel_edges (by linarith) hp2 hθ0 hθpi
  have heq_c : -2 * Complex.I * (Real.sin (Real.pi * p) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (mellinPoleRes p θ + mellinPoleRes p (-θ)) := by
    have huniq := tendsto_nhds_unique ((hhoriz.add hright).sub hleft)
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    rw [add_zero] at huniq; exact sub_eq_zero.mp huniq
  rw [mellinPoleRes_add_neg hθ0 hθpi] at heq_c
  set J : ℝ := ∫ x : ℝ, h x
  have hc_cancel : -(Real.sin (Real.pi * p) : ℂ) * (J : ℂ) =
      (Real.pi : ℂ) * ((Real.sin ((p - 1) * θ) / Real.sin θ : ℝ) : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination heq_c)
  have hre := congrArg Complex.re hc_cancel
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  have hsin_p_neg : Real.sin (Real.pi * p) < 0 := by
    rw [show Real.pi * p = Real.pi * (p - 1) + Real.pi by ring, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
      (by nlinarith [Real.pi_pos])
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  change J = -Real.pi * Real.sin ((p - 1) * θ) / (Real.sin (Real.pi * p) * Real.sin θ)
  field_simp [hsin_p_neg.ne, hs_pos.ne'] at hre ⊢
  linarith

/-- Exact evaluation of $\int_0^\infty s^\alpha / (s^{2\alpha} - 2 s^\alpha \cos(\alpha \pi)
+ 1)\,ds$ for $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even. -/
theorem integral_rpow_div_evenFloorDenom {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    (∫ s in Ioi (0 : ℝ),
        s ^ α / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)) =
      Real.pi * Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
        (α * Real.sin (α * Real.pi) * Real.sin (((α + 1) / α) * Real.pi)) := by
  obtain ⟨m, _, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hα0 : 0 < α := by linarith
  set p : ℝ := (α + 1) / α
  set θ : ℝ := (2 * (m : ℝ) + 1 - α) * Real.pi
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hα0]; linarith
  have hp2 : p < 2 := by dsimp only [p]; rw [div_lt_iff₀ hα0]; linarith
  have hθ0 : 0 < θ := mul_pos (by linarith) Real.pi_pos
  have hθpi : θ < Real.pi := by nlinarith [Real.pi_pos]
  have hcosθ : Real.cos θ = -Real.cos (α * Real.pi) := by
    rw [show α * Real.pi = (α - 2 * (m : ℝ)) * Real.pi + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_periodic.nat_mul m,
      show θ = Real.pi - (α - 2 * (m : ℝ)) * Real.pi by dsimp only [θ]; ring, Real.cos_pi_sub]
  have hsinθ : Real.sin θ = Real.sin (α * Real.pi) := by
    rw [show α * Real.pi = (α - 2 * (m : ℝ)) * Real.pi + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_periodic.nat_mul m,
      show θ = Real.pi - (α - 2 * (m : ℝ)) * Real.pi by dsimp only [θ]; ring, Real.sin_pi_sub]
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (x / α)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (α⁻¹ * Real.exp (x / α)) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t / α) α⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const α⁻¹
    exact hd.exp.congr_deriv (mul_comm _ _)
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    (div_left_inj₀ hα0.ne').mp (Real.exp_injective h)
  have hψ_img : ψ '' univ = Ioi (0 : ℝ) := by
    ext s; simp only [ψ, mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨_, hx⟩ ↦ hx ▸ Real.exp_pos _, fun hs ↦ ⟨α * Real.log s, by
      rw [mul_div_cancel_left₀ _ hα0.ne', Real.exp_log hs]⟩⟩
  let g : ℝ → ℝ := fun s ↦ s ^ α / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)
  let h : ℝ → ℝ := fun x ↦
    Real.exp (p * x) / (Real.exp (2 * x) + 2 * Real.exp x * Real.cos θ + 1)
  have hcov_eq : ∀ x : ℝ, |α⁻¹ * Real.exp (x / α)| • g (ψ x) = α⁻¹ * h x := fun x ↦ by
    have hex1 : (Real.exp (x / α)) ^ α = Real.exp x := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hα0.ne']
    have hex2 : (Real.exp (x / α)) ^ (2 * α) = Real.exp (2 * x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hα0.ne']
    have hexp_p : Real.exp (x / α) * Real.exp x = Real.exp (p * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [p]; field_simp [hα0.ne']; ring
    dsimp only [g, h, ψ]
    rw [smul_eq_mul, abs_of_pos (by positivity), hex1, hex2, hcosθ]
    rw [show α⁻¹ * Real.exp (x / α) *
        (Real.exp x / (Real.exp (2 * x) - 2 * Real.exp x * Real.cos (α * Real.pi) + 1)) =
      α⁻¹ * ((Real.exp (x / α) * Real.exp x) /
        (Real.exp (2 * x) + 2 * Real.exp x * -Real.cos (α * Real.pi) + 1)) by ring, hexp_p]
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa only [g, evenFloorDenom_def] using
      integrableOn_rpow_div_evenFloorDenom (by linarith) hnotint heven
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt) hψ_inj.injOn g).mp (by rwa [hψ_img])
    rw [integrableOn_univ] at hcov
    refine (hcov.const_mul α).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hcov_eq x, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul]
  have hchg : (∫ s in Ioi (0 : ℝ), g s) = α⁻¹ * ∫ x : ℝ, h x := by
    rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt) hψ_inj.injOn,
      setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq), integral_const_mul]
  have hmellin := integral_exp_div_add_cos hp1 hp2 hθ0 hθpi hh_int
  have hfl : (⌊α⌋ : ℝ) = 2 * (m : ℝ) := by
    rw [intFloor_eq_two_mul_of_bounds hlo hhi]; push_cast; ring
  have hnum_sin : -Real.sin ((p - 1) * θ) = Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) := by
    rw [hfl, show (p - 1) * θ = ((2 * (m : ℝ) + 1) / α) * Real.pi - Real.pi by
      dsimp only [p, θ]; field_simp [hα0.ne']; ring, Real.sin_sub_pi, neg_neg]
  change (∫ s in Ioi (0 : ℝ), g s) = _
  rw [hchg, show (∫ x : ℝ, h x) =
      -Real.pi * Real.sin ((p - 1) * θ) / (Real.sin (Real.pi * p) * Real.sin θ) from hmellin,
    show -Real.pi * Real.sin ((p - 1) * θ) = Real.pi * -Real.sin ((p - 1) * θ) by ring,
    hnum_sin, hsinθ, mul_comm Real.pi p]
  dsimp only [p]; field_simp [hα0.ne']

end Papers.arxiv_2111_02747
