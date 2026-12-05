module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Daniel
   Benevides da Costa, and Le-Nam Tran, "On the Secrecy Rate of Downlink NOMA in Underlay
   Spectrum Sharing with Imperfect CSI", arXiv:2105.07398 (v1),
   https://arxiv.org/abs/2105.07398. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Exponential-Logarithmic Integrals for Underlay NOMA Secrecy Rate

This module formalizes the closed-form exponential-logarithmic integral functions $\mathbb{J}_1$
and $\mathbb{J}_2$, proves the improper integral identities evaluating them via the Fundamental
Theorem of Calculus, and establishes the asymptotic vanishing of $\mathbb{J}_2$ as the peak
interference threshold $I_{\mathrm{p}} \to \infty$.

## Main declarations

- `Papers.«arxiv-2105.07398».expLogIntegralJ1`: the closed-form integral $\mathbb{J}_1$.
- `Papers.«arxiv-2105.07398».expLogIntegralJ2Formula`,
  `Papers.«arxiv-2105.07398».expLogIntegralJ2Resonant`,
  `Papers.«arxiv-2105.07398».expLogIntegralJ2`,
  `Papers.«arxiv-2105.07398».expLogIntegralJ2_eq_formula`: the closed-form integral
  $\mathbb{J}_2$ in generic and resonant regimes.
- `Papers.«arxiv-2105.07398».integrableOn_log_one_add_mul_exp_neg_div`,
  `Papers.«arxiv-2105.07398».integral_log_one_add_mul_exp_neg_div`: integrability and
  exact evaluation of $\int_s^\infty \log(1 + p x) e^{-x / \Omega}\,dx =
  \Omega\,\mathbb{J}_1(p, s, \Omega)$.
- `Papers.«arxiv-2105.07398».integrableOn_exp_neg_mul_J1`,
  `Papers.«arxiv-2105.07398».integral_exp_neg_mul_J1`,
  `Papers.«arxiv-2105.07398».integral_exp_neg_mul_J1_of_ne`,
  `Papers.«arxiv-2105.07398».integral_exp_neg_mul_inner_J1_of_ne`: integrability and exact
  evaluation of $\int_\Theta^\infty B e^{-B y}\,\mathbb{J}_1(I_{\mathrm{p}} / y, s, \Omega)\,dy$
  and the iterated improper integral for $s \ge 0$.
- `Papers.«arxiv-2105.07398».exp_neg_sub_mul_expIntegralE1_pos`,
  `Papers.«arxiv-2105.07398».expLogIntegralJ2Formula_ne_integral_of_resonant`: strict positivity
  $e^{-u} - u E_1(u) > 0$ and resonant-locus discrepancy between `expLogIntegralJ2Formula` and
  the outer integral when $B^{-1} = I_{\mathrm{p}} \Omega$.
- `Papers.«arxiv-2105.07398».tendsto_expLogIntegralJ2_atTop`,
  `Papers.«arxiv-2105.07398».tendsto_expLogIntegralJ2Formula_atTop`,
  `Papers.«arxiv-2105.07398».tendsto_deriv_expLogIntegralJ2Formula_atTop`: asymptotic vanishing
  of $\mathbb{J}_2(B, I_{\mathrm{p}} / P_{\max}, I_{\mathrm{p}}, s, \Omega)$ and its
  $I_{\mathrm{p}}$-derivative as $I_{\mathrm{p}} \to \infty$.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`):
  - Eq. (7): `expLogIntegralJ1`, `expLogIntegralJ1_def`, `expLogIntegralJ1_apply`.
  - Eq. (8): `expLogIntegralJ2Formula`, `expLogIntegralJ2Formula_def`,
    `expLogIntegralJ2Formula_apply`, `expLogIntegralJ2Resonant`, `expLogIntegralJ2Resonant_def`,
    `expLogIntegralJ2Resonant_apply`, `expLogIntegralJ2`, `expLogIntegralJ2_def`,
    `expLogIntegralJ2_apply`, `expLogIntegralJ2_eq_formula`, `exp_neg_sub_mul_expIntegralE1_pos`,
    `expLogIntegralJ2Formula_ne_integral_of_resonant`.
  - Appendix A (Proof of Theorem 1): `integrableOn_log_one_add_mul_exp_neg_div`,
    `integral_log_one_add_mul_exp_neg_div`, `integrableOn_exp_neg_mul_J1`,
    `integral_exp_neg_mul_J1`, `integral_exp_neg_mul_J1_of_ne`,
    `integral_exp_neg_mul_inner_J1_of_ne`.
  - Section IV (asymptotic $I_{\mathrm{p}} \to \infty$ limit):
    `tendsto_expLogIntegralJ2_atTop`, `tendsto_expLogIntegralJ2Formula_atTop`,
    `tendsto_deriv_expLogIntegralJ2Formula_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2105_07398

open Filter MeasureTheory Set
open scoped Topology

section Definitions

/-- Closed-form expression for the exponential-logarithmic integral $\mathbb{J}_1$:
$\exp(-\sigma^2 / \Omega) \log(1 + \sigma^2 P_{\max}) +
\exp(1 / (\Omega P_{\max})) E_1((1 / P_{\max} + \sigma^2) / \Omega)$. -/
noncomputable def expLogIntegralJ1 (Pmax sigmaSq Omega : ℝ) : ℝ :=
  Real.exp (-sigmaSq / Omega) * Real.log (1 + sigmaSq * Pmax) +
    Real.exp (1 / (Omega * Pmax)) * Real.expIntegralE1 ((1 / Omega) * (1 / Pmax + sigmaSq))

/-- Definitional unfolding lemma for `Papers.«arxiv-2105.07398».expLogIntegralJ1`. -/
lemma expLogIntegralJ1_def :
    expLogIntegralJ1 = fun Pmax sigmaSq Omega : ℝ ↦
      Real.exp (-sigmaSq / Omega) * Real.log (1 + sigmaSq * Pmax) +
        Real.exp (1 / (Omega * Pmax)) * Real.expIntegralE1 ((1 / Omega) * (1 / Pmax + sigmaSq)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2105.07398».expLogIntegralJ1`. -/
@[simp, grind =]
lemma expLogIntegralJ1_apply (Pmax sigmaSq Omega : ℝ) :
    expLogIntegralJ1 Pmax sigmaSq Omega =
      Real.exp (-sigmaSq / Omega) * Real.log (1 + sigmaSq * Pmax) +
        Real.exp (1 / (Omega * Pmax)) * Real.expIntegralE1 ((1 / Omega) * (1 / Pmax + sigmaSq)) :=
  rfl

/-- Generic non-resonant closed-form expression for the outer integral $\mathbb{J}_2$ when
$B^{-1} \neq I_{\mathrm{p}} \Omega$. -/
noncomputable def expLogIntegralJ2Formula (B Theta Ip sigmaSq Omega : ℝ) : ℝ :=
  Real.exp (-sigmaSq / Omega) * Real.cauchyExpIntegral (-B * Theta) -
    (B⁻¹ / (B⁻¹ - Ip * Omega)) *
      (Real.exp (Ip * sigmaSq * B - sigmaSq / Omega) *
        Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq)) -
      Real.exp (Theta / (Ip * Omega) - B * Theta) *
        Real.cauchyExpIntegral ((-Theta - Ip * sigmaSq) / (Ip * Omega))) +
    Real.exp (-B * Theta - sigmaSq / Omega) *
      (Real.log (1 + Ip * sigmaSq / Theta) +
        Real.exp ((Theta + Ip * sigmaSq) / (Ip * Omega)) *
          Real.expIntegralE1 ((Theta + Ip * sigmaSq) / (Ip * Omega)))

/-- Definitional unfolding lemma for
`Papers.«arxiv-2105.07398».expLogIntegralJ2Formula`. -/
lemma expLogIntegralJ2Formula_def :
    expLogIntegralJ2Formula = fun B Theta Ip sigmaSq Omega : ℝ ↦
      Real.exp (-sigmaSq / Omega) * Real.cauchyExpIntegral (-B * Theta) -
        (B⁻¹ / (B⁻¹ - Ip * Omega)) *
          (Real.exp (Ip * sigmaSq * B - sigmaSq / Omega) *
            Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq)) -
          Real.exp (Theta / (Ip * Omega) - B * Theta) *
            Real.cauchyExpIntegral ((-Theta - Ip * sigmaSq) / (Ip * Omega))) +
        Real.exp (-B * Theta - sigmaSq / Omega) *
          (Real.log (1 + Ip * sigmaSq / Theta) +
            Real.exp ((Theta + Ip * sigmaSq) / (Ip * Omega)) *
              Real.expIntegralE1 ((Theta + Ip * sigmaSq) / (Ip * Omega))) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2105.07398».expLogIntegralJ2Formula`. -/
@[simp, grind =]
lemma expLogIntegralJ2Formula_apply (B Theta Ip sigmaSq Omega : ℝ) :
    expLogIntegralJ2Formula B Theta Ip sigmaSq Omega =
      Real.exp (-sigmaSq / Omega) * Real.cauchyExpIntegral (-B * Theta) -
        (B⁻¹ / (B⁻¹ - Ip * Omega)) *
          (Real.exp (Ip * sigmaSq * B - sigmaSq / Omega) *
            Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq)) -
          Real.exp (Theta / (Ip * Omega) - B * Theta) *
            Real.cauchyExpIntegral ((-Theta - Ip * sigmaSq) / (Ip * Omega))) +
        Real.exp (-B * Theta - sigmaSq / Omega) *
          (Real.log (1 + Ip * sigmaSq / Theta) +
            Real.exp ((Theta + Ip * sigmaSq) / (Ip * Omega)) *
              Real.expIntegralE1 ((Theta + Ip * sigmaSq) / (Ip * Omega))) :=
  rfl

/-- Resonant closed-form expression for $\mathbb{J}_2$ when $B^{-1} = I_{\mathrm{p}} \Omega$. -/
noncomputable def expLogIntegralJ2Resonant (B Theta Ip sigmaSq Omega : ℝ) : ℝ :=
  Real.exp (-sigmaSq / Omega) *
    (Real.exp (-B * Theta) * Real.log (1 + Ip * sigmaSq / Theta) +
      Real.cauchyExpIntegral (-B * Theta) -
      Real.exp (B * Ip * sigmaSq) * Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq))) +
    Real.exp (-B * (Theta + Ip * sigmaSq)) -
    B * (Theta + Ip * sigmaSq) * Real.expIntegralE1 (B * (Theta + Ip * sigmaSq))

/-- Definitional unfolding lemma for
`Papers.«arxiv-2105.07398».expLogIntegralJ2Resonant`. -/
lemma expLogIntegralJ2Resonant_def :
    expLogIntegralJ2Resonant = fun B Theta Ip sigmaSq Omega : ℝ ↦
      Real.exp (-sigmaSq / Omega) *
        (Real.exp (-B * Theta) * Real.log (1 + Ip * sigmaSq / Theta) +
          Real.cauchyExpIntegral (-B * Theta) -
          Real.exp (B * Ip * sigmaSq) * Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq))) +
        Real.exp (-B * (Theta + Ip * sigmaSq)) -
        B * (Theta + Ip * sigmaSq) * Real.expIntegralE1 (B * (Theta + Ip * sigmaSq)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2105.07398».expLogIntegralJ2Resonant`. -/
@[simp, grind =]
lemma expLogIntegralJ2Resonant_apply (B Theta Ip sigmaSq Omega : ℝ) :
    expLogIntegralJ2Resonant B Theta Ip sigmaSq Omega =
      Real.exp (-sigmaSq / Omega) *
        (Real.exp (-B * Theta) * Real.log (1 + Ip * sigmaSq / Theta) +
          Real.cauchyExpIntegral (-B * Theta) -
          Real.exp (B * Ip * sigmaSq) * Real.cauchyExpIntegral (-B * (Theta + Ip * sigmaSq))) +
        Real.exp (-B * (Theta + Ip * sigmaSq)) -
        B * (Theta + Ip * sigmaSq) * Real.expIntegralE1 (B * (Theta + Ip * sigmaSq)) :=
  rfl

/-- Full closed-form evaluation of the outer exponential-logarithmic integral $\mathbb{J}_2$,
branching on whether $B^{-1} = I_{\mathrm{p}} \Omega$. -/
noncomputable def expLogIntegralJ2 (B Theta Ip sigmaSq Omega : ℝ) : ℝ :=
  if B⁻¹ = Ip * Omega then
    expLogIntegralJ2Resonant B Theta Ip sigmaSq Omega
  else
    expLogIntegralJ2Formula B Theta Ip sigmaSq Omega

/-- Definitional unfolding lemma for `Papers.«arxiv-2105.07398».expLogIntegralJ2`. -/
lemma expLogIntegralJ2_def :
    expLogIntegralJ2 = fun B Theta Ip sigmaSq Omega : ℝ ↦
      if B⁻¹ = Ip * Omega then
        expLogIntegralJ2Resonant B Theta Ip sigmaSq Omega
      else
        expLogIntegralJ2Formula B Theta Ip sigmaSq Omega :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2105.07398».expLogIntegralJ2`. -/
@[simp, grind =]
lemma expLogIntegralJ2_apply (B Theta Ip sigmaSq Omega : ℝ) :
    expLogIntegralJ2 B Theta Ip sigmaSq Omega =
      if B⁻¹ = Ip * Omega then
        expLogIntegralJ2Resonant B Theta Ip sigmaSq Omega
      else
        expLogIntegralJ2Formula B Theta Ip sigmaSq Omega :=
  rfl

/-- Under the non-resonance condition $B^{-1} \neq I_{\mathrm{p}} \Omega$,
`expLogIntegralJ2` agrees with `expLogIntegralJ2Formula`. -/
theorem expLogIntegralJ2_eq_formula {B Theta Ip sigmaSq Omega : ℝ} (h : B⁻¹ ≠ Ip * Omega) :
    expLogIntegralJ2 B Theta Ip sigmaSq Omega =
      expLogIntegralJ2Formula B Theta Ip sigmaSq Omega := by
  simp [expLogIntegralJ2_apply, h]

end Definitions

section Helpers

private lemma integrableOn_and_integral_Ioi_of_hasDerivAt {f F : ℝ → ℝ} {a : ℝ}
    (hf_nonneg : ∀ x ∈ Ioi a, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Ici a))
    (hF_cont : ContinuousWithinAt F (Ici a) a)
    (hF_deriv : ∀ x ∈ Ioi a, HasDerivAt F (f x) x)
    (hF_lim : Tendsto F atTop (𝓝 0)) :
    IntegrableOn f (Ioi a) ∧ ∫ x in Ioi a, f x = -F a := by
  have hloc : ∀ R : ℝ, IntegrableOn f (Ioc a R) := by
    intro R
    rcases le_or_gt R a with hRa | haR
    · rw [Ioc_eq_empty (not_lt.mpr hRa)]
      exact integrableOn_empty
    · exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hftc : ∀ R : ℝ, a ≤ R → ∫ x in a..R, f x = F R - F a := by
    intro R haR
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haR ?_
      (fun x hx ↦ hF_deriv x hx.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le haR).mpr (hloc R))
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact hF_cont.mono Icc_subset_Ici_self
    · exact (hF_deriv x hax).continuousAt.continuousWithinAt
  have hlim_sub : Tendsto (fun R : ℝ ↦ F R - F a) atTop (𝓝 (-F a)) := by
    simpa using hF_lim.sub (tendsto_const_nhds (x := F a))
  have hlim_norm : Tendsto (fun R : ℝ ↦ ∫ x in a..R, ‖f x‖) atTop (𝓝 (-F a)) := by
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop a] with R haR
    rw [intervalIntegral.integral_of_le haR]
    have hnorm : ∫ x in Ioc a R, ‖f x‖ = ∫ x in Ioc a R, f x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        Real.norm_of_nonneg (hf_nonneg x hx.1)
    rw [hnorm, ← intervalIntegral.integral_of_le haR, hftc R haR]
  have hf_int : IntegrableOn f (Ioi a) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (-F a) a hloc tendsto_id hlim_norm
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ x in a..R, f x) atTop (𝓝 (∫ x in Ioi a, f x)) :=
    intervalIntegral_tendsto_integral_Ioi a hf_int tendsto_id
  have hlim_int' : Tendsto (fun R : ℝ ↦ ∫ x in a..R, f x) atTop (𝓝 (-F a)) := by
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop a] with R haR
    exact (hftc R haR).symm
  exact ⟨hf_int, tendsto_nhds_unique hlim_int hlim_int'⟩

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-c * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun x : ℝ ↦ (c * x) * Real.exp (-(c * x))) atTop (𝓝 0) :=
    h1.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  have h3 := h2.const_mul c⁻¹
  rw [mul_zero] at h3
  refine h3.congr fun x ↦ ?_
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hcne]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  refine h.congr fun x ↦ ?_
  dsimp
  ring_nf

private lemma tendsto_expIntegralE1_atTop :
    Tendsto Real.expIntegralE1 atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hu).le, ← div_eq_mul_inv]
  exact Real.expIntegralE1_le_exp_neg_div hu

private lemma tendsto_cauchyExpIntegral_neg_atTop :
    Tendsto (fun u : ℝ ↦ Real.cauchyExpIntegral (-u)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ -Real.expIntegralE1 u) atTop (𝓝 0) := by
    simpa using tendsto_expIntegralE1_atTop.neg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hu).symm

private lemma tendsto_mul_expIntegralE1_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.expIntegralE1 u) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hpos : 0 < u * Real.expIntegralE1 u := mul_pos hu (Real.expIntegralE1_pos hu)
  rw [Real.norm_of_nonneg hpos.le]
  calc u * Real.expIntegralE1 u
    _ ≤ u * (Real.exp (-u) / u) :=
      mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hu) hu.le
    _ = Real.exp (-u) := mul_div_cancel₀ _ hu.ne'

end Helpers

section FirstIntegralJ1

private lemma hasDerivAt_j1Antideriv {p Omega x : ℝ}
    (hp : 0 < p) (hOmega : 0 < Omega) (hpos : 0 < 1 + p * x) :
    HasDerivAt
      (fun t : ℝ ↦ -Omega * Real.exp (-t / Omega) * Real.log (1 + p * t) -
        Omega * Real.exp (1 / (Omega * p)) * Real.expIntegralE1 ((1 + p * t) / (Omega * p)))
      (Real.log (1 + p * x) * Real.exp (-x / Omega)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Omega * Real.exp (-t / Omega)) (Real.exp (-x / Omega)) x := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ -t / Omega) (-1 / Omega) x := by
      simpa [neg_div] using (hasDerivAt_neg x).div_const Omega
    have hd := hdiv.exp.const_mul (-Omega)
    refine hd.congr_deriv ?_
    field_simp [hOmega.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + p * t)) (p / (1 + p * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + p * t) p x := by
      simpa using ((hasDerivAt_id' x).const_mul p).const_add (1 : ℝ)
    exact (hlin.log hpos.ne').congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun t : ℝ ↦ Omega * Real.exp (1 / (Omega * p)) *
        Real.expIntegralE1 ((1 + p * t) / (Omega * p)))
      (-(Omega * Real.exp (-x / Omega) * (p / (1 + p * x)))) x := by
    have hu_pos : 0 < (1 + p * x) / (Omega * p) := div_pos hpos (mul_pos hOmega hp)
    have hu : HasDerivAt (fun t : ℝ ↦ (1 + p * t) / (Omega * p)) (1 / Omega) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + p * t) p x := by
        simpa using ((hasDerivAt_id' x).const_mul p).const_add (1 : ℝ)
      have hd := hlin.div_const (Omega * p)
      refine hd.congr_deriv ?_
      field_simp [hOmega.ne', hp.ne']
    have hd := ((Real.hasDerivAt_expIntegralE1 hu_pos).comp x hu).const_mul
      (Omega * Real.exp (1 / (Omega * p)))
    refine hd.congr_deriv ?_
    have hexp : Real.exp (1 / (Omega * p)) * Real.exp (-((1 + p * x) / (Omega * p))) =
        Real.exp (-x / Omega) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hOmega.ne', hp.ne']
      ring
    calc Omega * Real.exp (1 / (Omega * p)) *
          ((-Real.exp (-((1 + p * x) / (Omega * p))) / ((1 + p * x) / (Omega * p))) * (1 / Omega))
      _ = -(Omega * (Real.exp (1 / (Omega * p)) * Real.exp (-((1 + p * x) / (Omega * p)))) /
          ((1 + p * x) / (Omega * p)) * (1 / Omega)) := by ring
      _ = -(Omega * Real.exp (-x / Omega) / ((1 + p * x) / (Omega * p)) * (1 / Omega)) := by
          rw [hexp]
      _ = -(Omega * Real.exp (-x / Omega) * (p / (1 + p * x))) := by
          field_simp [hOmega.ne', hp.ne', hpos.ne']
  exact ((h1.mul h2).sub h3).congr_deriv (by ring)

private lemma j1_integrableOn_and_integral {p Omega s : ℝ}
    (hp : 0 < p) (hOmega : 0 < Omega) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + p * x) * Real.exp (-x / Omega)) (Ioi s) ∧
      ∫ x in Ioi s, Real.log (1 + p * x) * Real.exp (-x / Omega) =
        Omega * expLogIntegralJ1 p s Omega := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + p * x) * Real.exp (-x / Omega)
  let F : ℝ → ℝ := fun x ↦ -Omega * Real.exp (-x / Omega) * Real.log (1 + p * x) -
    Omega * Real.exp (1 / (Omega * p)) * Real.expIntegralE1 ((1 + p * x) / (Omega * p))
  have h1px_pos : ∀ x ∈ Ici s, 0 < 1 + p * x := by
    intro x (hx : s ≤ x)
    have hpx : 0 ≤ p * x := mul_nonneg hp.le (hs.trans hx)
    linarith
  have hf_nonneg : ∀ x ∈ Ioi s, 0 ≤ f x := by
    intro x (hx : s < x)
    have hge1 : 1 ≤ 1 + p * x := by linarith [mul_nonneg hp.le (hs.trans hx.le)]
    exact mul_nonneg (Real.log_nonneg hge1) (Real.exp_pos _).le
  have hf_cont : ContinuousOn f (Ici s) := by
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 + p * x)) (Ici s) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).log
        fun x hx ↦ (h1px_pos x hx).ne'
    have hexp : ContinuousOn (fun x : ℝ ↦ Real.exp (-x / Omega)) (Ici s) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_id.neg.div_const Omega)
    exact hlog.mul hexp
  have hF_cont : ContinuousWithinAt F (Ici s) s :=
    (hasDerivAt_j1Antideriv hp hOmega (h1px_pos s self_mem_Ici)).continuousAt.continuousWithinAt
  have hF_deriv : ∀ x ∈ Ioi s, HasDerivAt F (f x) x :=
    fun x hx ↦ hasDerivAt_j1Antideriv hp hOmega (h1px_pos x hx.le)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun x : ℝ ↦ -Omega * Real.exp (-x / Omega) * Real.log (1 + p * x))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ ↦ (Omega * p) * (x * Real.exp (-(1 / Omega) * x)))
          atTop (𝓝 0) := by
        simpa using (tendsto_mul_exp_neg_mul_atTop (one_div_pos.mpr hOmega)).const_mul (Omega * p)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hpos1 : 0 < 1 + p * x := by linarith [mul_pos hp hx]
      have hlog_nn : 0 ≤ Real.log (1 + p * x) := Real.log_nonneg (by linarith [mul_pos hp hx])
      have hlog_le : Real.log (1 + p * x) ≤ p * x := by
        linarith [Real.log_le_sub_one_of_pos hpos1]
      have hnn : 0 ≤ Omega * Real.exp (-x / Omega) * Real.log (1 + p * x) :=
        mul_nonneg (mul_nonneg hOmega.le (Real.exp_pos _).le) hlog_nn
      rw [show -Omega * Real.exp (-x / Omega) * Real.log (1 + p * x) =
        -(Omega * Real.exp (-x / Omega) * Real.log (1 + p * x)) by ring,
        norm_neg, Real.norm_of_nonneg hnn]
      calc Omega * Real.exp (-x / Omega) * Real.log (1 + p * x)
        _ ≤ Omega * Real.exp (-x / Omega) * (p * x) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hOmega.le (Real.exp_pos _).le)
        _ = (Omega * p) * (x * Real.exp (-(1 / Omega) * x)) := by ring_nf
    have hterm2 : Tendsto (fun x : ℝ ↦ Omega * Real.exp (1 / (Omega * p)) *
        Real.expIntegralE1 ((1 + p * x) / (Omega * p))) atTop (𝓝 0) := by
      have hu : Tendsto (fun x : ℝ ↦ (1 + p * x) / (Omega * p)) atTop atTop := by
        have hlin : Tendsto (fun x : ℝ ↦ (1 / (Omega * p)) + (1 / Omega) * x) atTop atTop :=
          tendsto_const_nhds.add_atTop
            ((tendsto_const_mul_atTop_of_pos (one_div_pos.mpr hOmega)).mpr tendsto_id)
        refine hlin.congr fun x ↦ ?_
        field_simp [hOmega.ne', hp.ne']
      simpa using (tendsto_expIntegralE1_atTop.comp hu).const_mul
        (Omega * Real.exp (1 / (Omega * p)))
    simpa [F] using hterm1.sub hterm2
  obtain ⟨hint, hint_eq⟩ :=
    integrableOn_and_integral_Ioi_of_hasDerivAt hf_nonneg hf_cont hF_cont hF_deriv hF_lim
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  simp only [F, expLogIntegralJ1_apply]
  have harg : (1 + p * s) / (Omega * p) = 1 / Omega * (1 / p + s) := by
    field_simp [hOmega.ne', hp.ne']
  rw [harg]
  ring_nf

/-- Integrability of $x \mapsto \log(1 + p x) \exp(-x / \Omega)$ on $(s, \infty)$ for
$p > 0$, $\Omega > 0$, and $s \ge 0$. -/
theorem integrableOn_log_one_add_mul_exp_neg_div {p Omega s : ℝ}
    (hp : 0 < p) (hOmega : 0 < Omega) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + p * x) * Real.exp (-x / Omega)) (Ioi s) :=
  (j1_integrableOn_and_integral hp hOmega hs).1

/-- Exact evaluation of the improper integral
$\int_s^\infty \log(1 + p x) \exp(-x / \Omega)\,dx = \Omega\,\mathbb{J}_1(p, s, \Omega)$
for $p > 0$, $\Omega > 0$, and $s \ge 0$. -/
theorem integral_log_one_add_mul_exp_neg_div {p Omega s : ℝ}
    (hp : 0 < p) (hOmega : 0 < Omega) (hs : 0 ≤ s) :
    ∫ x in Ioi s, Real.log (1 + p * x) * Real.exp (-x / Omega) =
      Omega * expLogIntegralJ1 p s Omega :=
  (j1_integrableOn_and_integral hp hOmega hs).2

end FirstIntegralJ1

section SecondIntegralJ2

private lemma hasDerivAt_j2PartA {B c y : ℝ} (hB : 0 < B) (hc : 0 ≤ c) (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.exp (-B * t) * Real.log (1 + c / t) -
        Real.cauchyExpIntegral (-B * t) +
        Real.exp (B * c) * Real.cauchyExpIntegral (-B * (t + c)))
      (B * Real.exp (-B * y) * Real.log (1 + c / y)) y := by
  have hyc : 0 < y + c := add_pos_of_pos_of_nonneg hy hc
  have h1pc : 0 < 1 + c / y := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hc hy.le)
  have hnegBy : -B * y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hB.ne') hy.ne'
  have hnegByc : -B * (y + c) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hB.ne') hyc.ne'
  have hnegB : HasDerivAt (fun t : ℝ ↦ -B * t) (-B) y := by
    simpa using (hasDerivAt_id' y).const_mul (-B)
  have hexp1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-B * t)) (B * Real.exp (-B * y)) y := by
    refine hnegB.exp.neg.congr_deriv ?_
    ring
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + c / t)) (-c / (y * (y + c))) y := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ 1 + c / t) (-c / y ^ 2) y := by
      have h := (((hasDerivAt_id' y).inv hy.ne').const_mul c).const_add (1 : ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv]
      · ring
    refine (hdiv.log h1pc.ne').congr_deriv ?_
    field_simp [hy.ne', hyc.ne', h1pc.ne']
  have hei1 : HasDerivAt (fun t : ℝ ↦ Real.cauchyExpIntegral (-B * t))
      (Real.exp (-B * y) / y) y := by
    refine ((Real.hasDerivAt_cauchyExpIntegral hnegBy).comp y hnegB).congr_deriv ?_
    field_simp [hB.ne', hy.ne']
  have hei2 : HasDerivAt
      (fun t : ℝ ↦ Real.exp (B * c) * Real.cauchyExpIntegral (-B * (t + c)))
      (Real.exp (-B * y) / (y + c)) y := by
    have harg : HasDerivAt (fun t : ℝ ↦ -B * (t + c)) (-B) y := by
      simpa using ((hasDerivAt_id' y).add_const c).const_mul (-B)
    refine (((Real.hasDerivAt_cauchyExpIntegral hnegByc).comp y harg).const_mul
      (Real.exp (B * c))).congr_deriv ?_
    have hexp : Real.exp (B * c) * Real.exp (-B * (y + c)) = Real.exp (-B * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (B * c) * ((Real.exp (-B * (y + c)) / (-B * (y + c))) * (-B))
      _ = (Real.exp (B * c) * Real.exp (-B * (y + c))) / (-B * (y + c)) * (-B) := by ring
      _ = Real.exp (-B * y) / (-B * (y + c)) * (-B) := by rw [hexp]
      _ = Real.exp (-B * y) / (y + c) := by field_simp [hB.ne', hyc.ne']
  refine (((hexp1.mul hlog).sub hei1).add hei2).congr_deriv ?_
  field_simp [hy.ne', hyc.ne']
  ring

private lemma tendsto_j2PartA_atTop {B c : ℝ} (hB : 0 < B) :
    Tendsto
      (fun t : ℝ ↦ -Real.exp (-B * t) * Real.log (1 + c / t) -
        Real.cauchyExpIntegral (-B * t) +
        Real.exp (B * c) * Real.cauchyExpIntegral (-B * (t + c)))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ -Real.exp (-B * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hB).neg
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + c / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + c / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + c / t)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa using h2
  have hprod : Tendsto (fun t : ℝ ↦ -Real.exp (-B * t) * Real.log (1 + c / t)) atTop (𝓝 0) := by
    simpa using hexp.mul hlog
  have hei1 : Tendsto (fun t : ℝ ↦ Real.cauchyExpIntegral (-B * t)) atTop (𝓝 0) := by
    have h := tendsto_cauchyExpIntegral_neg_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hB).mpr tendsto_id)
    refine h.congr fun t ↦ ?_
    dsimp
    ring_nf
  have hei2 : Tendsto (fun t : ℝ ↦ Real.exp (B * c) * Real.cauchyExpIntegral (-B * (t + c)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ B * (t + c)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hB).mpr (tendsto_atTop_add_const_right atTop c tendsto_id)
    have h := (tendsto_cauchyExpIntegral_neg_atTop.comp harg).const_mul (Real.exp (B * c))
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    dsimp
    ring_nf
  simpa using (hprod.sub hei1).add hei2

private lemma hasDerivAt_j2PartB {B Ip Omega c y : ℝ}
    (hB : 0 < B) (hIp : 0 < Ip) (hOmega : 0 < Omega) (hc : 0 ≤ c) (hy : 0 < y)
    (hlam : (Ip * Omega)⁻¹ - B ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (B / ((Ip * Omega)⁻¹ - B)) *
        (Real.exp (((Ip * Omega)⁻¹ - B) * t) * Real.expIntegralE1 ((t + c) / (Ip * Omega)) +
          Real.exp (-(((Ip * Omega)⁻¹ - B) * c)) * Real.cauchyExpIntegral (-B * (t + c))))
      (B * Real.exp (((Ip * Omega)⁻¹ - B) * y) *
        Real.expIntegralE1 ((y + c) / (Ip * Omega))) y := by
  let lam : ℝ := (Ip * Omega)⁻¹ - B
  have hIpO : 0 < Ip * Omega := mul_pos hIp hOmega
  have hyc : 0 < y + c := add_pos_of_pos_of_nonneg hy hc
  have hu_pos : 0 < (y + c) / (Ip * Omega) := div_pos hyc hIpO
  have hnegByc : -B * (y + c) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hB.ne') hyc.ne'
  have hexp_lam : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t))
      (lam * Real.exp (lam * y)) y := by
    simpa [mul_comm] using ((hasDerivAt_id' y).const_mul lam).exp
  have he1 : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 ((t + c) / (Ip * Omega)))
      (-Real.exp (-((y + c) / (Ip * Omega))) / (y + c)) y := by
    have hu : HasDerivAt (fun t : ℝ ↦ (t + c) / (Ip * Omega)) (1 / (Ip * Omega)) y := by
      simpa using ((hasDerivAt_id' y).add_const c).div_const (Ip * Omega)
    refine ((Real.hasDerivAt_expIntegralE1 hu_pos).comp y hu).congr_deriv ?_
    field_simp [hIpO.ne', hyc.ne']
  have hei : HasDerivAt
      (fun t : ℝ ↦ Real.exp (-(lam * c)) * Real.cauchyExpIntegral (-B * (t + c)))
      (Real.exp (-(lam * c)) * Real.exp (-B * (y + c)) / (y + c)) y := by
    have harg : HasDerivAt (fun t : ℝ ↦ -B * (t + c)) (-B) y := by
      simpa using ((hasDerivAt_id' y).add_const c).const_mul (-B)
    refine (((Real.hasDerivAt_cauchyExpIntegral hnegByc).comp y harg).const_mul
      (Real.exp (-(lam * c)))).congr_deriv ?_
    field_simp [hB.ne', hyc.ne']
  have hexp_eq : Real.exp (lam * y) * Real.exp (-((y + c) / (Ip * Omega))) =
      Real.exp (-(lam * c)) * Real.exp (-B * (y + c)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [lam]
    field_simp [hIpO.ne']
    ring
  refine (((hexp_lam.mul he1).add hei).const_mul (B / lam)).congr_deriv ?_
  calc (B / lam) *
        ((lam * Real.exp (lam * y)) * Real.expIntegralE1 ((y + c) / (Ip * Omega)) +
          Real.exp (lam * y) * (-Real.exp (-((y + c) / (Ip * Omega))) / (y + c)) +
          Real.exp (-(lam * c)) * Real.exp (-B * (y + c)) / (y + c))
    _ = (B / lam) *
          (lam * Real.exp (lam * y) * Real.expIntegralE1 ((y + c) / (Ip * Omega)) -
            (Real.exp (lam * y) * Real.exp (-((y + c) / (Ip * Omega)))) / (y + c) +
            Real.exp (-(lam * c)) * Real.exp (-B * (y + c)) / (y + c)) := by ring
    _ = (B / lam) * (lam * Real.exp (lam * y) * Real.expIntegralE1 ((y + c) / (Ip * Omega))) := by
        rw [hexp_eq]; ring
    _ = B * Real.exp (lam * y) * Real.expIntegralE1 ((y + c) / (Ip * Omega)) := by
        rw [mul_assoc, ← mul_assoc (B / lam) lam, div_mul_cancel₀ _ hlam, mul_assoc]

private lemma tendsto_j2PartB_atTop {B Ip Omega c : ℝ}
    (hB : 0 < B) (hIp : 0 < Ip) (hOmega : 0 < Omega) (hc : 0 ≤ c) :
    Tendsto
      (fun t : ℝ ↦ (B / ((Ip * Omega)⁻¹ - B)) *
        (Real.exp (((Ip * Omega)⁻¹ - B) * t) * Real.expIntegralE1 ((t + c) / (Ip * Omega)) +
          Real.exp (-(((Ip * Omega)⁻¹ - B) * c)) * Real.cauchyExpIntegral (-B * (t + c))))
      atTop (𝓝 0) := by
  let lam : ℝ := (Ip * Omega)⁻¹ - B
  have hIpO : 0 < Ip * Omega := mul_pos hIp hOmega
  have hterm1 : Tendsto
      (fun t : ℝ ↦ Real.exp (lam * t) * Real.expIntegralE1 ((t + c) / (Ip * Omega)))
      atTop (𝓝 0) := by
    have hdom : Tendsto
        (fun t : ℝ ↦ (Ip * Omega * Real.exp (-c / (Ip * Omega))) * Real.exp (-B * t))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hB).const_mul
        (Ip * Omega * Real.exp (-c / (Ip * Omega)))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t (ht1 : 1 < t)
    have ht : 0 < t := zero_lt_one.trans ht1
    have htc : 0 < t + c := add_pos_of_pos_of_nonneg ht hc
    have hu : 0 < (t + c) / (Ip * Omega) := div_pos htc hIpO
    have hnn : 0 ≤ Real.exp (lam * t) * Real.expIntegralE1 ((t + c) / (Ip * Omega)) :=
      mul_nonneg (Real.exp_pos _).le (Real.expIntegralE1_pos hu).le
    rw [Real.norm_of_nonneg hnn]
    have hexp : Real.exp (lam * t) * Real.exp (-((t + c) / (Ip * Omega))) =
        Real.exp (-c / (Ip * Omega)) * Real.exp (-B * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [lam]
      field_simp [hIpO.ne']
      ring
    calc Real.exp (lam * t) * Real.expIntegralE1 ((t + c) / (Ip * Omega))
      _ ≤ Real.exp (lam * t) * (Real.exp (-((t + c) / (Ip * Omega))) / ((t + c) / (Ip * Omega))) :=
          mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hu) (Real.exp_pos _).le
      _ = (Ip * Omega * (Real.exp (lam * t) * Real.exp (-((t + c) / (Ip * Omega))))) / (t + c) := by
          field_simp [hIpO.ne', htc.ne']
      _ = (Ip * Omega * Real.exp (-c / (Ip * Omega)) / (t + c)) * Real.exp (-B * t) := by
          rw [hexp]; ring
      _ ≤ (Ip * Omega * Real.exp (-c / (Ip * Omega))) * Real.exp (-B * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact div_le_self (by positivity) (by linarith)
  have hterm2 : Tendsto
      (fun t : ℝ ↦ Real.exp (-(lam * c)) * Real.cauchyExpIntegral (-B * (t + c)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ B * (t + c)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hB).mpr (tendsto_atTop_add_const_right atTop c tendsto_id)
    have h := (tendsto_cauchyExpIntegral_neg_atTop.comp harg).const_mul (Real.exp (-(lam * c)))
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    dsimp
    ring_nf
  have hsum := (hterm1.add hterm2).const_mul (B / lam)
  rw [add_zero, mul_zero] at hsum
  exact hsum

private lemma hasDerivAt_j2PartB0 {B c y : ℝ} (hB : 0 < B) (hc : 0 ≤ c) (hy : 0 < y) :
    HasDerivAt
      (fun t : ℝ ↦ B * (t + c) * Real.expIntegralE1 (B * (t + c)) - Real.exp (-B * (t + c)))
      (B * Real.expIntegralE1 (B * (y + c))) y := by
  have hyc : 0 < y + c := add_pos_of_pos_of_nonneg hy hc
  have hu : 0 < B * (y + c) := mul_pos hB hyc
  have harg : HasDerivAt (fun t : ℝ ↦ B * (t + c)) B y := by
    simpa using ((hasDerivAt_id' y).add_const c).const_mul B
  have he1 : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (B * (t + c)))
      (-Real.exp (-(B * (y + c))) / (y + c)) y := by
    refine ((Real.hasDerivAt_expIntegralE1 hu).comp y harg).congr_deriv ?_
    field_simp [hB.ne', hyc.ne']
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-B * (t + c)))
      (-B * Real.exp (-B * (y + c))) y := by
    have harg2 : HasDerivAt (fun t : ℝ ↦ -B * (t + c)) (-B) y := by
      simpa using ((hasDerivAt_id' y).add_const c).const_mul (-B)
    exact harg2.exp.congr_deriv (by ring)
  refine ((harg.mul he1).sub hexp).congr_deriv ?_
  field_simp [hyc.ne']
  ring

private lemma tendsto_j2PartB0_atTop {B c : ℝ} (hB : 0 < B) :
    Tendsto
      (fun t : ℝ ↦ B * (t + c) * Real.expIntegralE1 (B * (t + c)) - Real.exp (-B * (t + c)))
      atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ ↦ B * (t + c)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hB).mpr (tendsto_atTop_add_const_right atTop c tendsto_id)
  have h1 : Tendsto (fun t : ℝ ↦ B * (t + c) * Real.expIntegralE1 (B * (t + c))) atTop (𝓝 0) :=
    tendsto_mul_expIntegralE1_atTop.comp harg
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-B * (t + c))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
    refine h.congr fun t ↦ ?_
    dsimp
    ring_nf
  simpa using h1.sub h2

private lemma j2_integrand_nonneg {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    ∀ y ∈ Ioi Theta, 0 ≤ B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega := by
  intro y (hy : Theta < y)
  have hy_pos : 0 < y := hTheta.trans hy
  have hp_pos : 0 < Ip / y := div_pos hIp hy_pos
  have hge1 : 1 ≤ 1 + s * (Ip / y) := by linarith [mul_nonneg hs hp_pos.le]
  have hu_pos : 0 < (1 / Omega) * (1 / (Ip / y) + s) :=
    mul_pos (one_div_pos.mpr hOmega) (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp_pos) hs)
  have hj1_nn : 0 ≤ expLogIntegralJ1 (Ip / y) s Omega := by
    rw [expLogIntegralJ1_apply]
    exact add_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hge1))
      (mul_nonneg (Real.exp_pos _).le (Real.expIntegralE1_pos hu_pos).le)
  exact mul_nonneg (mul_nonneg hB.le (Real.exp_pos _).le) hj1_nn

private lemma j2_integrand_continuousOn {B Theta Ip s Omega : ℝ}
    (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    ContinuousOn (fun y : ℝ ↦ B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega)
      (Ici Theta) := by
  intro y (hy : Theta ≤ y)
  have hy_pos : 0 < y := hTheta.trans_le hy
  have hp_pos : 0 < Ip / y := div_pos hIp hy_pos
  have h1_pos : 0 < 1 + s * (Ip / y) := by linarith [mul_nonneg hs hp_pos.le]
  have hu_pos : 0 < (1 / Omega) * (1 / (Ip / y) + s) :=
    mul_pos (one_div_pos.mpr hOmega) (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp_pos) hs)
  have hp_cont : ContinuousAt (fun t : ℝ ↦ Ip / t) y :=
    continuousAt_const.div continuousAt_id hy_pos.ne'
  have hlog_cont : ContinuousAt (fun t : ℝ ↦ Real.log (1 + s * (Ip / t))) y :=
    (continuousAt_const.add (continuousAt_const.mul hp_cont)).log h1_pos.ne'
  have hexp2_cont : ContinuousAt (fun t : ℝ ↦ Real.exp (1 / (Omega * (Ip / t)))) y :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul hp_cont) (mul_pos hOmega hp_pos).ne')
  have hu_cont : ContinuousAt (fun t : ℝ ↦ (1 / Omega) * (1 / (Ip / t) + s)) y :=
    continuousAt_const.mul ((continuousAt_const.div hp_cont hp_pos.ne').add continuousAt_const)
  have he1_cont : ContinuousAt
      (fun t : ℝ ↦ Real.expIntegralE1 ((1 / Omega) * (1 / (Ip / t) + s))) y :=
    ContinuousAt.comp (f := fun t : ℝ ↦ (1 / Omega) * (1 / (Ip / t) + s))
      (g := Real.expIntegralE1) (Real.hasDerivAt_expIntegralE1 hu_pos).continuousAt hu_cont
  have hj1_cont : ContinuousAt (fun t : ℝ ↦ expLogIntegralJ1 (Ip / t) s Omega) y := by
    simp only [expLogIntegralJ1_apply]
    exact (continuousAt_const.mul hlog_cont).add (hexp2_cont.mul he1_cont)
  have hpre_cont : ContinuousAt (fun t : ℝ ↦ B * Real.exp (-B * t)) y :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))
  exact (hpre_cont.mul hj1_cont).continuousWithinAt

private lemma j2_integrand_split {B Ip s Omega y : ℝ}
    (hIp : 0 < Ip) (hOmega : 0 < Omega) (hy : 0 < y) :
    B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega =
      Real.exp (-s / Omega) * (B * Real.exp (-B * y) * Real.log (1 + Ip * s / y)) +
        B * Real.exp (((Ip * Omega)⁻¹ - B) * y) *
          Real.expIntegralE1 ((y + Ip * s) / (Ip * Omega)) := by
  simp only [expLogIntegralJ1_apply]
  have harg1 : 1 + s * (Ip / y) = 1 + Ip * s / y := by ring
  have harg2 : (1 / Omega) * (1 / (Ip / y) + s) = (y + Ip * s) / (Ip * Omega) := by
    field_simp [hOmega.ne', hIp.ne', hy.ne']
  have hexp1 : Real.exp (-B * y) * Real.exp (-s / Omega) =
      Real.exp (-s / Omega) * Real.exp (-B * y) := by ring
  have hexp2 : Real.exp (-B * y) * Real.exp (1 / (Omega * (Ip / y))) =
      Real.exp (((Ip * Omega)⁻¹ - B) * y) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hOmega.ne', hIp.ne', hy.ne']
    ring
  rw [harg1, harg2]
  calc B * Real.exp (-B * y) *
        (Real.exp (-s / Omega) * Real.log (1 + Ip * s / y) +
          Real.exp (1 / (Omega * (Ip / y))) * Real.expIntegralE1 ((y + Ip * s) / (Ip * Omega)))
    _ = B * (Real.exp (-B * y) * Real.exp (-s / Omega)) * Real.log (1 + Ip * s / y) +
        B * (Real.exp (-B * y) * Real.exp (1 / (Omega * (Ip / y)))) *
          Real.expIntegralE1 ((y + Ip * s) / (Ip * Omega)) := by ring
    _ = Real.exp (-s / Omega) * (B * Real.exp (-B * y) * Real.log (1 + Ip * s / y)) +
        B * Real.exp (((Ip * Omega)⁻¹ - B) * y) *
          Real.expIntegralE1 ((y + Ip * s) / (Ip * Omega)) := by
        rw [hexp1, hexp2]; ring

private lemma j2_nonresonant_eval {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hc : 0 ≤ Ip * s) (hOmega : 0 < Omega)
    (hres : B⁻¹ ≠ Ip * Omega) :
    -(Real.exp (-s / Omega) *
        (-Real.exp (-B * Theta) * Real.log (1 + (Ip * s) / Theta) -
          Real.cauchyExpIntegral (-B * Theta) +
          Real.exp (B * (Ip * s)) * Real.cauchyExpIntegral (-B * (Theta + Ip * s))) +
      (B / ((Ip * Omega)⁻¹ - B)) *
        (Real.exp (((Ip * Omega)⁻¹ - B) * Theta) *
            Real.expIntegralE1 ((Theta + Ip * s) / (Ip * Omega)) +
          Real.exp (-(((Ip * Omega)⁻¹ - B) * (Ip * s))) *
            Real.cauchyExpIntegral (-B * (Theta + Ip * s)))) =
      expLogIntegralJ2Formula B Theta Ip s Omega := by
  let c : ℝ := Ip * s
  let lam : ℝ := (Ip * Omega)⁻¹ - B
  change -(Real.exp (-s / Omega) *
      (-Real.exp (-B * Theta) * Real.log (1 + c / Theta) -
        Real.cauchyExpIntegral (-B * Theta) +
        Real.exp (B * c) * Real.cauchyExpIntegral (-B * (Theta + c))) +
    (B / lam) *
      (Real.exp (lam * Theta) * Real.expIntegralE1 ((Theta + c) / (Ip * Omega)) +
        Real.exp (-(lam * c)) * Real.cauchyExpIntegral (-B * (Theta + c)))) =
    expLogIntegralJ2Formula B Theta Ip s Omega
  simp only [expLogIntegralJ2Formula_apply]
  have hIpO : 0 < Ip * Omega := mul_pos hIp hOmega
  have hlam : lam ≠ 0 := by
    intro h0
    apply hres
    have hB_eq : B = (Ip * Omega)⁻¹ := (sub_eq_zero.mp h0).symm
    rw [hB_eq, inv_inv]
  have hu_pos : 0 < (Theta + c) / (Ip * Omega) :=
    div_pos (add_pos_of_pos_of_nonneg hTheta hc) hIpO
  have hei_refl : Real.cauchyExpIntegral ((-Theta - c) / (Ip * Omega)) =
      -Real.expIntegralE1 ((Theta + c) / (Ip * Omega)) := by
    rw [show (-Theta - c) / (Ip * Omega) = -((Theta + c) / (Ip * Omega)) by ring]
    exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hu_pos
  have h1m : 1 - B * Ip * Omega ≠ 0 := by
    intro h0
    apply hres
    have hB_eq : B * Ip * Omega = 1 := (sub_eq_zero.mp h0).symm
    calc B⁻¹ = B⁻¹ * (B * Ip * Omega) := by rw [hB_eq, mul_one]
      _ = (B⁻¹ * B) * (Ip * Omega) := by ring
      _ = Ip * Omega := by rw [inv_mul_cancel₀ hB.ne', one_mul]
  have hcoeff : B / lam = B⁻¹ / (B⁻¹ - Ip * Omega) - 1 := by
    dsimp [lam]
    field_simp [hB.ne', hIpO.ne', hlam, h1m]
    ring
  have hexp_isB : Real.exp (Ip * s * B - s / Omega) =
      Real.exp (-s / Omega) * Real.exp (B * c) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hexp_lamC : Real.exp (-(lam * c)) = Real.exp (-s / Omega) * Real.exp (B * c) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [lam, c]
    field_simp [hIpO.ne']
    ring
  have hexp_lamT : Real.exp (Theta / (Ip * Omega) - B * Theta) = Real.exp (lam * Theta) := by
    congr 1
    dsimp [lam]
    field_simp [hIpO.ne']
  have hexp_BT : Real.exp (-B * Theta - s / Omega) =
      Real.exp (-s / Omega) * Real.exp (-B * Theta) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_prod : Real.exp (-s / Omega) * Real.exp (-B * Theta) *
      Real.exp ((Theta + c) / (Ip * Omega)) = Real.exp (lam * Theta) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [lam, c]
    field_simp [hIpO.ne']
    ring
  have hsplit_lam : (B⁻¹ / (B⁻¹ - Ip * Omega) - 1) *
      (Real.exp (lam * Theta) * Real.expIntegralE1 ((Theta + c) / (Ip * Omega)) +
        Real.exp (-s / Omega) * Real.exp (B * c) *
          Real.cauchyExpIntegral (-B * (Theta + c))) =
      (B⁻¹ / (B⁻¹ - Ip * Omega)) *
        (Real.exp (lam * Theta) * Real.expIntegralE1 ((Theta + c) / (Ip * Omega)) +
          Real.exp (-s / Omega) * Real.exp (B * c) *
            Real.cauchyExpIntegral (-B * (Theta + c))) -
      (Real.exp (-s / Omega) * Real.exp (-B * Theta) *
        Real.exp ((Theta + c) / (Ip * Omega))) *
        Real.expIntegralE1 ((Theta + c) / (Ip * Omega)) -
      Real.exp (-s / Omega) * Real.exp (B * c) *
        Real.cauchyExpIntegral (-B * (Theta + c)) := by
    rw [← hexp_prod]
    ring
  rw [hei_refl, hcoeff, hexp_isB, hexp_lamC, hexp_lamT, hexp_BT, hsplit_lam]
  dsimp [c]
  ring

private lemma j2_integrableOn_and_integral {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    IntegrableOn (fun y : ℝ ↦ B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega)
      (Ioi Theta) ∧
      ∫ y in Ioi Theta, B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega =
        expLogIntegralJ2 B Theta Ip s Omega := by
  let c : ℝ := Ip * s
  have hc : 0 ≤ c := mul_nonneg hIp.le hs
  let f : ℝ → ℝ := fun y ↦ B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega
  have hf_nonneg : ∀ y ∈ Ioi Theta, 0 ≤ f y :=
    j2_integrand_nonneg hB hTheta hIp hs hOmega
  have hf_cont : ContinuousOn f (Ici Theta) :=
    j2_integrand_continuousOn hTheta hIp hs hOmega
  by_cases hres : B⁻¹ = Ip * Omega
  · have hB_eq : B = (Ip * Omega)⁻¹ := by
      rw [← inv_inv B, hres]
    let F : ℝ → ℝ := fun y ↦
      Real.exp (-s / Omega) *
        (-Real.exp (-B * y) * Real.log (1 + c / y) -
          Real.cauchyExpIntegral (-B * y) +
          Real.exp (B * c) * Real.cauchyExpIntegral (-B * (y + c))) +
        (B * (y + c) * Real.expIntegralE1 (B * (y + c)) - Real.exp (-B * (y + c)))
    have hF_deriv_all : ∀ y : ℝ, 0 < y → HasDerivAt F (f y) y := by
      intro y hy
      have hdA := (hasDerivAt_j2PartA hB hc hy).const_mul (Real.exp (-s / Omega))
      have hdB0 := hasDerivAt_j2PartB0 hB hc hy
      refine (hdA.add hdB0).congr_deriv ?_
      have hargB : B * (y + c) = (y + c) / (Ip * Omega) := by
        rw [hB_eq]
        ring
      dsimp only [f]
      rw [j2_integrand_split hIp hOmega hy, hargB, hB_eq]
      simp [c]
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have h1 := (tendsto_j2PartA_atTop (c := c) hB).const_mul (Real.exp (-s / Omega))
      have h2 := tendsto_j2PartB0_atTop (c := c) hB
      simpa [F] using h1.add h2
    obtain ⟨hint, hint_eq⟩ := integrableOn_and_integral_Ioi_of_hasDerivAt hf_nonneg hf_cont
      (hF_deriv_all Theta hTheta).continuousAt.continuousWithinAt
      (fun y hy ↦ hF_deriv_all y (hTheta.trans hy)) hF_lim
    refine ⟨hint, ?_⟩
    rw [hint_eq]
    simp only [F, expLogIntegralJ2_apply, hres, ↓reduceIte, expLogIntegralJ2Resonant_apply, c]
    ring_nf
  · have hlam : (Ip * Omega)⁻¹ - B ≠ 0 := by
      intro h0
      apply hres
      have hB_eq : B = (Ip * Omega)⁻¹ := (sub_eq_zero.mp h0).symm
      rw [hB_eq, inv_inv]
    let lam : ℝ := (Ip * Omega)⁻¹ - B
    let F : ℝ → ℝ := fun y ↦
      Real.exp (-s / Omega) *
        (-Real.exp (-B * y) * Real.log (1 + c / y) -
          Real.cauchyExpIntegral (-B * y) +
          Real.exp (B * c) * Real.cauchyExpIntegral (-B * (y + c))) +
        (B / lam) *
          (Real.exp (lam * y) * Real.expIntegralE1 ((y + c) / (Ip * Omega)) +
            Real.exp (-(lam * c)) * Real.cauchyExpIntegral (-B * (y + c)))
    have hF_deriv_all : ∀ y : ℝ, 0 < y → HasDerivAt F (f y) y := by
      intro y hy
      have hdA := (hasDerivAt_j2PartA hB hc hy).const_mul (Real.exp (-s / Omega))
      have hdB := hasDerivAt_j2PartB hB hIp hOmega hc hy hlam
      refine (hdA.add hdB).congr_deriv ?_
      exact (j2_integrand_split hIp hOmega hy).symm
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have h1 := (tendsto_j2PartA_atTop (c := c) hB).const_mul (Real.exp (-s / Omega))
      have h2 := tendsto_j2PartB_atTop hB hIp hOmega hc
      simpa [F, lam] using h1.add h2
    obtain ⟨hint, hint_eq⟩ := integrableOn_and_integral_Ioi_of_hasDerivAt hf_nonneg hf_cont
      (hF_deriv_all Theta hTheta).continuousAt.continuousWithinAt
      (fun y hy ↦ hF_deriv_all y (hTheta.trans hy)) hF_lim
    refine ⟨hint, ?_⟩
    rw [hint_eq, expLogIntegralJ2_eq_formula hres]
    exact j2_nonresonant_eval hB hTheta hIp hc hOmega hres

/-- Integrability of $y \mapsto B \exp(-B y)\,\mathbb{J}_1(I_{\mathrm{p}} / y, s, \Omega)$ on
$(\Theta, \infty)$ for $B, \Theta, I_{\mathrm{p}}, \Omega > 0$ and $s \ge 0$. -/
theorem integrableOn_exp_neg_mul_J1 {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    IntegrableOn
      (fun y : ℝ ↦ B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega)
      (Ioi Theta) :=
  (j2_integrableOn_and_integral hB hTheta hIp hs hOmega).1

/-- Exact evaluation of the outer improper integral
$\int_\Theta^\infty B \exp(-B y)\,\mathbb{J}_1(I_{\mathrm{p}} / y, s, \Omega)\,dy =
\mathbb{J}_2(B, \Theta, I_{\mathrm{p}}, s, \Omega)$ for
$B, \Theta, I_{\mathrm{p}}, \Omega > 0$ and $s \ge 0$. -/
theorem integral_exp_neg_mul_J1 {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    ∫ y in Ioi Theta, B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega =
      expLogIntegralJ2 B Theta Ip s Omega :=
  (j2_integrableOn_and_integral hB hTheta hIp hs hOmega).2

/-- Exact evaluation of the outer improper integral in terms of `expLogIntegralJ2Formula`
under the non-resonance condition $B^{-1} \neq I_{\mathrm{p}} \Omega$. -/
theorem integral_exp_neg_mul_J1_of_ne {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hne : B⁻¹ ≠ Ip * Omega) :
    ∫ y in Ioi Theta, B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega =
      expLogIntegralJ2Formula B Theta Ip s Omega := by
  rw [integral_exp_neg_mul_J1 hB hTheta hIp hs hOmega, expLogIntegralJ2_eq_formula hne]

/-- Exact evaluation of the iterated improper integral
$\int_\Theta^\infty B \exp(-B y) \left(\int_s^\infty \log(1 + (I_{\mathrm{p}}/y) x)
\exp(-x/\Omega)\,dx\right) dy = \Omega\,\mathbb{J}_2(B, \Theta, I_{\mathrm{p}}, s, \Omega)$
under the non-resonance condition $B^{-1} \neq I_{\mathrm{p}} \Omega$. -/
theorem integral_exp_neg_mul_inner_J1_of_ne {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hne : B⁻¹ ≠ Ip * Omega) :
    ∫ y in Ioi Theta, B * Real.exp (-B * y) *
      (∫ x in Ioi s, Real.log (1 + (Ip / y) * x) * Real.exp (-x / Omega)) =
      Omega * expLogIntegralJ2Formula B Theta Ip s Omega := by
  have hcongr : EqOn
      (fun y : ℝ ↦ B * Real.exp (-B * y) *
        (∫ x in Ioi s, Real.log (1 + (Ip / y) * x) * Real.exp (-x / Omega)))
      (fun y : ℝ ↦ Omega * (B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega))
      (Ioi Theta) := by
    intro y (hy : Theta < y)
    dsimp only
    have hp : 0 < Ip / y := div_pos hIp (hTheta.trans hy)
    rw [integral_log_one_add_mul_exp_neg_div hp hOmega hs]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_neg_mul_J1_of_ne hB hTheta hIp hs hOmega hne]

end SecondIntegralJ2

section ResonantDiscrepancy

/-- Strict positivity $e^{-u} - u E_1(u) > 0$ for every $u > 0$. -/
theorem exp_neg_sub_mul_expIntegralE1_pos {u : ℝ} (hu : 0 < u) :
    0 < Real.exp (-u) - u * Real.expIntegralE1 u := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) / u - Real.exp (-t) / t
  have hu1 : u < u + 1 := by linarith
  have hg_cont : ContinuousOn g (Icc u (u + 1)) := by
    have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Icc u (u + 1)) :=
      Real.continuous_exp.comp_continuousOn continuousOn_id.neg
    exact (hexp.div_const u).sub
      (hexp.div continuousOn_id fun t ht ↦ (hu.trans_le ht.1).ne')
  have hg_nonneg : ∀ t ∈ Ioc u (u + 1), 0 ≤ g t := by
    intro t ht
    have hle : Real.exp (-t) / t ≤ Real.exp (-t) / u :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hu ht.1.le
    dsimp [g]
    linarith
  have hg_pos : 0 < g (u + 1) := by
    have hu1_pos : 0 < u + 1 := by linarith
    have heq : g (u + 1) = Real.exp (-(u + 1)) / (u * (u + 1)) := by
      dsimp [g]
      field_simp [hu.ne', hu1_pos.ne']
      ring
    rw [heq]
    exact div_pos (Real.exp_pos _) (mul_pos hu hu1_pos)
  have hint_pos : 0 < ∫ t in u..(u + 1), g t :=
    intervalIntegral.integral_pos hu1 hg_cont hg_nonneg ⟨u + 1, ⟨hu1.le, le_rfl⟩, hg_pos⟩
  have hexp_ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi u) ∧
      ∫ t in Ioi u, Real.exp (-t) = Real.exp (-u) := by
    simpa using integrableOn_and_integral_Ioi_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (-t)) (F := fun t : ℝ ↦ -Real.exp (-t))
      (fun t _ ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.comp_continuousOn continuousOn_id.neg)
      ((hasDerivAt_neg u).exp.neg.continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring))
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / u) (Ioi u) := hexp_ioi.1.div_const u
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi u) :=
    Real.integrableOn_exp_neg_div_Ioi hu
  have hg_int : IntegrableOn g (Ioi u) := hint1.sub hint2
  have hle_Ioi : ∫ t in u..(u + 1), g t ≤ ∫ t in Ioi u, g t := by
    rw [intervalIntegral.integral_of_le hu1.le]
    refine setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : u < t) ↦ ?_)
      (Eventually.of_forall Ioc_subset_Ioi_self)
    have hle : Real.exp (-t) / t ≤ Real.exp (-t) / u :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hu ht.le
    dsimp [g]
    linarith
  have hval_Ioi : ∫ t in Ioi u, g t = Real.exp (-u) / u - Real.expIntegralE1 u := by
    rw [integral_sub hint1 hint2, integral_div, hexp_ioi.2, ← Real.expIntegralE1_apply]
  have hquot_pos : 0 < Real.exp (-u) / u - Real.expIntegralE1 u := by linarith
  have hmul_pos : 0 < u * (Real.exp (-u) / u - Real.expIntegralE1 u) := mul_pos hu hquot_pos
  have hmul_eq : u * (Real.exp (-u) / u - Real.expIntegralE1 u) =
      Real.exp (-u) - u * Real.expIntegralE1 u := by
    rw [mul_sub, mul_div_cancel₀ _ hu.ne']
  linarith

/-- On the resonant locus $B^{-1} = I_{\mathrm{p}} \Omega$, the generic closed-form expression
`expLogIntegralJ2Formula` does not equal the true outer integral. -/
theorem expLogIntegralJ2Formula_ne_integral_of_resonant {B Theta Ip s Omega : ℝ}
    (hB : 0 < B) (hTheta : 0 < Theta) (hIp : 0 < Ip) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hres : B⁻¹ = Ip * Omega) :
    expLogIntegralJ2Formula B Theta Ip s Omega ≠
      ∫ y in Ioi Theta, B * Real.exp (-B * y) * expLogIntegralJ1 (Ip / y) s Omega := by
  rw [integral_exp_neg_mul_J1 hB hTheta hIp hs hOmega, expLogIntegralJ2_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hres h)]
  let u : ℝ := B * (Theta + Ip * s)
  have hu : 0 < u := mul_pos hB (add_pos_of_pos_of_nonneg hTheta (mul_nonneg hIp.le hs))
  have hB_eq : B = (Ip * Omega)⁻¹ := by rw [← inv_inv B, hres]
  have hu_eq : (Theta + Ip * s) / (Ip * Omega) = u := by dsimp [u]; rw [hB_eq]; ring
  have hu_neg : -B * (Theta + Ip * s) = -u := by dsimp [u]; ring
  have hsub_zero : B⁻¹ - Ip * Omega = 0 := sub_eq_zero.mpr hres
  have hform : expLogIntegralJ2Formula B Theta Ip s Omega =
      Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * Theta) +
        Real.exp (-B * Theta - s / Omega) *
          (Real.log (1 + Ip * s / Theta) + Real.exp u * Real.expIntegralE1 u) := by
    simp only [expLogIntegralJ2Formula_apply, hsub_zero, div_zero, zero_mul, sub_zero, hu_eq]
  have hei_neg : Real.cauchyExpIntegral (-u) = -Real.expIntegralE1 u :=
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hu
  have hexp1 : Real.exp (-s / Omega) * Real.exp (-B * Theta) =
      Real.exp (-B * Theta - s / Omega) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-s / Omega) * Real.exp (B * Ip * s) =
      Real.exp (-B * Theta - s / Omega) * Real.exp u := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [u]; ring
  have hdiff : expLogIntegralJ2Resonant B Theta Ip s Omega -
      expLogIntegralJ2Formula B Theta Ip s Omega =
      Real.exp (-u) - u * Real.expIntegralE1 u := by
    rw [hform, expLogIntegralJ2Resonant_apply, hu_neg, hei_neg]
    calc Real.exp (-s / Omega) *
          (Real.exp (-B * Theta) * Real.log (1 + Ip * s / Theta) +
            Real.cauchyExpIntegral (-B * Theta) -
            Real.exp (B * Ip * s) * (-Real.expIntegralE1 u)) +
        Real.exp (-u) -
        B * (Theta + Ip * s) * Real.expIntegralE1 (B * (Theta + Ip * s)) -
        (Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * Theta) +
          Real.exp (-B * Theta - s / Omega) *
            (Real.log (1 + Ip * s / Theta) + Real.exp u * Real.expIntegralE1 u))
      _ = (Real.exp (-s / Omega) * Real.exp (-B * Theta)) * Real.log (1 + Ip * s / Theta) +
          Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * Theta) +
          (Real.exp (-s / Omega) * Real.exp (B * Ip * s)) * Real.expIntegralE1 u +
          Real.exp (-u) - u * Real.expIntegralE1 u -
          (Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * Theta) +
            Real.exp (-B * Theta - s / Omega) * Real.log (1 + Ip * s / Theta) +
            (Real.exp (-B * Theta - s / Omega) * Real.exp u) * Real.expIntegralE1 u) := by
          dsimp [u]; ring
      _ = Real.exp (-u) - u * Real.expIntegralE1 u := by rw [hexp1, hexp2]; ring
  have hpos := exp_neg_sub_mul_expIntegralE1_pos hu
  intro heq
  linarith

end ResonantDiscrepancy

section AsymptoticLimit

private lemma tendsto_j2Formula_term2a_atTop {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) :
    Tendsto
      (fun Ip : ℝ ↦ Real.exp (Ip * s * B - s / Omega) *
        Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s)))
      atTop (𝓝 0) := by
  have hBP : 0 < B / Pmax := div_pos hB hPmax
  have hc1 : 0 < B * (1 / Pmax + s) :=
    mul_pos hB (add_pos_of_pos_of_nonneg (one_div_pos.mpr hPmax) hs)
  let c1 : ℝ := B * (1 / Pmax + s)
  have hdom : Tendsto
      (fun Ip : ℝ ↦ (Real.exp (-s / Omega) / c1) * (Ip⁻¹ * Real.exp (-B / Pmax * Ip)))
      atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.mul (tendsto_exp_neg_mul_atTop hBP)).const_mul
      (Real.exp (-s / Omega) / c1)
    rw [mul_zero, mul_zero] at h
    refine h.congr fun Ip ↦ ?_
    ring_nf
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ip (hIp : 0 < Ip)
  have hu : 0 < Ip * c1 := mul_pos hIp hc1
  have harg : -B * (Ip / Pmax + Ip * s) = -(Ip * c1) := by
    dsimp [c1]
    ring
  rw [harg, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hu, mul_neg, norm_neg,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.expIntegralE1_pos hu).le)]
  have hexp : Real.exp (Ip * s * B - s / Omega) * Real.exp (-(Ip * c1)) =
      Real.exp (-s / Omega) * Real.exp (-B / Pmax * Ip) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c1]
    ring
  calc Real.exp (Ip * s * B - s / Omega) * Real.expIntegralE1 (Ip * c1)
    _ ≤ Real.exp (Ip * s * B - s / Omega) * (Real.exp (-(Ip * c1)) / (Ip * c1)) :=
        mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hu) (Real.exp_pos _).le
    _ = (Real.exp (-s / Omega) * Real.exp (-B / Pmax * Ip)) / (Ip * c1) := by
        rw [mul_div_assoc', hexp]
    _ = (Real.exp (-s / Omega) / c1) * (Ip⁻¹ * Real.exp (-B / Pmax * Ip)) := by
        field_simp [hIp.ne', hc1.ne']

/-- Asymptotic vanishing of `expLogIntegralJ2Formula` as $I_{\mathrm{p}} \to \infty$ with
$\Theta = I_{\mathrm{p}} / P_{\max}$ for $B, P_{\max}, \Omega > 0$ and $s \ge 0$. -/
theorem tendsto_expLogIntegralJ2Formula_atTop {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    Tendsto (fun Ip : ℝ ↦ expLogIntegralJ2Formula B (Ip / Pmax) Ip s Omega) atTop (𝓝 0) := by
  have hBP : 0 < B / Pmax := div_pos hB hPmax
  have hterm1 : Tendsto
      (fun Ip : ℝ ↦ Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * (Ip / Pmax)))
      atTop (𝓝 0) := by
    have h := (tendsto_cauchyExpIntegral_neg_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hBP).mpr tendsto_id)).const_mul (Real.exp (-s / Omega))
    rw [mul_zero] at h
    refine h.congr fun Ip ↦ ?_
    dsimp
    ring_nf
  have hpref : Tendsto (fun Ip : ℝ ↦ B⁻¹ / (B⁻¹ - Ip * Omega)) atTop (𝓝 0) := by
    have hden : Tendsto (fun Ip : ℝ ↦ B⁻¹ - Ip * Omega) atTop atBot := by
      have hneg : Tendsto (fun Ip : ℝ ↦ -(Ip * Omega)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hOmega)
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
    exact tendsto_const_nhds.div_atBot hden
  have hterm2a := tendsto_j2Formula_term2a_atTop (Omega := Omega) hB hPmax hs
  have hterm2b : Tendsto
      (fun Ip : ℝ ↦ Real.exp ((Ip / Pmax) / (Ip * Omega) - B * (Ip / Pmax)) *
        Real.cauchyExpIntegral ((-(Ip / Pmax) - Ip * s) / (Ip * Omega)))
      atTop (𝓝 0) := by
    let C2b : ℝ := Real.cauchyExpIntegral (-(1 / Pmax + s) / Omega)
    have hlim : Tendsto
        (fun Ip : ℝ ↦ (Real.exp (1 / (Pmax * Omega)) * C2b) * Real.exp (-(B / Pmax) * Ip))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hBP).const_mul (Real.exp (1 / (Pmax * Omega)) * C2b)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ip (hIp : 0 < Ip)
    have hIp_ne : Ip ≠ 0 := hIp.ne'
    have hexp : Real.exp ((Ip / Pmax) / (Ip * Omega) - B * (Ip / Pmax)) =
        Real.exp (1 / (Pmax * Omega)) * Real.exp (-(B / Pmax) * Ip) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hIp_ne, hPmax.ne', hOmega.ne']
      ring
    have hei : (-(Ip / Pmax) - Ip * s) / (Ip * Omega) = -(1 / Pmax + s) / Omega := by
      field_simp [hIp_ne, hPmax.ne', hOmega.ne']
      ring
    rw [hexp, hei]
    dsimp [C2b]
    ring
  have hterm3 : Tendsto
      (fun Ip : ℝ ↦ Real.exp (-B * (Ip / Pmax) - s / Omega) *
        (Real.log (1 + Ip * s / (Ip / Pmax)) +
          Real.exp ((Ip / Pmax + Ip * s) / (Ip * Omega)) *
            Real.expIntegralE1 ((Ip / Pmax + Ip * s) / (Ip * Omega))))
      atTop (𝓝 0) := by
    let C3 : ℝ := Real.log (1 + Pmax * s) +
      Real.exp ((1 / Pmax + s) / Omega) * Real.expIntegralE1 ((1 / Pmax + s) / Omega)
    have hlim : Tendsto
        (fun Ip : ℝ ↦ (Real.exp (-s / Omega) * C3) * Real.exp (-(B / Pmax) * Ip))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hBP).const_mul (Real.exp (-s / Omega) * C3)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ip (hIp : 0 < Ip)
    have hIp_ne : Ip ≠ 0 := hIp.ne'
    have hexp : Real.exp (-B * (Ip / Pmax) - s / Omega) =
        Real.exp (-s / Omega) * Real.exp (-(B / Pmax) * Ip) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have harg1 : Ip * s / (Ip / Pmax) = Pmax * s := by
      field_simp [hIp_ne, hPmax.ne']
    have harg2 : (Ip / Pmax + Ip * s) / (Ip * Omega) = (1 / Pmax + s) / Omega := by
      field_simp [hIp_ne, hPmax.ne', hOmega.ne']
    rw [hexp, harg1, harg2]
    dsimp [C3]
    ring
  have htot := (hterm1.sub (hpref.mul (hterm2a.sub hterm2b))).add hterm3
  simpa [expLogIntegralJ2Formula_apply] using htot

/-- Asymptotic vanishing of `expLogIntegralJ2` as $I_{\mathrm{p}} \to \infty$ with
$\Theta = I_{\mathrm{p}} / P_{\max}$ for $B, P_{\max}, \Omega > 0$ and $s \ge 0$. -/
theorem tendsto_expLogIntegralJ2_atTop {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    Tendsto (fun Ip : ℝ ↦ expLogIntegralJ2 B (Ip / Pmax) Ip s Omega) atTop (𝓝 0) := by
  refine (tendsto_expLogIntegralJ2Formula_atTop hB hPmax hs hOmega).congr' ?_
  have hgt : ∀ᶠ Ip : ℝ in atTop, B⁻¹ < Ip * Omega :=
    (tendsto_id.atTop_mul_const hOmega).eventually_gt_atTop B⁻¹
  filter_upwards [hgt] with Ip (hIp : B⁻¹ < Ip * Omega)
  exact (expLogIntegralJ2_eq_formula hIp.ne).symm

private lemma hasDerivAt_j2Formula_term1 {B Pmax s Omega Ip : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hIp : 0 < Ip) :
    HasDerivAt
      (fun x : ℝ ↦ Real.exp (-s / Omega) * Real.cauchyExpIntegral (-B * (x / Pmax)))
      (Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip)) Ip := by
  let a : ℝ := B / Pmax
  have ha : 0 < a := div_pos hB hPmax
  have hne : -a * Ip ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha.ne') hIp.ne'
  have hd := ((Real.hasDerivAt_cauchyExpIntegral hne).comp Ip
    ((hasDerivAt_id' Ip).const_mul (-a))).const_mul (Real.exp (-s / Omega))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp [a]
    ring
  · dsimp [a]
    field_simp [hB.ne', hPmax.ne', hIp.ne']

private lemma hasDerivAt_j2Formula_pref {B Omega Ip : ℝ}
    (hne : B⁻¹ - Ip * Omega ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ B⁻¹ / (B⁻¹ - x * Omega))
      ((B⁻¹ * Omega) / (B⁻¹ - Ip * Omega) ^ 2) Ip := by
  have hden : HasDerivAt (fun x : ℝ ↦ B⁻¹ - x * Omega) (-Omega) Ip := by
    simpa using ((hasDerivAt_id' Ip).mul_const Omega).const_sub B⁻¹
  refine ((hden.inv hne).const_mul B⁻¹).congr_deriv ?_
  ring

private lemma hasDerivAt_j2Formula_term2a {B Pmax s Omega Ip : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hIp : 0 < Ip) :
    HasDerivAt
      (fun x : ℝ ↦ Real.exp (x * s * B - s / Omega) *
        Real.cauchyExpIntegral (-B * (x / Pmax + x * s)))
      ((s * B) * (Real.exp (Ip * s * B - s / Omega) *
          Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s))) +
        Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip)) Ip := by
  let c1 : ℝ := B * (1 / Pmax + s)
  have hc1 : 0 < c1 := mul_pos hB (add_pos_of_pos_of_nonneg (one_div_pos.mpr hPmax) hs)
  have hne : -c1 * Ip ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc1.ne') hIp.ne'
  have hexp1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * s * B - s / Omega))
      ((s * B) * Real.exp (Ip * s * B - s / Omega)) Ip := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * s * B - s / Omega) (s * B) Ip := by
      simpa using (((hasDerivAt_id' Ip).mul_const s).mul_const B).sub_const (s / Omega)
    exact hlin.exp.congr_deriv (by ring)
  have hei : HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-B * (x / Pmax + x * s)))
      (Real.exp (-(c1 * Ip)) / Ip) Ip := by
    have hd := (Real.hasDerivAt_cauchyExpIntegral hne).comp Ip
      ((hasDerivAt_id' Ip).const_mul (-c1))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · dsimp [c1]
      ring
    · have hexp_eq : Real.exp (-c1 * Ip) = Real.exp (-(c1 * Ip)) := by congr 1; ring
      rw [hexp_eq]
      field_simp [hc1.ne', hIp.ne']
  refine (hexp1.mul hei).congr_deriv ?_
  have hexp_prod : Real.exp (Ip * s * B - s / Omega) * Real.exp (-(c1 * Ip)) =
      Real.exp (-s / Omega) * Real.exp (-(B / Pmax) * Ip) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c1]
    ring
  calc (s * B) * Real.exp (Ip * s * B - s / Omega) *
        Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s)) +
      Real.exp (Ip * s * B - s / Omega) * (Real.exp (-(c1 * Ip)) / Ip)
    _ = (s * B) * (Real.exp (Ip * s * B - s / Omega) *
          Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s))) +
        (Real.exp (Ip * s * B - s / Omega) * Real.exp (-(c1 * Ip))) / Ip := by ring
    _ = (s * B) * (Real.exp (Ip * s * B - s / Omega) *
          Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s))) +
        Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip) := by
        rw [hexp_prod]; ring

private lemma hasDerivAt_j2Formula_term2b {B Pmax s Omega Ip : ℝ}
    (hPmax : 0 < Pmax) (hOmega : 0 < Omega) (hIp : 0 < Ip) :
    HasDerivAt
      (fun x : ℝ ↦ Real.exp ((x / Pmax) / (x * Omega) - B * (x / Pmax)) *
        Real.cauchyExpIntegral ((-(x / Pmax) - x * s) / (x * Omega)))
      ((Real.exp (1 / (Pmax * Omega)) * Real.cauchyExpIntegral (-(1 / Pmax + s) / Omega)) *
        (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))) Ip := by
  let C2b : ℝ := Real.exp (1 / (Pmax * Omega)) * Real.cauchyExpIntegral (-(1 / Pmax + s) / Omega)
  have hd : HasDerivAt (fun x : ℝ ↦ C2b * Real.exp (-(B / Pmax) * x))
      (C2b * (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))) Ip := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(B / Pmax) * x) (-(B / Pmax)) Ip := by
      simpa using (hasDerivAt_id' Ip).const_mul (-(B / Pmax))
    exact (hlin.exp.const_mul C2b).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hIp] with x (hx : 0 < x)
  have hx_ne : x ≠ 0 := hx.ne'
  have hexp : Real.exp ((x / Pmax) / (x * Omega) - B * (x / Pmax)) =
      Real.exp (1 / (Pmax * Omega)) * Real.exp (-(B / Pmax) * x) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hx_ne, hPmax.ne', hOmega.ne']
    ring
  have hei : (-(x / Pmax) - x * s) / (x * Omega) = -(1 / Pmax + s) / Omega := by
    field_simp [hx_ne, hPmax.ne', hOmega.ne']
    ring
  rw [hexp, hei]
  dsimp [C2b]
  ring

private lemma hasDerivAt_j2Formula_term3 {B Pmax s Omega Ip : ℝ}
    (hPmax : 0 < Pmax) (hOmega : 0 < Omega) (hIp : 0 < Ip) :
    HasDerivAt
      (fun x : ℝ ↦ Real.exp (-B * (x / Pmax) - s / Omega) *
        (Real.log (1 + x * s / (x / Pmax)) +
          Real.exp ((x / Pmax + x * s) / (x * Omega)) *
            Real.expIntegralE1 ((x / Pmax + x * s) / (x * Omega))))
      ((Real.exp (-s / Omega) *
          (Real.log (1 + Pmax * s) +
            Real.exp ((1 / Pmax + s) / Omega) * Real.expIntegralE1 ((1 / Pmax + s) / Omega))) *
        (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))) Ip := by
  let C3 : ℝ := Real.exp (-s / Omega) *
    (Real.log (1 + Pmax * s) +
      Real.exp ((1 / Pmax + s) / Omega) * Real.expIntegralE1 ((1 / Pmax + s) / Omega))
  have hd : HasDerivAt (fun x : ℝ ↦ C3 * Real.exp (-(B / Pmax) * x))
      (C3 * (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))) Ip := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(B / Pmax) * x) (-(B / Pmax)) Ip := by
      simpa using (hasDerivAt_id' Ip).const_mul (-(B / Pmax))
    exact (hlin.exp.const_mul C3).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hIp] with x (hx : 0 < x)
  have hx_ne : x ≠ 0 := hx.ne'
  have hexp : Real.exp (-B * (x / Pmax) - s / Omega) =
      Real.exp (-s / Omega) * Real.exp (-(B / Pmax) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have harg1 : x * s / (x / Pmax) = Pmax * s := by
    field_simp [hx_ne, hPmax.ne']
  have harg2 : (x / Pmax + x * s) / (x * Omega) = (1 / Pmax + s) / Omega := by
    field_simp [hx_ne, hPmax.ne', hOmega.ne']
  rw [hexp, harg1, harg2]
  dsimp [C3]
  ring

private lemma hasDerivAt_j2Formula_region {B Pmax s Omega Ip : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hIp_max : max 0 (B⁻¹ / Omega) < Ip) :
    HasDerivAt (fun x : ℝ ↦ expLogIntegralJ2Formula B (x / Pmax) x s Omega)
      (Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip) -
        (((B⁻¹ * Omega) / (B⁻¹ - Ip * Omega) ^ 2) *
            (Real.exp (Ip * s * B - s / Omega) *
                Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s)) -
              Real.exp ((Ip / Pmax) / (Ip * Omega) - B * (Ip / Pmax)) *
                Real.cauchyExpIntegral ((-(Ip / Pmax) - Ip * s) / (Ip * Omega))) +
          (B⁻¹ / (B⁻¹ - Ip * Omega)) *
            (((s * B) * (Real.exp (Ip * s * B - s / Omega) *
                  Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s))) +
                Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip)) -
              (Real.exp (1 / (Pmax * Omega)) *
                  Real.cauchyExpIntegral (-(1 / Pmax + s) / Omega)) *
                (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip)))) +
        (Real.exp (-s / Omega) * (Real.log (1 + Pmax * s) +
            Real.exp ((1 / Pmax + s) / Omega) * Real.expIntegralE1 ((1 / Pmax + s) / Omega))) *
          (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))) Ip := by
  have hIp : 0 < Ip := lt_of_le_of_lt (le_max_left _ _) hIp_max
  have hgt : B⁻¹ / Omega < Ip := lt_of_le_of_lt (le_max_right _ _) hIp_max
  have hlt : B⁻¹ < Ip * Omega := (div_lt_iff₀ hOmega).mp hgt
  have hne : B⁻¹ - Ip * Omega ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hd1 := hasDerivAt_j2Formula_term1 (s := s) (Omega := Omega) hB hPmax hIp
  have hd2 := hasDerivAt_j2Formula_pref hne
  have hd3 := hasDerivAt_j2Formula_term2a (Omega := Omega) hB hPmax hs hIp
  have hd4 := hasDerivAt_j2Formula_term2b (B := B) (s := s) hPmax hOmega hIp
  have hd5 := hasDerivAt_j2Formula_term3 (B := B) (s := s) hPmax hOmega hIp
  exact (hd1.sub (hd2.mul (hd3.sub hd4))).add hd5

/-- Asymptotic vanishing of the $I_{\mathrm{p}}$-derivative of `expLogIntegralJ2Formula` along
$\Theta = I_{\mathrm{p}} / P_{\max}$ as $I_{\mathrm{p}} \to \infty$ for
$B, P_{\max}, \Omega > 0$ and $s \ge 0$. -/
theorem tendsto_deriv_expLogIntegralJ2Formula_atTop {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    Tendsto (deriv (fun Ip : ℝ ↦ expLogIntegralJ2Formula B (Ip / Pmax) Ip s Omega))
      atTop (𝓝 0) := by
  have hBP : 0 < B / Pmax := div_pos hB hPmax
  let T2a : ℝ → ℝ := fun Ip ↦ Real.exp (Ip * s * B - s / Omega) *
    Real.cauchyExpIntegral (-B * (Ip / Pmax + Ip * s))
  let T2b : ℝ → ℝ := fun Ip ↦ Real.exp ((Ip / Pmax) / (Ip * Omega) - B * (Ip / Pmax)) *
    Real.cauchyExpIntegral ((-(Ip / Pmax) - Ip * s) / (Ip * Omega))
  let dT1 : ℝ → ℝ := fun Ip ↦ Real.exp (-s / Omega) * (Real.exp (-(B / Pmax) * Ip) / Ip)
  let dP : ℝ → ℝ := fun Ip ↦ (B⁻¹ * Omega) / (B⁻¹ - Ip * Omega) ^ 2
  let P : ℝ → ℝ := fun Ip ↦ B⁻¹ / (B⁻¹ - Ip * Omega)
  let dT2a : ℝ → ℝ := fun Ip ↦ (s * B) * T2a Ip + dT1 Ip
  let C2b : ℝ := Real.exp (1 / (Pmax * Omega)) * Real.cauchyExpIntegral (-(1 / Pmax + s) / Omega)
  let dT2b : ℝ → ℝ := fun Ip ↦ C2b * (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))
  let C3 : ℝ := Real.exp (-s / Omega) *
    (Real.log (1 + Pmax * s) +
      Real.exp ((1 / Pmax + s) / Omega) * Real.expIntegralE1 ((1 / Pmax + s) / Omega))
  let dT3 : ℝ → ℝ := fun Ip ↦ C3 * (-(B / Pmax) * Real.exp (-(B / Pmax) * Ip))
  let derivExpr : ℝ → ℝ := fun Ip ↦
    dT1 Ip - (dP Ip * (T2a Ip - T2b Ip) + P Ip * (dT2a Ip - dT2b Ip)) + dT3 Ip
  have hdT1 : Tendsto dT1 atTop (𝓝 0) := by
    have h := ((tendsto_exp_neg_mul_atTop hBP).mul tendsto_inv_atTop_zero).const_mul
      (Real.exp (-s / Omega))
    rw [mul_zero, mul_zero] at h
    refine h.congr fun Ip ↦ ?_
    dsimp [dT1]
    ring
  have hden : Tendsto (fun Ip : ℝ ↦ B⁻¹ - Ip * Omega) atTop atBot := by
    have hneg : Tendsto (fun Ip : ℝ ↦ -(Ip * Omega)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hOmega)
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
  have hP : Tendsto P atTop (𝓝 0) := tendsto_const_nhds.div_atBot hden
  have hdP : Tendsto dP atTop (𝓝 0) := by
    have hP2 : Tendsto (fun Ip : ℝ ↦ Omega / (B⁻¹ - Ip * Omega)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atBot hden
    have h := hP.mul hP2
    rw [mul_zero] at h
    refine h.congr fun Ip ↦ ?_
    dsimp [dP, P]
    rw [div_mul_div_comm, sq]
  have hT2a : Tendsto T2a atTop (𝓝 0) := tendsto_j2Formula_term2a_atTop (Omega := Omega) hB hPmax hs
  have hT2b : Tendsto T2b atTop (𝓝 0) := by
    have hlim : Tendsto (fun Ip : ℝ ↦ C2b * Real.exp (-(B / Pmax) * Ip)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hBP).const_mul C2b
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ip (hIp : 0 < Ip)
    have hx_ne : Ip ≠ 0 := hIp.ne'
    have hexp : Real.exp ((Ip / Pmax) / (Ip * Omega) - B * (Ip / Pmax)) =
        Real.exp (1 / (Pmax * Omega)) * Real.exp (-(B / Pmax) * Ip) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hx_ne, hPmax.ne', hOmega.ne']
      ring
    have hei : (-(Ip / Pmax) - Ip * s) / (Ip * Omega) = -(1 / Pmax + s) / Omega := by
      field_simp [hx_ne, hPmax.ne', hOmega.ne']
      ring
    dsimp [T2b, C2b]
    rw [hexp, hei]
    ring
  have hdT2a : Tendsto dT2a atTop (𝓝 0) := by
    simpa [dT2a] using (hT2a.const_mul (s * B)).add hdT1
  have hdT2b : Tendsto dT2b atTop (𝓝 0) := by
    simpa [dT2b] using ((tendsto_exp_neg_mul_atTop hBP).const_mul (-(B / Pmax))).const_mul C2b
  have hdT3 : Tendsto dT3 atTop (𝓝 0) := by
    simpa [dT3] using ((tendsto_exp_neg_mul_atTop hBP).const_mul (-(B / Pmax))).const_mul C3
  have hlim : Tendsto derivExpr atTop (𝓝 0) := by
    have h := (hdT1.sub ((hdP.mul (hT2a.sub hT2b)).add (hP.mul (hdT2a.sub hdT2b)))).add hdT3
    simpa [derivExpr] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (B⁻¹ / Omega))] with Ip hIp_max
  exact (hasDerivAt_j2Formula_region hB hPmax hs hOmega hIp_max).deriv.symm

/-- Differentiability of `Ip ↦ expLogIntegralJ2Formula B (Ip / Pmax) Ip s Omega` for
$I_{\mathrm{p}} > \max\{0, (B\Omega)^{-1}\}$. -/
theorem differentiableAt_expLogIntegralJ2Formula {B Pmax s Omega Ip : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hIp_max : max 0 (B⁻¹ / Omega) < Ip) :
    DifferentiableAt ℝ (fun x : ℝ ↦ expLogIntegralJ2Formula B (x / Pmax) x s Omega) Ip :=
  (hasDerivAt_j2Formula_region hB hPmax hs hOmega hIp_max).differentiableAt

end AsymptoticLimit

end Papers.arxiv_2105_07398
