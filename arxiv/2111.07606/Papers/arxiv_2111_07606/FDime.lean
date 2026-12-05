module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# $f$-DIME Variational Framework and GAN / i-DIME Duality

This module formalizes the general $f$-divergence discriminative mutual information estimation
($f$-DIME) framework and its GAN / i-DIME specialization from Section IV (``,
Eqs. (11)–(20)) of `arXiv:2111.07606v1` under standard Lean axioms:

1. **Fenchel convex duality on $(0, \infty)$**: `fenchelConjPos`, the Fenchel–Young inequality
   `fenchel_young_pos`, and tightness at the derivative `fenchelConjPos_deriv_eq`.
2. **$f$-DIME variational dual functional and plug-in estimator**: `fDimeValue`, `fDimeJointValue`,
   `fDimeChannelValue`, `ofReal_fDimeValue_le_fDiv`, Eq. (12) supremum bounds
   `iSup_ofReal_fDimeValue_le_fDiv` and `fDiv_eq_iSup_ofReal_fDimeValue_of_deriv`, global
   optimality at $T^*(x) = f'(d\mu/d\nu(x))$, and `fDimeEstimator` recovery of $I(X; Y)$.
3. **GAN / i-DIME generator**: `ganGenerator` $f_{\mathrm{GAN}}(u) = u\log u - (u+1)\log(u+1)
   + \log 4$, convexity `convexOn_ganGenerator`, inverse derivative `ganInvDeriv`, conjugate
   `ganConj`, Goodfellow GAN value function representation `fDimeValue_ganConj_log` under
   $T(x) = \log D(x)$ with $D(x) \in (0, 1)$, and exact optimal discriminator `ganOptDisc`.

## Main declarations

* `Papers.arxiv_2111_07606.fenchelConjPos`, `Papers.arxiv_2111_07606.fenchel_young_pos`,
  `Papers.arxiv_2111_07606.fenchelConjPos_deriv_eq`
* `Papers.arxiv_2111_07606.fDimeValue`, `Papers.arxiv_2111_07606.fDimeJointValue`,
  `Papers.arxiv_2111_07606.fDimeChannelValue`, `Papers.arxiv_2111_07606.fDimeEstimator`,
  `Papers.arxiv_2111_07606.ofReal_fDimeValue_le_fDiv`,
  `Papers.arxiv_2111_07606.fDiv_eq_iSup_ofReal_fDimeValue_of_deriv`,
  `Papers.arxiv_2111_07606.fDimeEstimator_opt_eq_toReal_mutualInfo`
* `Papers.arxiv_2111_07606.ganGenerator`, `Papers.arxiv_2111_07606.ganInvDeriv`,
  `Papers.arxiv_2111_07606.ganConj`, `Papers.arxiv_2111_07606.ganOptDisc`,
  `Papers.arxiv_2111_07606.fDimeValue_ganConj_log`,
  `Papers.arxiv_2111_07606.ofReal_ganValue_le_fDiv`

## Source correspondence

* `Theory.tex`: Section IV ``, Eqs. (11)–(20)
  (``, ``, ``,
  ``).

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`
for `Theory.tex:16`
and `Theory.tex:104`).
-/

public section

namespace Papers.arxiv_2111_07606

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Fenchel duality on `(0, ∞)` and the $f$-DIME variational framework -/

section FDimeFramework

/-- The Fenchel conjugate $f^*(t) = \sup_{u > 0} (u t - f(u))$ of a generator
$f : (0, \infty) \to \mathbb{R}$ restricted to positive density ratios $u \in (0, \infty)$. -/
noncomputable def fenchelConjPos (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u ↦ u * t - f u) '' Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `fenchelConjPos`. -/
theorem fenchelConjPos_def (f : ℝ → ℝ) (t : ℝ) :
    fenchelConjPos f t = sSup ((fun u ↦ u * t - f u) '' Set.Ioi (0 : ℝ)) := by rfl

/-- For any $u > 0$, if $v \mapsto v t - f(v)$ is bounded above on $(0, \infty)$, then
$u t - f(u) \le f^*(t)$. -/
theorem le_fenchelConjPos {f : ℝ → ℝ} {t u : ℝ}
    (hbdd : BddAbove ((fun v ↦ v * t - f v) '' Set.Ioi (0 : ℝ))) (hu : 0 < u) :
    u * t - f u ≤ fenchelConjPos f t :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- The **Fenchel–Young inequality** on $(0, \infty)$: if $v \mapsto v t - f(v)$ is bounded above
on $(0, \infty)$ and $u > 0$, then $u t - f^*(t) \le f(u)$. -/
theorem fenchel_young_pos {f : ℝ → ℝ} {t u : ℝ}
    (hbdd : BddAbove ((fun v ↦ v * t - f v) '' Set.Ioi (0 : ℝ))) (hu : 0 < u) :
    u * t - fenchelConjPos f t ≤ f u := by
  linarith [le_fenchelConjPos hbdd hu]

/-- If $r > 0$ maximizes $u \mapsto u t - f(u)$ over all $u > 0$, then the Fenchel conjugate on
$(0, \infty)$ satisfies $f^*(t) = r t - f(r)$ and $r t - f^*(t) = f(r)$. -/
theorem fenchelConjPos_eq_of_isMaxOn {f : ℝ → ℝ} {t r : ℝ} (hr : 0 < r)
    (hmax : ∀ u > 0, u * t - f u ≤ r * t - f r) :
    fenchelConjPos f t = r * t - f r ∧ r * t - fenchelConjPos f t = f r := by
  have hsup : fenchelConjPos f t = r * t - f r := by
    rw [fenchelConjPos_def]
    refine le_antisymm (csSup_le ⟨r * t - f r, ⟨r, hr, rfl⟩⟩ ?_)
      (le_csSup ⟨r * t - f r, ?_⟩ ⟨r, hr, rfl⟩) <;>
    · rintro _ ⟨u, hu, rfl⟩; exact hmax u hu
  exact ⟨hsup, by rw [hsup]; ring⟩

/-- Supporting-line inequality for a function $f$ convex on $(0, \infty)$ and differentiable at
$r > 0$ with derivative $f'(r) = f_{\mathrm{prime}}$: for every $u > 0$,
$u f_{\mathrm{prime}} - f(u) \le r f_{\mathrm{prime}} - f(r)$. -/
theorem sub_f_le_of_convexOn_hasDerivAt {f : ℝ → ℝ} {r f_prime : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hr : 0 < r) (hd : HasDerivAt f f_prime r)
    {u : ℝ} (hu : 0 < u) :
    u * f_prime - f u ≤ r * f_prime - f r := by
  have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hr
  rcases lt_trichotomy u r with hlt | rfl | hgt
  · have hleft : derivWithin f (Set.Iio r) r = f_prime :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio r)
    have hsl := hf.slope_le_leftDeriv_of_mem_interior hu hr_int hlt
    rw [hleft, slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · exact le_rfl
  · have hright : derivWithin f (Set.Ioi r) r = f_prime :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi r)
    have hsl := hf.rightDeriv_le_slope_of_mem_interior hr_int hu hgt
    rw [hright, slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- **Fenchel duality tightness at the derivative**: if $f$ is convex on $(0, \infty)$ and has
derivative $f_{\mathrm{prime}}$ at $r > 0$, then $u \mapsto u f_{\mathrm{prime}} - f(u)$ attains
its maximum over $(0, \infty)$ at $u = r$, giving
$f^*(f_{\mathrm{prime}}) = r f_{\mathrm{prime}} - f(r)$ and
$r f_{\mathrm{prime}} - f^*(f_{\mathrm{prime}}) = f(r)$. -/
theorem fenchelConjPos_deriv_eq {f : ℝ → ℝ} {r f_prime : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hr : 0 < r) (hd : HasDerivAt f f_prime r) :
    (∀ u > 0, u * f_prime - f u ≤ r * f_prime - f r) ∧
      fenchelConjPos f f_prime = r * f_prime - f r ∧
      r * f_prime - fenchelConjPos f f_prime = f r := by
  have hmax : ∀ u > 0, u * f_prime - f u ≤ r * f_prime - f r :=
    fun _ hu ↦ sub_f_le_of_convexOn_hasDerivAt hf hr hd hu
  obtain ⟨h1, h2⟩ := fenchelConjPos_eq_of_isMaxOn hr hmax
  exact ⟨hmax, h1, h2⟩

/-- The general $f$-DIME variational dual value functional
$\mathcal{J}_f(T) = \int T\,d\mu - \int f^*(T)\,d\nu$ associated with a conjugate function
$f^* : \mathbb{R} \to \mathbb{R}$, measures $\mu, \nu$, and test function
$T : \alpha \to \mathbb{R}$. -/
noncomputable def fDimeValue {α : Type*} [MeasurableSpace α]
    (f_star : ℝ → ℝ) (μ ν : Measure α) (T : α → ℝ) : ℝ := ∫ x, T x ∂μ - ∫ x, f_star (T x) ∂ν

/-- Definitional unfolding of `fDimeValue`. -/
theorem fDimeValue_def {α : Type*} [MeasurableSpace α]
    (f_star : ℝ → ℝ) (μ ν : Measure α) (T : α → ℝ) :
    fDimeValue f_star μ ν T = ∫ x, T x ∂μ - ∫ x, f_star (T x) ∂ν := by rfl

/-- The joint-distribution $f$-DIME value functional
$\mathcal{J}_f(T) = \mathbb{E}_{\rho}[T] - \mathbb{E}_{\rho_1 \otimes \rho_2}[f^*(T)]$ for a joint
measure $\rho$ on $\alpha \times \beta$. -/
noncomputable def fDimeJointValue {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f_star : ℝ → ℝ) (ρ : Measure (α × β)) (T : α × β → ℝ) : ℝ :=
  fDimeValue f_star ρ (ρ.fst.prod ρ.snd) T

/-- Definitional unfolding of `fDimeJointValue`. -/
theorem fDimeJointValue_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f_star : ℝ → ℝ) (ρ : Measure (α × β)) (T : α × β → ℝ) :
    fDimeJointValue f_star ρ T = fDimeValue f_star ρ (ρ.fst.prod ρ.snd) T := by rfl

/-- The channel $f$-DIME value functional for an input measure $\mu$ on $\alpha$ and Markov channel
kernel $\kappa : \alpha \leadsto \beta$, evaluated on the joint law $\mu \otimes_m \kappa$. -/
noncomputable def fDimeChannelValue {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f_star : ℝ → ℝ) (μ : Measure α) (κ : Kernel α β) (T : α × β → ℝ) : ℝ :=
  fDimeJointValue f_star (μ ⊗ₘ κ) T

/-- Definitional unfolding of `fDimeChannelValue`. -/
theorem fDimeChannelValue_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f_star : ℝ → ℝ) (μ : Measure α) (κ : Kernel α β) (T : α × β → ℝ) :
    fDimeChannelValue f_star μ κ T = fDimeJointValue f_star (μ ⊗ₘ κ) T := by rfl

/-- Single-integral Radon–Nikodym representation of `fDimeValue` when $\mu \ll \nu$:
$\mathcal{J}_f(T) = \int \bigl(\frac{d\mu}{d\nu}(x) T(x) - f^*(T(x))\bigr)\,d\nu(x)$. -/
theorem fDimeValue_eq_integral_rnDeriv {α : Type*} [MeasurableSpace α]
    {f_star : ℝ → ℝ} {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {T : α → ℝ} (hT : Integrable T μ) (hfT : Integrable (fun x ↦ f_star (T x)) ν) :
    fDimeValue f_star μ ν T = ∫ x, ((μ.rnDeriv ν x).toReal * T x - f_star (T x)) ∂ν := by
  rw [fDimeValue_def, ← integral_toReal_rnDeriv_mul hμν,
    ← integral_sub ((integrable_toReal_rnDeriv_mul_iff hμν).mpr hT) hfT]

/-- Pointwise Fenchel–Young lower bound on `InformationTheory.fDivIntegrand`: for a convex
generator $f$ on $(0, \infty)$ with $f(1) = 0$, any $t \in \mathbb{R}$ such that
$v \mapsto v t - f(v)$ is bounded above on $(0, \infty)$, and any $u \ge 0$,
$\mathrm{ofReal}\bigl(u t - f^*(t) - a(u - 1)\bigr) \le \mathrm{fDivIntegrand}(f, u)$, where
$a = \mathrm{fDivSubgrad}(f)$. -/
theorem ofReal_sub_fenchelConjPos_sub_subgrad_le_fDivIntegrand {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0) {t u : ℝ}
    (hbdd : BddAbove ((fun v ↦ v * t - f v) '' Set.Ioi (0 : ℝ))) (hu : 0 ≤ u) :
    ENNReal.ofReal (u * t - fenchelConjPos f t - InformationTheory.fDivSubgrad f * (u - 1)) ≤
      InformationTheory.fDivIntegrand f u := by
  set a := InformationTheory.fDivSubgrad f
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [InformationTheory.fDivIntegrand_def]
    have hcont := InformationTheory.continuousOn_fDivShifted hf hf1
      fun _ hs ↦ InformationTheory.fDivSubgrad_spec hf hf1 hs
    have htend_rhs : Tendsto (InformationTheory.fDivShifted f a) (𝓝[>] 0)
        (𝓝 (InformationTheory.fDivShifted f a 0)) :=
      (hcont 0 (mem_Ici.mpr le_rfl)).mono (Ioi_subset_Ici le_rfl)
    have htend_lhs : Tendsto
        (fun s : ℝ ↦ ENNReal.ofReal (s * t - fenchelConjPos f t - a * (s - 1)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (0 * t - fenchelConjPos f t - a * (0 - 1)))) :=
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    rw [InformationTheory.fDivShifted_of_pos f a hs]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (fenchel_young_pos hbdd hs) _)
  · rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_of_pos f a hu_pos]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (fenchel_young_pos hbdd hu_pos) _)

private lemma fDimeValue_eq_integral_sub_subgrad {α : Type*} [MeasurableSpace α]
    {f_star : ℝ → ℝ} (a : ℝ) {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    {T : α → ℝ} (hT : Integrable T μ) (hfT : Integrable (fun x ↦ f_star (T x)) ν) :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * T x - f_star (T x) -
      a * ((μ.rnDeriv ν x).toReal - 1)) ν ∧
    fDimeValue f_star μ ν T = ∫ x, ((μ.rnDeriv ν x).toReal * T x - f_star (T x) -
      a * ((μ.rnDeriv ν x).toReal - 1)) ∂ν := by
  have h1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * T x - f_star (T x)) ν :=
    ((integrable_toReal_rnDeriv_mul_iff hμν).mpr hT).sub hfT
  have h2 : Integrable (fun x ↦ a * ((μ.rnDeriv ν x).toReal - 1)) ν :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).const_mul a
  refine ⟨h1.sub h2, ?_⟩
  rw [fDimeValue_eq_integral_rnDeriv hμν hT hfT, integral_sub h1 h2, integral_const_mul,
    integral_sub Measure.integrable_toReal_rnDeriv (integrable_const 1),
    Measure.integral_toReal_rnDeriv hμν]
  simp

/-- **Variational Fenchel lower bound on $f$-divergence** (`ℝ≥0∞` form): for any convex generator
$f$ on $(0, \infty)$ with $f(1) = 0$, probability measures $\mu, \nu$, and test function
$T : \alpha \to \mathbb{R}$ with $T \in L^1(\mu)$, $f^* \circ T \in L^1(\nu)$, and
$v \mapsto v T(x) - f(v)$ bounded above on $(0, \infty)$ for $\nu$-almost every $x$,
$\mathrm{ofReal}(\mathcal{J}_f(T)) \le D_f(\mu \Vert \nu)$. -/
theorem ofReal_fDimeValue_le_fDiv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : α → ℝ} (hbdd : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T x - f v) '' Set.Ioi (0 : ℝ)))
    (hT : Integrable T μ) (hfT : Integrable (fun x ↦ fenchelConjPos f (T x)) ν) :
    ENNReal.ofReal (fDimeValue (fenchelConjPos f) μ ν T) ≤ InformationTheory.fDiv f μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [InformationTheory.fDiv_of_not_ac f hμν]; exact le_top
  obtain ⟨hg_int, hg_eq⟩ := fDimeValue_eq_integral_sub_subgrad (InformationTheory.fDivSubgrad f)
    hμν hT hfT
  rw [hg_eq, InformationTheory.fDiv_of_ac f hμν]
  calc ENNReal.ofReal (∫ x, _ ∂ν)
      ≤ ENNReal.ofReal (∫ x, max _ 0 ∂ν) :=
        ENNReal.ofReal_le_ofReal
          (integral_mono hg_int (hg_int.sup (integrable_const 0)) fun _ ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max _ 0) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal (hg_int.sup (integrable_const 0))
          (ae_of_all _ fun _ ↦ le_max_right _ _)
    _ ≤ ∫⁻ x, InformationTheory.fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν := by
        refine lintegral_mono_ae (hbdd.mono fun x hx ↦ ?_)
        rcases le_total ((μ.rnDeriv ν x).toReal * T x - fenchelConjPos f (T x) -
            InformationTheory.fDivSubgrad f * ((μ.rnDeriv ν x).toReal - 1)) 0 with hle | hge
        · rw [max_eq_right hle, ENNReal.ofReal_zero]; exact zero_le
        · rw [max_eq_left hge]
          exact ofReal_sub_fenchelConjPos_sub_subgrad_le_fDivIntegrand hf hf1 hx
            ENNReal.toReal_nonneg

/-- **Variational Fenchel lower bound on $f$-divergence** (real form): when
$D_f(\mu \Vert \nu) < \infty$, $\mathcal{J}_f(T) \le D_f(\mu \Vert \nu)$. -/
theorem fDimeValue_le_toReal_fDiv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdiv : InformationTheory.fDiv f μ ν ≠ ⊤)
    {T : α → ℝ} (hbdd : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T x - f v) '' Set.Ioi (0 : ℝ)))
    (hT : Integrable T μ) (hfT : Integrable (fun x ↦ fenchelConjPos f (T x)) ν) :
    fDimeValue (fenchelConjPos f) μ ν T ≤ (InformationTheory.fDiv f μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hdiv).mp (ofReal_fDimeValue_le_fDiv hf hf1 hbdd hT hfT)

/-- **Eq. (12) supremum lower bound on $f$-divergence**: taking the supremum over all
admissible $L^1$-integrable critics $T$ satisfies $\sup_T \mathcal{J}_f(T) \le D_f(\mu \Vert \nu)$.
-/
theorem iSup_ofReal_fDimeValue_le_fDiv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ⨆ (T : α → ℝ)
      (_ : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T x - f v) '' Set.Ioi (0 : ℝ)))
      (_ : Integrable T μ) (_ : Integrable (fun x ↦ fenchelConjPos f (T x)) ν),
      ENNReal.ofReal (fDimeValue (fenchelConjPos f) μ ν T) ≤
        InformationTheory.fDiv f μ ν :=
  iSup₂_le fun _ hbdd ↦ iSup₂_le fun hT hfT ↦
    ofReal_fDimeValue_le_fDiv hf hf1 hbdd hT hfT

/-- **Tightness of the variational Fenchel bound at $T^*(x) = f'(d\mu/d\nu(x))$**: for a convex
generator $f$ on $(0, \infty)$ with $f(1) = 0$ and probability measures $\mu \ll \nu$ with
$\nu$-a.e. positive Radon–Nikodym density $\frac{d\mu}{d\nu}(x) > 0$, if $f$ has derivative
$T^*(x)$ at $\frac{d\mu}{d\nu}(x)$ for $\nu$-a.e. $x$ with $T^* \in L^1(\mu)$ and
$f^* \circ T^* \in L^1(\nu)$, then $D_f(\mu \Vert \nu) = \mathrm{ofReal}(\mathcal{J}_f(T^*))$
and $\mathcal{J}_f(T^*) = D_f(\mu \Vert \nu)$. -/
theorem fDimeValue_opt_eq_toReal_fDiv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hrn : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal)
    {T_star : α → ℝ} (hd : ∀ᵐ x ∂ν, HasDerivAt f (T_star x) (μ.rnDeriv ν x).toReal)
    (hT : Integrable T_star μ) (hfT : Integrable (fun x ↦ fenchelConjPos f (T_star x)) ν) :
    InformationTheory.fDiv f μ ν = ENNReal.ofReal (fDimeValue (fenchelConjPos f) μ ν T_star) ∧
      fDimeValue (fenchelConjPos f) μ ν T_star = (InformationTheory.fDiv f μ ν).toReal := by
  set a := InformationTheory.fDivSubgrad f
  obtain ⟨hg_int, hg_eq⟩ := fDimeValue_eq_integral_sub_subgrad a hμν hT hfT
  have hae_g : ∀ᵐ x ∂ν,
      0 ≤ (μ.rnDeriv ν x).toReal * T_star x - fenchelConjPos f (T_star x) -
          a * ((μ.rnDeriv ν x).toReal - 1) ∧
        InformationTheory.fDivIntegrand f (μ.rnDeriv ν x).toReal =
          ENNReal.ofReal ((μ.rnDeriv ν x).toReal * T_star x - fenchelConjPos f (T_star x) -
            a * ((μ.rnDeriv ν x).toReal - 1)) := by
    filter_upwards [hrn, hd] with x hx_pos hx_d
    have hopt := (fenchelConjPos_deriv_eq hf hx_pos hx_d).2.2
    have hsub := InformationTheory.fDivSubgrad_spec hf hf1 hx_pos
    refine ⟨by linarith, ?_⟩
    rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_of_pos f a hx_pos, hopt]
  have hdiv_eq : InformationTheory.fDiv f μ ν =
      ENNReal.ofReal (fDimeValue (fenchelConjPos f) μ ν T_star) := by
    rw [InformationTheory.fDiv_of_ac f hμν, lintegral_congr_ae (hae_g.mono fun _ h ↦ h.2),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (hae_g.mono fun _ h ↦ h.1), hg_eq]
  refine ⟨hdiv_eq, ?_⟩
  rw [hdiv_eq, ENNReal.toReal_ofReal (hg_eq ▸ integral_nonneg_of_ae (hae_g.mono fun _ h ↦ h.1))]

/-- **Eq. (12) exact supremum representation when $T^*(x) = f'(d\mu/d\nu(x))$ is integrable**:
$D_f(\mu \Vert \nu) = \sup_T \mathrm{ofReal}(\mathcal{J}_f(T))$. -/
theorem fDiv_eq_iSup_ofReal_fDimeValue_of_deriv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hrn : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal)
    {T_star : α → ℝ} (hd : ∀ᵐ x ∂ν, HasDerivAt f (T_star x) (μ.rnDeriv ν x).toReal)
    (hT : Integrable T_star μ) (hfT : Integrable (fun x ↦ fenchelConjPos f (T_star x)) ν) :
    InformationTheory.fDiv f μ ν =
      ⨆ (T : α → ℝ)
        (_ : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T x - f v) '' Set.Ioi (0 : ℝ)))
        (_ : Integrable T μ) (_ : Integrable (fun x ↦ fenchelConjPos f (T x)) ν),
        ENNReal.ofReal (fDimeValue (fenchelConjPos f) μ ν T) := by
  refine le_antisymm ?_ (iSup_ofReal_fDimeValue_le_fDiv hf hf1 μ ν)
  have hbdd : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T_star x - f v) '' Set.Ioi (0 : ℝ)) := by
    filter_upwards [hrn, hd] with x hx_pos hx_d
    refine ⟨(μ.rnDeriv ν x).toReal * T_star x - f (μ.rnDeriv ν x).toReal, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (fenchelConjPos_deriv_eq hf hx_pos hx_d).1 u hu
  rw [(fDimeValue_opt_eq_toReal_fDiv hf hf1 hμν hrn hd hT hfT).1]
  exact le_iSup₂_of_le T_star hbdd (le_iSup₂_of_le hT hfT le_rfl)

/-- **Global optimality of $T^*(x) = f'(d\mu/d\nu(x))$ for the $f$-DIME value functional**: for a
convex generator $f$ on $(0, \infty)$ with $f(1) = 0$ and probability measures $\mu \ll \nu$ with
$\nu$-a.e. positive Radon–Nikodym density, every integrable critic $T$ satisfies
$\mathcal{J}_f(T) \le \mathcal{J}_f(T^*)$. -/
theorem fDimeValue_le_fDimeValue_opt {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hrn : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal)
    {T T_star : α → ℝ}
    (hbdd : ∀ᵐ x ∂ν, BddAbove ((fun v ↦ v * T x - f v) '' Set.Ioi (0 : ℝ)))
    (hd : ∀ᵐ x ∂ν, HasDerivAt f (T_star x) (μ.rnDeriv ν x).toReal)
    (hT : Integrable T μ) (hfT : Integrable (fun x ↦ fenchelConjPos f (T x)) ν)
    (hT_star : Integrable T_star μ)
    (hfT_star : Integrable (fun x ↦ fenchelConjPos f (T_star x)) ν) :
    fDimeValue (fenchelConjPos f) μ ν T ≤ fDimeValue (fenchelConjPos f) μ ν T_star := by
  obtain ⟨hdiv_eq, hopt_eq⟩ := fDimeValue_opt_eq_toReal_fDiv hf hf1 hμν hrn hd hT_star hfT_star
  rw [hopt_eq]
  exact fDimeValue_le_toReal_fDiv hf hf1 (hdiv_eq ▸ ENNReal.ofReal_ne_top) hbdd hT hfT

/-- The $f$-DIME plug-in mutual information estimator
$I_{f\mathrm{DIME}}(X; Y) = \mathbb{E}_{\rho}\bigl[\log\bigl((f')^{-1}(T(x,y))\bigr)\bigr]$
obtained by inverting $f'$ on the critic $T$. -/
noncomputable def fDimeEstimator {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (inv_f_deriv : ℝ → ℝ) (ρ : Measure (α × β)) (T : α × β → ℝ) : ℝ :=
  ∫ z, Real.log (inv_f_deriv (T z)) ∂ρ

/-- Definitional unfolding of `fDimeEstimator`. -/
theorem fDimeEstimator_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (inv_f_deriv : ℝ → ℝ) (ρ : Measure (α × β)) (T : α × β → ℝ) :
    fDimeEstimator inv_f_deriv ρ T = ∫ z, Real.log (inv_f_deriv (T z)) ∂ρ := by rfl

/-- When $\mu \ll \nu$ for $\sigma$-finite measures, the real-valued Radon–Nikodym density
$\frac{d\mu}{d\nu}(x)$ is strictly positive for $\mu$-almost every $x$. -/
theorem ae_toReal_rnDeriv_pos_of_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν)]
    with x hx_pos hx_lt using ENNReal.toReal_pos hx_pos.ne' hx_lt.ne

/-- **Consistency of the $f$-DIME mutual information estimator at the optimal critic**: for any
joint probability measure $\rho \ll \rho_1 \otimes \rho_2$ with finite mutual information
$I(\rho) < \infty$, if $\mathrm{inv\_f\_deriv}$ is a left inverse of $f'$ on $(0, \infty)$, then at
the optimal critic $T^*(z) = f'\bigl(\frac{d\rho}{d(\rho_1 \otimes \rho_2)}(z)\bigr)$ one has
$\mathrm{inv\_f\_deriv}(T^*(z)) = \frac{d\rho}{d(\rho_1 \otimes \rho_2)}(z)$ for $\rho$-almost
every $z$, and $I_{f\mathrm{DIME}}(\rho, T^*) = I(\rho)$. -/
theorem fDimeEstimator_opt_eq_toReal_mutualInfo {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f_deriv inv_f_deriv : ℝ → ℝ}
    (hinv : ∀ r > 0, inv_f_deriv (f_deriv r) = r)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hρ : ρ ≪ ρ.fst.prod ρ.snd)
    (hmi : InformationTheory.mutualInfo ρ ≠ ⊤) :
    (∀ᵐ z ∂ρ, inv_f_deriv (f_deriv (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal) =
        (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal) ∧
      fDimeEstimator inv_f_deriv ρ
        (fun z ↦ f_deriv (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal) =
        (InformationTheory.mutualInfo ρ).toReal := by
  have hae : ∀ᵐ z ∂ρ, inv_f_deriv (f_deriv (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal) =
      (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal :=
    (ae_toReal_rnDeriv_pos_of_ac hρ).mono fun _ hz ↦ hinv _ hz
  have hllr : Integrable (llr ρ (ρ.fst.prod ρ.snd)) ρ :=
    (InformationTheory.klDiv_ne_top_iff.mp (by rwa [← InformationTheory.mutualInfo_def])).2
  refine ⟨hae, ?_⟩
  rw [fDimeEstimator_def, InformationTheory.mutualInfo_def,
    InformationTheory.toReal_klDiv hρ hllr, probReal_univ, probReal_univ, add_sub_cancel_right]
  refine integral_congr_ae (hae.mono fun z hz ↦ ?_); dsimp only; rw [hz, llr_def]

end FDimeFramework

/-! ### Section 2: GAN / i-DIME Generator and Goodfellow Value Function -/

section GanGenerator

/-- The GAN / i-DIME $f$-divergence generator
$f_{\mathrm{GAN}}(u) = u \log u - (u + 1) \log(u + 1) + \log 4$. -/
noncomputable def ganGenerator (u : ℝ) : ℝ :=
  u * Real.log u - (u + 1) * Real.log (u + 1) + Real.log 4

/-- Definitional unfolding of `ganGenerator`. -/
theorem ganGenerator_def (u : ℝ) :
    ganGenerator u = u * Real.log u - (u + 1) * Real.log (u + 1) + Real.log 4 := by rfl

/-- Normalization of `ganGenerator` at $u = 1$: $f_{\mathrm{GAN}}(1) = 0$. -/
@[simp, grind =]
theorem ganGenerator_one : ganGenerator 1 = 0 := by
  rw [ganGenerator_def, Real.log_one, mul_zero, zero_sub, show (1 : ℝ) + 1 = 2 by norm_num,
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat, neg_add_cancel]

/-- Boundary value of `ganGenerator` at $u = 0$: $f_{\mathrm{GAN}}(0) = \log 4$. -/
@[simp, grind =]
theorem ganGenerator_zero : ganGenerator 0 = Real.log 4 := by simp [ganGenerator]

/-- For $u > 0$, `ganGenerator` has derivative $f_{\mathrm{GAN}}'(u) = \log\bigl(u / (u + 1)\bigr)$.
-/
theorem hasDerivAt_ganGenerator {u : ℝ} (hu : 0 < u) :
    HasDerivAt ganGenerator (Real.log (u / (u + 1))) u := by
  have hu1 : u + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log u + 1) u :=
    Real.hasDerivAt_mul_log hu.ne'
  have h2 : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.log (x + 1)) (Real.log (u + 1) + 1) u := by
    have hcomp := (Real.hasDerivAt_mul_log hu1).comp u ((hasDerivAt_id u).add_const 1)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have h3 : HasDerivAt ganGenerator (Real.log u + 1 - (Real.log (u + 1) + 1)) u :=
    (h1.sub h2).add_const (Real.log 4)
  convert h3 using 1; rw [Real.log_div hu.ne' hu1]; ring

/-- `ganGenerator` is convex on $(0, \infty)$. -/
theorem convexOn_ganGenerator : ConvexOn ℝ (Set.Ioi (0 : ℝ)) ganGenerator := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_ganGenerator hu).continuousAt.continuousWithinAt)
    (fun u hu ↦
      (hasDerivAt_ganGenerator (by simpa using hu)).differentiableAt.differentiableWithinAt)
    fun u hu v hv huv ↦ ?_
  have hu' : 0 < u := by simpa using hu
  have hv' : 0 < v := by simpa using hv
  rw [(hasDerivAt_ganGenerator hu').deriv, (hasDerivAt_ganGenerator hv').deriv]
  refine Real.log_le_log (div_pos hu' (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The inverse derivative $(f_{\mathrm{GAN}}')^{-1}(t) = e^t / (1 - e^t)$ of `ganGenerator`,
mapping $T(x) = \log D(x)$ to the odds ratio $D(x) / (1 - D(x))$. -/
noncomputable def ganInvDeriv (t : ℝ) : ℝ := Real.exp t / (1 - Real.exp t)

/-- Definitional unfolding of `ganInvDeriv`. -/
theorem ganInvDeriv_def (t : ℝ) : ganInvDeriv t = Real.exp t / (1 - Real.exp t) := by rfl

/-- For $t < 0$, `ganInvDeriv t` is strictly positive. -/
theorem ganInvDeriv_pos_of_neg {t : ℝ} (ht : t < 0) : 0 < ganInvDeriv t := by
  rw [ganInvDeriv_def]
  exact div_pos (Real.exp_pos t) (sub_pos.mpr (Real.exp_lt_one_iff.mpr ht))

/-- `ganInvDeriv` inverts $f_{\mathrm{GAN}}'(u) = \log(u / (u + 1))$ on $(0, \infty)$. -/
@[simp, grind =]
theorem ganInvDeriv_log_div {u : ℝ} (hu : 0 < u) :
    ganInvDeriv (Real.log (u / (u + 1))) = u := by
  have hu1 : 0 < u + 1 := by linarith
  rw [ganInvDeriv_def, Real.exp_log (div_pos hu hu1)]; field_simp [hu1.ne']; ring

/-- For $t < 0$, `ganGenerator` has derivative $t$ at `ganInvDeriv t`. -/
theorem hasDerivAt_ganGenerator_ganInvDeriv {t : ℝ} (ht : t < 0) :
    HasDerivAt ganGenerator t (ganInvDeriv t) := by
  have hpos := ganInvDeriv_pos_of_neg ht
  have he1 : 0 < 1 - Real.exp t := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
  convert hasDerivAt_ganGenerator hpos using 1
  have hdiv : ganInvDeriv t / (ganInvDeriv t + 1) = Real.exp t := by
    rw [ganInvDeriv_def]; field_simp [he1.ne']; ring
  rw [hdiv, Real.log_exp]

/-- The Fenchel conjugate $f_{\mathrm{GAN}}^*(t) = -\log(1 - e^t) - \log 4$ of `ganGenerator` on
$(-\infty, 0)$. -/
noncomputable def ganConj (t : ℝ) : ℝ := -Real.log (1 - Real.exp t) - Real.log 4

/-- Definitional unfolding of `ganConj`. -/
theorem ganConj_def (t : ℝ) :
    ganConj t = -Real.log (1 - Real.exp t) - Real.log 4 := by rfl

/-- For $t < 0$, $v \mapsto v t - f_{\mathrm{GAN}}(v)$ is bounded above on $(0, \infty)$ and its
Fenchel conjugate `fenchelConjPos ganGenerator t` equals `ganConj t`. -/
theorem fenchelConjPos_ganGenerator {t : ℝ} (ht : t < 0) :
    BddAbove ((fun v ↦ v * t - ganGenerator v) '' Set.Ioi (0 : ℝ)) ∧
      fenchelConjPos ganGenerator t = ganConj t := by
  obtain ⟨hmax, hconj, -⟩ := fenchelConjPos_deriv_eq convexOn_ganGenerator
    (ganInvDeriv_pos_of_neg ht) (hasDerivAt_ganGenerator_ganInvDeriv ht)
  refine ⟨⟨ganInvDeriv t * t - ganGenerator (ganInvDeriv t), ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hmax u hu
  · rw [hconj, ganGenerator_def, ganConj_def]
    have he : 0 < Real.exp t := Real.exp_pos t
    have he1 : 0 < 1 - Real.exp t := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
    have hu1 : ganInvDeriv t + 1 = 1 / (1 - Real.exp t) := by
      rw [ganInvDeriv_def]; field_simp [he1.ne']; ring
    have hlogu : Real.log (ganInvDeriv t) = t - Real.log (1 - Real.exp t) := by
      rw [ganInvDeriv_def, Real.log_div he.ne' he1.ne', Real.log_exp]
    have hlogu1 : Real.log (ganInvDeriv t + 1) = -Real.log (1 - Real.exp t) := by
      rw [hu1, Real.log_div one_ne_zero he1.ne', Real.log_one, zero_sub]
    rw [hlogu, hlogu1]; ring

/-- Variational $f$-divergence bound for `ganGenerator`: for any probability measures $\mu, \nu$
and any critic $T : \alpha \to \mathbb{R}$ with $T < 0$ $\nu$-a.e., $T \in L^1(\mu)$, and
$f_{\mathrm{GAN}}^* \circ T \in L^1(\nu)$,
$\mathrm{ofReal}(\mathcal{J}_{f_{\mathrm{GAN}}}(T)) \le D_{f_{\mathrm{GAN}}}(\mu \Vert \nu)$. -/
theorem ofReal_fDimeValue_ganGenerator_le_fDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : α → ℝ} (hT_neg : ∀ᵐ x ∂ν, T x < 0)
    (hT : Integrable T μ) (hfT : Integrable (fun x ↦ ganConj (T x)) ν) :
    ENNReal.ofReal (fDimeValue ganConj μ ν T) ≤ InformationTheory.fDiv ganGenerator μ ν := by
  have hconj_ae : (fun x ↦ ganConj (T x)) =ᵐ[ν] fun x ↦ fenchelConjPos ganGenerator (T x) :=
    hT_neg.mono fun _ hx ↦ (fenchelConjPos_ganGenerator hx).2.symm
  have hval_eq : fDimeValue ganConj μ ν T = fDimeValue (fenchelConjPos ganGenerator) μ ν T := by
    rw [fDimeValue_def, fDimeValue_def, integral_congr_ae hconj_ae]
  rw [hval_eq]
  exact ofReal_fDimeValue_le_fDiv convexOn_ganGenerator ganGenerator_one
    (hT_neg.mono fun _ hx ↦ (fenchelConjPos_ganGenerator hx).1) hT (hfT.congr hconj_ae)

/-- Under the GAN critic parameterization $T(x) = \log D(x)$ with $D(x) \in (0, 1)$,
$(f_{\mathrm{GAN}}')^{-1}(\log D(x)) = D(x) / (1 - D(x))$. -/
theorem ganInvDeriv_log {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    ganInvDeriv (Real.log d) = d / (1 - d) := by rw [ganInvDeriv_def, Real.exp_log hd.1]

/-- **Goodfellow GAN / i-DIME value function under $T(x) = \log D(x)$** (`Theory.tex:93–97`):
for probability measures $\mu, \nu$ and a discriminator $D : \alpha \to (0, 1)$ $\nu$-a.e.,
$\mathcal{J}_{f_{\mathrm{GAN}}}(\log D) = \mathbb{E}_\mu[\log D] + \mathbb{E}_\nu[\log(1 - D)]
+ \log 4$. -/
theorem fDimeValue_ganConj_log {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure ν] {D : α → ℝ}
    (hD : ∀ᵐ x ∂ν, D x ∈ Set.Ioo (0 : ℝ) 1)
    (hlog1D : Integrable (fun x ↦ Real.log (1 - D x)) ν) :
    fDimeValue ganConj μ ν (fun x ↦ Real.log (D x)) =
      (∫ x, Real.log (D x) ∂μ) + (∫ x, Real.log (1 - D x) ∂ν) + Real.log 4 := by
  have hae : (fun x ↦ ganConj (Real.log (D x))) =ᵐ[ν]
      fun x ↦ -Real.log (1 - D x) - Real.log 4 := by
    filter_upwards [hD] with x ⟨hx0, _⟩
    rw [ganConj_def, Real.exp_log hx0]
  have hsub : ∫ x, (-Real.log (1 - D x) - Real.log 4) ∂ν =
      (∫ x, -Real.log (1 - D x) ∂ν) - ∫ _ : α, Real.log 4 ∂ν :=
    integral_sub hlog1D.neg (integrable_const (Real.log 4))
  rw [fDimeValue_def, integral_congr_ae hae, hsub, integral_neg, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  ring

/-- **Goodfellow GAN lower bound on $D_{f_{\mathrm{GAN}}}$** for discriminators $D : \alpha \to
(0, 1)$: $\mathrm{ofReal}(\mathbb{E}_\mu[\log D] + \mathbb{E}_\nu[\log(1 - D)] + \log 4) \le
D_{f_{\mathrm{GAN}}}(\mu \Vert \nu)$. -/
theorem ofReal_ganValue_le_fDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : α → ℝ}
    (hD : ∀ᵐ x ∂ν, D x ∈ Set.Ioo (0 : ℝ) 1)
    (hlogD : Integrable (fun x ↦ Real.log (D x)) μ)
    (hlog1D : Integrable (fun x ↦ Real.log (1 - D x)) ν) :
    ENNReal.ofReal ((∫ x, Real.log (D x) ∂μ) + (∫ x, Real.log (1 - D x) ∂ν) + Real.log 4) ≤
      InformationTheory.fDiv ganGenerator μ ν := by
  have hT_neg : ∀ᵐ x ∂ν, Real.log (D x) < 0 :=
    hD.mono fun _ ⟨hx0, hx1⟩ ↦ Real.log_neg hx0 hx1
  have hfT : Integrable (fun x ↦ ganConj (Real.log (D x))) ν := by
    refine (hlog1D.neg.sub (integrable_const (Real.log 4))).congr ?_
    filter_upwards [hD] with x ⟨hx0, _⟩
    simp only [Pi.sub_apply, Pi.neg_apply, ganConj_def, Real.exp_log hx0]
  rw [← fDimeValue_ganConj_log hD hlog1D]
  exact ofReal_fDimeValue_ganGenerator_le_fDiv hT_neg hlogD hfT

/-- The **optimal GAN / i-DIME discriminator**
$D^*(x) = \frac{\frac{d\mu}{d\nu}(x)}{\frac{d\mu}{d\nu}(x) + 1} \in (0, 1)$. -/
noncomputable def ganOptDisc {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (x : α) : ℝ :=
  (μ.rnDeriv ν x).toReal / ((μ.rnDeriv ν x).toReal + 1)

/-- Definitional unfolding of `ganOptDisc`. -/
theorem ganOptDisc_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (x : α) :
    ganOptDisc μ ν x = (μ.rnDeriv ν x).toReal / ((μ.rnDeriv ν x).toReal + 1) := by rfl

/-- Wherever $\frac{d\mu}{d\nu}(x) > 0$, `ganOptDisc μ ν x` lies strictly in $(0, 1)$. -/
theorem ganOptDisc_mem_Ioo {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {x : α}
    (hx : 0 < (μ.rnDeriv ν x).toReal) : ganOptDisc μ ν x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ganOptDisc_def]
  exact ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Plug-in formula for the GAN / i-DIME mutual information estimator under $T(z) = \log D(z)$
with $D(z) \in (0, 1)$ $\rho$-a.e.:
$I_{f_{\mathrm{GAN}}\mathrm{DIME}}(\log D) = \mathbb{E}_\rho\bigl[\log\frac{D}{1-D}\bigr]$. -/
theorem fDimeEstimator_ganInvDeriv_log {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure (α × β)} {D : α × β → ℝ} (hD : ∀ᵐ z ∂ρ, D z ∈ Set.Ioo (0 : ℝ) 1) :
    fDimeEstimator ganInvDeriv ρ (fun z ↦ Real.log (D z)) =
      ∫ z, Real.log (D z / (1 - D z)) ∂ρ := by
  rw [fDimeEstimator_def]
  refine integral_congr_ae (hD.mono fun z hz ↦ ?_)
  dsimp only
  rw [ganInvDeriv_log hz]

/-- Consistency of the GAN-based $f$-DIME (i-DIME) estimator at the optimal log-discriminator
$T^*(z) = \log D^*(z) = \log\bigl(\frac{r(z)}{r(z) + 1}\bigr)$ when $I(\rho) < \infty$. -/
theorem fDimeEstimator_ganInvDeriv_opt_eq_toReal_mutualInfo
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hρ : ρ ≪ ρ.fst.prod ρ.snd)
    (hmi : InformationTheory.mutualInfo ρ ≠ ⊤) :
    fDimeEstimator ganInvDeriv ρ
      (fun z ↦ Real.log (ganOptDisc ρ (ρ.fst.prod ρ.snd) z)) =
      (InformationTheory.mutualInfo ρ).toReal :=
  (fDimeEstimator_opt_eq_toReal_mutualInfo (fun _ hr ↦ ganInvDeriv_log_div hr) ρ hρ hmi).2

end GanGenerator

end Papers.arxiv_2111_07606
