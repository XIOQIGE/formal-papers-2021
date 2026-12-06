module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Hayes
public import Papers.arxiv_2110_01850.StateDependentModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Stability Diagram for Scalar Delayed State-Dependent Feedback

Linear stability analysis of the equilibrium $u \equiv 0$ of the scalar delay differential equation
with delayed state-dependent feedback $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ studied by
Humphries, Krauskopf, Ruschel, and Sieber (`arXiv:2110.01850v3`), including exponential and
oscillatory eigenmodes of the unit-delay linearization $x'(t) = \alpha x(t) + \beta x(t - 1)$,
the zero-eigenvalue line $\mathbf{Z}$, the double-zero point $\mathbf{DZ} = (1, -1)$, the principal
Hopf curve $\mathbf{H}$, the open linear stability wedge via Hayes' root-location theorem, and
separation from higher Hopf branches $H_n$ ($n \ge 1$), formalized under standard Lean axioms.

## Main declarations

* Eigenmode bridges for the unit-delay linearization $x'(t) = \alpha x(t) + \beta x(t - 1)$:
  `isLinearDDESol_exp_iff`, `isLinearDDESol_exp_mul_cos_and_sin_iff`,
  `isLinearDDESol_cos_sin_hayesHopfCurve`.
* Parameter-plane bifurcation loci and linear stability region:
  `zeroEigenvalueLine`, `zeroEigenvalueLine_def`, `mem_zeroEigenvalueLine_iff`,
  `mem_zeroEigenvalueLine_iff_hayesUnitCharFun_zero`,
  `doubleZeroPoint`, `doubleZeroPoint_def`, `doubleZeroPoint_fst`,
  `doubleZeroPoint_snd`, `mem_doubleZeroPoint_iff_double_root`,
  `zeroEigenvalueLine_inter_hayesPrincipalHopfCurve`,
  `tendsto_hayesHopfCurve_sub_pi`,
  `linearStabilityRegion`, `linearStabilityRegion_def`,
  `mem_linearStabilityRegion_iff`, `mem_linearStabilityRegion_iff_forall_re_neg`,
  `isOpen_linearStabilityRegion`,
  `disjoint_linearStabilityRegion_zeroEigenvalueLine`,
  `disjoint_linearStabilityRegion_hayesPrincipalHopfCurve`,
  `disjoint_linearStabilityRegion_hayesHopfBranch`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`), Section 2.1.
- Eqs. (5), (6), and (7):
  `isLinearDDESol_exp_iff`, `isLinearDDESol_exp_mul_cos_and_sin_iff`,
  `isLinearDDESol_cos_sin_hayesHopfCurve`, `zeroEigenvalueLine`,
  `mem_zeroEigenvalueLine_iff_hayesUnitCharFun_zero`, `doubleZeroPoint`,
  `mem_doubleZeroPoint_iff_double_root`,
  `zeroEigenvalueLine_inter_hayesPrincipalHopfCurve`, `tendsto_hayesHopfCurve_sub_pi`,
  `linearStabilityRegion`, `mem_linearStabilityRegion_iff_forall_re_neg`,
  `isOpen_linearStabilityRegion`,
  `disjoint_linearStabilityRegion_zeroEigenvalueLine`,
  `disjoint_linearStabilityRegion_hayesPrincipalHopfCurve`,
  `disjoint_linearStabilityRegion_hayesHopfBranch`.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter Metric ODE Real Set
open scoped Topology

section LinearStability

/-- An exponential mode $t \mapsto e^{\mu t}$ ($\mu \in \mathbb{R}$) solves the unit-delay linear
equation $x'(t) = \alpha x(t) + \beta x(t - 1)$ if and only if $\mu$ is a root of the
characteristic quasipolynomial $\Delta_{\alpha,\beta}(\mu) = \mu - \alpha - \beta e^{-\mu} = 0$. -/
theorem isLinearDDESol_exp_iff (α β μ : ℝ) :
    IsLinearDDESol α β 1 (fun t ↦ Real.exp (μ * t)) ↔ hayesUnitCharFun α β (μ : ℂ) = 0 := by
  rw [isLinearDDESol_iff, hayesUnitCharFun_eq_zero_iff_re_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
    and_true]
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := fun t ↦ by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul μ).congr_deriv (mul_one μ)).exp
  constructor
  · intro hsol
    have h0 := (hd 0).unique (hsol 0)
    simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, mul_neg] at h0
    linarith
  · intro hchar t
    have hexp : Real.exp (μ * (t - 1)) = Real.exp (μ * t) * Real.exp (-μ) := by
      rw [← Real.exp_add]; ring_nf
    refine (hd t).congr_deriv ?_
    rw [hexp]
    linear_combination Real.exp (μ * t) * hchar

/-- The oscillatory modes $t \mapsto e^{\sigma t} \cos(\omega t)$ and
$t \mapsto e^{\sigma t} \sin(\omega t)$ both solve $x'(t) = \alpha x(t) + \beta x(t - 1)$ if and
only if $\sigma + i \omega$ is a characteristic root of $\Delta_{\alpha,\beta}(z) = 0$. -/
theorem isLinearDDESol_exp_mul_cos_and_sin_iff (α β σ ω : ℝ) :
    (IsLinearDDESol α β 1 (fun t ↦ Real.exp (σ * t) * Real.cos (ω * t)) ∧
      IsLinearDDESol α β 1 (fun t ↦ Real.exp (σ * t) * Real.sin (ω * t))) ↔
      hayesUnitCharFun α β ((σ : ℂ) + Complex.I * (ω : ℂ)) = 0 := by
  rw [isLinearDDESol_iff, isLinearDDESol_iff, hayesUnitCharFun_eq_zero_iff_re_im]
  have hre : ((σ : ℂ) + Complex.I * (ω : ℂ)).re = σ := by simp
  have him : ((σ : ℂ) + Complex.I * (ω : ℂ)).im = ω := by simp
  rw [hre, him]
  have hdc : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (σ * s) * Real.cos (ω * s))
      (Real.exp (σ * t) * (σ * Real.cos (ω * t) - ω * Real.sin (ω * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (σ * s)) (Real.exp (σ * t) * σ) t :=
      (((hasDerivAt_id t).const_mul σ).congr_deriv (mul_one σ)).exp
    have h2 : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t
        (((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω))
    exact (h1.mul h2).congr_deriv (by ring)
  have hds : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (σ * s) * Real.sin (ω * s))
      (Real.exp (σ * t) * (σ * Real.sin (ω * t) + ω * Real.cos (ω * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (σ * s)) (Real.exp (σ * t) * σ) t :=
      (((hasDerivAt_id t).const_mul σ).congr_deriv (mul_one σ)).exp
    have h2 : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t
        (((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω))
    exact (h1.mul h2).congr_deriv (by ring)
  constructor
  · rintro ⟨hsol_c, hsol_s⟩
    have hc0 := (hdc 0).unique (hsol_c 0)
    have hs0 := (hds 0).unique (hsol_s 0)
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add,
      one_mul, zero_sub, mul_neg, Real.cos_neg, Real.sin_neg] at hc0 hs0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hchar_re, hchar_im⟩
    constructor
    · intro t
      have hexp : Real.exp (σ * (t - 1)) = Real.exp (σ * t) * Real.exp (-σ) := by
        rw [← Real.exp_add]; ring_nf
      have hcos : Real.cos (ω * (t - 1)) =
          Real.cos (ω * t) * Real.cos ω + Real.sin (ω * t) * Real.sin ω := by
        rw [show ω * (t - 1) = ω * t - ω by ring, Real.cos_sub]
      refine (hdc t).congr_deriv ?_
      rw [hexp, hcos]
      linear_combination
        Real.exp (σ * t) * Real.cos (ω * t) * hchar_re -
          Real.exp (σ * t) * Real.sin (ω * t) * hchar_im
    · intro t
      have hexp : Real.exp (σ * (t - 1)) = Real.exp (σ * t) * Real.exp (-σ) := by
        rw [← Real.exp_add]; ring_nf
      have hsin : Real.sin (ω * (t - 1)) =
          Real.sin (ω * t) * Real.cos ω - Real.cos (ω * t) * Real.sin ω := by
        rw [show ω * (t - 1) = ω * t - ω by ring, Real.sin_sub]
      refine (hds t).congr_deriv ?_
      rw [hexp, hsin]
      linear_combination
        Real.exp (σ * t) * Real.sin (ω * t) * hchar_re +
          Real.exp (σ * t) * Real.cos (ω * t) * hchar_im

/-- Along the open principal Hopf curve $(\alpha, \beta) = H(\theta)$ with $\theta \in (0, \pi)$,
the undamped harmonic functions $t \mapsto \cos(\theta t)$ and $t \mapsto \sin(\theta t)$ solve the
unit-delay linear equation $x'(t) = \alpha x(t) + \beta x(t - 1)$. -/
theorem isLinearDDESol_cos_sin_hayesHopfCurve {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    IsLinearDDESol (hayesHopfCurve θ).1 (hayesHopfCurve θ).2 1 (fun t ↦ Real.cos (θ * t)) ∧
      IsLinearDDESol (hayesHopfCurve θ).1 (hayesHopfCurve θ).2 1 (fun t ↦ Real.sin (θ * t)) := by
  have hroot : hayesUnitCharFun (hayesHopfCurve θ).1 (hayesHopfCurve θ).2
      (((0 : ℝ) : ℂ) + Complex.I * (θ : ℂ)) = 0 := by
    simp only [Complex.ofReal_zero, zero_add]
    rw [hayesUnitCharFun_mul_I_eq_zero_iff hθ.1, hayesHopfCurve_of_ne_zero hθ.1.ne']
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne', rfl, rfl⟩
  have hpair := (isLinearDDESol_exp_mul_cos_and_sin_iff
    (hayesHopfCurve θ).1 (hayesHopfCurve θ).2 0 θ).mpr hroot
  simpa only [zero_mul, Real.exp_zero, one_mul] using hpair

/-- Zero-eigenvalue line $\mathbf{Z} = \{(\alpha, \beta) \in \mathbb{R}^2 : \beta = -\alpha\}$ in
the parameter plane of $x'(t) = \alpha x(t) + \beta x(t - 1)$. -/
def zeroEigenvalueLine : Set (ℝ × ℝ) := {p | p.2 = -p.1}

lemma zeroEigenvalueLine_def : zeroEigenvalueLine = {p | p.2 = -p.1} := by rfl

@[simp] lemma mem_zeroEigenvalueLine_iff {p : ℝ × ℝ} :
    p ∈ zeroEigenvalueLine ↔ p.2 = -p.1 := by rfl

/-- A parameter pair $p = (\alpha, \beta)$ lies on $\mathbf{Z}$ if and only if $z = 0$ is a root of
the unit-delay characteristic quasipolynomial $\Delta_{\alpha,\beta}(z)$. -/
theorem mem_zeroEigenvalueLine_iff_hayesUnitCharFun_zero {p : ℝ × ℝ} :
    p ∈ zeroEigenvalueLine ↔ hayesUnitCharFun p.1 p.2 0 = 0 := by
  rw [mem_zeroEigenvalueLine_iff, hayesUnitCharFun_zero_eq_zero_iff]

/-- Double-zero bifurcation point $\mathbf{DZ} = (1, -1) \in \mathbb{R}^2$, where $z = 0$ is a
double characteristic root and the line $\mathbf{Z}$ meets the principal Hopf curve $\mathbf{H}$. -/
def doubleZeroPoint : ℝ × ℝ := (1, -1)

lemma doubleZeroPoint_def : doubleZeroPoint = (1, -1) := by rfl

@[simp] lemma doubleZeroPoint_fst : doubleZeroPoint.1 = 1 := by rfl

@[simp] lemma doubleZeroPoint_snd : doubleZeroPoint.2 = -1 := by rfl

/-- A parameter pair $p = (\alpha, \beta)$ equals $\mathbf{DZ} = (1, -1)$ if and only if $z = 0$ is
a root of $\Delta_{\alpha,\beta}$ of multiplicity at least two ($\Delta_{\alpha,\beta}(0) = 0$ and
$\Delta_{\alpha,\beta}'(0) = 0$). -/
theorem mem_doubleZeroPoint_iff_double_root {p : ℝ × ℝ} :
    p = doubleZeroPoint ↔
      hayesUnitCharFun p.1 p.2 0 = 0 ∧ deriv (hayesUnitCharFun p.1 p.2) 0 = 0 := by
  rw [hayesUnitCharFun_double_zero_iff, Prod.ext_iff, doubleZeroPoint_fst, doubleZeroPoint_snd]

/-- The zero-eigenvalue line $\mathbf{Z}$ and the principal Hopf curve $\mathbf{H}$ intersect at the
single point $\mathbf{DZ} = (1, -1)$. -/
theorem zeroEigenvalueLine_inter_hayesPrincipalHopfCurve :
    zeroEigenvalueLine ∩ hayesPrincipalHopfCurve = {doubleZeroPoint} := by
  ext p
  simp only [Set.mem_inter_iff, mem_zeroEigenvalueLine_iff, mem_hayesPrincipalHopfCurve_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, θ, hθ, rfl⟩
    rcases hθ.1.eq_or_lt with h0 | hpos
    · rw [← h0, hayesHopfCurve_zero, doubleZeroPoint_def]
    · have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hθ.2).ne'
      have hinv := sq_snd_sub_sq_fst_hayesHopfCurve (Or.inr hsin)
      rw [hz, neg_sq, sub_self] at hinv
      nlinarith [sq_pos_of_pos hpos]
  · rintro rfl
    exact ⟨by simp, 0, ⟨le_rfl, Real.pi_pos⟩, by rw [hayesHopfCurve_zero, doubleZeroPoint_def]⟩

/-- As $\theta \to \pi^-$, the coordinate difference $(H(\theta))_2 - (H(\theta))_1$ along the
principal Hopf curve converges to $0$, so $\mathbf{H}$ approaches the diagonal $\beta = \alpha$. -/
theorem tendsto_hayesHopfCurve_sub_pi :
    Tendsto (fun θ ↦ (hayesHopfCurve θ).2 - (hayesHopfCurve θ).1) (𝓝[<] Real.pi) (𝓝 0) := by
  have h1mcos_pi : 1 - Real.cos Real.pi ≠ 0 := by rw [Real.cos_pi]; norm_num
  have hcont : ContinuousAt (fun θ : ℝ ↦ -θ * Real.sin θ / (1 - Real.cos θ)) Real.pi :=
    (continuousAt_id.neg.mul Real.continuous_sin.continuousAt).div
      (continuousAt_const.sub Real.continuous_cos.continuousAt) h1mcos_pi
  have htend : Tendsto (fun θ : ℝ ↦ -θ * Real.sin θ / (1 - Real.cos θ))
      (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [Real.sin_pi] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h1mcos : 1 - Real.cos θ ≠ 0 := by
    intro hzero
    have hcos1 : Real.cos θ = 1 := by linarith
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hcos1] at hsq
    exact hsin (sq_eq_zero_iff.mp (by linarith))
  have hcs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hayesHopfCurve_of_ne_zero hθ.1.ne']
  dsimp only
  symm
  calc -θ / Real.sin θ - θ * Real.cos θ / Real.sin θ
    _ = (-θ * (1 - Real.cos θ ^ 2)) / (Real.sin θ * (1 - Real.cos θ)) := by
        field_simp [hsin, h1mcos]; ring
    _ = (-θ * Real.sin θ ^ 2) / (Real.sin θ * (1 - Real.cos θ)) := by rw [hcs]
    _ = -θ * Real.sin θ / (1 - Real.cos θ) := by field_simp [hsin, h1mcos]

/-- Open linear stability region in the $(\alpha, \beta)$-plane bounded above by $\mathbf{Z}$ and
below by the principal Hopf curve $\mathbf{H}$, with tip $\mathbf{DZ} = (1, -1)$. -/
def linearStabilityRegion : Set (ℝ × ℝ) :=
  {p | p.1 < 1 ∧ hayesLowerBound p.1 < p.2 ∧ p.2 < -p.1}

lemma linearStabilityRegion_def :
    linearStabilityRegion = {p | p.1 < 1 ∧ hayesLowerBound p.1 < p.2 ∧ p.2 < -p.1} := by rfl

@[simp] lemma mem_linearStabilityRegion_iff {p : ℝ × ℝ} :
    p ∈ linearStabilityRegion ↔ p.1 < 1 ∧ hayesLowerBound p.1 < p.2 ∧ p.2 < -p.1 := by rfl

/-- Hayes' root-location criterion for `linearStabilityRegion`: $p = (\alpha, \beta)$ lies in
`linearStabilityRegion` if and only if every root $z \in \mathbb{C}$ of $\Delta_{\alpha,\beta}(z)$
has strictly negative real part. -/
theorem mem_linearStabilityRegion_iff_forall_re_neg {p : ℝ × ℝ} :
    p ∈ linearStabilityRegion ↔ ∀ z : ℂ, hayesUnitCharFun p.1 p.2 z = 0 → z.re < 0 :=
  (forall_re_neg_of_hayesUnitCharFun_eq_zero_iff p.1 p.2).symm

/-- `linearStabilityRegion` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_linearStabilityRegion : IsOpen linearStabilityRegion := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases mem_linearStabilityRegion_iff.mp hp with ⟨hp1, hp2, hp3⟩
  have hcont_b : ContinuousAt hayesLowerBound p.1 :=
    (continuousOn_hayesLowerBound p.1 hp1.le).continuousAt (Iic_mem_nhds hp1)
  have hev1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 1 :=
    continuous_fst.continuousAt.eventually (Iio_mem_nhds hp1)
  have hev2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, hayesLowerBound q.1 < q.2 := by
    have hsub : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - hayesLowerBound q.1) p :=
      continuous_snd.continuousAt.sub (hcont_b.comp continuous_fst.continuousAt)
    filter_upwards [hsub.eventually (Ioi_mem_nhds (sub_pos.mpr hp2))] with q hq
    linarith
  have hev3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < -q.1 := by
    have hadd : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 + q.2) p :=
      continuous_fst.continuousAt.add continuous_snd.continuousAt
    filter_upwards [hadd.eventually (Iio_mem_nhds (by linarith : p.1 + p.2 < 0))] with q hq
    change q.1 + q.2 < 0 at hq
    linarith
  filter_upwards [hev1, hev2, hev3] with q h1 h2 h3
  exact mem_linearStabilityRegion_iff.mpr ⟨h1, h2, h3⟩

/-- `linearStabilityRegion` is disjoint from the zero-eigenvalue line $\mathbf{Z}$. -/
theorem disjoint_linearStabilityRegion_zeroEigenvalueLine :
    Disjoint linearStabilityRegion zeroEigenvalueLine := by
  rw [Set.disjoint_iff]
  rintro p ⟨hp, hz⟩
  rw [mem_linearStabilityRegion_iff] at hp
  rw [mem_zeroEigenvalueLine_iff] at hz
  linarith [hp.2.2]

/-- `linearStabilityRegion` is disjoint from the principal Hopf curve $\mathbf{H}$. -/
theorem disjoint_linearStabilityRegion_hayesPrincipalHopfCurve :
    Disjoint linearStabilityRegion hayesPrincipalHopfCurve := by
  rw [Set.disjoint_iff]
  rintro p ⟨hp, θ, hθ, rfl⟩
  rcases mem_linearStabilityRegion_iff.mp hp with ⟨hp1, hp2, -⟩
  rcases hθ.1.eq_or_lt with h0 | hpos
  · rw [← h0, hayesHopfCurve_zero] at hp1
    linarith
  · have hθ_eq : θ = hayesTheta (hayesHopfCurve θ).1 := hayesTheta_unique ⟨hpos, hθ.2⟩ rfl
    have hcurve := hayesHopfCurve_hayesTheta hp1
    rw [← hθ_eq] at hcurve
    have hsnd : (hayesHopfCurve θ).2 = hayesLowerBound (hayesHopfCurve θ).1 :=
      (Prod.ext_iff.mp hcurve).2
    linarith

/-- `linearStabilityRegion` is disjoint from every higher open Hopf branch $\mathcal{H}_n$
($n \ge 1$). -/
theorem disjoint_linearStabilityRegion_hayesHopfBranch {n : ℕ} (hn : 1 ≤ n) :
    Disjoint linearStabilityRegion (hayesHopfBranch n) :=
  (disjoint_hayesHopfBranch_stabilityClosure hn).symm.mono_left fun _ hp ↦ by
    rcases mem_linearStabilityRegion_iff.mp hp with ⟨h1, h2, h3⟩
    exact ⟨h1.le, h2.le, h3.le⟩

end LinearStability

end Papers.arxiv_2110_01850
