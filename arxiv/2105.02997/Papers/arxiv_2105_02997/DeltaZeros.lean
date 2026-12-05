module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# One-Dimensional Dirac Pullbacks at Simple Zeros

This file formalizes the general one-dimensional distributional pullback $\delta(\Phi(\theta))$
from Section III.A ("$\delta$ and Zeros") and the scaling step in Section III of Brad Osgood,
*A Note on the Convolution of Circle Impulses* (`arXiv:2105.02997v1`).

We define `pullbackDiracZero1D` on an open set $U \subseteq \mathbb{R}$, establish its finite-sum
expansion over simple zeros, its vanishing off zeros, its positive-scaling law
$\delta(c \Phi) = |c|^{-1} \delta(\Phi)$, and its classical approximate-identity limit
characterization.

## Main declarations

* `Papers.arxiv_2105_02997.pullbackDiracZero1D`,
  `Papers.arxiv_2105_02997.pullbackDiracZero1D_eq_ofFun`,
  `Papers.arxiv_2105_02997.pullbackDiracZero1D_eq_zero_of_not`:
  one-dimensional distributional pullback $\delta(\Phi(\theta))$ on an open set $U \subseteq
  \mathbb{R}$ and its unfolding rules.
* `Papers.arxiv_2105_02997.pullbackDiracZero1D_eq_sum_delta`: finite simple-zero expansion
  $\delta(\Phi(\theta)) = \sum_{\theta_n} |\Phi'(\theta_n)|^{-1} \delta(\theta - \theta_n)$.
* `Papers.arxiv_2105_02997.pullbackDiracZero1D_eq_zero_of_forall_ne_zero`: vanishing of
  $\delta(\Phi(\theta))$ when $\Phi$ has no zeros in $U$.
* `Papers.arxiv_2105_02997.pullbackDiracZero1D_const_mul`: nonzero scaling law
  $\delta(c \Phi(\theta)) = |c|^{-1} \delta(\Phi(\theta))$.
* `Papers.arxiv_2105_02997.tendsto_approxIdentity_comp_pullbackDiracZero1D`:
  approximate-identity limit
  $\int_U \varepsilon^{-1} \eta(\Phi(\theta)/\varepsilon)\varphi(\theta)\,d\theta \to
  \langle \delta(\Phi), \varphi \rangle$ as $\varepsilon \to 0^+$.

## Source correspondence

* `circle_convolution.tex` Section III (lines 142–144, $\delta(2\pi\rho - 2\pi\Psi(\theta)) =
  (2\pi)^{-1}\delta(\rho - \Psi(\theta))$): `pullbackDiracZero1D_const_mul`.
* `circle_convolution.tex` Section III.A (``):
  `pullbackDiracZero1D`, `pullbackDiracZero1D_eq_sum_delta`,
  `pullbackDiracZero1D_eq_zero_of_forall_ne_zero`,
  `tendsto_approxIdentity_comp_pullbackDiracZero1D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

/-! ### One-dimensional distributional pullback $\delta(\Phi(\theta))$ at simple zeros -/

/-- One-dimensional distributional pullback $\delta(\Phi(\theta))$ of the point Dirac impulse along
$\Phi : \mathbb{R} \to \mathbb{R}$ on an open set $U \subseteq \mathbb{R}$. When $\Phi$ is
differentiable with nonzero derivative at every zero of $\Phi$ in $U$, this is the distribution
induced by $|\Phi'(\theta)|^{-1}$ against the $0$-dimensional Hausdorff measure restricted to
$\Phi^{-1}(\{0\})$; otherwise it takes the value $0$. -/
def pullbackDiracZero1D (U : TopologicalSpace.Opens ℝ) (Φ : ℝ → ℝ) : 𝓓'(U, ℝ) := by
  classical
  exact
    if ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0 then
      Distribution.ofFun U (fun θ ↦ |deriv Φ θ|⁻¹) ((μH[0] : Measure ℝ).restrict (Φ ⁻¹' {0})) ⊤
    else 0

/-- When $\Phi$ is differentiable with nonzero derivative at every zero in $U$,
`pullbackDiracZero1D U Φ` equals `Distribution.ofFun` of $|\Phi'|^{-1}$ against `μH[0]`
restricted to $\Phi^{-1}(\{0\})$. -/
theorem pullbackDiracZero1D_eq_ofFun {U : TopologicalSpace.Opens ℝ} {Φ : ℝ → ℝ}
    (hdiff : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ)
    (hderiv : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, deriv Φ θ ≠ 0) :
    pullbackDiracZero1D U Φ =
      Distribution.ofFun U (fun θ ↦ |deriv Φ θ|⁻¹)
        ((μH[0] : Measure ℝ).restrict (Φ ⁻¹' {0})) ⊤ := by
  classical
  have hreg : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0 :=
    fun θ hθ ↦ ⟨hdiff θ hθ, hderiv θ hθ⟩
  change
    (if ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0 then
      Distribution.ofFun U (fun θ ↦ |deriv Φ θ|⁻¹)
        ((μH[0] : Measure ℝ).restrict (Φ ⁻¹' {0})) ⊤
    else 0) = _
  exact ite_eq_left hreg

/-- Outside the regular-zero locus, `pullbackDiracZero1D U Φ` defaults to `0`. -/
theorem pullbackDiracZero1D_eq_zero_of_not {U : TopologicalSpace.Opens ℝ} {Φ : ℝ → ℝ}
    (hnot : ¬ ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0) :
    pullbackDiracZero1D U Φ = 0 := by
  classical
  change
    (if ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0 then
      Distribution.ofFun U (fun θ ↦ |deriv Φ θ|⁻¹)
        ((μH[0] : Measure ℝ).restrict (Φ ⁻¹' {0})) ⊤
    else 0) = 0
  exact ite_eq_right hnot

private lemma integrableOn_count_of_finite {s : Set ℝ} (hs : s.Finite) (f : ℝ → ℝ) :
    IntegrableOn f s Measure.count := by
  rw [← s.biUnion_of_singleton, integrableOn_finite_biUnion hs]
  intro x _
  simp [integrableOn_singleton_iff]

/-- Distributional pullback $\delta(\Phi(\theta))$ on an open set $U \subseteq \mathbb{R}$ when
$\Phi$ has finitely many zeros in $U$, at each of which $\Phi$ is differentiable with nonzero
derivative (``):
$\delta(\Phi(\theta)) = \sum_{\theta_n} |\Phi'(\theta_n)|^{-1} \delta(\theta - \theta_n)$. -/
theorem pullbackDiracZero1D_eq_sum_delta (U : TopologicalSpace.Opens ℝ) (Φ : ℝ → ℝ)
    (hZ : ((U : Set ℝ) ∩ Φ ⁻¹' {0}).Finite)
    (hdiff : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ)
    (hderiv : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, deriv Φ θ ≠ 0) :
    pullbackDiracZero1D U Φ = ∑ θ ∈ hZ.toFinset, |deriv Φ θ|⁻¹ • Distribution.delta θ := by
  rw [pullbackDiracZero1D_eq_ofFun hdiff hderiv, TauCeti.hausdorffMeasure_zero_eq_count]
  have hint : IntegrableOn (fun θ ↦ |deriv Φ θ|⁻¹) U
      ((Measure.count : Measure ℝ).restrict (Φ ⁻¹' {0})) := by
    rw [IntegrableOn, Measure.restrict_restrict U.isOpen.measurableSet, ← IntegrableOn]
    exact integrableOn_count_of_finite hZ _
  ext φ
  rw [Distribution.ofFun_apply hint.locallyIntegrableOn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set ℝ))
      fun θ hθ ↦ by simp [φ.zero_on_compl hθ]]
  have hmeas : ((Measure.count : Measure ℝ).restrict (Φ ⁻¹' {0})).restrict U =
      (Measure.count : Measure ℝ).restrict (hZ.toFinset : Set ℝ) := by
    rw [Measure.restrict_restrict U.isOpen.measurableSet, hZ.coe_toFinset]
  change ∫ θ, φ θ • |deriv Φ θ|⁻¹
      ∂((Measure.count : Measure ℝ).restrict (Φ ⁻¹' {0})).restrict U = _
  rw [hmeas,
    setIntegral_finset hZ.toFinset (integrableOn_count_of_finite hZ.toFinset.finite_toSet _),
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  simp [mul_comm]

/-- If $\Phi$ has no zeros in $U$, then the distributional pullback $\delta(\Phi(\theta))$ on $U$
is zero. -/
theorem pullbackDiracZero1D_eq_zero_of_forall_ne_zero {U : TopologicalSpace.Opens ℝ} {Φ : ℝ → ℝ}
    (h : ∀ θ ∈ U, Φ θ ≠ 0) : pullbackDiracZero1D U Φ = 0 := by
  have hempty : (U : Set ℝ) ∩ Φ ⁻¹' {0} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun θ hθ ↦ h θ hθ.1 hθ.2
  have hZ : ((U : Set ℝ) ∩ Φ ⁻¹' {0}).Finite := by simp [hempty]
  rw [pullbackDiracZero1D_eq_sum_delta U Φ hZ (by simp [hempty]) (by simp [hempty])]
  have hfin : hZ.toFinset = ∅ := by simp [hempty]
  simp [hfin]

/-- Scaling law for the 1D distributional pullback: for every $c \neq 0$,
$\delta(c \Phi(\theta)) = |c|^{-1} \delta(\Phi(\theta))$. -/
theorem pullbackDiracZero1D_const_mul (U : TopologicalSpace.Opens ℝ) (Φ : ℝ → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    pullbackDiracZero1D U (fun θ ↦ c * Φ θ) = |c|⁻¹ • pullbackDiracZero1D U Φ := by
  have hpre : (fun θ ↦ c * Φ θ) ⁻¹' {0} = Φ ⁻¹' {0} := by
    ext θ; simp [mul_eq_zero, hc]
  have hdiff_iff : ∀ θ, DifferentiableAt ℝ (fun t ↦ c * Φ t) θ ↔ DifferentiableAt ℝ Φ θ :=
    fun θ ↦ ⟨fun h ↦ (h.const_mul c⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (inv_mul_cancel_left₀ hc (Φ t)).symm),
      fun h ↦ h.const_mul c⟩
  have hderiv_eq : ∀ θ, deriv (fun t ↦ c * Φ t) θ = c * deriv Φ θ := fun θ ↦ by
    by_cases h : DifferentiableAt ℝ Φ θ
    · exact deriv_const_mul c h
    · have hn : ¬ DifferentiableAt ℝ (fun t ↦ c * Φ t) θ := fun hc' ↦ h ((hdiff_iff θ).1 hc')
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hn, mul_zero]
  by_cases hreg : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ ∧ deriv Φ θ ≠ 0
  · have hreg' : ∀ θ ∈ (U : Set ℝ) ∩ (fun t ↦ c * Φ t) ⁻¹' {0},
        DifferentiableAt ℝ (fun t ↦ c * Φ t) θ ∧ deriv (fun t ↦ c * Φ t) θ ≠ 0 := by
      intro θ hθ
      rw [hpre] at hθ
      obtain ⟨hd, hne⟩ := hreg θ hθ
      exact ⟨(hdiff_iff θ).2 hd, by rw [hderiv_eq]; exact mul_ne_zero hc hne⟩
    rw [pullbackDiracZero1D_eq_ofFun (fun θ hθ ↦ (hreg' θ hθ).1) (fun θ hθ ↦ (hreg' θ hθ).2),
      pullbackDiracZero1D_eq_ofFun (fun θ hθ ↦ (hreg θ hθ).1) (fun θ hθ ↦ (hreg θ hθ).2),
      hpre, ← Distribution.ofFun_smul]
    congr 1
    ext θ
    rw [hderiv_eq, abs_mul, mul_inv, Pi.smul_apply, smul_eq_mul]
  · have hnot' : ¬ ∀ θ ∈ (U : Set ℝ) ∩ (fun t ↦ c * Φ t) ⁻¹' {0},
        DifferentiableAt ℝ (fun t ↦ c * Φ t) θ ∧ deriv (fun t ↦ c * Φ t) θ ≠ 0 := by
      intro h
      apply hreg
      intro θ hθ
      obtain ⟨hd, hne⟩ := h θ (by rwa [hpre])
      rw [hderiv_eq] at hne
      exact ⟨(hdiff_iff θ).1 hd, right_ne_zero_of_mul hne⟩
    rw [pullbackDiracZero1D_eq_zero_of_not hnot', pullbackDiracZero1D_eq_zero_of_not hreg,
      smul_zero]

private lemma intervalIntegral_approxIdentity_abs_deriv {Φ k : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hΦc : ContinuousOn Φ (Icc a b)) (hΦd : ∀ θ ∈ Icc a b, HasDerivAt Φ (deriv Φ θ) θ)
    (hsign : (∀ θ ∈ Icc a b, 0 < deriv Φ θ) ∨ (∀ θ ∈ Icc a b, deriv Φ θ < 0))
    (hksupp : Function.support k ⊆ Ioo (-1) 1) (hε0 : 0 < ε)
    (hεa : ε ≤ |Φ a|) (hεb : ε ≤ |Φ b|) (hΦab : Φ a * Φ b < 0) :
    ∫ θ in a..b, ε⁻¹ * k (Φ θ / ε) * |deriv Φ θ| = ∫ t, k t := by
  have h_out : ∀ {u v : ℝ}, u ≤ -1 → 1 ≤ v → ∫ t in u..v, k t = ∫ t, k t := fun hu hv ↦ by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    by_contra hkt
    exact ht ⟨by linarith [(hksupp hkt).1], by linarith [(hksupp hkt).2]⟩
  rcases hsign with hpos | hneg
  · have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hΦc fun x hx ↦
      hpos x (interior_subset hx)
    have ha_neg : Φ a < 0 := by
      by_contra h0; push Not at h0
      have hb_pos : 0 ≤ Φ b :=
        h0.trans (hmono.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
      linarith [mul_nonneg h0 hb_pos]
    have hb_pos : 0 < Φ b := by nlinarith
    have hcongr : ∫ θ in a..b, ε⁻¹ * k (Φ θ / ε) * |deriv Φ θ| =
        ∫ θ in a..b, deriv Φ θ • ((fun u ↦ ε⁻¹ * k (u / ε)) ∘ Φ) θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hab] at hθ
      simp only [Function.comp_apply, smul_eq_mul, abs_of_pos (hpos θ hθ)]; ring
    rw [hcongr, intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (by rwa [uIcc_of_le hab])
      (fun x hx ↦ hΦd x (Ioo_subset_Icc_self (by simpa [hab] using hx)))
      (fun x hx ↦ (hpos x (Ioo_subset_Icc_self (by simpa [hab] using hx))).le)]
    have hdiv : ∫ u in Φ a..Φ b, ε⁻¹ * k (u / ε) = ∫ t in (Φ a / ε)..(Φ b / ε), k t := by
      simpa [smul_eq_mul, intervalIntegral.integral_const_mul] using
        intervalIntegral.inv_smul_integral_comp_div k (a := Φ a) (b := Φ b) ε
    rw [hdiv]
    exact h_out ((div_le_iff₀ hε0).2 (by linarith [abs_of_neg ha_neg]))
      ((le_div_iff₀ hε0).2 (by linarith [abs_of_pos hb_pos]))
  · have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b) hΦc fun x hx ↦
      hneg x (interior_subset hx)
    have ha_pos : 0 < Φ a := by
      by_contra h0; push Not at h0
      have hb_neg : Φ b ≤ 0 :=
        (hanti.antitoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab).trans h0
      linarith [mul_nonneg_of_nonpos_of_nonpos h0 hb_neg]
    have hb_neg : Φ b < 0 := by nlinarith
    have hcongr : ∫ θ in a..b, ε⁻¹ * k (Φ θ / ε) * |deriv Φ θ| =
        -(∫ θ in a..b, deriv Φ θ • ((fun u ↦ ε⁻¹ * k (u / ε)) ∘ Φ) θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hab] at hθ
      simp only [Function.comp_apply, smul_eq_mul, abs_of_neg (hneg θ hθ)]; ring
    rw [hcongr, intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (by rwa [uIcc_of_le hab])
      (fun x hx ↦ hΦd x (Ioo_subset_Icc_self (by simpa [hab] using hx)))
      (fun x hx ↦ (hneg x (Ioo_subset_Icc_self (by simpa [hab] using hx))).le),
      ← intervalIntegral.integral_symm]
    have hdiv : ∫ u in Φ b..Φ a, ε⁻¹ * k (u / ε) = ∫ t in (Φ b / ε)..(Φ a / ε), k t := by
      simpa [smul_eq_mul, intervalIntegral.integral_const_mul] using
        intervalIntegral.inv_smul_integral_comp_div k (a := Φ b) (b := Φ a) ε
    rw [hdiv]
    exact h_out ((div_le_iff₀ hε0).2 (by linarith [abs_of_neg hb_neg]))
      ((le_div_iff₀ hε0).2 (by linarith [abs_of_pos ha_pos]))

private lemma strictMono_bounds_off_Ioo {Φ : ℝ → ℝ} {z δ r : ℝ} (hΦz : Φ z = 0) (hr0 : 0 < r)
    (hrδ : r ≤ δ) (hm : StrictMonoOn Φ (Icc (z - δ) (z + δ))) :
    0 < |Φ (z - r)| ∧ 0 < |Φ (z + r)| ∧ Φ (z - r) * Φ (z + r) < 0 ∧
      ∀ θ ∈ Icc (z - δ) (z + δ), θ ∉ Ioo (z - r) (z + r) →
        min |Φ (z - r)| |Φ (z + r)| ≤ |Φ θ| := by
  have hz_mem : z ∈ Icc (z - δ) (z + δ) := ⟨by linarith, by linarith⟩
  have hzr_l : z - r ∈ Icc (z - δ) (z + δ) := ⟨by linarith, by linarith⟩
  have hzr_u : z + r ∈ Icc (z - δ) (z + δ) := ⟨by linarith, by linarith⟩
  have hl : Φ (z - r) < 0 := hΦz ▸ hm hzr_l hz_mem (by linarith)
  have hu : 0 < Φ (z + r) := hΦz ▸ hm hz_mem hzr_u (by linarith)
  refine ⟨abs_pos.2 hl.ne, abs_pos.2 hu.ne', mul_neg_of_neg_of_pos hl hu, fun θ hθ hnot ↦ ?_⟩
  rcases le_or_gt θ (z - r) with hle | hgt
  · have hθl : Φ θ ≤ Φ (z - r) := hm.monotoneOn hθ hzr_l hle
    refine (min_le_left _ _).trans ?_
    rw [abs_of_neg hl, abs_of_neg (hθl.trans_lt hl)]; linarith
  · have hge : z + r ≤ θ := not_lt.1 fun hlt ↦ hnot ⟨hgt, hlt⟩
    have hθu : Φ (z + r) ≤ Φ θ := hm.monotoneOn hzr_u hθ hge
    refine (min_le_right _ _).trans ?_
    rw [abs_of_pos hu, abs_of_pos (hu.trans_le hθu)]; linarith

private lemma tendsto_intervalIntegral_approxIdentity_single {Φ η φ : ℝ → ℝ} {z δ : ℝ}
    (hδ : 0 < δ) (hΦz : Φ z = 0) (hΦc : ContinuousOn Φ (Icc (z - δ) (z + δ)))
    (hΦd : ∀ θ ∈ Icc (z - δ) (z + δ), HasDerivAt Φ (deriv Φ θ) θ)
    (hdcont : ContinuousOn (deriv Φ) (Icc (z - δ) (z + δ)))
    (hsign : (∀ θ ∈ Icc (z - δ) (z + δ), 0 < deriv Φ θ) ∨
      (∀ θ ∈ Icc (z - δ) (z + δ), deriv Φ θ < 0))
    (hη_cont : Continuous η) (hη_supp : Function.support η ⊆ Ioo (-1) 1)
    (hη_int : ∫ t, η t = 1) (hφ_cont : ContinuousOn φ (Icc (z - δ) (z + δ))) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ)
      (𝓝[>] 0) (𝓝 (|deriv Φ z|⁻¹ * φ z)) := by
  let ψ : ℝ → ℝ := fun θ ↦ |deriv Φ θ|⁻¹ * φ θ
  have hd_ne : ∀ θ ∈ Icc (z - δ) (z + δ), |deriv Φ θ| ≠ 0 := fun θ hθ ↦ by
    rcases hsign with hpos | hneg
    · exact abs_ne_zero.2 (hpos θ hθ).ne'
    · exact abs_ne_zero.2 (hneg θ hθ).ne
  have hψ_at : ContinuousAt ψ z :=
    ((hdcont.abs.inv₀ hd_ne).mul hφ_cont).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have habs_supp : Function.support (fun t ↦ |η t|) ⊆ Ioo (-1) 1 :=
    fun t ht ↦ hη_supp (by simpa using ht)
  let M : ℝ := ∫ t, |η t|
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hmono_or_anti : ∀ {r : ℝ}, 0 < r → r ≤ δ →
      0 < |Φ (z - r)| ∧ 0 < |Φ (z + r)| ∧ Φ (z - r) * Φ (z + r) < 0 ∧
        ∀ θ ∈ Icc (z - δ) (z + δ), θ ∉ Ioo (z - r) (z + r) →
          min |Φ (z - r)| |Φ (z + r)| ≤ |Φ θ| := by
    intro r hr0 hrδ
    rcases hsign with hpos | hneg
    · exact strictMono_bounds_off_Ioo hΦz hr0 hrδ
        (strictMonoOn_of_deriv_pos (convex_Icc _ _) hΦc fun x hx ↦ hpos x (interior_subset hx))
    · have hm_neg : StrictMonoOn (-Φ) (Icc (z - δ) (z + δ)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hΦc.neg fun x hx ↦ by
          rw [deriv.neg]
          exact neg_pos.2 (hneg x (interior_subset hx))
      simpa [neg_eq_zero] using strictMono_bounds_off_Ioo (Φ := -Φ) (by simp [hΦz]) hr0 hrδ hm_neg
  rw [Metric.tendsto_nhds]
  intro ξ hξ
  let ξ' : ℝ := ξ / (2 * (M + 1))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.1 hψ_at ξ' (by positivity)
  let r : ℝ := min (r₀ / 2) δ
  obtain ⟨hΦlr_pos, hΦur_pos, _, hout_r⟩ :=
    hmono_or_anti (lt_min (half_pos hr₀_pos) hδ) (min_le_right _ _)
  obtain ⟨hΦlδ_pos, hΦuδ_pos, hprod_δ, _⟩ := hmono_or_anti hδ le_rfl
  let ε₁ : ℝ := min (min |Φ (z - r)| |Φ (z + r)|) (min |Φ (z - δ)| |Φ (z + δ)|)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hΦlr_pos hΦur_pos) (lt_min hΦlδ_pos hΦuδ_pos)
  filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε_lt : ε < ε₁ := hε.2
  have hε_δ₁ : ε ≤ |Φ (z - δ)| := (le_min_iff.1 (le_min_iff.1 hε_lt.le).2).1
  have hε_δ₂ : ε ≤ |Φ (z + δ)| := (le_min_iff.1 (le_min_iff.1 hε_lt.le).2).2
  have h_one : ∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ| = 1 := by
    rw [intervalIntegral_approxIdentity_abs_deriv (by linarith) hΦc hΦd hsign hη_supp hε0
      hε_δ₁ hε_δ₂ hprod_δ, hη_int]
  have h_abs : ∫ θ in (z - δ)..(z + δ), ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ| = M :=
    intervalIntegral_approxIdentity_abs_deriv (by linarith) hΦc hΦd hsign habs_supp hε0
      hε_δ₁ hε_δ₂ hprod_δ
  have h_rewrite : (∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ) - ψ z =
      ∫ θ in (z - δ)..(z + δ), (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * (ψ θ - ψ z) := by
    have hint₁ : ContinuousOn (fun θ ↦ ε⁻¹ * η (Φ θ / ε) * φ θ) (uIcc (z - δ) (z + δ)) := by
      rw [uIcc_of_le (by linarith)]
      exact (continuousOn_const.mul (hη_cont.comp_continuousOn (hΦc.div_const ε))).mul hφ_cont
    have hint₂ : ContinuousOn (fun θ ↦ (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * ψ z)
        (uIcc (z - δ) (z + δ)) := by
      rw [uIcc_of_le (by linarith)]
      exact ((continuousOn_const.mul (hη_cont.comp_continuousOn
        (hΦc.div_const ε))).mul hdcont.abs).mul continuousOn_const
    calc
      (∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ) - ψ z
        = (∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ) -
            ∫ θ in (z - δ)..(z + δ), (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * ψ z := by
          rw [intervalIntegral.integral_mul_const, h_one, one_mul]
      _ = ∫ θ in (z - δ)..(z + δ), (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * (ψ θ - ψ z) := by
          rw [← intervalIntegral.integral_sub hint₁.intervalIntegrable hint₂.intervalIntegrable]
          refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
          rw [uIcc_of_le (by linarith)] at hθ
          have hne := hd_ne θ hθ
          dsimp [ψ]
          field_simp [hne]
  rw [Real.dist_eq, h_rewrite, ← Real.norm_eq_abs]
  have hdom_cont : ContinuousOn (fun θ ↦ ξ' * (ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ|))
      (uIcc (z - δ) (z + δ)) := by
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.mul ((continuousOn_const.mul
      (hη_cont.abs.comp_continuousOn (hΦc.div_const ε))).mul hdcont.abs)
  have hbound : ‖∫ θ in (z - δ)..(z + δ), (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * (ψ θ - ψ z)‖ ≤
      ∫ θ in (z - δ)..(z + δ), ξ' * (ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      hdom_cont.intervalIntegrable
    refine ae_of_all _ fun θ hθ ↦ ?_
    have hθ' : θ ∈ Icc (z - δ) (z + δ) := Ioc_subset_Icc_self hθ
    by_cases hη0 : η (Φ θ / ε) = 0
    · simp [hη0]
    · have h_in_r : θ ∈ Ioo (z - r) (z + r) := by
        by_contra hnot
        have hle1 : min |Φ (z - r)| |Φ (z + r)| ≤ |Φ θ| := hout_r θ hθ' hnot
        have hlt1 : ε < min |Φ (z - r)| |Φ (z + r)| := hε_lt.trans_le (min_le_left _ _)
        have habs_div : |Φ θ / ε| < 1 := abs_lt.2 (hη_supp hη0)
        rw [abs_div, abs_of_pos hε0, div_lt_one hε0] at habs_div
        linarith
      have hdist_θ : dist θ z < r₀ := by
        rw [Real.dist_eq, abs_lt]
        have hr_r0 : r ≤ r₀ / 2 := min_le_left _ _
        constructor <;> linarith [h_in_r.1, h_in_r.2]
      have hψ_le : |ψ θ - ψ z| ≤ ξ' := by simpa [Real.dist_eq] using (hr₀ hdist_θ).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε0), abs_abs]
      calc
        ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ| * |ψ θ - ψ z|
          ≤ ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ| * ξ' := by gcongr
        _ = ξ' * (ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ|) := by ring
  calc
    ‖∫ θ in (z - δ)..(z + δ), (ε⁻¹ * η (Φ θ / ε) * |deriv Φ θ|) * (ψ θ - ψ z)‖
      ≤ ∫ θ in (z - δ)..(z + δ), ξ' * (ε⁻¹ * |η (Φ θ / ε)| * |deriv Φ θ|) := hbound
    _ = ξ' * M := by rw [intervalIntegral.integral_const_mul, h_abs]
    _ = ξ * M / (2 * (M + 1)) := by dsimp [ξ']; ring
    _ < ξ := by rw [div_lt_iff₀ (by positivity)]; nlinarith

private lemma exists_uniform_isolating_delta {U : TopologicalSpace.Opens ℝ} {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U) (F : Finset ℝ) (hFU : ∀ z ∈ F, z ∈ (U : Set ℝ))
    (hderiv : ∀ z ∈ F, deriv Φ z ≠ 0) :
    ∃ δ > 0,
      (∀ z ∈ F, Icc (z - δ) (z + δ) ⊆ U ∧
        ((∀ θ ∈ Icc (z - δ) (z + δ), 0 < deriv Φ θ) ∨
          (∀ θ ∈ Icc (z - δ) (z + δ), deriv Φ θ < 0))) ∧
      (F : Set ℝ).Pairwise fun z₁ z₂ ↦
        Disjoint (Icc (z₁ - δ) (z₁ + δ)) (Icc (z₂ - δ) (z₂ + δ)) := by
  have hd_cont : ContinuousOn (deriv Φ) U :=
    ContDiffOn.continuousOn_deriv_of_isOpen hΦ U.isOpen le_rfl
  have hsingle : ∀ z ∈ F, ∃ r > 0, Icc (z - r) (z + r) ⊆ U ∧
      ((∀ θ ∈ Icc (z - r) (z + r), 0 < deriv Φ θ) ∨
        (∀ θ ∈ Icc (z - r) (z + r), deriv Φ θ < 0)) := by
    intro z hz
    obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.1 U.isOpen z (hFU z hz)
    have hdat : ContinuousAt (deriv Φ) z := hd_cont.continuousAt (U.isOpen.mem_nhds (hFU z hz))
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      Metric.continuousAt_iff.1 hdat (|deriv Φ z| / 2) (half_pos (abs_pos.2 (hderiv z hz)))
    let r := min (r₁ / 2) (r₂ / 2)
    have hnear_all : ∀ θ ∈ Icc (z - r) (z + r), dist (deriv Φ θ) (deriv Φ z) < |deriv Φ z| / 2 := by
      intro θ hθ
      refine hr₂ ?_
      rw [Real.dist_eq, abs_lt]
      have h2 : r ≤ r₂ / 2 := min_le_right _ _
      constructor <;> linarith [hθ.1, hθ.2]
    refine ⟨r, lt_min (half_pos hr₁_pos) (half_pos hr₂_pos), fun θ hθ ↦ hr₁U ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : r ≤ r₁ / 2 := min_le_left _ _
      constructor <;> linarith [hθ.1, hθ.2]
    · rcases lt_or_gt_of_ne (hderiv z hz) with hneg | hpos
      · right; intro θ hθ
        have hnear := hnear_all θ hθ
        rw [Real.dist_eq, abs_lt, abs_of_neg hneg] at hnear; linarith
      · left; intro θ hθ
        have hnear := hnear_all θ hθ
        rw [Real.dist_eq, abs_lt, abs_of_pos hpos] at hnear; linarith
  have hshrink : ∀ {z r δ : ℝ}, δ ≤ r →
      (Icc (z - r) (z + r) ⊆ U ∧ ((∀ θ ∈ Icc (z - r) (z + r), 0 < deriv Φ θ) ∨
        (∀ θ ∈ Icc (z - r) (z + r), deriv Φ θ < 0))) →
      Icc (z - δ) (z + δ) ⊆ U ∧ ((∀ θ ∈ Icc (z - δ) (z + δ), 0 < deriv Φ θ) ∨
        (∀ θ ∈ Icc (z - δ) (z + δ), deriv Φ θ < 0)) := by
    intro z r δ hle ⟨hU, hsg⟩
    have hsub : Icc (z - δ) (z + δ) ⊆ Icc (z - r) (z + r) :=
      Icc_subset_Icc (by linarith) (by linarith)
    exact ⟨hsub.trans hU, hsg.imp (fun h θ hθ ↦ h θ (hsub hθ)) (fun h θ hθ ↦ h θ (hsub hθ))⟩
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ_s, hδ_s_pos, hprop_s, hdisj_s⟩ := ih
      (fun z hz ↦ hFU z (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hderiv z (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hsingle z (Finset.mem_insert_of_mem hz))
    obtain ⟨r_a, hr_a_pos, ha_prop⟩ := hsingle a (Finset.mem_insert_self a s)
    obtain ⟨ε_a, hε_a_pos, hball_a⟩ :=
      Metric.isOpen_iff.1 s.finite_toSet.isClosed.isOpen_compl a (by simpa using ha)
    let δ := min δ_s (min r_a (ε_a / 3))
    have hδ_pos : 0 < δ := lt_min hδ_s_pos (lt_min hr_a_pos (by positivity))
    have hδ_le_s : δ ≤ δ_s := min_le_left _ _
    have hδ_le_ra : δ ≤ r_a := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_εa : δ ≤ ε_a / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hsep : ∀ z ∈ s, Disjoint (Icc (a - δ) (a + δ)) (Icc (z - δ) (z + δ)) := by
      intro z hzs
      have hdist_ge : ε_a ≤ |z - a| := not_lt.1 fun hlt ↦ hball_a
        (by simpa [Metric.mem_ball, Real.dist_eq] using hlt) hzs
      rw [Set.disjoint_left]
      intro x hxa hxz
      have habs : |z - a| ≤ 2 * δ :=
        abs_le.2 ⟨by linarith [hxa.1, hxa.2, hxz.1, hxz.2],
          by linarith [hxa.1, hxa.2, hxz.1, hxz.2]⟩
      linarith
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.1 hz with hza | hzs
      · subst hza; exact hshrink hδ_le_ra ha_prop
      · exact hshrink hδ_le_s (hprop_s z hzs)
    · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz₁) with hz₁a | hz₁s <;>
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz₂) with hz₂a | hz₂s
      · exact absurd (hz₁a.trans hz₂a.symm) hne
      · subst hz₁a; exact hsep z₂ hz₂s
      · subst hz₂a; exact (hsep z₁ hz₁s).symm
      · exact (hdisj_s hz₁s hz₂s hne).mono
          (Icc_subset_Icc (by linarith) (by linarith))
          (Icc_subset_Icc (by linarith) (by linarith))

/-- Classical approximate-identity limit characterization of $\delta(\Phi(\theta))$: if $\Phi$ is
$C^1$ on $U$ with finitely many zeros in $U$, all of which have $\Phi'(\theta) \neq 0$, and
$\eta : \mathbb{R} \to \mathbb{R}$ is continuous with $\mathrm{supp}(\eta) \subseteq (-1, 1)$ and
$\int_{\mathbb{R}} \eta(t)\,dt = 1$, then $\int_U \varepsilon^{-1} \eta(\Phi(\theta)/\varepsilon)
\varphi(\theta)\,d\theta \to \langle \delta(\Phi), \varphi \rangle$ as $\varepsilon \to 0^+$ for
every test function $\varphi \in \mathcal{D}(U, \mathbb{R})$. -/
theorem tendsto_approxIdentity_comp_pullbackDiracZero1D (U : TopologicalSpace.Opens ℝ) (Φ : ℝ → ℝ)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hZ : ((U : Set ℝ) ∩ Φ ⁻¹' {0}).Finite)
    (hderiv : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, deriv Φ θ ≠ 0) {η : ℝ → ℝ} (hη_cont : Continuous η)
    (hη_supp : Function.support η ⊆ Set.Ioo (-1) 1) (hη_int : ∫ t, η t = 1) (φ : 𝓓(U, ℝ)) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in (U : Set ℝ), ε⁻¹ * η (Φ θ / ε) * φ θ) (𝓝[>] 0)
      (𝓝 (pullbackDiracZero1D U Φ φ)) := by
  classical
  have hdiff : ∀ θ ∈ (U : Set ℝ) ∩ Φ ⁻¹' {0}, DifferentiableAt ℝ Φ θ := fun θ hθ ↦
    (hΦ.contDiffAt (U.isOpen.mem_nhds hθ.1)).differentiableAt one_ne_zero
  rw [pullbackDiracZero1D_eq_sum_delta U Φ hZ hdiff hderiv, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Distribution.delta_apply, smul_eq_mul]
  let F := hZ.toFinset
  have hFU : ∀ z ∈ F, z ∈ (U : Set ℝ) := fun z hz ↦ (hZ.mem_toFinset.1 hz).1
  have hF0 : ∀ z ∈ F, Φ z = 0 := fun z hz ↦ (hZ.mem_toFinset.1 hz).2
  have hFd : ∀ z ∈ F, deriv Φ z ≠ 0 := fun z hz ↦ hderiv z (hZ.mem_toFinset.1 hz)
  obtain ⟨δ, hδ_pos, hF_prop, hF_disj⟩ := exists_uniform_isolating_delta hΦ F hFU hFd
  let W : Set ℝ := ⋃ z ∈ F, Ioo (z - δ) (z + δ)
  let K' : Set ℝ := tsupport φ \ W
  have hK'_compact : IsCompact K' := φ.hasCompactSupport.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hΦ_ne_on_K' : ∀ x ∈ K', Φ x ≠ 0 := fun x hx h0 ↦
    hx.2 (mem_biUnion (hZ.mem_toFinset.2 ⟨φ.tsupport_subset hx.1, h0⟩) ⟨by linarith, by linarith⟩)
  have hex_ε₀ : ∃ ε₀ > 0, ∀ x ∈ K', ε₀ ≤ |Φ x| := by
    rcases K'.eq_empty_or_nonempty with hK'e | hK'ne
    · exact ⟨1, zero_lt_one, by simp [hK'e]⟩
    · have hcont_K' : ContinuousOn (fun x ↦ |Φ x|) K' :=
        (hΦ.continuousOn.mono (Set.sdiff_subset.trans φ.tsupport_subset)).abs
      obtain ⟨x₀, hx₀, hmin⟩ := hK'_compact.exists_isMinOn hK'ne hcont_K'
      exact ⟨|Φ x₀|, abs_pos.2 (hΦ_ne_on_K' x₀ hx₀), fun x hx ↦ hmin hx⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hex_ε₀
  have hd_cont : ContinuousOn (deriv Φ) U :=
    ContDiffOn.continuousOn_deriv_of_isOpen hΦ U.isOpen le_rfl
  have hterm_tendsto : ∀ z ∈ F,
      Tendsto (fun ε : ℝ ↦ ∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ)
        (𝓝[>] 0) (𝓝 (|deriv Φ z|⁻¹ * φ z)) := by
    intro z hz
    obtain ⟨hz_sub, hz_sign⟩ := hF_prop z hz
    exact tendsto_intervalIntegral_approxIdentity_single hδ_pos (hF0 z hz)
      (hΦ.continuousOn.mono hz_sub)
      (fun θ hθ ↦ ((hΦ.contDiffAt (U.isOpen.mem_nhds (hz_sub hθ))).differentiableAt
        one_ne_zero).hasDerivAt)
      (hd_cont.mono hz_sub) hz_sign hη_cont hη_supp hη_int φ.contDiff.continuous.continuousOn
  have hsum_tendsto : Tendsto
      (fun ε : ℝ ↦ ∑ z ∈ F, ∫ θ in (z - δ)..(z + δ), ε⁻¹ * η (Φ θ / ε) * φ θ)
      (𝓝[>] 0) (𝓝 (∑ z ∈ F, |deriv Φ z|⁻¹ * φ z)) := by
    revert hterm_tendsto
    refine Finset.induction_on F (by simp) fun a s ha ih ht ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).add
      (ih fun z hz ↦ ht z (Finset.mem_insert_of_mem hz))
  refine hsum_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε_lt : ε < ε₀ := hε.2
  let g : ℝ → ℝ := fun θ ↦ ε⁻¹ * η (Φ θ / ε) * φ θ
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hxU : x ∈ (U : Set ℝ)
    · exact (continuousAt_const.mul (hη_cont.continuousAt.comp
        ((hΦ.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)).div_const ε))).mul
        φ.contDiff.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
        fun hmem ↦ hxU (φ.tsupport_subset hmem)] with y hy
      simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport
    (φ.hasCompactSupport.mono (Function.support_mul_subset_right _ _))
  have hg_zero_off_Ioc : ∀ θ, θ ∉ (⋃ z ∈ F, Ioc (z - δ) (z + δ)) → g θ = 0 := by
    intro θ hθ
    by_cases hφθ : θ ∈ tsupport φ
    · have hθW : θ ∉ W := fun hmem ↦ by
        rcases mem_iUnion₂.1 hmem with ⟨z, hz, hz_in⟩
        exact hθ (mem_biUnion hz (Ioo_subset_Ioc_self hz_in))
      have hge : ε₀ ≤ |Φ θ| := hε₀_le θ ⟨hφθ, hθW⟩
      have hη0 : η (Φ θ / ε) = 0 := by
        by_contra hne0
        have habs : |Φ θ / ε| < 1 := abs_lt.2 (hη_supp hne0)
        rw [abs_div, abs_of_pos hε0, div_lt_one hε0] at habs
        linarith
      simp [g, hη0]
    · simp [g, image_eq_zero_of_notMem_tsupport hφθ]
  have hdisj_Ioc : (F : Set ℝ).PairwiseDisjoint fun z ↦ Ioc (z - δ) (z + δ) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ (hF_disj hz₁ hz₂ hne).mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  symm
  calc
    ∫ θ in (U : Set ℝ), g θ = ∫ θ, g θ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by simp [g, φ.zero_on_compl hθ]
    _ = ∫ θ in (⋃ z ∈ F, Ioc (z - δ) (z + δ)), g θ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_off_Ioc).symm
    _ = ∑ z ∈ F, ∫ θ in Ioc (z - δ) (z + δ), g θ :=
      integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ioc) hdisj_Ioc
        fun _ _ ↦ hg_int.integrableOn
    _ = ∑ z ∈ F, ∫ θ in (z - δ)..(z + δ), g θ :=
      Finset.sum_congr rfl fun z _ ↦ (intervalIntegral.integral_of_le (by linarith)).symm

end

end Papers.arxiv_2105_02997
