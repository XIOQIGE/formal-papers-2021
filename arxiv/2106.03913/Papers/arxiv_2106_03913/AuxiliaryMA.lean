module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, Freid Tong,
   "Stability estimates for the complex Monge-Ampère and Hessian equations", arXiv:2106.03913,
   https://arxiv.org/abs/2106.03913, DOI: https://doi.org/10.1007/s00526-022-02344-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_03913.AlphaInvariant
public import Papers.arxiv_2106_03913.KolodziejLemma

import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax
import TauCeti.Analysis.Complex.LeviForm

/-!
# Auxiliary Monge–Ampère Comparison and Exponential Integrability (`arXiv:2106.03913`)

Formalizes the auxiliary complex Monge–Ampère comparison argument of Guo–Phong–Tong
(`arXiv:2106.03913`, Section 3, lines 416–469):

1. Sublevel sets $\Omega_s = \{v_t \le (1 - r) u_t - 3\beta_0 r - s\}$ and energy integrals
   $A_s = \frac{c_t^{n/k}}{V_t} \int_{\Omega_s} w_s(x) e^{\frac{n}{k}h}\,\omega^n$.
2. Pointwise maximum-principle comparison (`gpt_pointwise_aux_ma_bound`) for
   $\Phi = -\varepsilon (-\psi_j + \Lambda)^{\frac{n}{n+1}} + (-v_t + (1 - r) u_t - 3\beta_0 r - s)$
   using Gårding's mixed Monge–Ampère / $k$-Hessian bound (`TauCeti.mixedWedgeRatio_ge_maRatio`).
3. Uniform exponential integrability (`exists_gpt_exp_integral_bound`)
   via Yau's theorem (`twistedKHessianSolvable_n`) and the uniform $\alpha$-invariant along
   $\omega_t = \chi + t\omega$ (`exists_degeneratingForm_alphaInvariant_bound`).

## Main declarations

* `Papers.arxiv_2106_03913.gptSublevel`: sublevel set $\Omega_s$.
* `Papers.arxiv_2106_03913.gptSurplus`: surplus function
  $w_s(x) = -v_t(x) + (1 - r) u_t(x) - 3\beta_0 r - s$.
* `Papers.arxiv_2106_03913.gptEnergy`: energy integral $A_s$.
* `Papers.arxiv_2106_03913.gpt_pointwise_aux_ma_bound`: pointwise maximum-principle bound.
* `Papers.arxiv_2106_03913.exists_gpt_exp_integral_bound`: exponential integrability estimate
  `\label{eqn:useful}`.

## Source correspondence

* `main.tex` (`arXiv:2106.03913`): Section 3,
  `\label{eqn:useful}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 1: Sublevel Sets $\Omega_s$, Surplus $w_s$, and Energy $A_s$ -/

section AuxiliarySetup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Sublevel set $\Omega_s = \{x \in M \mid v(x) \le (1 - r) u(x) - 3\beta_0 r - s\}$
(`main.tex` line 417). -/
def gptSublevel (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) : Set M :=
  {x : M | v x ≤ (1 - r) * u x - 3 * β₀ * r - s}

/-- Surplus function $w_s(x) = -v(x) + (1 - r) u(x) - 3\beta_0 r - s$. -/
def gptSurplus (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) (x : M) : ℝ :=
  -v x + (1 - r) * u x - 3 * β₀ * r - s

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Definitional unfolding of `gptSurplus`. -/
theorem gptSurplus_def (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) (x : M) :
    gptSurplus u v β₀ r s x = -v x + (1 - r) * u x - 3 * β₀ * r - s := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Membership in `gptSublevel u v β₀ r s` is equivalent to `0 ≤ gptSurplus u v β₀ r s x`. -/
theorem mem_gptSublevel_iff {u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {β₀ r s : ℝ} {x : M} :
    x ∈ gptSublevel u v β₀ r s ↔ 0 ≤ gptSurplus u v β₀ r s x := by
  change v x ≤ (1 - r) * u x - 3 * β₀ * r - s ↔
    0 ≤ -v x + (1 - r) * u x - 3 * β₀ * r - s
  constructor <;> intro h <;> linarith

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Measurability of `gptSublevel u v β₀ r s`. -/
theorem measurableSet_gptSublevel [MeasurableSpace M] [BorelSpace M]
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    MeasurableSet (gptSublevel u v β₀ r s) := by
  have hclosed : IsClosed {x : M | v x ≤ (1 - r) * u x - 3 * β₀ * r - s} :=
    isClosed_le v.contMDiff.continuous
      (((continuous_const.mul u.contMDiff.continuous).sub continuous_const).sub continuous_const)
  exact hclosed.measurableSet

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Antitonicity of `gptSublevel` in `s`: if `s₁ ≤ s₂`, then `Ω_{s₂} ⊆ Ω_{s₁}`. -/
theorem gptSublevel_anti {u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {β₀ r s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) :
    gptSublevel u v β₀ r s₂ ⊆ gptSublevel u v β₀ r s₁ := by
  intro x hx
  change v x ≤ (1 - r) * u x - 3 * β₀ * r - s₂ at hx
  change v x ≤ (1 - r) * u x - 3 * β₀ * r - s₁
  linarith

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Inclusion $\Omega_s \subseteq E_2$ for any $s \ge 0$, $r > 0$, and $-\beta_0 \le u$
(`main.tex` line 417). -/
theorem gptSublevel_subset_kolodziejSublevel2 {u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {β₀ r s : ℝ} (hs : 0 ≤ s) (hr0 : 0 < r) (hu_lo : ∀ x : M, -β₀ ≤ u x) :
    gptSublevel u v β₀ r s ⊆ kolodziejSublevel u v β₀ r 2 := by
  intro x hx
  change v x ≤ (1 - r) * u x - 3 * β₀ * r - s at hx
  change v x ≤ u x - (2 : ℕ) * β₀ * r
  push_cast
  have h1 := hu_lo x
  nlinarith

/-- Energy integral $A_s = \frac{c_t^{n/k}}{V_t} \int_{\Omega_s} w_s(x) e^{\frac{n}{k} h(x)}
\, d\mu_\omega$ (`main.tex` line 439). -/
def gptEnergy [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) : ℝ :=
  (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
    ∫ x in gptSublevel u v β₀ r s,
      gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure

/-- Definitional unfolding of `gptEnergy`. -/
theorem gptEnergy_def [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    gptEnergy hω hn χ t k u v h β₀ r s =
      (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
        ∫ x in gptSublevel u v β₀ r s,
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
            ∂hω.kahlerVolMeasure := rfl

/-- Nonnegativity of `gptEnergy` for `1 ≤ k ≤ n`, closed invariant nonnegative `χ`, and `0 < t`. -/
theorem gptEnergy_nonneg [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    0 ≤ gptEnergy hω hn χ t k u v h β₀ r s := by
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  unfold gptEnergy
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg (measurableSet_gptSublevel u v β₀ r s) fun x hx ↦ ?_
  exact mul_nonneg (mem_gptSublevel_iff.mp hx) (Real.exp_nonneg _)

/-- Strict positivity of `gptEnergy` whenever `gptSurplus` is strictly positive at some point. -/
theorem gptEnergy_pos_of_exists_pos [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ)
    (hex : ∃ x₀ : M, 0 < gptSurplus u v β₀ r s x₀) :
    0 < gptEnergy hω hn χ t k u v h β₀ r s := by
  obtain ⟨x₀, hx₀⟩ := hex
  let _ : Nonempty M := ⟨x₀⟩
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  let U : Set M := {x : M | 0 < gptSurplus u v β₀ r s x}
  have hw_cont : Continuous (gptSurplus u v β₀ r s) := by
    unfold gptSurplus
    exact ((v.contMDiff.continuous.neg.add
      (continuous_const.mul u.contMDiff.continuous)).sub continuous_const).sub continuous_const
  have hU_open : IsOpen U := isOpen_lt continuous_const hw_cont
  have hU_ne : U.Nonempty := ⟨x₀, hx₀⟩
  have hU_sub : U ⊆ gptSublevel u v β₀ r s := fun x hx ↦ mem_gptSublevel_iff.mpr hx.le
  have hU_meas_pos : 0 < hω.kahlerVolMeasure U := hU_open.measure_pos hω.kahlerVolMeasure hU_ne
  let g : M → ℝ := fun x ↦
    gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
  have hg_cont : Continuous g :=
    hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous))
  have hg_int : Integrable g hω.kahlerVolMeasure :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU_int_pos : 0 < ∫ x in U, g x ∂hω.kahlerVolMeasure := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hU_open.measurableSet).mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (mem_gptSublevel_iff.mp (hU_sub hx)) (Real.exp_nonneg _)))
      hg_int.integrableOn]
    · have hsupp : U ⊆ Function.support g := fun x hx ↦ (mul_pos hx (Real.exp_pos _)).ne'
      rw [Set.inter_eq_right.mpr hsupp]
      exact hU_meas_pos
  have hΩ_ge_U : ∫ x in U, g x ∂hω.kahlerVolMeasure ≤
      ∫ x in gptSublevel u v β₀ r s, g x ∂hω.kahlerVolMeasure :=
    setIntegral_mono_set hg_int.integrableOn
      ((ae_restrict_iff' (measurableSet_gptSublevel u v β₀ r s)).mpr
        (ae_of_all _ fun x hx ↦ mul_nonneg (mem_gptSublevel_iff.mp hx) (Real.exp_nonneg _)))
      (Eventually.of_forall hU_sub)
  unfold gptEnergy
  exact mul_pos (by positivity) (hU_int_pos.trans_le hΩ_ge_U)

end AuxiliarySetup

/-! ### Part 2: Pointwise Maximum-Principle Estimate -/

section PointwiseMaximumPrinciple

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
private lemma realIDelDelBar_eval₂_J_eq_re_leviForm
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).eval₂ x₀ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (extChartAt 𝓘(ℂ, E) x₀ x₀) (v : E) (v : E)).re := by
  let vE : E := v
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      (realIDelDelBar E φ).1 x₀ :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x₀
  have hJv : (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v : E) = Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x₀ v
  have hvec : ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      ![vE, Complex.I • vE] := by
    ext i; fin_cases i
    · rfl
    · exact hJv
  rw [SmoothBundleForm.eval₂_apply, ← hself, hvec]
  exact realIDelDelBar_inChartAt_eval_I φ x₀ (mem_extChartAt_target x₀) vE vE

private lemma real_deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg_c1 : ContDiffAt ℝ 1 (deriv g) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp 0
      (hg.fderiv_right (m := 1) (by norm_num))
  have hderiv2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg_c1.differentiableAt one_ne_zero).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv2
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
    hslope.eventually (Ioi_mem_nhds hlt)
  have hdiff_ev : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hmem : {t : ℝ | g t ≤ g 0 ∧ DifferentiableAt ℝ g t ∧
      (t ≠ 0 → 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0))} ∈ 𝓝 0 :=
    hmax.and (hdiff_ev.and (eventually_nhdsWithin_iff.mp hpos_ev))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  set a : ℝ := δ / 2
  have ha_pos : 0 < a := half_pos hδ_pos
  have ha_lt : a < δ := half_lt_self hδ_pos
  have hcont : ContinuousOn g (Set.Icc 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]))).2.1.continuousAt
        |>.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 a) := fun t ht ↦
    (hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; linarith [ht.2]))).2.1
        |>.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope g ha_pos hcont hdiff
  have hc_ball : c ∈ Metric.ball 0 δ := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2])
  have hc_pos_deriv : 0 < deriv g c := by
    have h := (hδ hc_ball).2.2 hc.1.ne'
    rw [zero_add, hd0, sub_zero, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc.1)).mp h
  have ha_le : g a ≤ g 0 := (hδ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_pos.le]; linarith))).1
  have hslope_nonpos : (g a - g 0) / (a - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

omit [FiniteDimensional ℂ E] in
private lemma realIDelDelBar_eval₂_J_nonpos_of_isMax
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x₀ : M} (hmax : ∀ y : M, φ y ≤ φ x₀)
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).eval₂ x₀ v
      (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) ≤ 0 := by
  let vE : E := v
  rw [realIDelDelBar_eval₂_J_eq_re_leviForm φ x₀ v]
  change 2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
    (extChartAt 𝓘(ℂ, E) x₀ x₀) vE vE).re ≤ 0
  rw [re_leviForm_apply]
  set e := extChartAt 𝓘(ℂ, E) x₀
  set z₀ := e x₀
  set f : E → ℝ := φ ∘ e.symm
  have hf_c2 : ContDiffAt ℝ 2 f z₀ := by
    have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    have hcd := (contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x₀)
    exact (hcd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).of_le (by simp)
  have hf_max : IsLocalMax f z₀ := by
    refine Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)) fun y _ ↦ ?_
    change φ (e.symm y) ≤ φ (e.symm z₀)
    rw [e.left_inv (mem_extChartAt_source x₀)]
    exact hmax _
  have hdir (w : E) : fderiv ℝ (fderiv ℝ f) z₀ w w ≤ 0 := by
    let γ : ℝ → E := fun t ↦ z₀ + t • w
    have hγ_sm : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hg_c2 : ContDiffAt ℝ 2 (f ∘ γ) 0 := (hγ0.symm ▸ hf_c2).comp 0 hγ_sm.contDiffAt
    have hg_max : IsLocalMax (f ∘ γ) 0 :=
      (hγ0.symm ▸ hf_max).comp_of_tendsto hγ_sm.continuous.continuousAt.tendsto
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
      have h := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const w)
      simpa [γ, Pi.add_def] using h
    have h1 : deriv (f ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (γ t) w := by
      have hf_diff : ∀ᶠ y : E in 𝓝 z₀, DifferentiableAt ℝ f y :=
        hf_c2.eventually (by simp) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [(hγ0 ▸ hγ_sm.continuous.continuousAt.tendsto).eventually hf_diff] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
    have h2 : deriv (deriv (f ∘ γ)) 0 = fderiv ℝ (fderiv ℝ f) z₀ w w := by
      rw [h1.deriv_eq]
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z₀ :=
        (hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hg : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z₀)) (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z₀ hfd_diff.hasFDerivAt
      simpa [Function.comp_def] using (hg.comp_hasDerivAt (0 : ℝ) (hγ_deriv 0)).deriv
    rw [← h2]
    exact real_deriv_deriv_nonpos_of_isLocalMax hg_c2 hg_max
  linarith [hdir vE, hdir (Complex.I • vE)]

private lemma sum_esymmDel_mul_self {n k : ℕ} (hk1 : 1 ≤ k) (lam : Fin n → ℝ) :
    ∑ i : Fin n, esymmDel (k - 1) lam i * lam i = (k : ℝ) * esymm k lam := by
  simp only [esymmDel_def, esymm_def, Finset.sum_mul]
  have hrhs : (k : ℝ) * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ r ∈ s, lam r =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ _i ∈ s, ∏ r ∈ s, lam r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hs).2]
  rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨insert p.1 p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1.erase q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, ht⟩
    rcases Finset.mem_powersetCard.mp ht with ⟨ht_sub, ht_card⟩
    have hp_not_mem : p.1 ∉ p.2 := fun h ↦ (Finset.mem_erase.mp (ht_sub h)).1 rfl
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hp_not_mem, ht_card]
    omega
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hs, hq2⟩
    rcases Finset.mem_powersetCard.mp hs with ⟨_, hs_card⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx1, _⟩
      exact Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hq2, hs_card]
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, ht⟩
    have hp_not_mem : p.1 ∉ p.2 :=
      fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 h)).1 rfl
    ext <;> simp [Finset.erase_insert hp_not_mem]
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hq2⟩
    ext <;> simp [Finset.insert_erase hq2]
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, ht⟩
    have hp_not_mem : p.1 ∉ p.2 :=
      fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 h)).1 rfl
    dsimp only
    rw [Finset.prod_insert hp_not_mem, mul_comm]

/-- **Pointwise auxiliary Monge–Ampère comparison** (`main.tex` lines 441–456, using
`\label{eqn:str}` via `TauCeti.mixedWedgeRatio_ge_maRatio`): if $\psi$ solves
$(\omega_t + i\partial\bar\partial \psi)^n =
c_t^{n/k} \frac{\eta(w_s)}{A} e^{\frac{n}{k}h} \omega^n$
with $\sup_M \psi = 0$ and $\eta(y) > \max(y, 0)$, then everywhere on $M$,
$$w_s(x) \le \varepsilon (-\psi(x) + \Lambda)^{\frac{n}{n+1}},$$
where $\varepsilon = \left(\frac{n+1}{n}\right)^{\frac{n}{n+1}} A^{\frac{1}{n+1}}$ and
$\Lambda = \left(\frac{n}{n+1} \frac{\varepsilon}{r}\right)^{n+1}$. -/
theorem gpt_pointwise_aux_ma_bound [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hu_sol : IsKHessianDensitySol hω hn χ t k u f)
    (hv_sol : IsKHessianDensitySol hω hn χ t k v h)
    {β₀ s A : ℝ} (hA_pos : 0 < A) {η : ℝ → ℝ} (hη_gt : ∀ y : ℝ, max y 0 < η y)
    {ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hψ_kpos : IsKPositive hω hn n ((degeneratingForm χ «ω» t).perturbedForm ψ))
    (hψ_sup : sSup (Set.range ψ) = 0)
    (hψ_ma : ∀ x : M,
      hω.maRatio ((degeneratingForm χ «ω» t).perturbedForm ψ) hn x =
        kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) *
          (η (gptSurplus u v β₀ r s x) / A) * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) :
    ∀ x : M,
      gptSurplus u v β₀ r s x ≤
        (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
          A ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
            (-ψ x +
              (((n : ℝ) / ((n : ℝ) + 1)) *
                ((((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
                  A ^ ((1 : ℝ) / ((n : ℝ) + 1)) / r)) ^ (n + 1)) ^
              ((n : ℝ) / ((n : ℝ) + 1)) := by
  intro x_target
  let _ : Nonempty M := ⟨x_target⟩
  let _ := kahlerRiemannianBundle hω
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hct_pos : 0 < kHessianMass hω hn χ t k :=
    kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  set c_t : ℝ := kHessianMass hω hn χ t k
  let ω_t := degeneratingForm χ «ω» t
  have hωt : ω_t.IsKahler E := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
  have hωtψ_closed : (ω_t.perturbedForm ψ).IsClosed := by
    rw [SmoothTwoForm.perturbedForm_def]
    exact hωt.isClosed.add (isClosed_realIDelDelBar ψ)
  have hωtψ : (ω_t.perturbedForm ψ).IsKahler E :=
    (isKPositive_n_iff_isKahler hω hn hωtψ_closed).mp hψ_kpos
  have hψ_le0 : ∀ y : M, ψ y ≤ 0 := by
    intro y
    rw [← hψ_sup]
    exact le_csSup (isCompact_range ψ.contMDiff.continuous).bddAbove ⟨y, rfl⟩
  set ε : ℝ := (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
    A ^ ((1 : ℝ) / ((n : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  set Λ : ℝ := (((n : ℝ) / ((n : ℝ) + 1)) * (ε / r)) ^ (n + 1)
  have hΛ_pos : 0 < Λ := by positivity
  set α : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  -- Build smooth test function Φ(y) = -ε (-ψ y + Λ)^α + w_s(y)
  have h_cdAt : ∀ {t₁ : ℝ}, 0 < -t₁ + Λ →
      ContDiffAt ℝ ∞ (fun t₂ : ℝ ↦ -ε * (-t₂ + Λ) ^ α) t₁ := by
    intro t₁ ht₁
    have h1 : ContDiffAt ℝ ∞ (fun t₂ : ℝ ↦ -t₂ + Λ) t₁ :=
      contDiffAt_id.neg.add contDiffAt_const
    exact contDiffAt_const.mul
      (ContDiffAt.comp (g := fun x : ℝ ↦ x ^ α) t₁ (Real.contDiffAt_rpow_const_of_ne ht₁.ne') h1)
  have hΦ_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y : M ↦ -ε * (-ψ y + Λ) ^ α + gptSurplus u v β₀ r s y) := by
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : M ↦ -ε * (-ψ y + Λ) ^ α) := fun y ↦
      (h_cdAt (by linarith [hψ_le0 y, hΛ_pos])).contMDiffAt.comp y (ψ.contMDiff y)
    have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gptSurplus u v β₀ r s) := by
      unfold gptSurplus
      exact ((v.contMDiff.neg.add (contMDiff_const.mul u.contMDiff)).sub contMDiff_const).sub
        contMDiff_const
    exact h1.add h2
  let Φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y : M ↦ -ε * (-ψ y + Λ) ^ α + gptSurplus u v β₀ r s y, hΦ_md⟩
  obtain ⟨x₀, _, hΦ_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty Φ.contMDiff.continuous.continuousOn
  have hΦ_x0_le : Φ x₀ ≤ 0 := by
    by_contra hΦ_pos
    push Not at hΦ_pos
    set u₀ : ℝ := -ψ x₀ + Λ
    have hu₀_ge : Λ ≤ u₀ := by dsimp only [u₀]; linarith [hψ_le0 x₀]
    have hu₀_pos : 0 < u₀ := hΛ_pos.trans_le hu₀_ge
    have hw₀_gt : ε * u₀ ^ α < gptSurplus u v β₀ r s x₀ := by
      change 0 < -ε * u₀ ^ α + gptSurplus u v β₀ r s x₀ at hΦ_pos
      linarith
    have hw₀_pos : 0 < gptSurplus u v β₀ r s x₀ := (by positivity : 0 < ε * u₀ ^ α).trans hw₀_gt
    -- First and second derivatives of g(t) = -ε (-t + Λ)^α at t₀ = ψ x₀
    let g : ℝ → ℝ := fun t₂ ↦ -ε * (-t₂ + Λ) ^ α
    set t₀ : ℝ := ψ x₀
    have hg_deriv_near : ∀ᶠ t₂ : ℝ in 𝓝 t₀,
        HasDerivAt g (ε * α * (-t₂ + Λ) ^ (α - 1)) t₂ := by
      filter_upwards [(continuous_id.neg.add continuous_const).continuousAt.eventually
        (Ioi_mem_nhds hu₀_pos)] with t₂ ht₂
      have hinner : HasDerivAt (fun r₂ : ℝ ↦ -r₂ + Λ) (-1) t₂ := by
        simpa using (hasDerivAt_id t₂).neg.add_const Λ
      have hpow : HasDerivAt (fun r₂ : ℝ ↦ (-r₂ + Λ) ^ α) (-1 * α * (-t₂ + Λ) ^ (α - 1)) t₂ :=
        hinner.rpow_const (Or.inl ht₂.ne')
      refine (hpow.const_mul (-ε)).congr_deriv ?_
      ring
    have hg_d1 : deriv g t₀ = ε * α * u₀ ^ (α - 1) :=
      (Filter.Eventually.self_of_nhds
        (p := fun t₂ : ℝ ↦ HasDerivAt g (ε * α * (-t₂ + Λ) ^ (α - 1)) t₂) hg_deriv_near).deriv
    have hg_d2 : iteratedDeriv 2 g t₀ = ε * α * (1 - α) * u₀ ^ (α - 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        Filter.EventuallyEq.deriv_eq (hg_deriv_near.mono fun _ h ↦ h.deriv)]
      have hinner : HasDerivAt (fun r₂ : ℝ ↦ -r₂ + Λ) (-1) t₀ := by
        simpa using (hasDerivAt_id t₀).neg.add_const Λ
      have hpow : HasDerivAt (fun r₂ : ℝ ↦ (-r₂ + Λ) ^ (α - 1))
          (-1 * (α - 1) * (-t₀ + Λ) ^ (α - 1 - 1)) t₀ :=
        hinner.rpow_const (Or.inl hu₀_pos.ne')
      refine ((hpow.const_mul (ε * α)).congr_deriv ?_).deriv
      have hexp : α - 1 - 1 = α - 2 := by ring
      change ε * α * (-1 * (α - 1) * u₀ ^ (α - 1 - 1)) = _
      rw [hexp]; ring
    have hg_d2_nn : 0 ≤ iteratedDeriv 2 g t₀ := by
      rw [hg_d2]
      have h1 : 0 ≤ 1 - α := by linarith
      positivity
    set c₀ : ℝ := deriv g t₀
    have hc₀_pos : 0 < c₀ := by rw [show c₀ = ε * α * u₀ ^ (α - 1) from hg_d1]; positivity
    have hc₀_le_r : c₀ ≤ r := by
      have hexp : α - 1 = -(1 / ((n : ℝ) + 1)) := by
        dsimp only [α]; field_simp [hn1_pos.ne']; ring
      have hmono : u₀ ^ (α - 1) ≤ Λ ^ (α - 1) := by
        rw [hexp, Real.rpow_neg hu₀_pos.le, Real.rpow_neg hΛ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hΛ_pos _)
          (Real.rpow_le_rpow hΛ_pos.le hu₀_ge (by positivity))
      have hΛ_pow : Λ ^ (α - 1) = (α * (ε / r))⁻¹ := by
        rw [hexp, Real.rpow_neg hΛ_pos.le]
        congr 1
        dsimp only [Λ, α]
        rw [← Real.rpow_natCast (((n : ℝ) / ((n : ℝ) + 1)) * (ε / r)) (n + 1),
          ← Real.rpow_mul (by positivity)]
        have hnat : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
          push_cast; field_simp [hn1_pos.ne']
        rw [hnat, Real.rpow_one]
      calc c₀ = ε * α * u₀ ^ (α - 1) := hg_d1
        _ ≤ ε * α * Λ ^ (α - 1) := mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = ε * α * (α * (ε / r))⁻¹ := by rw [hΛ_pow]
        _ = r := by field_simp [hα_pos.ne', hε_pos.ne', hr0.ne']
    -- Second derivative test on Φ at x₀
    let gψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun y : M ↦ g (ψ y), fun y ↦
        (h_cdAt (by linarith [hψ_le0 y, hΛ_pos])).contMDiffAt.comp y (ψ.contMDiff y)⟩
    have hcomp_le (w : TangentSpace 𝓘(ℝ, E) x₀) :
        c₀ * (realIDelDelBar E ψ).eval₂ x₀ w (J x₀ w) ≤
          (realIDelDelBar E gψ).eval₂ x₀ w (J x₀ w) := by
      rw [realIDelDelBar_eval₂_J_eq_re_leviForm ψ x₀ w,
        realIDelDelBar_eval₂_J_eq_re_leviForm gψ x₀ w]
      set e := extChartAt 𝓘(ℂ, E) x₀
      set z₀ := e x₀
      have hψ_c2 : ContDiffAt ℝ 2 (ψ ∘ e.symm) z₀ := by
        have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ψ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
            (extChartAt 𝓘(ℝ, E) x₀).target :=
          ψ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
        have hcd := (contMDiffOn_iff_contDiffOn.mp hsm) z₀ (mem_extChartAt_target x₀)
        exact (hcd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
          (mem_extChartAt_target x₀))).of_le (by simp)
      have hz₀_val : (ψ ∘ e.symm) z₀ = t₀ := by
        simp only [Function.comp_apply, z₀, t₀, e.left_inv (mem_extChartAt_source x₀)]
      have hcomp_eq : (gψ : M → ℝ) ∘ e.symm = g ∘ (ψ ∘ e.symm) := rfl
      rw [hcomp_eq]
      have hg_c2 : ContDiffAt ℝ 2 g ((ψ ∘ e.symm) z₀) := by
        rw [hz₀_val]; exact (h_cdAt hu₀_pos).of_le (by simp)
      have hgg₂ : 0 ≤ iteratedDeriv 2 g ((ψ ∘ e.symm) z₀) := by rwa [hz₀_val]
      have hle := le_re_leviForm_scalar_comp_apply_self hg_c2 hψ_c2 hgg₂ (w : E)
      rw [hz₀_val] at hle
      change deriv g t₀ * (2 * (leviForm (ψ ∘ e.symm) z₀ (w : E) (w : E)).re) ≤ _
      linarith
    let c_const : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ContMDiffMap.const (3 * β₀ * r + s)
    have hΦ_eq : Φ = gψ - v + (1 - r) • u - c_const := by
      ext y
      change -ε * (-ψ y + Λ) ^ α + gptSurplus u v β₀ r s y =
        g (ψ y) - v y + (1 - r) * u y - (3 * β₀ * r + s)
      dsimp only [g, gptSurplus]
      ring
    have hdd_Φ : realIDelDelBar E Φ =
        realIDelDelBar E gψ - realIDelDelBar E v + (1 - r) • realIDelDelBar E u := by
      rw [hΦ_eq, map_sub, map_add, map_sub, map_smul]
      dsimp only [c_const]
      rw [realIDelDelBar_const, sub_zero]
    have hform_le (w : TangentSpace 𝓘(ℝ, E) x₀) :
        c₀ * (ω_t.perturbedForm ψ).eval₂ x₀ w (J x₀ w) +
          (1 - r) * (ω_t.perturbedForm u).eval₂ x₀ w (J x₀ w) ≤
          (ω_t.perturbedForm v).eval₂ x₀ w (J x₀ w) := by
      have hmax_dd : (realIDelDelBar E Φ).eval₂ x₀ w (J x₀ w) ≤ 0 :=
        realIDelDelBar_eval₂_J_nonpos_of_isMax Φ (fun y ↦ hΦ_max (Set.mem_univ y)) w
      rw [hdd_Φ] at hmax_dd
      have hωt_nn : 0 ≤ ω_t.eval₂ x₀ w (J x₀ w) := by
        by_cases hw : w = 0
        · subst hw
          simp only [SmoothBundleForm.eval₂_apply]
          exact (ω_t.1 x₀).map_coord_zero (0 : Fin 2) (m := ![0, J x₀ 0]) rfl |>.ge
        · exact ((SmoothTwoForm.tames_iff.mp hωt.tames) x₀ w hw).le
      have hcomp := hcomp_le w
      simp only [SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_apply,
        Submodule.coe_add, Submodule.coe_sub, SmoothForm.smul_toRoughForm, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] at hmax_dd hωt_nn hcomp ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hc₀_le_r) hωt_nn]
    -- Pair against positive (k-1)-Newton tensor of α_v = ω_t + i∂∂̄ v
    let α_u := ω_t.perturbedForm u
    let α_v := ω_t.perturbedForm v
    let β_ψ := ω_t.perturbedForm ψ
    obtain ⟨b, lam, hbJ, hωd, hαd, _⟩ := exists_unitaryBasis_isDiag hω hn hv_sol.1.1 x₀
    have hαd' : IsDiagTwoForm (⇑b.toBasis) (α_v.1 x₀) lam := by
      dsimp only [α_v, ω_t]; exact hαd
    have hmw_u_nn : 0 ≤ mixedWedgeRatio hω hn α_u α_v k x₀ := by
      dsimp only [α_u, α_v, ω_t]
      have hge := mixedWedgeRatio_ge_rpow hω hn hk1 hkn hv_sol.1 hu_sol.1 x₀
      have hv_nn : 0 ≤ wedgePowerRatio hω hn ((degeneratingForm χ «ω» t).perturbedForm v) k x₀ :=
        (hv_sol.1.2 x₀ k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
      have hu_nn : 0 ≤ wedgePowerRatio hω hn ((degeneratingForm χ «ω» t).perturbedForm u) k x₀ :=
        (hu_sol.1.2 x₀ k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
      exact (mul_nonneg (Real.rpow_nonneg hv_nn _) (Real.rpow_nonneg hu_nn _)).trans hge
    have hmw_le : c₀ * mixedWedgeRatio hω hn β_ψ α_v k x₀ ≤
        wedgePowerRatio hω hn α_v k x₀ := by
      have hself : mixedWedgeRatio hω hn α_v α_v k x₀ = wedgePowerRatio hω hn α_v k x₀ := by
        rw [mixedWedgeRatio_eq_sum_esymmDel hω hn hk1 hkn α_v α_v x₀ b.toBasis hωd hαd',
          wedgePowerRatio_eq_esymm_div_choose hω hn hkn α_v x₀ b.toBasis hωd hαd']
        have hdiag : ∀ i : Fin n,
            α_v.eval₂ x₀ (b.toBasis (i, 0)) (b.toBasis (i, 1)) = lam i := fun i ↦ by
          simpa [SmoothBundleForm.eval₂_apply] using hαd'.2.2 i i
        simp_rw [hdiag]
        rw [sum_esymmDel_mul_self hk1 lam]
        field_simp [hk_pos.ne']
      have hpair_comb :
          c₀ * mixedWedgeRatio hω hn β_ψ α_v k x₀ +
            (1 - r) * mixedWedgeRatio hω hn α_u α_v k x₀ ≤
          mixedWedgeRatio hω hn α_v α_v k x₀ := by
        rw [mixedWedgeRatio_eq_sum_esymmDel hω hn hk1 hkn β_ψ α_v x₀ b.toBasis hωd hαd',
          mixedWedgeRatio_eq_sum_esymmDel hω hn hk1 hkn α_u α_v x₀ b.toBasis hωd hαd',
          mixedWedgeRatio_eq_sum_esymmDel hω hn hk1 hkn α_v α_v x₀ b.toBasis hωd hαd',
          mul_left_comm c₀, mul_left_comm (1 - r), ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hw_pos : 0 ≤ esymmDel (k - 1) lam i :=
          (esymmDel_pos_of_isKPositive hω hn hk1 hkn hv_sol.1 x₀ b.toBasis hωd hαd i).le
        have hfi := hform_le (b (i, 0))
        simp only [OrthonormalBasis.coe_toBasis, hbJ i]
        calc c₀ * (esymmDel (k - 1) lam i * β_ψ.eval₂ x₀ (b (i, 0)) (J x₀ (b (i, 0)))) +
              (1 - r) * (esymmDel (k - 1) lam i * α_u.eval₂ x₀ (b (i, 0)) (J x₀ (b (i, 0))))
            = esymmDel (k - 1) lam i *
                (c₀ * β_ψ.eval₂ x₀ (b (i, 0)) (J x₀ (b (i, 0))) +
                  (1 - r) * α_u.eval₂ x₀ (b (i, 0)) (J x₀ (b (i, 0)))) := by ring
          _ ≤ esymmDel (k - 1) lam i * α_v.eval₂ x₀ (b (i, 0)) (J x₀ (b (i, 0))) :=
              mul_le_mul_of_nonneg_left hfi hw_pos
      rw [← hself]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) hmw_u_nn]
    -- Combine with mixedWedgeRatio_ge_maRatio
    have hstr : wedgePowerRatio hω hn α_v k x₀ ^ (((k : ℝ) - 1) / (k : ℝ)) *
        hω.maRatio β_ψ hn x₀ ^ ((1 : ℝ) / (n : ℝ)) ≤
        mixedWedgeRatio hω hn β_ψ α_v k x₀ := by
      dsimp only [α_v, β_ψ, ω_t]
      exact mixedWedgeRatio_ge_maRatio hω hn hk1 hkn hv_sol.1 hωtψ x₀
    have hv_x0 : wedgePowerRatio hω hn α_v k x₀ = c_t * Real.exp (h x₀) := by
      dsimp only [α_v, ω_t]; exact hv_sol.2 x₀
    have hψ_x0 : hω.maRatio β_ψ hn x₀ =
        c_t ^ ((n : ℝ) / (k : ℝ)) * (η (gptSurplus u v β₀ r s x₀) / A) *
          Real.exp (((n : ℝ) / (k : ℝ)) * h x₀) := by
      dsimp only [β_ψ, ω_t]; exact hψ_ma x₀
    have hma_prod :
        wedgePowerRatio hω hn α_v k x₀ ^ (((k : ℝ) - 1) / (k : ℝ)) *
          hω.maRatio β_ψ hn x₀ ^ ((1 : ℝ) / (n : ℝ)) =
        c_t * Real.exp (h x₀) * (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [hv_x0, hψ_x0]
      have h1 : (c_t * Real.exp (h x₀)) ^ (((k : ℝ) - 1) / (k : ℝ)) =
          c_t ^ (((k : ℝ) - 1) / (k : ℝ)) * Real.exp (h x₀) ^ (((k : ℝ) - 1) / (k : ℝ)) :=
        Real.mul_rpow hct_pos.le (Real.exp_nonneg _)
      have h2 : (c_t ^ ((n : ℝ) / (k : ℝ)) * (η (gptSurplus u v β₀ r s x₀) / A) *
          Real.exp (((n : ℝ) / (k : ℝ)) * h x₀)) ^ ((1 : ℝ) / (n : ℝ)) =
          (c_t ^ ((n : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) *
            (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) *
            (Real.exp (((n : ℝ) / (k : ℝ)) * h x₀)) ^ ((1 : ℝ) / (n : ℝ)) := by
        have hη_nn : 0 ≤ η (gptSurplus u v β₀ r s x₀) / A := by
          have := (le_max_right (gptSurplus u v β₀ r s x₀) 0).trans_lt (hη_gt _)
          positivity
        rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
          Real.mul_rpow (by positivity) hη_nn]
      rw [h1, h2, ← Real.rpow_mul hct_pos.le, ← Real.exp_mul, ← Real.exp_mul]
      have hct_exp : c_t ^ (((k : ℝ) - 1) / (k : ℝ)) *
          c_t ^ (((n : ℝ) / (k : ℝ)) * ((1 : ℝ) / (n : ℝ))) = c_t := by
        rw [← Real.rpow_add hct_pos]
        have heq : ((k : ℝ) - 1) / (k : ℝ) + ((n : ℝ) / (k : ℝ)) * ((1 : ℝ) / (n : ℝ)) = 1 := by
          field_simp [hk_pos.ne', hn_pos.ne']; ring
        rw [heq, Real.rpow_one]
      have hexp_h : Real.exp (h x₀ * (((k : ℝ) - 1) / (k : ℝ))) *
          Real.exp (((n : ℝ) / (k : ℝ)) * h x₀ * ((1 : ℝ) / (n : ℝ))) = Real.exp (h x₀) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hk_pos.ne', hn_pos.ne']; ring
      calc c_t ^ (((k : ℝ) - 1) / (k : ℝ)) * Real.exp (h x₀ * (((k : ℝ) - 1) / (k : ℝ))) *
            (c_t ^ (((n : ℝ) / (k : ℝ)) * ((1 : ℝ) / (n : ℝ))) *
              (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) *
              Real.exp (((n : ℝ) / (k : ℝ)) * h x₀ * ((1 : ℝ) / (n : ℝ))))
          = (c_t ^ (((k : ℝ) - 1) / (k : ℝ)) *
              c_t ^ (((n : ℝ) / (k : ℝ)) * ((1 : ℝ) / (n : ℝ)))) *
            (Real.exp (h x₀ * (((k : ℝ) - 1) / (k : ℝ))) *
              Real.exp (((n : ℝ) / (k : ℝ)) * h x₀ * ((1 : ℝ) / (n : ℝ)))) *
            (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) := by ring
        _ = c_t * Real.exp (h x₀) *
              (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) := by
            rw [hct_exp, hexp_h]
    have hcomb_bound :
        c₀ * (c_t * Real.exp (h x₀) * (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ))) ≤
          c_t * Real.exp (h x₀) := by
      have h1 : c₀ * (c_t * Real.exp (h x₀) *
          (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ))) ≤
          c₀ * mixedWedgeRatio hω hn β_ψ α_v k x₀ := by
        rw [← hma_prod]
        exact mul_le_mul_of_nonneg_left hstr hc₀_pos.le
      exact h1.trans (hmw_le.trans_eq hv_x0)
    have hc₀_η_le1 : c₀ * (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 := by
      have h1 : (c_t * Real.exp (h x₀)) *
          (c₀ * (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ))) ≤
          (c_t * Real.exp (h x₀)) * 1 := by
        linarith [hcomb_bound]
      exact le_of_mul_le_mul_left h1 (by positivity)
    -- Contradict hw₀_gt : ε * u₀ ^ α < gptSurplus u v β₀ r s x₀
    have hη_gt_w : gptSurplus u v β₀ r s x₀ < η (gptSurplus u v β₀ r s x₀) :=
      (le_max_left _ 0).trans_lt (hη_gt _)
    have hw_rpow_lt : (ε * u₀ ^ α / A) ^ ((1 : ℝ) / (n : ℝ)) <
        (η (gptSurplus u v β₀ r s x₀) / A) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_lt_rpow (by positivity)
        (div_lt_div_of_pos_right (hw₀_gt.trans hη_gt_w) hA_pos) (by positivity)
    have hexact_one : c₀ * (ε * u₀ ^ α / A) ^ ((1 : ℝ) / (n : ℝ)) = 1 := by
      rw [show c₀ = ε * α * u₀ ^ (α - 1) from hg_d1,
        Real.div_rpow (by positivity) hA_pos.le,
        Real.mul_rpow hε_pos.le (Real.rpow_nonneg hu₀_pos.le _),
        ← Real.rpow_mul hu₀_pos.le]
      have hu₀_exp : u₀ ^ (α - 1) * u₀ ^ (α * ((1 : ℝ) / (n : ℝ))) = 1 := by
        rw [← Real.rpow_add hu₀_pos]
        have heq : (α - 1) + α * ((1 : ℝ) / (n : ℝ)) = 0 := by
          dsimp only [α]; field_simp [hn1_pos.ne', hn_pos.ne']; ring
        rw [heq, Real.rpow_zero]
      have hε_exp : ε * ε ^ ((1 : ℝ) / (n : ℝ)) / A ^ ((1 : ℝ) / (n : ℝ)) = α⁻¹ := by
        have hε_split : ε * ε ^ ((1 : ℝ) / (n : ℝ)) = ε ^ (((n : ℝ) + 1) / (n : ℝ)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ε]
          rw [← Real.rpow_add hε_pos]
          congr 1; field_simp [hn_pos.ne']
        rw [hε_split]
        dsimp only [ε]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hA_pos.le]
        have he1 : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        have he2 : ((1 : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) =
            (1 : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [he1, he2, Real.rpow_one, mul_div_cancel_right₀ _ (by positivity), inv_div]
      calc ε * α * u₀ ^ (α - 1) *
            (ε ^ ((1 : ℝ) / (n : ℝ)) * u₀ ^ (α * ((1 : ℝ) / (n : ℝ))) /
              A ^ ((1 : ℝ) / (n : ℝ)))
          = α * (ε * ε ^ ((1 : ℝ) / (n : ℝ)) / A ^ ((1 : ℝ) / (n : ℝ))) *
              (u₀ ^ (α - 1) * u₀ ^ (α * ((1 : ℝ) / (n : ℝ)))) := by ring
        _ = α * α⁻¹ * 1 := by rw [hε_exp, hu₀_exp]
        _ = 1 := by rw [mul_inv_cancel₀ hα_pos.ne', one_mul]
    have hstrict := mul_lt_mul_of_pos_left hw_rpow_lt hc₀_pos
    linarith
  have hle_target := (hΦ_max (Set.mem_univ x_target)).trans hΦ_x0_le
  change -ε * (-ψ x_target + Λ) ^ α + gptSurplus u v β₀ r s x_target ≤ 0 at hle_target
  linarith

end PointwiseMaximumPrinciple

/-! ### Part 3: Uniform Exponential Integrability -/

section ExponentialIntegrability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **Exponential integrability on $\Omega_s$** (`\label{eqn:useful}`, `main.tex` lines 457–468):
there exist uniform constants $c_0 > 0$ and $C > 0$ depending only on $(M, \omega, \chi, n)$
such that for all $t \in (0, 1]$, $r \in (0, 1)$, $s \ge 0$, and admissible solutions $u, v$,
$$\int_{\Omega_s} \exp\left\{ c_0 \left(\frac{w_s(x)}{A_s^{1/(n+1)}}\right)^{\frac{n+1}{n}} \right\}
\, d\mu_\omega \le C \exp\left(\frac{A_s}{r^{n+1}}\right).$$ -/
theorem exists_gpt_exp_integral_bound [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v)) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (t r s β₀ : ℝ), 0 < t → t ≤ 1 → 0 < r → r < 1 → 0 ≤ s →
        ∀ (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          IsKHessianDensitySol hω hn χ t k u f →
          IsKHessianDensitySol hω hn χ t k v h →
          ∫ x in gptSublevel u v β₀ r s,
              Real.exp (c₀ *
                (gptSurplus u v β₀ r s x /
                  gptEnergy hω hn χ t k u v h β₀ r s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                  (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure ≤
            C * Real.exp (gptEnergy hω hn χ t k u v h β₀ r s / r ^ (n + 1)) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  obtain ⟨α_raw, C_α, hα_raw, hC_α, halpha_bound⟩ :=
    exists_degeneratingForm_alphaInvariant_bound hω hn hχ_closed hχ_inv hχ_nn
  set α₀ : ℝ := min α_raw 1
  have hα₀_pos : 0 < α₀ := lt_min hα_raw zero_lt_one
  have hα₀_le1 : α₀ ≤ 1 := min_le_right _ _
  have hα₀_le_raw : α₀ ≤ α_raw := min_le_left _ _
  set c₀ : ℝ := ((n : ℝ) / ((n : ℝ) + 1)) * α₀
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  set C : ℝ := max C_α Vω
  have hc₀_pos : 0 < c₀ := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_α (le_max_left _ _)
  refine ⟨c₀, C, hc₀_pos, hC_pos, fun t r s β₀ ht0 ht1 hr0 hr1 hs u v f h hu_sol hv_sol ↦ ?_⟩
  let Ω_s := gptSublevel u v β₀ r s
  have hΩ_meas : MeasurableSet Ω_s := measurableSet_gptSublevel u v β₀ r s
  set A_s : ℝ := gptEnergy hω hn χ t k u v h β₀ r s
  have hAs_nn : 0 ≤ A_s := gptEnergy_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u v h β₀ r s
  by_cases hex_pos : ∃ x₀ : M, 0 < gptSurplus u v β₀ r s x₀
  · -- Case 1: gptSurplus is strictly positive somewhere, so A_s > 0.
    have hAs_pos : 0 < A_s :=
      gptEnergy_pos_of_exists_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u v h β₀ r s hex_pos
    have hct_pos : 0 < kHessianMass hω hn χ t k :=
      kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
    have hVt_pos : 0 < kahlerFamilyVol hω hn χ t :=
      kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
    let ω_t := degeneratingForm χ «ω» t
    have hωt : ω_t.IsKahler E := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
    have hsol_n := twistedKHessianSolvable_n hω hn hn0 hωt
    -- Sequence of smooth positive approximations η_j(y) = regMax δ_j y + δ_j
    let δ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
    have hδ_pos : ∀ j : ℕ, 0 < δ j := fun _ ↦ by positivity
    let η : ℕ → ℝ → ℝ := fun j y ↦ regMax (δ j) y + δ j
    have hη_gt : ∀ j : ℕ, ∀ y : ℝ, max y 0 < η j y := fun j y ↦ by
      have h := max_zero_le_regMax (hδ_pos j) y
      dsimp only [η]; linarith [hδ_pos j]
    have hη_le : ∀ j : ℕ, ∀ y : ℝ, η j y ≤ max y 0 + 2 * δ j := fun j y ↦ by
      have h := regMax_le_max_zero_add (hδ_pos j) y
      dsimp only [η]; linarith
    let A_j : ℕ → ℝ := fun j ↦
      (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
        ∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
          ∂hω.kahlerVolMeasure
    have hw_cont : Continuous (gptSurplus u v β₀ r s) := by
      unfold gptSurplus
      exact ((v.contMDiff.continuous.neg.add
        (continuous_const.mul u.contMDiff.continuous)).sub continuous_const).sub continuous_const
    have heh_cont : Continuous (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) :=
      Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
    have hAj_gt_As : ∀ j : ℕ, A_s < A_j j := fun j ↦ by
      dsimp only [A_s, A_j, gptEnergy]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [← integral_indicator hΩ_meas]
      have hint1 : Integrable (Ω_s.indicator fun x : M ↦
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) hω.kahlerVolMeasure :=
        ((hw_cont.mul heh_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hΩ_meas
      have hint2 : Integrable (fun x : M ↦
          η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x))
          hω.kahlerVolMeasure :=
        (((contDiff_regMax (δ j)).continuous.add continuous_const).comp hw_cont |>.mul heh_cont)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle_pt : ∀ x : M,
          Ω_s.indicator (fun x : M ↦
            gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) x ≤
          η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x) := by
        intro x
        by_cases hx : x ∈ Ω_s
        · rw [indicator_of_mem hx]
          have h1 : gptSurplus u v β₀ r s x ≤ max (gptSurplus u v β₀ r s x) 0 := le_max_left _ _
          exact mul_le_mul_of_nonneg_right (h1.trans (hη_gt j _).le) (Real.exp_nonneg _)
        · rw [indicator_of_notMem hx]
          have h1 : 0 ≤ η j (gptSurplus u v β₀ r s x) :=
            (le_max_right _ 0).trans (hη_gt j _).le
          exact mul_nonneg h1 (Real.exp_nonneg _)
      have _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure :=
        hω.isOpenPosMeasure_kahlerVolMeasure
      have hcont_diff : Continuous (fun x : M ↦
          η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x) -
            max (gptSurplus u v β₀ r s x) 0 * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) :=
        ((((contDiff_regMax (δ j)).continuous.add continuous_const).comp hw_cont).mul heh_cont).sub
          ((hw_cont.max continuous_const).mul heh_cont)
      have hind_eq : (Ω_s.indicator fun x : M ↦
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) =
          fun x : M ↦ max (gptSurplus u v β₀ r s x) 0 * Real.exp (((n : ℝ) / (k : ℝ)) * h x) := by
        ext x
        by_cases hx : x ∈ Ω_s
        · rw [indicator_of_mem hx, max_eq_left (mem_gptSublevel_iff.mp hx)]
        · rw [indicator_of_notMem hx,
            max_eq_right (le_of_not_ge (fun h0 ↦ hx (mem_gptSublevel_iff.mpr h0))), zero_mul]
      rw [hind_eq, ← sub_pos, ← integral_sub hint2 (hind_eq ▸ hint1)]
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (by
        rw [← congr_fun hind_eq x]; exact hle_pt x))
        (hcont_diff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hsupp_univ : Function.support (fun x : M ↦
          η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x) -
            max (gptSurplus u v β₀ r s x) 0 * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) = Set.univ := by
        ext x; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, sub_eq_zero]
        intro h0
        have := mul_right_cancel₀ (Real.exp_pos _).ne' h0
        linarith [hη_gt j (gptSurplus u v β₀ r s x)]
      rw [hsupp_univ]
      exact hω.kahlerVolMeasure_univ_pos
    have hAj_lim : Tendsto A_j atTop (𝓝 A_s) := by
      dsimp only [A_j, A_s, gptEnergy]
      refine tendsto_const_nhds.mul ?_
      rw [← integral_indicator hΩ_meas]
      have hind_eq : (Ω_s.indicator fun x : M ↦
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) =
          fun x : M ↦ max (gptSurplus u v β₀ r s x) 0 * Real.exp (((n : ℝ) / (k : ℝ)) * h x) := by
        ext x
        by_cases hx : x ∈ Ω_s
        · rw [indicator_of_mem hx, max_eq_left (mem_gptSublevel_iff.mp hx)]
        · rw [indicator_of_notMem hx,
            max_eq_right (le_of_not_ge (fun h0 ↦ hx (mem_gptSublevel_iff.mpr h0))), zero_mul]
      rw [hind_eq]
      have hdom : Integrable
          (fun x : M ↦ (max (gptSurplus u v β₀ r s x) 0 + 2) *
            Real.exp (((n : ℝ) / (k : ℝ)) * h x)) hω.kahlerVolMeasure :=
        (((hw_cont.max continuous_const).add continuous_const).mul
          heh_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine tendsto_integral_filter_of_dominated_convergence _
        (Filter.Eventually.of_forall fun j ↦
          ((((contDiff_regMax (δ j)).continuous.add continuous_const).comp hw_cont).mul
            heh_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun j ↦ ae_of_all _ fun x ↦ ?_)
        hdom (ae_of_all _ fun x ↦ ?_)
      · have h1 := hη_le j (gptSurplus u v β₀ r s x)
        have h0 : 0 ≤ η j (gptSurplus u v β₀ r s x) :=
          (le_max_right _ 0).trans (hη_gt j _).le
        have hδ_le1 : δ j ≤ 1 := by
          dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      · have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hmax_lim : Tendsto (fun j : ℕ ↦ η j (gptSurplus u v β₀ r s x))
            atTop (𝓝 (max (gptSurplus u v β₀ r s x) 0)) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add (hδ_lim.const_mul 2))
            (fun j ↦ (hη_gt j _).le) (fun j ↦ hη_le j _)
        exact hmax_lim.mul tendsto_const_nhds
    -- Solve auxiliary Monge–Ampère equation for each j and apply uniform α-invariant
    have hj_bound : ∀ j : ℕ,
        ∫ x in Ω_s,
          Real.exp (c₀ *
            (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure ≤
        C * Real.exp (A_j j / r ^ (n + 1)) := by
      intro j
      have hAj_pos : 0 < A_j j := hAs_pos.trans (hAj_gt_As j)
      have hη_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x : M ↦ η j (gptSurplus u v β₀ r s x)) := by
        have h1 : ContDiff ℝ ∞ (η j) := (contDiff_regMax (δ j)).add contDiff_const
        have hw_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gptSurplus u v β₀ r s) := by
          unfold gptSurplus
          exact ((v.contMDiff.neg.add (contMDiff_const.mul u.contMDiff)).sub contMDiff_const).sub
            contMDiff_const
        exact h1.contMDiff.comp hw_md
      let F_j : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
        ⟨fun x : M ↦ kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) *
            (η j (gptSurplus u v β₀ r s x) / A_j j) * Real.exp (((n : ℝ) / (k : ℝ)) * h x),
          ((contMDiff_const.mul (hη_md.div_const (A_j j))).mul
            (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul h.contMDiff)))⟩
      have hFj_pos : ∀ x : M, 0 < F_j x := fun x ↦ by
        have := (le_max_right (gptSurplus u v β₀ r s x) 0).trans_lt (hη_gt j _)
        change 0 < kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) *
          (η j (gptSurplus u v β₀ r s x) / A_j j) * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
        positivity
      have hFj_int : ∫ x, F_j x ∂hω.kahlerVolMeasure =
          ∫ x, wedgePowerRatio hω hn ω_t n x ∂hω.kahlerVolMeasure := by
        simp_rw [wedgePowerRatio_n_eq_maRatio]
        change ∫ x, F_j x ∂hω.kahlerVolMeasure = kahlerFamilyVol hω hn χ t
        have heq : (∫ x, F_j x ∂hω.kahlerVolMeasure) =
            (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / A_j j) *
              ∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
                ∂hω.kahlerVolMeasure := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) *
            (η j (gptSurplus u v β₀ r s x) / A_j j) * Real.exp (((n : ℝ) / (k : ℝ)) * h x) = _
          ring
        rw [heq]
        simp only [div_eq_mul_inv]
        have h1 : kHessianMass hω hn χ t k ^ ((n : ℝ) * (k : ℝ)⁻¹) ≠ 0 :=
          (Real.rpow_pos_of_pos hct_pos _).ne'
        have h2 : (∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x)
            ∂hω.kahlerVolMeasure) ≠ 0 := by
          have hpos : 0 < ∫ x, η j (gptSurplus u v β₀ r s x) *
              Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x) ∂hω.kahlerVolMeasure := by
            have hint2 : Integrable (fun x : M ↦
                η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x))
                hω.kahlerVolMeasure :=
              (((contDiff_regMax (δ j)).continuous.add continuous_const).comp hw_cont |>.mul
                (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)))
                |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            rw [integral_pos_iff_support_of_nonneg (fun x ↦ by
              have := (le_max_right (gptSurplus u v β₀ r s x) 0).trans_lt (hη_gt j _)
              positivity) hint2]
            have hsupp : Function.support (fun x : M ↦
                η j (gptSurplus u v β₀ r s x) *
                  Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x)) = Set.univ := by
              ext x; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
              have := (le_max_right (gptSurplus u v β₀ r s x) 0).trans_lt (hη_gt j _)
              positivity
            rw [hsupp]
            exact hω.kahlerVolMeasure_univ_pos
          exact hpos.ne'
        calc (kHessianMass hω hn χ t k ^ ((n : ℝ) * (k : ℝ)⁻¹) * (A_j j)⁻¹) *
              ∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x)
                ∂hω.kahlerVolMeasure
            = kahlerFamilyVol hω hn χ t *
                (kHessianMass hω hn χ t k ^ ((n : ℝ) * (k : ℝ)⁻¹) *
                  (kHessianMass hω hn χ t k ^ ((n : ℝ) * (k : ℝ)⁻¹))⁻¹) *
                ((∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x)
                    ∂hω.kahlerVolMeasure) *
                  (∫ x, η j (gptSurplus u v β₀ r s x) * Real.exp (((n : ℝ) * (k : ℝ)⁻¹) * h x)
                    ∂hω.kahlerVolMeasure)⁻¹) := by
                dsimp only [A_j]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
          _ = kahlerFamilyVol hω hn χ t := by
                rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_one, mul_one]
      obtain ⟨ψ_j, hψ_kpos, hψ_sup, hψ_ma⟩ := hsol_n F_j hFj_pos hFj_int
      have hpt := gpt_pointwise_aux_ma_bound hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
        hr0 hr1 hu_sol hv_sol hAj_pos (hη_gt j) hψ_kpos hψ_sup
        (fun x ↦ by
          have h1 := hψ_ma x
          rw [wedgePowerRatio_n_eq_maRatio] at h1
          simpa [F_j, ω_t] using h1)
      have hψ_mem : ψ_j ∈ ω_t.kahlerPotentials := by
        rw [SmoothTwoForm.mem_kahlerPotentials_iff]
        exact ((isKPositive_n_iff_compatible hω hn (ω_t.perturbedForm ψ_j)).mp hψ_kpos).tames
      have hψ_le0 : ∀ x : M, ψ_j x ≤ 0 := fun x ↦ by
        rw [← hψ_sup]
        exact le_csSup (isCompact_range ψ_j.contMDiff.continuous).bddAbove ⟨x, rfl⟩
      -- Pointwise exponential bound on Ω_s
      have hexp_pt : ∀ x ∈ Ω_s,
          Real.exp (c₀ *
            (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))) ≤
          Real.exp (A_j j / r ^ (n + 1)) * Real.exp (-α₀ * ψ_j x) := by
        intro x hx
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hw_nn : 0 ≤ gptSurplus u v β₀ r s x := mem_gptSublevel_iff.mp hx
        set ε_j := (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
          A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))
        set Λ_j := (((n : ℝ) / ((n : ℝ) + 1)) * (ε_j / r)) ^ (n + 1)
        have hΛj_pos : 0 < Λ_j := by positivity
        have hΛ_j_eq : ((n : ℝ) + 1) / (n : ℝ) * Λ_j = A_j j / r ^ (n + 1) := by
          have hε_pow : ε_j ^ (n + 1) = (((n : ℝ) + 1) / (n : ℝ)) ^ n * A_j j := by
            dsimp only [ε_j]
            rw [mul_pow,
              ← Real.rpow_natCast ((((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1))) (n + 1),
              ← Real.rpow_natCast (A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) (n + 1),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hAj_pos.le]
            have he1 : ((n : ℝ) / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
              push_cast; field_simp [hn1_pos.ne']
            have he2 : ((1 : ℝ) / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = 1 := by
              push_cast; field_simp [hn1_pos.ne']
            rw [he1, he2, Real.rpow_one, Real.rpow_natCast]
          dsimp only [Λ_j]
          rw [mul_pow, div_pow, div_pow ε_j r (n + 1), hε_pow, div_pow ((n : ℝ) + 1) (n : ℝ) n,
            pow_succ (n : ℝ) n, pow_succ ((n : ℝ) + 1) n]
          field_simp [hn_pos.ne', hn1_pos.ne', hr0.ne']
        have hdiv_le : gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
            (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
              (-ψ_j x + Λ_j) ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [div_le_iff₀ (by positivity)]
          calc gptSurplus u v β₀ r s x
              ≤ ε_j * (-ψ_j x + Λ_j) ^ ((n : ℝ) / ((n : ℝ) + 1)) := hpt x
            _ = (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
                  (-ψ_j x + Λ_j) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
                  A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by dsimp only [ε_j]; ring
        have hrpow_le := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity :
          (0 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ))
        have hbase_nn : 0 ≤ -ψ_j x + Λ_j := by linarith [hψ_le0 x, hΛj_pos]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase_nn _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hbase_nn] at hrpow_le
        have he_cancel : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [he_cancel, Real.rpow_one, Real.rpow_one] at hrpow_le
        have hmul_c0 : c₀ *
            (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ)) ≤
            α₀ * (-ψ_j x) + (((n : ℝ) / ((n : ℝ) + 1)) * α₀) * (A_j j / r ^ (n + 1)) := by
          calc c₀ * (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                (((n : ℝ) + 1) / (n : ℝ))
              ≤ c₀ * (((n : ℝ) + 1) / (n : ℝ) * (-ψ_j x + Λ_j)) :=
                mul_le_mul_of_nonneg_left hrpow_le hc₀_pos.le
            _ = α₀ * (-ψ_j x) + (((n : ℝ) / ((n : ℝ) + 1)) * α₀) *
                  (((n : ℝ) + 1) / (n : ℝ) * Λ_j) := by
                dsimp only [c₀]; field_simp [hn_pos.ne', hn1_pos.ne']
            _ = α₀ * (-ψ_j x) + (((n : ℝ) / ((n : ℝ) + 1)) * α₀) * (A_j j / r ^ (n + 1)) := by
                rw [hΛ_j_eq]
        have hc₀_le1 : ((n : ℝ) / ((n : ℝ) + 1)) * α₀ ≤ 1 := by
          have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
          nlinarith
        have hA_term : (((n : ℝ) / ((n : ℝ) + 1)) * α₀) * (A_j j / r ^ (n + 1)) ≤
            A_j j / r ^ (n + 1) :=
          mul_le_of_le_one_left (by positivity) hc₀_le1
        linarith [show α₀ * (-ψ_j x) = -α₀ * ψ_j x by ring]
      have hint_lhs : Integrable (fun x : M ↦
          Real.exp (c₀ *
            (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ)))) hω.kahlerVolMeasure :=
        (Real.continuous_exp.comp (continuous_const.mul
          ((hw_cont.div_const _).rpow_const fun _ ↦ Or.inr (by positivity))))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun x : M ↦
          Real.exp (A_j j / r ^ (n + 1)) * Real.exp (-α₀ * ψ_j x)) hω.kahlerVolMeasure :=
        ((Real.continuous_exp.comp (continuous_const.mul ψ_j.contMDiff.continuous)).const_mul _)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hα_int_le : ∫ x, Real.exp (-α₀ * ψ_j x) ∂hω.kahlerVolMeasure ≤ C_α := by
        have h1 : ∫ x, Real.exp (-α₀ * ψ_j x) ∂hω.kahlerVolMeasure ≤
            ∫ x, Real.exp (-α_raw * ψ_j x) ∂hω.kahlerVolMeasure := by
          refine integral_mono
            ((Real.continuous_exp.comp (continuous_const.mul ψ_j.contMDiff.continuous))
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((Real.continuous_exp.comp (continuous_const.mul ψ_j.contMDiff.continuous))
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
          refine Real.exp_le_exp.mpr ?_
          nlinarith [hψ_le0 x, hα₀_le_raw]
        exact h1.trans (halpha_bound t ht0 ht1 ψ_j hψ_mem hψ_sup)
      calc ∫ x in Ω_s, Real.exp (c₀ *
              (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure
          ≤ ∫ x in Ω_s, Real.exp (A_j j / r ^ (n + 1)) * Real.exp (-α₀ * ψ_j x)
              ∂hω.kahlerVolMeasure :=
            setIntegral_mono_on hint_lhs.integrableOn hint_rhs.integrableOn hΩ_meas hexp_pt
        _ ≤ ∫ x, Real.exp (A_j j / r ^ (n + 1)) * Real.exp (-α₀ * ψ_j x)
              ∂hω.kahlerVolMeasure :=
            setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦ by positivity)
        _ = Real.exp (A_j j / r ^ (n + 1)) *
              ∫ x, Real.exp (-α₀ * ψ_j x) ∂hω.kahlerVolMeasure := integral_const_mul _ _
        _ ≤ Real.exp (A_j j / r ^ (n + 1)) * C_α :=
            mul_le_mul_of_nonneg_left hα_int_le (Real.exp_nonneg _)
        _ ≤ C * Real.exp (A_j j / r ^ (n + 1)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    -- Pass to the limit j → ∞ via dominated convergence on Ω_s
    have hlim_lhs : Tendsto
        (fun j : ℕ ↦ ∫ x in Ω_s, Real.exp (c₀ *
          (gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
            (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure)
        atTop
        (𝓝 (∫ x in Ω_s, Real.exp (c₀ *
          (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
            (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure)) := by
      let μΩ := hω.kahlerVolMeasure.restrict Ω_s
      have hdom : Integrable (fun x : M ↦ Real.exp (c₀ *
          (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
            (((n : ℝ) + 1) / (n : ℝ)))) μΩ :=
        (Real.continuous_exp.comp (continuous_const.mul
          ((hw_cont.div_const _).rpow_const fun _ ↦ Or.inr (by positivity))))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine tendsto_integral_filter_of_dominated_convergence _
        (Filter.Eventually.of_forall fun j ↦
          (Real.continuous_exp.comp (continuous_const.mul
            ((hw_cont.div_const _).rpow_const fun _ ↦ Or.inr (by positivity))))
            |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun j ↦ ?_)
        hdom (ae_of_all _ fun x ↦ ?_)
      · refine (ae_restrict_iff' hΩ_meas).mpr (ae_of_all _ fun x hx ↦ ?_)
        have hw_nn : 0 ≤ gptSurplus u v β₀ r s x := mem_gptSublevel_iff.mp hx
        have hAj_pos : 0 < A_j j := hAs_pos.trans (hAj_gt_As j)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc₀_pos.le)
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        exact div_le_div_of_nonneg_left hw_nn (by positivity)
          (Real.rpow_le_rpow hAs_pos.le (hAj_gt_As j).le (by positivity))
      · refine Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ?_)
        have hrpow1 : Tendsto (fun j : ℕ ↦ A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)))) :=
          (continuousAt_id.rpow_const (Or.inr (by positivity))).tendsto.comp hAj_lim
        have hdiv : Tendsto
            (fun j : ℕ ↦ gptSurplus u v β₀ r s x / A_j j ^ ((1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)))) :=
          tendsto_const_nhds.div hrpow1 (ne_of_gt (Real.rpow_pos_of_pos hAs_pos _))
        exact (continuousAt_id.rpow_const (Or.inr (by positivity))).tendsto.comp hdiv
    have hlim_rhs : Tendsto (fun j : ℕ ↦ C * Real.exp (A_j j / r ^ (n + 1)))
        atTop (𝓝 (C * Real.exp (A_s / r ^ (n + 1)))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hAj_lim.div_const _))
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hj_bound)
  · -- Case 2: gptSurplus ≤ 0 everywhere, so gptSurplus = 0 on Ω_s and A_s = 0.
    push Not at hex_pos
    have hzero_on : ∀ x ∈ Ω_s, gptSurplus u v β₀ r s x = 0 := fun x hx ↦
      le_antisymm (hex_pos x) (mem_gptSublevel_iff.mp hx)
    have hAs_zero : A_s = 0 := by
      dsimp only [A_s, gptEnergy]
      have h0 : ∫ x in Ω_s, gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
          ∂hω.kahlerVolMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [hzero_on x hx, zero_mul]
      rw [h0, mul_zero]
    have hlhs_eq :
        ∫ x in Ω_s, Real.exp (c₀ *
          (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
            (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure =
        (hω.kahlerVolMeasure Ω_s).toReal := by
      have h1 : ∫ x in Ω_s, Real.exp (c₀ *
            (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure =
          ∫ _ in Ω_s, (1 : ℝ) ∂hω.kahlerVolMeasure := by
        refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
        rw [hzero_on x hx, zero_div, Real.zero_rpow (by positivity), mul_zero, Real.exp_zero]
      rw [h1, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hlhs_eq, hAs_zero, zero_div, Real.exp_zero, mul_one]
    have hmeas_le : (hω.kahlerVolMeasure Ω_s).toReal ≤ Vω :=
      ENNReal.toReal_mono (measure_ne_top hω.kahlerVolMeasure Set.univ)
        (measure_mono (Set.subset_univ Ω_s))
    exact hmeas_le.trans (le_max_right _ _)

end ExponentialIntegrability

end Papers.arxiv_2106_03913
