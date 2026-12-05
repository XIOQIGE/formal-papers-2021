module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09824.TwoStepLookahead
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gradient-Expectation Interchange and Concrete GP `2LEY` Instantiation

Formalization of Theorem 4.2 (``, ``, ``,
``, ``) of Renganathan, Larson, and Wild
(`arXiv:2105.09824v1`) on canonical `PaperLib` Gaussian process and Bayesian optimization
carriers under standard Lean axioms:

* **Abstract Theorem 4.2** (`hasFDerivAt_expectation_gStar`, `fderiv_expectation_gStar_eq`,
  `hasFDerivAt_expectation_gStar_of_continuousOn`, `integral_mcTwoStepLookaheadGrad_eq_fderiv`,
  `integral_mcTwoStepLookaheadGrad_pi_gaussianReal`): interchange of Fréchet differentiation and
  expectation under dominated convergence and unbiasedness of the $N$-sample Monte Carlo gradient
  estimator.
* **Concrete GP `2LEY` instantiation** (`hasFDerivAt_acq2LEY_productSEKernel`,
  `hasFDerivAt_acq2LEY_productSEKernel_eval_maximizer`,
  `integral_mcTwoStepLookaheadGrad_acq2LEY_pi_gaussianReal`): verifies all measurability,
  differentiability, and integrable dominating-function hypotheses of Theorem 4.2 directly for
  `acq2LEY (productSEKernel θx θt)` on any nonempty compact action domain $\mathcal{X}$ via
  joint $C^1$ regularity of the affine reparameterization decomposition and Danskin's envelope
  theorem (`Optimization.hasFDerivAt_sSup_of_isMaxOn`).

Minor source index typo in Theorem 4.2 (`main.tex`, lines 1108–1119): dominating functions are
introduced as $q_0, q_1$ and referenced as $q_1, q_2$ on the following line.
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology Real Matrix

/-! ### 1. Theorem 4.2: Interchange of Gradient and Expectation Operators -/

section GradientExpectationInterchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 4.2 (``)**: Interchange of Fréchet derivative and expectation
over $\mathcal{Y} \subseteq \mathbb{R}$ with density $p(y)$ under integrable domination
$|g^*(\mathbf{x}, y) p(y)| \le q_0(y)$ and $\|p(y)\nabla_{\mathbf{x}} g^*(\mathbf{x}, y)\|
\le q_1(y)$. -/
theorem hasFDerivAt_expectation_gStar
    {gStar : E → ℝ → ℝ} {dgStar : E → ℝ → (E →L[ℝ] ℝ)}
    {p q₀ q₁ : ℝ → ℝ} {Y : Set ℝ} {s : Set E} {x₀ : E} (hs : s ∈ 𝓝 x₀)
    (hmeas : ∀ x ∈ s, AEStronglyMeasurable (fun y ↦ gStar x y * p y) (volume.restrict Y))
    (hdmeas : AEStronglyMeasurable (fun y ↦ p y • dgStar x₀ y) (volume.restrict Y))
    (hdom₀ : ∀ x ∈ s, ∀ y ∈ Y, |gStar x y * p y| ≤ q₀ y)
    (hdom₁ : ∀ x ∈ s, ∀ y ∈ Y, ‖p y • dgStar x y‖ ≤ q₁ y)
    (hq₀ : IntegrableOn q₀ Y) (hq₁ : IntegrableOn q₁ Y) (hMeasY : MeasurableSet Y)
    (hdiff : ∀ y ∈ Y, ∀ x ∈ s, HasFDerivAt (fun x' ↦ gStar x' y) (dgStar x y) x) :
    HasFDerivAt (fun x ↦ ∫ y in Y, gStar x y * p y) (∫ y in Y, p y • dgStar x₀ y) x₀ := by
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs (eventually_of_mem hs hmeas)
    (hq₀.mono' (hmeas x₀ hx₀) <| by
      filter_upwards [ae_restrict_mem hMeasY] with y hy
      rw [Real.norm_eq_abs]; exact hdom₀ x₀ hx₀ y hy)
    hdmeas (by filter_upwards [ae_restrict_mem hMeasY] with y hy x hx; exact hdom₁ x hx y hy) hq₁
    (by filter_upwards [ae_restrict_mem hMeasY] with y hy x hx
        exact ((hdiff y hy x hx).mul_const (p y)).congr_fderiv (by ext v; simp [smul_eq_mul]))

/-- Equality of `fderiv` and the expected gradient under Theorem 4.2 (``). -/
theorem fderiv_expectation_gStar_eq
    {gStar : E → ℝ → ℝ} {dgStar : E → ℝ → (E →L[ℝ] ℝ)}
    {p q₀ q₁ : ℝ → ℝ} {Y : Set ℝ} {s : Set E} {x₀ : E} (hs : s ∈ 𝓝 x₀)
    (hmeas : ∀ x ∈ s, AEStronglyMeasurable (fun y ↦ gStar x y * p y) (volume.restrict Y))
    (hdmeas : AEStronglyMeasurable (fun y ↦ p y • dgStar x₀ y) (volume.restrict Y))
    (hdom₀ : ∀ x ∈ s, ∀ y ∈ Y, |gStar x y * p y| ≤ q₀ y)
    (hdom₁ : ∀ x ∈ s, ∀ y ∈ Y, ‖p y • dgStar x y‖ ≤ q₁ y)
    (hq₀ : IntegrableOn q₀ Y) (hq₁ : IntegrableOn q₁ Y) (hMeasY : MeasurableSet Y)
    (hdiff : ∀ y ∈ Y, ∀ x ∈ s, HasFDerivAt (fun x' ↦ gStar x' y) (dgStar x y) x) :
    fderiv ℝ (fun x ↦ ∫ y in Y, gStar x y * p y) x₀ = ∫ y in Y, p y • dgStar x₀ y :=
  (hasFDerivAt_expectation_gStar hs hmeas hdmeas hdom₀ hdom₁ hq₀ hq₁ hMeasY hdiff).fderiv

/-- Joint-continuity version of Theorem 4.2 (``) on $s \times \mathcal{Y}$. -/
theorem hasFDerivAt_expectation_gStar_of_continuousOn
    {gStar : E → ℝ → ℝ} {dgStar : E → ℝ → (E →L[ℝ] ℝ)}
    {p q₀ q₁ : ℝ → ℝ} {Y : Set ℝ} {s : Set E} {x₀ : E} (hs : s ∈ 𝓝 x₀)
    (hcont : ContinuousOn (fun z : E × ℝ ↦ gStar z.1 z.2 * p z.2) (s ×ˢ Y))
    (hdcont : ContinuousOn (fun z : E × ℝ ↦ p z.2 • dgStar z.1 z.2) (s ×ˢ Y))
    (hdom₀ : ∀ x ∈ s, ∀ y ∈ Y, |gStar x y * p y| ≤ q₀ y)
    (hdom₁ : ∀ x ∈ s, ∀ y ∈ Y, ‖p y • dgStar x y‖ ≤ q₁ y)
    (hq₀ : IntegrableOn q₀ Y) (hq₁ : IntegrableOn q₁ Y) (hMeasY : MeasurableSet Y)
    (hdiff : ∀ y ∈ Y, ∀ x ∈ s, HasFDerivAt (fun x' ↦ gStar x' y) (dgStar x y) x) :
    HasFDerivAt (fun x ↦ ∫ y in Y, gStar x y * p y) (∫ y in Y, p y • dgStar x₀ y) x₀ :=
  hasFDerivAt_expectation_gStar hs
    (fun _ hx ↦ (hcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨hx, hy⟩).aestronglyMeasurable hMeasY)
    ((hdcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨mem_of_mem_nhds hs, hy⟩).aestronglyMeasurable hMeasY)
    hdom₀ hdom₁ hq₀ hq₁ hMeasY hdiff

private lemma integral_finset_sum_vec {Ω ι F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → Ω → F} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω : Ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω : Ω, f i ω ∂P := by
  classical
  suffices h : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω : Ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω : Ω, f i ω ∂P from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- **Genuine $N$-sample unbiasedness of `mcTwoStepLookaheadGrad` (Theorem 4.2,
``, ``)**: for any probability space $(\Omega, P)$ and
$N \ge 1$ draws $Y_1, \dots, Y_N$ with marginal density
$p(y)\,\mathbf{1}_{\mathcal{Y}}(y)\,\mathrm{d}y$, the expectation of `mcTwoStepLookaheadGrad`
equals $\nabla_{\mathbf{x}} \int_{\mathcal{Y}} g^*(\mathbf{x}, y) p(y)\,\mathrm{d}y$ at
$\mathbf{x}_0$. -/
theorem integral_mcTwoStepLookaheadGrad_eq_fderiv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {gStar : E → ℝ → ℝ} {dgStar : E → ℝ → (E →L[ℝ] ℝ)}
    {p q₀ q₁ : ℝ → ℝ} {Y : Set ℝ} {s : Set E} {x₀ : E} (hN : N ≠ 0) (hs : s ∈ 𝓝 x₀)
    (hmeas : ∀ x ∈ s, AEStronglyMeasurable (fun y ↦ gStar x y * p y) (volume.restrict Y))
    (hdmeas : AEStronglyMeasurable (fun y ↦ p y • dgStar x₀ y) (volume.restrict Y))
    (hdom₀ : ∀ x ∈ s, ∀ y ∈ Y, |gStar x y * p y| ≤ q₀ y)
    (hdom₁ : ∀ x ∈ s, ∀ y ∈ Y, ‖p y • dgStar x y‖ ≤ q₁ y)
    (hq₀ : IntegrableOn q₀ Y) (hq₁ : IntegrableOn q₁ Y) (hMeasY : MeasurableSet Y)
    (hdiff : ∀ y ∈ Y, ∀ x ∈ s, HasFDerivAt (fun x' ↦ gStar x' y) (dgStar x y) x)
    (hp_nonneg : ∀ y ∈ Y, 0 ≤ p y) (hp_meas : AEMeasurable p (volume.restrict Y))
    (YDraw : Fin N → Ω → ℝ) (hYDraw_meas : ∀ i : Fin N, AEMeasurable (YDraw i) P)
    (hYDraw_law : ∀ i : Fin N,
      P.map (YDraw i) = (volume.restrict Y).withDensity (fun y ↦ ENNReal.ofReal (p y))) :
    (∫ ω : Ω, mcTwoStepLookaheadGrad (fun i : Fin N ↦ dgStar x₀ (YDraw i ω)) ∂P) =
      fderiv ℝ (fun x ↦ ∫ y in Y, gStar x y * p y) x₀ := by
  set μY : Measure ℝ := volume.restrict Y
  set ν : Measure ℝ := μY.withDensity (fun y ↦ ENNReal.ofReal (p y))
  have hp_nn : AEMeasurable (fun y : ℝ ↦ Real.toNNReal (p y)) μY := hp_meas.real_toNNReal
  have hν_eq : ν = μY.withDensity (fun y ↦ ((Real.toNNReal (p y) : NNReal) : ENNReal)) := rfl
  have hint_smul_p : Integrable (fun y ↦ p y • dgStar x₀ y) μY := hq₁.mono' hdmeas <| by
    filter_upwards [ae_restrict_mem hMeasY] with y hy; exact hdom₁ x₀ (mem_of_mem_nhds hs) y hy
  have hsmul_ae : (fun y ↦ (Real.toNNReal (p y) : NNReal) • dgStar x₀ y) =ᵐ[μY]
      (fun y ↦ p y • dgStar x₀ y) := by
    filter_upwards [ae_restrict_mem hMeasY] with y hy
    change (Real.toNNReal (p y) : ℝ) • dgStar x₀ y = p y • dgStar x₀ y
    rw [Real.coe_toNNReal _ (hp_nonneg y hy)]
  have hint_ν : Integrable (dgStar x₀) ν := by
    rw [hν_eq, integrable_withDensity_iff_integrable_smul₀ hp_nn]
    exact hint_smul_p.congr hsmul_ae.symm
  have hterm_eq : ∀ i : Fin N,
      (∫ ω : Ω, dgStar x₀ (YDraw i ω) ∂P) = ∫ y in Y, p y • dgStar x₀ y := fun i ↦ by
    rw [← integral_map (hYDraw_meas i) (by rw [hYDraw_law i]; exact hint_ν.aestronglyMeasurable),
      hYDraw_law i, hν_eq, integral_withDensity_eq_integral_smul₀ hp_nn]
    exact integral_congr_ae hsmul_ae
  simp only [mcTwoStepLookaheadGrad_def]
  rw [integral_smul, integral_finset_sum_vec (f := fun i ω ↦ dgStar x₀ (YDraw i ω)) Finset.univ
    fun i _ ↦ (by rwa [hYDraw_law i] : Integrable (dgStar x₀) (P.map (YDraw i))).comp_aemeasurable
      (hYDraw_meas i)]
  simp_rw [hterm_eq]
  rw [fderiv_expectation_gStar_eq hs hmeas hdmeas hdom₀ hdom₁ hq₀ hq₁ hMeasY hdiff,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]

/-- Concrete i.i.d. product-measure unbiasedness corollary of Theorem 4.2
(``, ``) on
$(\mathbb{R}^N, \mathcal{N}(0, 1)^{\otimes N})$. -/
theorem integral_mcTwoStepLookaheadGrad_pi_gaussianReal
    {N : ℕ} {gStar : E → ℝ → ℝ} {dgStar : E → ℝ → (E →L[ℝ] ℝ)}
    {q₀ q₁ : ℝ → ℝ} {s : Set E} {x₀ : E} (hN : N ≠ 0) (hs : s ∈ 𝓝 x₀)
    (hmeas : ∀ x ∈ s, AEStronglyMeasurable (fun γ ↦ gStar x γ * gaussianPDFReal 0 1 γ) volume)
    (hdmeas : AEStronglyMeasurable (fun γ ↦ gaussianPDFReal 0 1 γ • dgStar x₀ γ) volume)
    (hdom₀ : ∀ x ∈ s, ∀ γ : ℝ, |gStar x γ * gaussianPDFReal 0 1 γ| ≤ q₀ γ)
    (hdom₁ : ∀ x ∈ s, ∀ γ : ℝ, ‖gaussianPDFReal 0 1 γ • dgStar x γ‖ ≤ q₁ γ)
    (hq₀ : Integrable q₀ volume) (hq₁ : Integrable q₁ volume)
    (hdiff : ∀ γ : ℝ, ∀ x ∈ s, HasFDerivAt (fun x' ↦ gStar x' γ) (dgStar x γ) x) :
    (∫ γVec : Fin N → ℝ,
      mcTwoStepLookaheadGrad (fun i : Fin N ↦ dgStar x₀ (γVec i))
        ∂Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)) =
      fderiv ℝ (fun x ↦ ∫ γ : ℝ, gStar x γ * gaussianPDFReal 0 1 γ) x₀ := by
  simpa only [Measure.restrict_univ] using integral_mcTwoStepLookaheadGrad_eq_fderiv (Y := univ)
    hN hs (by simpa only [Measure.restrict_univ] using hmeas)
    (by simpa only [Measure.restrict_univ] using hdmeas)
    (fun x hx γ _ ↦ hdom₀ x hx γ) (fun x hx γ _ ↦ hdom₁ x hx γ)
    (by simpa only [IntegrableOn, Measure.restrict_univ] using hq₀)
    (by simpa only [IntegrableOn, Measure.restrict_univ] using hq₁)
    MeasurableSet.univ (fun γ _ x hx ↦ hdiff γ x hx) (fun γ _ ↦ gaussianPDFReal_nonneg 0 1 γ)
    (by rw [Measure.restrict_univ]; exact (measurable_gaussianPDFReal 0 1).aemeasurable)
    (fun i (γVec : Fin N → ℝ) ↦ γVec i) (fun i ↦ (measurable_pi_apply i).aemeasurable) fun i ↦ by
      rw [(measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq,
        Measure.restrict_univ, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl

end GradientExpectationInterchange

/-! ### 2. Concrete GP `2LEY` Instantiation of Theorem 4.2 -/

section ConcreteGP2LEYGradientInterchange

open scoped Matrix.Norms.Operator

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun γ : ℝ ↦ (√(2 * π * (1 : ℝ)))⁻¹ * Real.exp (-(γ - 0) ^ 2 / (2 * (1 : ℝ))) := by
    ext γ; simp [gaussianPDFReal_def]
  rw [h]; fun_prop

private lemma abs_sSup_image_sub_le {α : Type*} {X : Set α} {f g : α → ℝ} {ε : ℝ}
    (hX : X.Nonempty) (hf : BddAbove (f '' X)) (hg : BddAbove (g '' X))
    (hfg : ∀ x ∈ X, |f x - g x| ≤ ε) : |sSup (f '' X) - sSup (g '' X)| ≤ ε := by
  have hle : ∀ {f₁ f₂ : α → ℝ}, BddAbove (f₂ '' X) → (∀ x ∈ X, f₁ x - f₂ x ≤ ε) →
      sSup (f₁ '' X) - sSup (f₂ '' X) ≤ ε := fun {f₁ f₂} h2 hdiff ↦ by
    linarith [csSup_le (a := sSup (f₂ '' X) + ε) (hX.image f₁) fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h]; linarith [le_csSup h2 ⟨x, hx, rfl⟩, hdiff x hx]]
  exact abs_le.mpr
    ⟨by linarith [hle (f₁ := g) hf fun x hx ↦ by linarith [(abs_le.mp (hfg x hx)).1]],
     hle hg fun x hx ↦ (abs_le.mp (hfg x hx)).2⟩

private lemma gpPosteriorMean₀_append_affine {E τ : Type*} {n : ℕ}
    (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ)
    (σNoise : ℝ) (pNew pT : E × τ) (μ σ γ : ℝ) :
    gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y (μ + σ * γ)) σNoise pT =
      gpPosteriorMean₀ k (appendObsPoint z pNew) (appendObsVal y μ) σNoise pT +
        (gpCrossCov k (appendObsPoint z pNew) pT ⬝ᵥ
          ((nuggetMatrix (gpGramMatrix k (appendObsPoint z pNew)) (σNoise ^ 2))⁻¹ *ᵥ
            Pi.single (Fin.last n) σ)) * γ := by
  have hvec : appendObsVal y (μ + σ * γ) = appendObsVal y μ + γ • Pi.single (Fin.last n) σ := by
    ext i; exact Fin.lastCases (by simp [Pi.single_eq_same, mul_comm]) (fun _ ↦ by simp) i
  rw [gpPosteriorMean₀_def, gpPosteriorMean₀_def, hvec, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm γ]

private lemma contDiff_productSEKernel_joint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θx θt t₁ t₂ : ℝ) :
    ContDiff ℝ 1 (fun p : E × E ↦ productSEKernel θx θt (p.1, t₁) (p.2, t₂)) := by
  have hfun : (fun p : E × E ↦ productSEKernel θx θt (p.1, t₁) (p.2, t₂)) =
      fun p : E × E ↦ squaredExpKernel (V := E) 1 θx p.1 p.2 * temporalSEKernel θt t₁ t₂ := by
    ext p; exact productSEKernel_eq_mul θx θt (p.1, t₁) (p.2, t₂)
  rw [hfun]
  exact (contDiff_squaredExpKernel (F := E) 1 θx 1).mul contDiff_const

private lemma contDiff_inv_nuggetMatrix_append_entry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (tNext : ℝ) (i j : Fin (n + 1)) :
    ContDiff ℝ 1 (fun x : E ↦
      (nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, tNext)))
        (σNoise ^ 2))⁻¹ i j) := by
  let _ : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  set k := productSEKernel (E := E) θx θt
  set M : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x ↦
    nuggetMatrix (gpGramMatrix k (appendObsPoint z (x, tNext))) (σNoise ^ 2)
  have hM_entry : ∀ a b : Fin (n + 1), ContDiff ℝ 1 (fun x : E ↦ M x a b) := fun a b ↦ by
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · have hfun : (fun x : E ↦ M x (Fin.last n) (Fin.last n)) = fun _ ↦ 1 + σNoise ^ 2 := by
        ext x; simp [M, k, nuggetMatrix_apply, gpGramMatrix_apply, anisoSquaredExpKernel_self]
      rw [hfun]; exact contDiff_const
    · have hfun : (fun x : E ↦ M x (Fin.last n) b'.castSucc) =
          fun x ↦ k (z b') (x, tNext) := by
        ext x
        simp only [M, nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_last,
          appendObsPoint_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last b').symm,
          mul_zero, add_zero]
        dsimp only [k]
        rw [productSEKernel_eq_mul, productSEKernel_eq_mul]
        exact congrArg₂ (· * ·) (squaredExpKernel_comm 1 θx x (z b').1)
          (squaredExpKernel_comm 1 θt tNext (z b').2)
      rw [hfun]
      exact (contDiff_productSEKernel_right θx θt 1 (z b')).comp
        (contDiff_id.prodMk contDiff_const)
    · have hfun : (fun x : E ↦ M x a'.castSucc (Fin.last n)) =
          fun x ↦ k (z a') (x, tNext) := by
        ext x
        simp [M, nuggetMatrix_apply, gpGramMatrix_apply,
          Matrix.one_apply_ne (Fin.castSucc_ne_last a')]
      rw [hfun]
      exact (contDiff_productSEKernel_right θx θt 1 (z a')).comp
        (contDiff_id.prodMk contDiff_const)
    · have hfun : (fun x : E ↦ M x a'.castSucc b'.castSucc) =
          fun _ ↦ k (z a') (z b') +
            σNoise ^ 2 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a'.castSucc b'.castSucc := by
        ext x; simp [M, nuggetMatrix_apply, gpGramMatrix_apply]
      rw [hfun]; exact contDiff_const
  let Eab : Fin (n + 1) → Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a b ↦
    Matrix.of fun p q ↦ if p = a ∧ q = b then (1 : ℝ) else 0
  have hM_eq : M = fun x ↦ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), M x a b • Eab a b := by
    ext x p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eab, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hbq; simp [hbq.symm]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro a _ hap
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hap.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hM_cd : ContDiff ℝ 1 M := by
    rw [hM_eq]
    exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ (hM_entry a b).smul contDiff_const
  have hk : IsCovarianceKernel k :=
    isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt
  have hMinv_cd : ContDiff ℝ 1 (fun x : E ↦ (M x)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Matrix.contDiffAt_inv_of_isUnit (𝕜 := ℝ) (m := 1)
        (isUnit_nuggetMatrix_gpGramMatrix hk (appendObsPoint z (x, tNext)) hσ)).comp x
        hM_cd.contDiffAt
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Lc : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] ℝ :=
    L.mkContinuous 1 fun A ↦ by
      rw [one_mul]
      have h1 : ‖A i j‖₊ ≤ ∑ q : Fin (n + 1), ‖A i q‖₊ :=
        Finset.single_le_sum (f := fun q ↦ ‖A i q‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      have h2 : ∑ q : Fin (n + 1), ‖A i q‖₊ ≤
          Finset.univ.sup fun r ↦ ∑ q : Fin (n + 1), ‖A r q‖₊ :=
        Finset.le_sup (f := fun r ↦ ∑ q : Fin (n + 1), ‖A r q‖₊) (Finset.mem_univ i)
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast h1.trans h2
  exact Lc.contDiff.comp hMinv_cd

private lemma contDiff_gp2LEY_affine_parts
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ) :
    ContDiff ℝ 1 (fun p : E × E ↦
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (p.1, tNext))
        (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (p.1, tNext)))
        σNoise (p.2, T)) ∧
    ContDiff ℝ 1 (fun p : E × E ↦
      gpCrossCov (productSEKernel θx θt) (appendObsPoint z (p.1, tNext)) (p.2, T) ⬝ᵥ
        ((nuggetMatrix
          (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (p.1, tNext)))
          (σNoise ^ 2))⁻¹ *ᵥ
          Pi.single (Fin.last n)
            (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (p.1, tNext)))) := by
  set k := productSEKernel (E := E) θx θt
  have hcross_cd : ∀ i : Fin (n + 1),
      ContDiff ℝ 1 (fun p : E × E ↦ gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) i) :=
    fun i ↦ Fin.lastCases (by
      have hfun : (fun p : E × E ↦
          gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) (Fin.last n)) =
          fun p : E × E ↦ k (p.1, tNext) (p.2, T) := by
        ext p; simp [gpCrossCov_apply]
      rw [hfun]; exact contDiff_productSEKernel_joint θx θt tNext T) (fun j ↦ by
      have hfun : (fun p : E × E ↦
          gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) j.castSucc) =
          fun p : E × E ↦ k (z j) (p.2, T) := by
        ext p; simp [gpCrossCov_apply]
      rw [hfun]
      exact (contDiff_productSEKernel_right θx θt 1 (z j)).comp
        (contDiff_snd.prodMk contDiff_const)) i
  have hinv_cd : ∀ i j : Fin (n + 1), ContDiff ℝ 1 (fun p : E × E ↦
      (nuggetMatrix (gpGramMatrix k (appendObsPoint z (p.1, tNext))) (σNoise ^ 2))⁻¹ i j) :=
    fun i j ↦ (contDiff_inv_nuggetMatrix_append_entry hθx hθt hσ z tNext i j).comp contDiff_fst
  have hμ_cd : ContDiff ℝ 1 (fun p : E × E ↦ gpPosteriorMean₀ k z y σNoise (p.1, tNext)) :=
    (contDiff_gpPosteriorMean₀_productSEKernel θx θt z y σNoise 1).comp
      (contDiff_fst.prodMk contDiff_const)
  have hσ_cd : ContDiff ℝ 1 (fun p : E × E ↦ gpPosteriorStd₀ k z σNoise (p.1, tNext)) :=
    (contDiff_gpPosteriorStd₀_productSEKernel hθx hθt hσ z 1).comp
      (contDiff_fst.prodMk contDiff_const)
  have hy_cd : ∀ j : Fin (n + 1), ContDiff ℝ 1 (fun p : E × E ↦
      appendObsVal y (gpPosteriorMean₀ k z y σNoise (p.1, tNext)) j) := fun j ↦
    Fin.lastCases (by simpa using hμ_cd) (fun _ ↦ by simpa using contDiff_const) j
  have hA_eq : (fun p : E × E ↦
      gpPosteriorMean₀ k (appendObsPoint z (p.1, tNext))
        (appendObsVal y (gpPosteriorMean₀ k z y σNoise (p.1, tNext))) σNoise (p.2, T)) =
      fun p : E × E ↦ ∑ i : Fin (n + 1),
        gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) i *
          ∑ j : Fin (n + 1),
            (nuggetMatrix (gpGramMatrix k (appendObsPoint z (p.1, tNext))) (σNoise ^ 2))⁻¹ i j *
              appendObsVal y (gpPosteriorMean₀ k z y σNoise (p.1, tNext)) j := by
    ext p; simp only [gpPosteriorMean₀_def, dotProduct, mulVec]
  have hB_eq : (fun p : E × E ↦
      gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix k (appendObsPoint z (p.1, tNext))) (σNoise ^ 2))⁻¹ *ᵥ
          Pi.single (Fin.last n) (gpPosteriorStd₀ k z σNoise (p.1, tNext)))) =
      fun p : E × E ↦ ∑ i : Fin (n + 1),
        gpCrossCov k (appendObsPoint z (p.1, tNext)) (p.2, T) i *
          ((nuggetMatrix (gpGramMatrix k (appendObsPoint z (p.1, tNext))) (σNoise ^ 2))⁻¹
            i (Fin.last n) * gpPosteriorStd₀ k z σNoise (p.1, tNext)) := by
    ext p
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [Pi.single_eq_same]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ (Fin.last n)) h
  refine ⟨?_, ?_⟩
  · rw [hA_eq]
    exact ContDiff.sum fun i _ ↦ (hcross_cd i).mul <|
      ContDiff.sum fun j _ ↦ (hinv_cd i j).mul (hy_cd j)
  · rw [hB_eq]
    exact ContDiff.sum fun i _ ↦ (hcross_cd i).mul ((hinv_cd i (Fin.last n)).mul hσ_cd)

/-- Abstract affine-in-$\gamma$ $C^1$ envelope domination bundle discharging all hypotheses of
Theorem 4.2 without unfolding GP posterior formulas. -/
private theorem affine_sSup_grad_interchange_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {A B : E × E → ℝ} (hA_cd : ContDiff ℝ 1 A) (hB_cd : ContDiff ℝ 1 B)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {U : Set E} {x₀ : E} (hU : U ∈ 𝓝 x₀) {xStar : E → ℝ → E}
    (hxStar_max : ∀ γ : ℝ, ∀ x ∈ U, xStar x γ ∈ X ∧
      IsMaxOn (fun xT ↦ A (x, xT) + B (x, xT) * γ) X (xStar x γ))
    (hxStar_cont : ∀ γ : ℝ, ∀ x ∈ U, ContinuousAt (fun x' ↦ xStar x' γ) x)
    (hxStar_meas : AEStronglyMeasurable (fun γ : ℝ ↦ xStar x₀ γ) volume) :
    ∃ (s : Set E) (q₀ q₁ : ℝ → ℝ) (dgStar : E → ℝ → (E →L[ℝ] ℝ)),
      s ∈ 𝓝 x₀ ∧
      (∀ x ∈ s, AEStronglyMeasurable (fun γ ↦
        sSup ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X) * gaussianPDFReal 0 1 γ) volume) ∧
      AEStronglyMeasurable (fun γ ↦ gaussianPDFReal 0 1 γ • dgStar x₀ γ) volume ∧
      (∀ x ∈ s, ∀ γ : ℝ,
        |sSup ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X) * gaussianPDFReal 0 1 γ| ≤ q₀ γ) ∧
      (∀ x ∈ s, ∀ γ : ℝ, ‖gaussianPDFReal 0 1 γ • dgStar x γ‖ ≤ q₁ γ) ∧
      Integrable q₀ volume ∧ Integrable q₁ volume ∧
      (∀ γ : ℝ, ∀ x ∈ s,
        HasFDerivAt (fun x' ↦ sSup ((fun xT ↦ A (x', xT) + B (x', xT) * γ) '' X))
          (dgStar x γ) x) ∧
      (∀ γ : ℝ, dgStar x₀ γ =
        fderiv ℝ (fun x' ↦ A (x', xStar x₀ γ) + B (x', xStar x₀ γ) * γ) x₀) := by
  let dA : E → E → (E →L[ℝ] ℝ) := fun x xT ↦
    (fderiv ℝ A (x, xT)).comp (ContinuousLinearMap.inl ℝ E E)
  let dB : E → E → (E →L[ℝ] ℝ) := fun x xT ↦
    (fderiv ℝ B (x, xT)).comp (ContinuousLinearMap.inl ℝ E E)
  let preInl : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
  have hdA_cont : Continuous (fun p : E × E ↦ dA p.1 p.2) :=
    preInl.continuous.comp (hA_cd.continuous_fderiv one_ne_zero)
  have hdB_cont : Continuous (fun p : E × E ↦ dB p.1 p.2) :=
    preInl.continuous.comp (hB_cd.continuous_fderiv one_ne_zero)
  have hΦ_deriv : ∀ x xT : E, ∀ γ : ℝ,
      HasFDerivAt (fun x' ↦ A (x', xT) + B (x', xT) * γ) (dA x xT + γ • dB x xT) x :=
    fun x xT γ ↦ by
      have hpair : HasFDerivAt (fun x' : E ↦ (x', xT)) (ContinuousLinearMap.inl ℝ E E) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const xT x)
      have h1 : HasFDerivAt (fun x' ↦ A (x', xT)) (dA x xT) x :=
        (hA_cd.differentiable one_ne_zero (x, xT)).hasFDerivAt.comp x hpair
      have h2 : HasFDerivAt (fun x' ↦ B (x', xT) * γ) (γ • dB x xT) x :=
        (((hB_cd.differentiable one_ne_zero (x, xT)).hasFDerivAt.comp x hpair).mul_const
          γ).congr_fderiv (by ext v; simp [dB, smul_eq_mul])
      exact h1.add h2
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let s : Set E := Metric.ball x₀ r
  let K : Set (E × E) := Metric.closedBall x₀ r ×ˢ X
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr_pos
  have hs_sub_K : s ⊆ Metric.closedBall x₀ r := Metric.ball_subset_closedBall
  have hcb_sub_U : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hs_sub_U : s ⊆ U := hs_sub_K.trans hcb_sub_U
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ r).prod hX_comp
  obtain ⟨CA, hCA⟩ := hK_comp.exists_bound_of_continuousOn hA_cd.continuous.continuousOn
  obtain ⟨CB, hCB⟩ := hK_comp.exists_bound_of_continuousOn hB_cd.continuous.continuousOn
  obtain ⟨DA, hDA⟩ := hK_comp.exists_bound_of_continuousOn hdA_cont.continuousOn
  obtain ⟨DB, hDB⟩ := hK_comp.exists_bound_of_continuousOn hdB_cont.continuousOn
  have hCB_nn : 0 ≤ CB := by
    obtain ⟨xT₀, hxT₀⟩ := hX_ne
    exact (norm_nonneg _).trans (hCB (x₀, xT₀) ⟨Metric.mem_closedBall_self hr_pos.le, hxT₀⟩)
  let dgStar : E → ℝ → (E →L[ℝ] ℝ) := fun x γ ↦ dA x (xStar x γ) + γ • dB x (xStar x γ)
  have hpt_bound : ∀ x ∈ s, ∀ xT ∈ X, ∀ γ : ℝ, |A (x, xT) + B (x, xT) * γ| ≤ CA + CB * |γ| :=
    fun x hx xT hxT γ ↦ by
      have hp : (x, xT) ∈ K := ⟨hs_sub_K hx, hxT⟩
      have h1 : |A (x, xT)| ≤ CA := by simpa only [Real.norm_eq_abs] using hCA (x, xT) hp
      have h2 : |B (x, xT)| ≤ CB := by simpa only [Real.norm_eq_abs] using hCB (x, xT) hp
      exact (abs_add_le _ _).trans <| by
        rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg γ)]
  have hBdd : ∀ x ∈ s, ∀ γ : ℝ, BddAbove ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X) :=
    fun x hx γ ↦
      ⟨CA + CB * |γ|, fun _ ⟨xT, hxT, h⟩ ↦ h ▸ (le_abs_self _).trans (hpt_bound x hx xT hxT γ)⟩
  refine ⟨s,
    fun γ ↦ (CA + CB * |γ|) * gaussianPDFReal 0 1 γ,
    fun γ ↦ (DA + DB * |γ|) * gaussianPDFReal 0 1 γ,
    dgStar, hs_nhds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hlip : LipschitzWith ⟨CB, hCB_nn⟩ (fun γ : ℝ ↦
        sSup ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X)) :=
      LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
        simp only [Real.dist_eq]
        refine abs_sSup_image_sub_le hX_ne (hBdd x hx γ₁) (hBdd x hx γ₂) fun xT hxT ↦ ?_
        have h2 : |B (x, xT)| ≤ CB := by
          simpa only [Real.norm_eq_abs] using hCB (x, xT) ⟨hs_sub_K hx, hxT⟩
        rw [show A (x, xT) + B (x, xT) * γ₁ - (A (x, xT) + B (x, xT) * γ₂) =
          B (x, xT) * (γ₁ - γ₂) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    exact (hlip.continuous.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
  · have hpair : Continuous (fun xT : E ↦ (x₀, xT)) := continuous_const.prodMk continuous_id
    have hdA_meas : AEStronglyMeasurable (fun γ ↦ dA x₀ (xStar x₀ γ)) volume :=
      (hdA_cont.comp hpair).comp_aestronglyMeasurable hxStar_meas
    have hdB_meas : AEStronglyMeasurable (fun γ ↦ dB x₀ (xStar x₀ γ)) volume :=
      (hdB_cont.comp hpair).comp_aestronglyMeasurable hxStar_meas
    exact continuous_gaussianPDFReal_zero_one.aestronglyMeasurable.smul
      (hdA_meas.add (continuous_id.aestronglyMeasurable.smul hdB_meas))
  · intro x hx γ
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ)]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 γ)
    have ⟨xT₀, hxT₀⟩ := hX_ne
    exact abs_le.mpr
      ⟨by linarith [le_csSup (hBdd x hx γ) ⟨xT₀, hxT₀, rfl⟩,
            (abs_le.mp (hpt_bound x hx xT₀ hxT₀ γ)).1],
       csSup_le (hX_ne.image _) fun _ ⟨xT, hxT, h⟩ ↦
         h ▸ (le_abs_self _).trans (hpt_bound x hx xT hxT γ)⟩
  · intro x hx γ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 γ), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 γ)
    have hp : (x, xStar x γ) ∈ K := ⟨hs_sub_K hx, (hxStar_max γ x (hs_sub_U hx)).1⟩
    calc ‖dA x (xStar x γ) + γ • dB x (xStar x γ)‖
        ≤ ‖dA x (xStar x γ)‖ + ‖γ • dB x (xStar x γ)‖ := norm_add_le _ _
      _ = ‖dA x (xStar x γ)‖ + |γ| * ‖dB x (xStar x γ)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ DA + DB * |γ| := by
          have h1 := hDA (x, xStar x γ) hp
          have h2 := hDB (x, xStar x γ) hp
          nlinarith [abs_nonneg γ]
  · refine (((integrable_gaussianPDFReal 0 1).const_mul CA).add
      (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul CB)).congr (ae_of_all _ fun γ ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  · refine (((integrable_gaussianPDFReal 0 1).const_mul DA).add
      (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul DB)).congr (ae_of_all _ fun γ ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  · intro γ x hx
    have hdx_cont : Continuous (fun p : E × E ↦ dA p.1 p.2 + γ • dB p.1 p.2) :=
      hdA_cont.add (hdB_cont.const_smul γ)
    exact Optimization.hasFDerivAt_sSup_of_isMaxOn
      (φ := fun x' xT ↦ A (x', xT) + B (x', xT) * γ)
      (dx := fun x' xT ↦ dA x' xT + γ • dB x' xT) (u := fun x' ↦ xStar x' γ)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' hx' ↦
        hxStar_max γ x' (hs_sub_U hx'))
      (hxStar_cont γ x (hs_sub_U hx))
      (Filter.Eventually.of_forall fun p ↦ hΦ_deriv p.1 p.2 γ)
      hdx_cont.continuousAt
  · intro γ; exact (hΦ_deriv x₀ (xStar x₀ γ) γ).fderiv.symm

/-- Internal bundle of Theorem 4.2 hypotheses for `acq2LEY (productSEKernel θx θt)`, yielding
both the Fréchet-derivative interchange and unbiased Monte Carlo gradient estimation. -/
private theorem acq2LEY_productSEKernel_grad_interchange_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    {U : Set E} {x₀ : E} (hU : U ∈ 𝓝 x₀) {xStar : E → ℝ → E}
    (hxStar_max : ∀ γ : ℝ, ∀ x ∈ U, xStar x γ ∈ X ∧
      IsMaxOn (fun xT ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
          σNoise (xT, T)) X (xStar x γ))
    (hxStar_cont : ∀ γ : ℝ, ∀ x ∈ U, ContinuousAt (fun x' ↦ xStar x' γ) x)
    (hxStar_meas : AEStronglyMeasurable (fun γ : ℝ ↦ xStar x₀ γ) volume) :
    ∃ (s : Set E) (q₀ q₁ : ℝ → ℝ) (dgStar : E → ℝ → (E →L[ℝ] ℝ)),
      s ∈ 𝓝 x₀ ∧
      (∀ x ∈ s, AEStronglyMeasurable (fun γ ↦
        maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
          (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
            gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) *
          gaussianPDFReal 0 1 γ) volume) ∧
      AEStronglyMeasurable (fun γ ↦ gaussianPDFReal 0 1 γ • dgStar x₀ γ) volume ∧
      (∀ x ∈ s, ∀ γ : ℝ,
        |maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
          (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
            gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) *
          gaussianPDFReal 0 1 γ| ≤ q₀ γ) ∧
      (∀ x ∈ s, ∀ γ : ℝ, ‖gaussianPDFReal 0 1 γ • dgStar x γ‖ ≤ q₁ γ) ∧
      Integrable q₀ volume ∧ Integrable q₁ volume ∧
      (∀ γ : ℝ, ∀ x ∈ s,
        HasFDerivAt (fun x' ↦
          maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x' tNext
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ))
          (dgStar x γ) x) ∧
      (∀ γ : ℝ, dgStar x₀ γ =
        fderiv ℝ (fun x' ↦
          gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x', tNext))
            (appendObsVal y
              (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
                gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ))
            σNoise (xStar x₀ γ, T)) x₀) := by
  let A : E × E → ℝ := fun p ↦
    gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (p.1, tNext))
      (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (p.1, tNext)))
      σNoise (p.2, T)
  let B : E × E → ℝ := fun p ↦
    gpCrossCov (productSEKernel θx θt) (appendObsPoint z (p.1, tNext)) (p.2, T) ⬝ᵥ
      ((nuggetMatrix
        (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (p.1, tNext)))
        (σNoise ^ 2))⁻¹ *ᵥ
        Pi.single (Fin.last n) (gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (p.1, tNext)))
  obtain ⟨hA_cd, hB_cd⟩ := contDiff_gp2LEY_affine_parts hθx hθt hσ T z y tNext
  have hΦ_eq : ∀ x xT : E, ∀ γ : ℝ,
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
        (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
          gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ)) σNoise (xT, T) =
        A (x, xT) + B (x, xT) * γ := fun x xT γ ↦
    gpPosteriorMean₀_append_affine (productSEKernel θx θt) z y σNoise (x, tNext) (xT, T) _ _ γ
  have hmax_eq : ∀ x : E, ∀ γ : ℝ,
      maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
        (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
          gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) =
        sSup ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X) := fun x γ ↦ by
    simp only [maxHorizonValue_def, gpValueFunction_def, reparamValueFunction_id]
    congr 1; exact image_congr fun xT _ ↦ hΦ_eq x xT γ
  obtain ⟨s, q₀, q₁, dgStar, hs, hmeas, hdmeas, hdom₀, hdom₁, hq₀, hq₁, hdiff, hdg_eq⟩ :=
    affine_sSup_grad_interchange_aux (A := A) (B := B) hA_cd hB_cd hX_ne hX_comp hU
      (fun γ x hx ↦ by
        have h := hxStar_max γ x hx
        have heq : (fun xT ↦ A (x, xT) + B (x, xT) * γ) = fun xT ↦
            gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
              (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
                gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
              σNoise (xT, T) :=
          funext fun xT ↦ (hΦ_eq x xT γ).symm
        exact ⟨h.1, by rw [heq]; exact h.2⟩)
      hxStar_cont hxStar_meas
  refine ⟨s, q₀, q₁, dgStar, hs,
    fun x hx ↦ by
      have heq : (fun γ ↦
          maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) *
            gaussianPDFReal 0 1 γ) =
          fun γ ↦ sSup ((fun xT ↦ A (x, xT) + B (x, xT) * γ) '' X) * gaussianPDFReal 0 1 γ :=
        funext fun γ ↦ by rw [hmax_eq x γ]
      rw [heq]; exact hmeas x hx,
    hdmeas,
    fun x hx γ ↦ by rw [hmax_eq x γ]; exact hdom₀ x hx γ,
    hdom₁, hq₀, hq₁,
    fun γ x hx ↦ by
      have heq : (fun x' ↦
          maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x' tNext
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ)) =
          fun x' ↦ sSup ((fun xT ↦ A (x', xT) + B (x', xT) * γ) '' X) :=
        funext fun x' ↦ hmax_eq x' γ
      rw [heq]; exact hdiff γ x hx,
    fun γ ↦ by
      have heq : (fun x' ↦
          gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x', tNext))
            (appendObsVal y (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ))
            σNoise (xStar x₀ γ, T)) =
          fun x' ↦ A (x', xStar x₀ γ) + B (x', xStar x₀ γ) * γ :=
        funext fun x' ↦ hΦ_eq x' (xStar x₀ γ) γ
      rw [heq]; exact hdg_eq γ⟩

/-- **Concrete GP `2LEY` instantiation of Theorem 4.2 (``,
``)**: for the product composite squared-exponential kernel
`productSEKernel θx θt` on any nonempty compact domain $\mathcal{X} \subset E$ in a proper real
inner product space (in particular $\mathcal{X} = [0, 1]^d \subset \mathbb{R}^d$), given a local
continuous maximizer selector $\mathbf{x}^*(\mathbf{x}, \gamma)$ of the updated posterior mean
with measurable $\gamma \mapsto \mathbf{x}^*(\mathbf{x}_0, \gamma)$, all measurability,
differentiability, and integrable domination hypotheses of Theorem 4.2 hold automatically, and
$$\nabla_{\mathbf{x}} \alpha_{\mathrm{2LEY}}(\mathbf{x}_0, t_{n+1}) =
\mathbb{E}_{\gamma \sim \mathcal{N}(0, 1)}\bigl[
\nabla_{\mathbf{x}} \mu_{n,1}^*(\mathbf{x}_0, T; \gamma)\bigr].$$ -/
theorem hasFDerivAt_acq2LEY_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    {U : Set E} {x₀ : E} (hU : U ∈ 𝓝 x₀) {xStar : E → ℝ → E}
    (hxStar_max : ∀ γ : ℝ, ∀ x ∈ U, xStar x γ ∈ X ∧
      IsMaxOn (fun xT ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
          σNoise (xT, T)) X (xStar x γ))
    (hxStar_cont : ∀ γ : ℝ, ∀ x ∈ U, ContinuousAt (fun x' ↦ xStar x' γ) x)
    (hxStar_meas : AEStronglyMeasurable (fun γ : ℝ ↦ xStar x₀ γ) volume) :
    HasFDerivAt
      (fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext)
      (∫ γ : ℝ, gaussianPDFReal 0 1 γ •
        fderiv ℝ (fun x' ↦
          maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x' tNext
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ)) x₀)
      x₀ := by
  obtain ⟨s, q₀, q₁, dgStar, hs, hmeas, hdmeas, hdom₀, hdom₁, hq₀, hq₁, hdiff, _⟩ :=
    acq2LEY_productSEKernel_grad_interchange_aux hθx hθt hσ hX_ne hX_comp T z y tNext hU
      hxStar_max hxStar_cont hxStar_meas
  have hmain := hasFDerivAt_expectation_gStar (Y := univ) hs
    (by simpa only [Measure.restrict_univ] using hmeas)
    (by simpa only [Measure.restrict_univ] using hdmeas)
    (fun x hx γ _ ↦ hdom₀ x hx γ) (fun x hx γ _ ↦ hdom₁ x hx γ)
    (by simpa only [IntegrableOn, Measure.restrict_univ] using hq₀)
    (by simpa only [IntegrableOn, Measure.restrict_univ] using hq₁)
    MeasurableSet.univ (fun γ _ x hx ↦ hdiff γ x hx)
  simp only [Measure.restrict_univ] at hmain
  have hfun : (fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext) =
      fun x ↦ ∫ γ : ℝ,
        maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
          (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
            gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) *
          gaussianPDFReal 0 1 γ := by
    ext x; simp only [acq2LEY_def, twoStepLookaheadAcq_def]
  rw [hfun]
  refine hmain.congr_fderiv (integral_congr_ae (ae_of_all _ fun γ ↦ ?_))
  dsimp only
  rw [(hdiff γ x₀ (mem_of_mem_nhds hs)).fderiv]

/-- **Danskin-envelope form of `hasFDerivAt_acq2LEY_productSEKernel`**: the derivative inside the
expectation equals the partial Fréchet derivative of the updated GP posterior mean evaluated at
the fixed inner maximizer $\mathbf{x}^*(\mathbf{x}_0, \gamma)$ (``,
``). -/
theorem hasFDerivAt_acq2LEY_productSEKernel_eval_maximizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    {U : Set E} {x₀ : E} (hU : U ∈ 𝓝 x₀) {xStar : E → ℝ → E}
    (hxStar_max : ∀ γ : ℝ, ∀ x ∈ U, xStar x γ ∈ X ∧
      IsMaxOn (fun xT ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
          σNoise (xT, T)) X (xStar x γ))
    (hxStar_cont : ∀ γ : ℝ, ∀ x ∈ U, ContinuousAt (fun x' ↦ xStar x' γ) x)
    (hxStar_meas : AEStronglyMeasurable (fun γ : ℝ ↦ xStar x₀ γ) volume) :
    HasFDerivAt
      (fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext)
      (∫ γ : ℝ, gaussianPDFReal 0 1 γ •
        fderiv ℝ (fun x' ↦
          gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x', tNext))
            (appendObsVal y
              (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
                gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γ))
            σNoise (xStar x₀ γ, T)) x₀)
      x₀ := by
  obtain ⟨s, q₀, q₁, dgStar, hs, hmeas, hdmeas, hdom₀, hdom₁, hq₀, hq₁, hdiff, hdg_eq⟩ :=
    acq2LEY_productSEKernel_grad_interchange_aux hθx hθt hσ hX_ne hX_comp T z y tNext hU
      hxStar_max hxStar_cont hxStar_meas
  have hmain := hasFDerivAt_acq2LEY_productSEKernel hθx hθt hσ hX_ne hX_comp T z y tNext hU
    hxStar_max hxStar_cont hxStar_meas
  refine hmain.congr_fderiv (integral_congr_ae (ae_of_all _ fun γ ↦ ?_))
  dsimp only
  rw [(hdiff γ x₀ (mem_of_mem_nhds hs)).fderiv, hdg_eq γ]

/-- **Concrete GP `2LEY` Monte Carlo gradient unbiasedness (``,
``)**: under i.i.d. draws $(\gamma_1, \dots, \gamma_N) \sim
\mathcal{N}(0, 1)^{\otimes N}$ ($N \ge 1$), the expectation of `mcTwoStepLookaheadGrad` applied
to the sample gradients $\nabla_{\mathbf{x}} \mu_{n,1}^*(\mathbf{x}_0, T; \gamma_i)$ equals
$\nabla_{\mathbf{x}} \alpha_{\mathrm{2LEY}}(\mathbf{x}_0, t_{n+1})$ without any external
integrability or domination hypotheses. -/
theorem integral_mcTwoStepLookaheadGrad_acq2LEY_pi_gaussianReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {n N : ℕ}
    {θx θt σNoise : ℝ} (hN : N ≠ 0) (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    {U : Set E} {x₀ : E} (hU : U ∈ 𝓝 x₀) {xStar : E → ℝ → E}
    (hxStar_max : ∀ γ : ℝ, ∀ x ∈ U, xStar x γ ∈ X ∧
      IsMaxOn (fun xT ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ))
          σNoise (xT, T)) X (xStar x γ))
    (hxStar_cont : ∀ γ : ℝ, ∀ x ∈ U, ContinuousAt (fun x' ↦ xStar x' γ) x)
    (hxStar_meas : AEStronglyMeasurable (fun γ : ℝ ↦ xStar x₀ γ) volume) :
    (∫ γVec : Fin N → ℝ,
      mcTwoStepLookaheadGrad (fun i : Fin N ↦
        fderiv ℝ (fun x' ↦
          maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x' tNext
            (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x', tNext) +
              gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x', tNext) * γVec i)) x₀)
        ∂Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)) =
      fderiv ℝ (fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext) x₀ := by
  obtain ⟨s, q₀, q₁, dgStar, hs, hmeas, hdmeas, hdom₀, hdom₁, hq₀, hq₁, hdiff, _⟩ :=
    acq2LEY_productSEKernel_grad_interchange_aux hθx hθt hσ hX_ne hX_comp T z y tNext hU
      hxStar_max hxStar_cont hxStar_meas
  have hmc := integral_mcTwoStepLookaheadGrad_pi_gaussianReal hN hs hmeas hdmeas hdom₀ hdom₁
    hq₀ hq₁ hdiff
  have hfun : (fun x ↦ ∫ γ : ℝ,
      maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal) z y x tNext
        (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (x, tNext) +
          gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (x, tNext) * γ) *
        gaussianPDFReal 0 1 γ) =
      fun x ↦ acq2LEY (productSEKernel θx θt) X T σNoise z y x tNext := by
    ext x; simp only [acq2LEY_def, twoStepLookaheadAcq_def]
  rw [hfun] at hmc
  refine (integral_congr_ae (ae_of_all _ fun γVec ↦ ?_)).trans hmc
  congr 1; funext i
  exact (hdiff (γVec i) x₀ (mem_of_mem_nhds hs)).fderiv

end ConcreteGP2LEYGradientInterchange

end Papers.arxiv_2105_09824
