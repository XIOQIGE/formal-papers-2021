module

public import Papers.arxiv_2112_13932.SafetyAndReformulation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Residual Discrepancy Concentration, Three-Piece Wasserstein Reduction, and Radius Scaling

Formalizes the concentration reduction of Proposition 1, the three-piece
triangle-inequality and union-bound reduction and exact radius inversions of Theorem 1,
unconditional exponential concentration of the conditional
bootstrap empirical measure $\Phi_k^*(\hat{F}_n)$ around $\Phi(\hat{F}_n)$, and the Remark
asymptotic scaling ($\epsilon_1 \to 0, \epsilon_2 = O(n^{-1/2}), \epsilon_3 = O(n^{-1})$) of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

## Main results

- `convexOn_inv_sqrt_norm_residualDiscrepancySqrt` and
  `lipschitzWith_inv_sqrt_norm_residualDiscrepancySqrt` (Proposition 1 proof, line 751):
  $f(\varepsilon_n) = \frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2$ is convex and Lipschitz
  continuous with Lipschitz constant $\bar{L} = \frac{1}{\sqrt{n}} \|M^{1/2}\|$.
- `prop_conc1_event_subset` and `prop_conc1_measureReal_le` (Proposition 1 proof, lines 750–756):
  combining Lemma 3 (`wassersteinDist_two_empiricalResidualDist_le`) and Lemma 4
  (`integral_wassersteinDist_two_empiricalResidualDist_le`),
  $$P\left(d_2(F_n, \hat{F}_n) \ge \sigma \sqrt{\frac{p+1}{n}} + t\right) \le
    P\left(\left|\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2 -
      \mathbf{E}\left[\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2\right]\right| \ge t\right).$$
- `wassersteinEDist_triangle3`, `wassersteinDist_triangle3`, and
  `thm_mainconcbound_three_piece_le` (Theorem 1 proof, equations (15), (18), (23), lines 781–787):
  $$P\left(d_1(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon_1 + \epsilon_2 + \epsilon_3\right)
    \le P\left(d_1(\Phi(\hat{F}_n), \Phi_k^*(\hat{F}_n)) \ge \epsilon_1\right)
      + P\left(d_2(F_n, \hat{F}_n) \ge \frac{\epsilon_2}{\sqrt{n} L}\right)
      + P\left(d_2(F, F_n) \ge \frac{\epsilon_3}{\sqrt{n} L}\right).$$
- `fournierGuillinTail1_bootstrapRadius1_eq`, `sambaleTail2_bootstrapRadius2_eq`, and
  `fournierGuillinTail3_bootstrapRadius3_eq` (Theorem 1 proof, line 787):
  exact inversion of each of the three exponential concentration bounds at confidence budget
  $\delta / 3$.
- `bootstrap_empirical_exp_tail`: unconditional exponential concentration of the conditional
  bootstrap empirical measure $\Phi_k^*(\hat{F}_n)$ around $\Phi(\hat{F}_n)$ for every threshold
  $\epsilon_1 > 0$, proved from Lemma 1 (`lem_betabound_conditional`) and
  `MeasureTheory.wassersteinEDist_empirical_exp_tail`.
- `bootstrapRadius2_scaling_eq` and `bootstrapRadius3_scaling_eq` (Remark after Theorem 1,
  lines 523–526): under the canonical regression scaling $L(n) = c_L / \sqrt{n}$ and
  $\bar{L}(n) = c_{\bar{L}} / \sqrt{n}$, $\epsilon_2(n)$ scales as $O(n^{-1/2})$ and
  $\epsilon_3(n)$ scales as $O(n^{-1})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### Proposition 1: Convexity, Lipschitz Constant, and Deviation Reduction -/

/-- In the proof of Proposition 1 (`\label{prop:conc1}`, line 751): the function
$f(\varepsilon) = \frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon\|_2$ is convex on $\mathbb{R}^n$. -/
theorem convexOn_inv_sqrt_norm_residualDiscrepancySqrt {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ConvexOn ℝ Set.univ (fun ε : EuclideanSpace ℝ (Fin n) ↦
      (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  dsimp only
  have h1 : ‖(residualDiscrepancySqrt X).toEuclideanLin (a • u + b • v)‖ ≤
      a * ‖(residualDiscrepancySqrt X).toEuclideanLin u‖ +
        b * ‖(residualDiscrepancySqrt X).toEuclideanLin v‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  calc (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (a • u + b • v)‖
      ≤ (Real.sqrt n)⁻¹ *
          (a * ‖(residualDiscrepancySqrt X).toEuclideanLin u‖ +
            b * ‖(residualDiscrepancySqrt X).toEuclideanLin v‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg n))
    _ = a • ((Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin u‖) +
          b • ((Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin v‖) := by
        simp only [smul_eq_mul]
        ring

/-- In the proof of Proposition 1 (`\label{prop:conc1}`, line 751): the function
$f(\varepsilon) = \frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon\|_2$ is Lipschitz continuous with
Lipschitz constant
$\bar{L} = \frac{1}{\sqrt{n}} \|M^{1/2}\| = \text{residualSqrtSpectralNorm } X$. -/
theorem lipschitzWith_inv_sqrt_norm_residualDiscrepancySqrt {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) :
    LipschitzWith (Real.toNNReal (residualSqrtSpectralNorm X))
      (fun ε : EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖) := by
  have hL_nn : 0 ≤ residualSqrtSpectralNorm X := residualSqrtSpectralNorm_nonneg X
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL_nn, residualSqrtSpectralNorm_def,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg n))
  have h1 : |‖(residualDiscrepancySqrt X).toEuclideanLin u‖ -
      ‖(residualDiscrepancySqrt X).toEuclideanLin v‖| ≤
      ‖(residualDiscrepancySqrt X).toEuclideanLin (u - v)‖ := by
    rw [map_sub]
    exact abs_norm_sub_norm_le _ _
  exact h1.trans ((residualDiscrepancySqrt X).l2_opNorm_mulVec (u - v))

/-- Pointwise event inclusion in the proof of Proposition 1 (`\label{prop:conc1}`,
lines 750–756): since $d_2(F_n, \hat{F}_n) \le \frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2$
(Lemma 3) and
$\mathbf{E}[\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2] \le \sigma \sqrt{\frac{p+1}{n}}$
(Lemma 4), any realization $\omega$ with
$d_2(F_n(\omega), \hat{F}_n(\omega)) \ge \sigma \sqrt{\frac{p+1}{n}} + t$ satisfies
$$\left|\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n(\omega)\|_2 -
  \mathbf{E}\left[\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2\right]\right| \ge t.$$ -/
theorem prop_conc1_event_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K)
    {t : ℝ} :
    let εVec : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (fun i ↦ ε i ω)
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ linearRegressionData X β (εVec ω)
    let f : Ω → ℝ := fun ω ↦
      (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (εVec ω)‖
    {ω : Ω | σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) + t ≤
      wassersteinDist 2 (empiricalResidualDist (εVec ω))
        (centeredEmpiricalResidualDist X (y ω))} ⊆
      {ω : Ω | t ≤ |f ω - ∫ ω', f ω' ∂P|} := by
  dsimp only
  intro ω hω
  simp only [Set.mem_ofPred] at hω ⊢
  have hlem3 : wassersteinDist 2 (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ε i ω)))
      (centeredEmpiricalResidualDist X
        (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ε i ω)))) ≤
      (Real.sqrt n)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))‖ :=
    wassersteinDist_two_empiricalResidualDist_le hn hX β _
  have hlem4 : (∫ ω', (Real.sqrt n)⁻¹ *
      ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω'))‖ ∂P) ≤
      σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) :=
    (integral_wassersteinDist_two_empiricalResidualDist_le hn hX β hA).2
  have hdiff : t ≤ (Real.sqrt n)⁻¹ *
      ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))‖ -
      ∫ ω', (Real.sqrt n)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω'))‖ ∂P := by
    linarith
  exact hdiff.trans (le_abs_self _)

/-- Probabilistic reduction in the proof of Proposition 1 (`\label{prop:conc1}`, lines 750–756):
under Assumption 1 and invertible Gram matrix $X_n^T X_n$,
$$P\left(d_2(F_n, \hat{F}_n) \ge \sigma \sqrt{\frac{p+1}{n}} + t\right) \le
  P\left(\left|\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2 -
    \mathbf{E}\left[\frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2\right]\right| \ge t\right).$$ -/
theorem prop_conc1_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (t : ℝ) :
    let εVec : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (fun i ↦ ε i ω)
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ linearRegressionData X β (εVec ω)
    let f : Ω → ℝ := fun ω ↦
      (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (εVec ω)‖
    P.real {ω : Ω | σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) + t ≤
      wassersteinDist 2 (empiricalResidualDist (εVec ω))
        (centeredEmpiricalResidualDist X (y ω))} ≤
      P.real {ω : Ω | t ≤ |f ω - ∫ ω', f ω' ∂P|} :=
  measureReal_mono (prop_conc1_event_subset hn hX β hA)

/-! ### Theorem 1: Three-Way Triangle Inequality and Union-Bound Reduction -/

/-- Three-way triangle inequality for the extended $q$-Wasserstein distance (`q ≥ 1`) on a Polish
metric space (used with equations (15) and (23) in the proof of Theorem 1, lines 643–645,
702–704, and 781–787):
$$W_q(\mu_0, \mu_3) \le W_q(\mu_0, \mu_1) + W_q(\mu_1, \mu_2) + W_q(\mu_2, \mu_3).$$ -/
theorem wassersteinEDist_triangle3 {Ξ : Type*} [MetricSpace Ξ] [PolishSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (μ₀ μ₁ μ₂ μ₃ : Measure Ξ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    TauCeti.wassersteinEDist q μ₀ μ₃ ≤
      TauCeti.wassersteinEDist q μ₀ μ₁ +
        TauCeti.wassersteinEDist q μ₁ μ₂ +
        TauCeti.wassersteinEDist q μ₂ μ₃ := by
  calc TauCeti.wassersteinEDist q μ₀ μ₃
      ≤ TauCeti.wassersteinEDist q μ₀ μ₂ + TauCeti.wassersteinEDist q μ₂ μ₃ :=
        TauCeti.wassersteinEDist_triangle measurable_edist hq μ₀ μ₂ μ₃
    _ ≤ (TauCeti.wassersteinEDist q μ₀ μ₁ + TauCeti.wassersteinEDist q μ₁ μ₂) +
          TauCeti.wassersteinEDist q μ₂ μ₃ :=
        add_le_add (TauCeti.wassersteinEDist_triangle measurable_edist hq μ₀ μ₁ μ₂) le_rfl

/-- Real-valued three-way triangle inequality for `wassersteinDist q` (`q ≥ 1`) when the three
intermediate distances are finite (used with equations (15) and (23) in the proof of Theorem 1,
lines 643–645, 702–704, and 781–787):
$$d_q(\mu_0, \mu_3) \le d_q(\mu_0, \mu_1) + d_q(\mu_1, \mu_2) + d_q(\mu_2, \mu_3).$$ -/
theorem wassersteinDist_triangle3 {Ξ : Type*} [MetricSpace Ξ] [PolishSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (μ₀ μ₁ μ₂ μ₃ : Measure Ξ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h01 : TauCeti.wassersteinEDist q μ₀ μ₁ ≠ ⊤)
    (h12 : TauCeti.wassersteinEDist q μ₁ μ₂ ≠ ⊤)
    (h23 : TauCeti.wassersteinEDist q μ₂ μ₃ ≠ ⊤) :
    wassersteinDist q μ₀ μ₃ ≤
      wassersteinDist q μ₀ μ₁ + wassersteinDist q μ₁ μ₂ + wassersteinDist q μ₂ μ₃ := by
  have hsum_fin :
      TauCeti.wassersteinEDist q μ₀ μ₁ +
        TauCeti.wassersteinEDist q μ₁ μ₂ +
        TauCeti.wassersteinEDist q μ₂ μ₃ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h01, h12⟩, h23⟩
  rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def, wassersteinDist_def,
    ← ENNReal.toReal_add h01 h12, ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h01, h12⟩) h23]
  exact ENNReal.toReal_mono hsum_fin (wassersteinEDist_triangle3 hq μ₀ μ₁ μ₂ μ₃)

/-- Three-piece union-bound and Lipschitz reduction in the proof of Theorem 1
(`\label{thm:mainconcbound}`, equations (15), (18), (23), lines 781–787) when both
$\Phi_{\beta_0}(F)$ and $\Phi_{\beta_0}(\hat{F}_n)$ share the same center $\beta_0(\omega)$:
for any $\epsilon_1, \epsilon_2, \epsilon_3 \in \mathbb{R}$, if $\sqrt{n} L > 0$ where
$L = \text{olsSpectralNorm } X$, then
$$P\left(d_1(\Phi_{\beta_0}(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon_1 + \epsilon_2 + \epsilon_3\right)
  \le P\left(d_1(\Phi_{\beta_0}(\hat{F}_n), \Phi_k^*(\hat{F}_n)) \ge \epsilon_1\right)
    + P\left(d_2(F_n, \hat{F}_n) \ge \frac{\epsilon_2}{\sqrt{n} L}\right)
    + P\left(d_2(F, F_n) \ge \frac{\epsilon_3}{\sqrt{n} L}\right).$$
Note: in the paper, $\Phi(F)$ is centered at $\beta$ while bootstrap draws $\hat{\beta}_n^{*i} =
\hat{\beta}_n + (X_n^T X_n)^{-1} X_n^T \varepsilon_n^{*i}$ are centered at $\hat{\beta}_n$;
see `wassersteinDist_paramDist_shift_eq` below for the exact shift distance
$\|\hat{\beta}_n - \beta\|_2$. -/
theorem thm_mainconcbound_three_piece_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : Ω → EuclideanSpace ℝ (Fin p))
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (Fn Fhat : Ω → Measure ℝ)
    [∀ ω, IsProbabilityMeasure (Fn ω)] [∀ ω, IsProbabilityMeasure (Fhat ω)]
    (βStar : Ω → Fin k → EuclideanSpace ℝ (Fin p))
    (hL : 0 < Real.sqrt n * olsSpectralNorm X)
    (hfin1 : ∀ ω, TauCeti.wassersteinEDist 1
      (paramDist X (β₀ ω) (Fhat ω)) (empiricalBootstrapParamDist (βStar ω)) ≠ ⊤)
    (hfin2 : ∀ ω, TauCeti.wassersteinEDist 2 (Fn ω) (Fhat ω) ≠ ⊤)
    (hfin3 : ∀ ω, TauCeti.wassersteinEDist 2 F (Fn ω) ≠ ⊤)
    (ε₁ ε₂ ε₃ : ℝ) :
    P.real {ω | ε₁ + ε₂ + ε₃ ≤
      wassersteinDist 1 (paramDist X (β₀ ω) F)
        (empiricalBootstrapParamDist (βStar ω))} ≤
      P.real {ω | ε₁ ≤
        wassersteinDist 1 (paramDist X (β₀ ω) (Fhat ω))
          (empiricalBootstrapParamDist (βStar ω))} +
      P.real {ω | ε₂ / (Real.sqrt n * olsSpectralNorm X) ≤
        wassersteinDist 2 (Fn ω) (Fhat ω)} +
      P.real {ω | ε₃ / (Real.sqrt n * olsSpectralNorm X) ≤
        wassersteinDist 2 F (Fn ω)} := by
  have hparam_prob : ∀ (β : EuclideanSpace ℝ (Fin p)) (G : Measure ℝ) [IsProbabilityMeasure G],
      IsProbabilityMeasure (paramDist X β G) := fun β G _ ↦ by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hpt : ∀ ω : Ω,
      wassersteinDist 1 (paramDist X (β₀ ω) F)
        (empiricalBootstrapParamDist (βStar ω)) ≤
      wassersteinDist 1 (paramDist X (β₀ ω) (Fhat ω))
        (empiricalBootstrapParamDist (βStar ω)) +
      (Real.sqrt n * olsSpectralNorm X) * wassersteinDist 2 (Fn ω) (Fhat ω) +
      (Real.sqrt n * olsSpectralNorm X) * wassersteinDist 2 F (Fn ω) := fun ω ↦ by
    have : IsProbabilityMeasure (paramDist X (β₀ ω) (Fn ω)) := hparam_prob (β₀ ω) (Fn ω)
    have : IsProbabilityMeasure (paramDist X (β₀ ω) (Fhat ω)) := hparam_prob (β₀ ω) (Fhat ω)
    have h01_edist : TauCeti.wassersteinEDist 1
        (paramDist X (β₀ ω) F) (paramDist X (β₀ ω) (Fn ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin3 ω))
        (wassersteinEDist_one_paramDist_le X (β₀ ω) F (Fn ω))
    have h12_edist : TauCeti.wassersteinEDist 1
        (paramDist X (β₀ ω) (Fn ω)) (paramDist X (β₀ ω) (Fhat ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin2 ω))
        (wassersteinEDist_one_paramDist_le X (β₀ ω) (Fn ω) (Fhat ω))
    have htri := wassersteinDist_triangle3 le_rfl
      (paramDist X (β₀ ω) F)
      (paramDist X (β₀ ω) (Fn ω))
      (paramDist X (β₀ ω) (Fhat ω))
      (empiricalBootstrapParamDist (βStar ω))
      h01_edist h12_edist (hfin1 ω)
    have hb3 := wassersteinDist_one_paramDist_le X (β₀ ω) F (Fn ω) (hfin3 ω)
    have hb2 := wassersteinDist_one_paramDist_le X (β₀ ω) (Fn ω) (Fhat ω) (hfin2 ω)
    linarith
  have heq2 : {ω | ε₂ ≤ (Real.sqrt n * olsSpectralNorm X) * wassersteinDist 2 (Fn ω) (Fhat ω)} =
      {ω | ε₂ / (Real.sqrt n * olsSpectralNorm X) ≤ wassersteinDist 2 (Fn ω) (Fhat ω)} := by
    ext ω
    simp only [Set.mem_ofPred, div_le_iff₀' hL]
  have heq3 : {ω | ε₃ ≤ (Real.sqrt n * olsSpectralNorm X) * wassersteinDist 2 F (Fn ω)} =
      {ω | ε₃ / (Real.sqrt n * olsSpectralNorm X) ≤ wassersteinDist 2 F (Fn ω)} := by
    ext ω
    simp only [Set.mem_ofPred, div_le_iff₀' hL]
  have hadd3 := measureReal_ge_add3_le P hpt (ε := ε₁ + ε₂ + ε₃) rfl
  rwa [heq2, heq3] at hadd3

/-- Exact $q$-Wasserstein distance (`q ≥ 1`) between two differently centered parameter
distributions $\Phi_{\beta_1}(G)$ and $\Phi_{\beta_2}(G)$:
$$d_q(\Phi_{\beta_1}(G), \Phi_{\beta_2}(G)) = \|\beta_2 - \beta_1\|_2.$$ -/
theorem wassersteinDist_paramDist_shift_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (G : Measure ℝ) [IsProbabilityMeasure G]
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    wassersteinDist q (paramDist X β₁ G) (paramDist X β₂ G) = ‖β₂ - β₁‖ := by
  have hprob : IsProbabilityMeasure (paramDist X β₁ G) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β₁ + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap : paramDist X β₂ G = (paramDist X β₁ G).map (· + (β₂ - β₁)) := by
    have hcont₁ : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β₁ + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    have hcont₂ : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ v + (β₂ - β₁)) :=
      continuous_id.add continuous_const
    rw [paramDist_def, paramDist_def, Measure.map_map hcont₂.measurable hcont₁.measurable]
    congr 1
    funext ε
    dsimp only [Function.comp_def]
    abel
  rw [wassersteinDist_def, hmap,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hq _ (β₂ - β₁),
    eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

/-! ### Exact Radius Inversion Identities in the Proof of Theorem 1 -/

/-- Exact inversion of the first Wasserstein concentration bound (Theorem 5, equation (17),
lines 663–665, inverted in the proof of Theorem 1,
line 787): for $p, k \in \mathbb{N}$ with $k > 0$, and
$c_1 > 0, c_2 > 0, \alpha > 0, 0 < \delta \le 3 c_1$,
setting $\epsilon_1 = \text{bootstrapRadius1 } p k \alpha c_1 c_2 \delta$ gives
$$c_1 \exp\left(-c_2 k \cdot
  \begin{cases} \epsilon_1^{\max(p, 2)} & \text{if } \frac{\ln(3 c_1 \delta^{-1})}{c_2} \le k \\
    \epsilon_1^\alpha & \text{otherwise} \end{cases}\right) = \frac{\delta}{3}.$$ -/
theorem fournierGuillinTail1_bootstrapRadius1_eq (p : ℕ) {k : ℕ} (hk : 0 < k)
    {α c₁ c₂ δ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 * c₁) :
    let ε₁ := bootstrapRadius1 p k α c₁ c₂ δ
    c₁ * Real.exp (-c₂ * (k : ℝ) *
      (if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
        ε₁ ^ ((max p 2 : ℕ) : ℝ)
      else
        ε₁ ^ α)) = δ / 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmax_pos : (0 : ℝ) < ((max p 2 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_two (le_max_right p 2)
  have hratio_ge1 : 1 ≤ 3 * c₁ * δ⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hδ_pos]
    exact hδ_le
  have hlog_nn : 0 ≤ Real.log (3 * c₁ * δ⁻¹) := Real.log_nonneg hratio_ge1
  have hq_nn : 0 ≤ Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ)) := by positivity
  dsimp only
  rw [bootstrapRadius1_def]
  have hpow :
      (if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
        ((if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
            (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / ((max p 2 : ℕ) : ℝ))
          else (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / α)) ^ ((max p 2 : ℕ) : ℝ))
      else
        ((if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
            (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / ((max p 2 : ℕ) : ℝ))
          else (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / α)) ^ α)) =
      Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ)) := by
    split_ifs with hq
    · rw [← Real.rpow_mul hq_nn, one_div_mul_cancel hmax_pos.ne', Real.rpow_one]
    · rw [← Real.rpow_mul hq_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hpow]
  have hc₂k_ne : c₂ * (k : ℝ) ≠ 0 := by positivity
  have hexp_arg : -c₂ * (k : ℝ) * (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) =
      -Real.log (3 * c₁ * δ⁻¹) := by
    field_simp [hc₂k_ne]
  rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hc₁.ne', hδ_pos.ne']

/-- Exact inversion of the second concentration bound from Proposition 1
(`\label{prop:conc1}`, equation (28), lines 745–747, inverted in the proof of Theorem 1,
line 787): for $n, p \in \mathbb{N}$ with $n > 0$, and $L > 0, \bar{L} > 0, \psi > 0, \alpha > 0,
c > 0, 0 < \delta \le 6$, setting
$\epsilon_2 = \text{bootstrapRadius2 } n p L \bar{L} \psi \alpha c \sigma \delta$ and
$t = \frac{\epsilon_2}{\sqrt{n} L} - \sigma \sqrt{\frac{p+1}{n}}$ gives
$$2 \exp\left(-\frac{c t^\alpha}{\bar{L}^\alpha \psi^\alpha}\right) = \frac{\delta}{3}.$$ -/
theorem sambaleTail2_bootstrapRadius2_eq {n : ℕ} (hn : 0 < n) (p : ℕ)
    {L Lbar psiNorm α c σ δ : ℝ} (hL : 0 < L) (hLbar : 0 < Lbar) (hpsi : 0 < psiNorm)
    (hα : 0 < α) (hc : 0 < c) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 6) :
    let ε₂ := bootstrapRadius2 n p L Lbar psiNorm α c σ δ
    let t := ε₂ / (Real.sqrt n * L) - σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))
    2 * Real.exp (-c * (t / (Lbar * psiNorm)) ^ α) = δ / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrtL_ne : Real.sqrt n * L ≠ 0 := by positivity
  have hLpsi_ne : Lbar * psiNorm ≠ 0 := by positivity
  have hratio_ge1 : 1 ≤ 6 * δ⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hδ_pos]
    exact hδ_le
  have hlog_nn : 0 ≤ Real.log (6 * δ⁻¹) := Real.log_nonneg hratio_ge1
  have hq_nn : 0 ≤ Real.log (6 * δ⁻¹) / c := by positivity
  dsimp only
  have ht_div :
      (bootstrapRadius2 n p L Lbar psiNorm α c σ δ / (Real.sqrt n * L) -
          σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))) / (Lbar * psiNorm) =
        (Real.log (6 * δ⁻¹) / c) ^ (1 / α) := by
    rw [bootstrapRadius2_def]
    field_simp [hsqrtL_ne, hLpsi_ne]
    ring
  rw [ht_div, ← Real.rpow_mul hq_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hexp_arg : -c * (Real.log (6 * δ⁻¹) / c) = -Real.log (6 * δ⁻¹) := by
    field_simp [hc.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hδ_pos.ne']
  ring

/-- Exact inversion of the third Wasserstein concentration bound (Theorem 6, equation (25),
lines 712–714, inverted in the proof of Theorem 1,
line 787): for $n > 0, L > 0, \alpha > 0, c_3 > 0, c_4 > 0$, and $0 < \delta \le 3 c_3$, setting
$\epsilon_3 = \text{bootstrapRadius3 } n L \alpha c_3 c_4 \delta$ and
$r_3 = \frac{\epsilon_3}{\sqrt{n} L}$ gives
$$c_3 \exp\left(-c_4 n \cdot
  \begin{cases} r_3 & \text{if } \frac{\ln(3 c_3 \delta^{-1})}{c_4} \le n \\
    r_3^{\alpha / 2} & \text{otherwise} \end{cases}\right) = \frac{\delta}{3}.$$ -/
theorem fournierGuillinTail3_bootstrapRadius3_eq {n : ℕ} (hn : 0 < n)
    {L α c₃ c₄ δ : ℝ} (hL : 0 < L) (hα : 0 < α) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 * c₃) :
    let r₃ := bootstrapRadius3 n L α c₃ c₄ δ / (Real.sqrt n * L)
    c₃ * Real.exp (-c₄ * (n : ℝ) *
      (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then r₃ else r₃ ^ (α / 2))) = δ / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrtL_ne : Real.sqrt n * L ≠ 0 := by positivity
  have hratio_ge1 : 1 ≤ 3 * c₃ * δ⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hδ_pos]
    exact hδ_le
  have hlog_nn : 0 ≤ Real.log (3 * c₃ * δ⁻¹) := Real.log_nonneg hratio_ge1
  have hq_nn : 0 ≤ Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ)) := by positivity
  dsimp only
  rw [bootstrapRadius3_def, mul_div_cancel_left₀ _ hsqrtL_ne]
  have hpow :
      (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
        (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
          Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
        else (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) ^ (2 / α))
      else
        (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
          Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
        else (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) ^ (2 / α)) ^ (α / 2)) =
      Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ)) := by
    split_ifs with hq
    · rfl
    · rw [← Real.rpow_mul hq_nn, div_mul_div_cancel₀ hα.ne', div_self two_ne_zero,
        Real.rpow_one]
  rw [hpow]
  have hc₄n_ne : c₄ * (n : ℝ) ≠ 0 := by positivity
  have hexp_arg : -c₄ * (n : ℝ) * (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) =
      -Real.log (3 * c₃ * δ⁻¹) := by
    field_simp [hc₄n_ne]
  rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hc₃.ne', hδ_pos.ne']

/-! ### Conditional Bootstrap Empirical Measure Concentration -/

/-- Unconditional exponential concentration of the conditional bootstrap empirical distribution
$\Phi_k^*(\hat{F}_n)$ around the conditional bootstrap parameter distribution
$\Phi_{\hat{\beta}_n}(\hat{F}_n)$ in $1$-Wasserstein distance:
for any sample size $n > 0$, design matrix $X_n$, parameter $\hat{\beta}_n$, observed data $y_n$,
and threshold $\epsilon_1 > 0$, there exist $C_1 > 0$ and $C_2 > 0$ such that for all bootstrap
sample sizes $k \ge 1$,
$$(\Phi_{\hat{\beta}_n}(\hat{F}_n))^{\otimes k}\left\{\hat{\beta}_n^* \;\middle|\;
  \epsilon_1 \le W_1\left(\Phi_{\hat{\beta}_n}(\hat{F}_n),
    \text{uniformProbMeasure } \hat{\beta}_n^*\right)\right\}
  \le C_1 \exp(-C_2 k).$$ -/
theorem bootstrap_empirical_exp_tail {n p : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin n)) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ k ≥ 1,
      (Measure.pi fun _ : Fin k ↦ paramDist X β₀ (centeredEmpiricalResidualDist X y))
        {βStar : Fin k → EuclideanSpace ℝ (Fin p) |
          ENNReal.ofReal ε₁ ≤
            TauCeti.wassersteinEDist 1
              (paramDist X β₀ (centeredEmpiricalResidualDist X y))
              (MeasureTheory.uniformProbMeasure βStar)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * (k : ℝ))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hFhat_prob : IsProbabilityMeasure (centeredEmpiricalResidualDist X y) := by
    rw [centeredEmpiricalResidualDist_def, empiricalResidualDist_def]
    infer_instance
  have hparam_prob : IsProbabilityMeasure
      (paramDist X β₀ (centeredEmpiricalResidualDist X y)) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β₀ + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  obtain ⟨η, hη, hlight⟩ := lem_betabound_conditional hn X β₀ y zero_lt_two
  have h1 : (ENNReal.ofReal (1 : ℝ)) = 1 := ENNReal.ofReal_one
  simpa only [h1] using
    MeasureTheory.wassersteinEDist_empirical_exp_tail
      (P := paramDist X β₀ (centeredEmpiricalResidualDist X y))
      (p := 1) (a := 2) (t := η) (ε := ε₁) le_rfl one_le_two hη hlight hε₁

/-! ### Remark After Theorem 1: Asymptotic Scaling of $\epsilon_2$ and $\epsilon_3$ -/

/-- Remark after Theorem 1 (lines 523–526): under the standard regression scaling
$L(n) = c_L / \sqrt{n}$ and $\bar{L}(n) = c_{\bar{L}} / \sqrt{n}$, for all $n > 0$, the second
bootstrap radius component equals
$$\epsilon_2(n) = \frac{c_L}{\sqrt{n}}
  \left(c_{\bar{L}} \|\varepsilon_{n1}\|_{\Psi_\alpha}
    \left(\frac{\ln(6 \delta^{-1})}{c}\right)^{1/\alpha} +
    \sigma \sqrt{p + 1}\right),$$
exhibiting the $O(n^{-1/2})$ rate as $n \to \infty$ stated in the Remark. -/
theorem bootstrapRadius2_scaling_eq {n : ℕ} (hn : 0 < n) (p : ℕ)
    {cL cLbar psiNorm α c σ δ : ℝ} :
    bootstrapRadius2 n p (cL / Real.sqrt n) (cLbar / Real.sqrt n) psiNorm α c σ δ =
      (cL / Real.sqrt n) *
        (cLbar * psiNorm * (Real.log (6 * δ⁻¹) / c) ^ (1 / α) +
          σ * Real.sqrt ((p : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hdiv_sqrt : Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) =
      Real.sqrt ((p : ℝ) + 1) / Real.sqrt n :=
    Real.sqrt_div (by positivity) (n : ℝ)
  rw [bootstrapRadius2_def, hdiv_sqrt, mul_div_cancel₀ _ hsqrt_ne]
  ring

/-- Remark after Theorem 1 (lines 523–526): under the standard regression scaling
$L(n) = c_L / \sqrt{n}$, for all sample sizes $n > 0$ large enough that
$\frac{\ln(3 c_3 \delta^{-1})}{c_4} \le n$, the third bootstrap radius component equals
$$\epsilon_3(n) = c_L \frac{\ln(3 c_3 \delta^{-1})}{c_4 n},$$
vanishing as $n \to \infty$ as stated in the Remark. -/
theorem bootstrapRadius3_scaling_eq {n : ℕ} (hn : 0 < n)
    {cL α c₃ c₄ δ : ℝ}
    (hq : Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ)) :
    bootstrapRadius3 n (cL / Real.sqrt n) α c₃ c₄ δ =
      cL * (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  rw [bootstrapRadius3_def, mul_div_cancel₀ _ hsqrt_ne]
  simp only [hq, ↓reduceIte]

end Papers.arxiv_2112_13932
