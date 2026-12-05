module

public import Papers.arxiv_2112_13932.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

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
# Residual and Parameter Wasserstein Bounds

Formalizes the deterministic and second-moment Wasserstein bounds in the Appendix of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

## Main results

- `measureReal_ge_add_le` (Lemma 5, equation (29)) and
  `measureReal_ge_add3_le`: union bound for random variables satisfying
  $a(\omega) \le b(\omega) + c(\omega)$.
- `wassersteinDist_map_matrix_le` (equation (19)), `wassersteinDist_one_iidResidualVecDist_le`
  (equations (20)–(22)), and `wassersteinDist_one_paramDist_le` (Lemma 2,
  equation (18)):
  $$d_1(\Phi_{\beta_0}(F), \Phi_{\beta_0}(\hat{F}_n)) \le
    \sqrt{n} \|(X_n^T X_n)^{-1} X_n^T\| d_2(F, \hat{F}_n).$$
- `estimatedResiduals_sub_eq_neg_projMatrix`, `projMatrix_transpose`, `projMatrix_mul_self`,
  `projMatrix_posSemidef`, `trace_projMatrix`, `onesMatrix_posSemidef`, `trace_onesMatrix`,
  `residualDiscrepancyMatrix_posSemidef`, `inv_mul_norm_residualDiscrepancySqrt_sq`:
  spectral, trace, and positive-semidefiniteness properties of $\Pi$, $\mathbf{1}\mathbf{1}^T$,
  and $(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi)^{1/2}$.
- `wassersteinDist_two_empirical_centered_sq_le` (equation (26)) and
  `wassersteinDist_two_empiricalResidualDist_le` (Lemma 3):
  $$d_2(F_n, \hat{F}_n) \le
    \frac{1}{\sqrt{n}} \left\|\left(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
    \varepsilon_n\right\|_2.$$
- `integral_wassersteinDist_two_empiricalResidualDist_le` (Lemma 4):
  $$\mathbf{E}[d_2(F_n, \hat{F}_n)] \le
    \mathbf{E}\left[\frac{1}{\sqrt{n}}
      \left\|\left(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
      \varepsilon_n\right\|_2\right] \le \sigma \sqrt{\frac{p+1}{n}}.$$
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Lemma 5: Additive Probability Bound -/

/-- Lemma 5 (`\label{lem:additive_prob}`, equation (29)): for any functions
$a, b, c : \Omega \to \mathbb{R}$ satisfying $a(\omega) \le b(\omega) + c(\omega)$ for all
$\omega \in \Omega$ and any thresholds $\epsilon_a = \epsilon_b + \epsilon_c$,
$$P(a(\omega) \ge \epsilon_a) \le P(b(\omega) \ge \epsilon_b) + P(c(\omega) \ge \epsilon_c).$$ -/
theorem measureReal_ge_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {a b c : Ω → ℝ} (habc : ∀ ω, a ω ≤ b ω + c ω)
    {εa εb εc : ℝ} (hε : εa = εb + εc) :
    P.real {ω | εa ≤ a ω} ≤ P.real {ω | εb ≤ b ω} + P.real {ω | εc ≤ c ω} := by
  have hsub : {ω | εa ≤ a ω} ⊆ {ω | εb ≤ b ω} ∪ {ω | εc ≤ c ω} := by
    intro ω hω
    have ha : εb + εc ≤ a ω := hε ▸ Set.mem_ofPred.mp hω
    have hbc : εb + εc ≤ b ω + c ω := ha.trans (habc ω)
    by_contra hnot
    rcases not_or.mp hnot with ⟨hb, hc⟩
    have hb' : b ω < εb := not_le.mp (fun h ↦ hb (Set.mem_ofPred.mpr h))
    have hc' : c ω < εc := not_le.mp (fun h ↦ hc (Set.mem_ofPred.mpr h))
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Three-term union bound obtained by applying Lemma 5 twice, as
used in the proof of Theorem 1 (lines 782–786): if
$a(\omega) \le b_1(\omega) + b_2(\omega) + b_3(\omega)$ for all $\omega$ and
$\epsilon = \epsilon_1 + \epsilon_2 + \epsilon_3$, then
$$P(a \ge \epsilon) \le P(b_1 \ge \epsilon_1) + P(b_2 \ge \epsilon_2) + P(b_3 \ge \epsilon_3).$$ -/
theorem measureReal_ge_add3_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {a b₁ b₂ b₃ : Ω → ℝ}
    (hab : ∀ ω, a ω ≤ b₁ ω + b₂ ω + b₃ ω)
    {ε ε₁ ε₂ ε₃ : ℝ} (hε : ε = ε₁ + ε₂ + ε₃) :
    P.real {ω | ε ≤ a ω} ≤
      P.real {ω | ε₁ ≤ b₁ ω} + P.real {ω | ε₂ ≤ b₂ ω} + P.real {ω | ε₃ ≤ b₃ ω} := by
  have h1 : P.real {ω | ε ≤ a ω} ≤
      P.real {ω | ε₁ + ε₂ ≤ b₁ ω + b₂ ω} + P.real {ω | ε₃ ≤ b₃ ω} :=
    measureReal_ge_add_le P (c := b₃) hab hε
  have h2 : P.real {ω | ε₁ + ε₂ ≤ b₁ ω + b₂ ω} ≤
      P.real {ω | ε₁ ≤ b₁ ω} + P.real {ω | ε₂ ≤ b₂ ω} :=
    measureReal_ge_add_le P (fun _ ↦ le_rfl) rfl
  linarith

/-! ### Lemma 2: Relating Parameter-Space and Residual-Space Wasserstein Distances -/

theorem wassersteinDist_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (q : ℝ≥0∞) (μ ν : Measure X) : 0 ≤ wassersteinDist q μ ν := by
  rw [wassersteinDist_def]
  exact ENNReal.toReal_nonneg

theorem olsSpectralNorm_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ olsSpectralNorm X := by
  rw [olsSpectralNorm_def]
  exact norm_nonneg _

theorem residualSqrtSpectralNorm_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ residualSqrtSpectralNorm X := by
  rw [residualSqrtSpectralNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _)

instance isProbabilityMeasure_iidResidualVecDist (n : ℕ) (G : Measure ℝ)
    [IsProbabilityMeasure G] : IsProbabilityMeasure (iidResidualVecDist n G) := by
  rw [iidResidualVecDist_def]
  exact ⟨by rw [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma lipschitzWith_toEuclideanLin {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    LipschitzWith ‖A‖₊
      (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, coe_nnNorm]
  exact A.l2_opNorm_mulVec (u - v)

private lemma measurable_toEuclideanLin {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :=
  (lipschitzWith_toEuclideanLin A).continuous.measurable

/-- Equation (19) (Bickel and Freedman 1981, Section 8, equation (8.3)): for any matrix
$A \in \mathbb{R}^{p \times n}$, exponent $q \ge 1$, and probability distributions $\mu, \nu$ on
$\mathbb{R}^n$,
$$d_q(A_\# \mu, A_\# \nu) \le \|A\| \, d_q(\mu, \nu)$$
in extended Wasserstein distance. -/
theorem wassersteinEDist_map_matrix_le {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (q : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist q (μ.map A.toEuclideanLin) (ν.map A.toEuclideanLin) ≤
      (‖A‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist q μ ν :=
  TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_toEuclideanLin A)
    (lipschitzWith_toEuclideanLin A) μ ν

/-- Real-valued form of equation (19): if $d_q(\mu, \nu) < \infty$, then
$d_q(A_\# \mu, A_\# \nu) \le \|A\| d_q(\mu, \nu)$. -/
theorem wassersteinDist_map_matrix_le {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (q : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist q μ ν ≠ ⊤) :
    wassersteinDist q (μ.map A.toEuclideanLin) (ν.map A.toEuclideanLin) ≤
      ‖A‖ * wassersteinDist q μ ν := by
  rw [wassersteinDist_def, wassersteinDist_def]
  have hle := wassersteinEDist_map_matrix_le A q μ ν
  have htop : (‖A‖₊ : ℝ≥0∞) * TauCeti.wassersteinEDist q μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  exact (ENNReal.toReal_mono htop hle).trans_eq (by simp [ENNReal.toReal_mul])

/-- Equations (20)–(22): for product laws $U \sim G_1^{\otimes n}$ and $V \sim G_2^{\otimes n}$
on $\mathbb{R}^n$ equipped with the Euclidean norm,
$$d_1(G_1^{\otimes n}, G_2^{\otimes n}) \le d_2(G_1^{\otimes n}, G_2^{\otimes n}) =
  \sqrt{n} \, d_2(G_1, G_2)$$
in extended Wasserstein distance. -/
theorem wassersteinEDist_one_iidResidualVecDist_le (n : ℕ) (G₁ G₂ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂] :
    TauCeti.wassersteinEDist 1 (iidResidualVecDist n G₁) (iidResidualVecDist n G₂) ≤
      ENNReal.ofReal (Real.sqrt n) * TauCeti.wassersteinEDist 2 G₁ G₂ := by
  have h12 : TauCeti.wassersteinEDist 1 (iidResidualVecDist n G₁) (iidResidualVecDist n G₂) ≤
      TauCeti.wassersteinEDist 2 (iidResidualVecDist n G₁) (iidResidualVecDist n G₂) :=
    TauCeti.wassersteinEDist_mono_exponent (by norm_num) _ _
  refine h12.trans_eq ?_
  by_cases hn : n = 0
  · subst hn
    have heq : iidResidualVecDist 0 G₁ = iidResidualVecDist 0 G₂ := by
      rw [iidResidualVecDist_def, iidResidualVecDist_def, Measure.pi_of_empty, Measure.pi_of_empty]
    simp [heq]
  · have hpi := MeasureTheory.scaledWassersteinEDist_pi_eq hn measurable_edist G₁ G₂
    rw [MeasureTheory.scaledWassersteinEDist_eq_of_ne_zero hn, ← iidResidualVecDist_def,
      ← iidResidualVecDist_def] at hpi
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hinv : ((n : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.sqrt n) = 1 := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_natCast,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n),
        ENNReal.one_rpow]
    calc TauCeti.wassersteinEDist 2 (iidResidualVecDist n G₁) (iidResidualVecDist n G₂)
        = (ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ)) *
            TauCeti.wassersteinEDist 2 (iidResidualVecDist n G₁) (iidResidualVecDist n G₂) := by
          rw [mul_comm (ENNReal.ofReal _), hinv, one_mul]
      _ = ENNReal.ofReal (Real.sqrt n) * TauCeti.wassersteinEDist 2 G₁ G₂ := by
          rw [mul_assoc, hpi]

/-- Lemma 2 (`\label{eq:bound1}`, equation (18)) in extended Wasserstein distance:
for the Wasserstein distance induced by the Euclidean norm,
$$d_1(\Phi_{\beta_0}(F), \Phi_{\beta_0}(\hat{F}_n)) \le
  \sqrt{n} \|(X_n^T X_n)^{-1} X_n^T\| \, d_2(F, \hat{F}_n).$$ -/
theorem wassersteinEDist_one_paramDist_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (F Fhat : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Fhat] :
    TauCeti.wassersteinEDist 1 (paramDist X β₀ F) (paramDist X β₀ Fhat) ≤
      ENNReal.ofReal (Real.sqrt n * olsSpectralNorm X) *
        TauCeti.wassersteinEDist 2 F Fhat := by
  have hA_meas := measurable_toEuclideanLin (olsMatrix X)
  have hadd_meas : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦ β₀ + v) :=
    measurable_const.add measurable_id
  have hparam_eq : ∀ G : Measure ℝ,
      paramDist X β₀ G =
        ((iidResidualVecDist n G).map (olsMatrix X).toEuclideanLin).map (β₀ + ·) := fun G ↦ by
    rw [paramDist_def, Measure.map_map hadd_meas hA_meas]
    rfl
  rw [hparam_eq F, hparam_eq Fhat, TauCeti.wassersteinEDist_map_add_left]
  calc TauCeti.wassersteinEDist 1
        ((iidResidualVecDist n F).map (olsMatrix X).toEuclideanLin)
        ((iidResidualVecDist n Fhat).map (olsMatrix X).toEuclideanLin)
      ≤ (‖olsMatrix X‖₊ : ℝ≥0∞) *
          TauCeti.wassersteinEDist 1 (iidResidualVecDist n F) (iidResidualVecDist n Fhat) :=
        wassersteinEDist_map_matrix_le (olsMatrix X) 1 _ _
    _ ≤ (‖olsMatrix X‖₊ : ℝ≥0∞) *
          (ENNReal.ofReal (Real.sqrt n) * TauCeti.wassersteinEDist 2 F Fhat) :=
        mul_le_mul_of_nonneg_left (wassersteinEDist_one_iidResidualVecDist_le n F Fhat) zero_le
    _ = ENNReal.ofReal (Real.sqrt n * olsSpectralNorm X) *
          TauCeti.wassersteinEDist 2 F Fhat := by
        rw [← mul_assoc, mul_comm (‖olsMatrix X‖₊ : ℝ≥0∞), olsSpectralNorm_def,
          ENNReal.ofReal_mul (Real.sqrt_nonneg n), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- Lemma 2 (`\label{eq:bound1}`, equation (18)) in real-valued Wasserstein distance:
if $d_2(F, \hat{F}_n) < \infty$, then
$$d_1(\Phi_{\beta_0}(F), \Phi_{\beta_0}(\hat{F}_n)) \le
  \sqrt{n} \|(X_n^T X_n)^{-1} X_n^T\| \, d_2(F, \hat{F}_n).$$ -/
theorem wassersteinDist_one_paramDist_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (F Fhat : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Fhat]
    (hfin : TauCeti.wassersteinEDist 2 F Fhat ≠ ⊤) :
    wassersteinDist 1 (paramDist X β₀ F) (paramDist X β₀ Fhat) ≤
      Real.sqrt n * olsSpectralNorm X * wassersteinDist 2 F Fhat := by
  rw [wassersteinDist_def, wassersteinDist_def]
  have hle := wassersteinEDist_one_paramDist_le X β₀ F Fhat
  have htop : ENNReal.ofReal (Real.sqrt n * olsSpectralNorm X) *
      TauCeti.wassersteinEDist 2 F Fhat ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hnn : 0 ≤ Real.sqrt n * olsSpectralNorm X :=
    mul_nonneg (Real.sqrt_nonneg n) (olsSpectralNorm_nonneg X)
  exact (ENNReal.toReal_mono htop hle).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn])

/-! ### Projection and Residual-Discrepancy Matrix Properties -/

/-- Under invertible Gram matrix $X_n^T X_n$, the difference between the estimated residuals
$\hat{\varepsilon}_n = y_n - X_n \hat{\beta}_n$ and the true residuals $\varepsilon_n$ for
$y_n = X_n \beta + \varepsilon_n$ satisfies
$\hat{\varepsilon}_n - \varepsilon_n = -\Pi \varepsilon_n$. -/
theorem estimatedResiduals_sub_eq_neg_projMatrix {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    estimatedResiduals X (linearRegressionData X β ε) - ε =
      -(projMatrix X).toEuclideanLin ε := by
  have hols := olsEstimator_linearRegressionData hX β ε
  ext i
  rw [WithLp.ofLp_sub, Pi.sub_apply, estimatedResiduals_apply, hols,
    linearRegressionData_apply, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
  have hproj : ((projMatrix X).toEuclideanLin ε).ofLp i =
      (X *ᵥ ((olsMatrix X).toEuclideanLin ε).ofLp) i := by
    simp [projMatrix_def, olsMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec]
  rw [WithLp.ofLp_neg, Pi.neg_apply, hproj]
  ring

/-- The Euclidean norm of the residual estimation error satisfies
$\|\hat{\varepsilon}_n - \varepsilon_n\|_2 = \|\Pi \varepsilon_n\|_2$. -/
theorem norm_estimatedResiduals_sub_eq_norm_projMatrix {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    ‖estimatedResiduals X (linearRegressionData X β ε) - ε‖ =
      ‖(projMatrix X).toEuclideanLin ε‖ := by
  rw [estimatedResiduals_sub_eq_neg_projMatrix hX β ε, norm_neg]

/-- The projection matrix $\Pi = X_n (X_n^T X_n)^{-1} X_n^T$ is symmetric. -/
theorem projMatrix_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (projMatrix X)ᵀ = projMatrix X := by
  rw [projMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

/-- Under invertible Gram matrix $X_n^T X_n$, $\Pi$ is idempotent: $\Pi^2 = \Pi$. -/
theorem projMatrix_mul_self {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    projMatrix X * projMatrix X = projMatrix X := by
  calc projMatrix X * projMatrix X
      = X * ((gramMatrix X)⁻¹ * ((Xᵀ * X) * (gramMatrix X)⁻¹)) * Xᵀ := by
        simp only [projMatrix_def, Matrix.mul_assoc]
    _ = projMatrix X := by
        rw [← gramMatrix_def, Matrix.mul_nonsing_inv _ hX, Matrix.mul_one, projMatrix_def]

/-- Under invertible Gram matrix $X_n^T X_n$, $\Pi$ is positive semidefinite. -/
theorem projMatrix_posSemidef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    (projMatrix X).PosSemidef := by
  have h1 : (projMatrix X)ᴴ * projMatrix X = projMatrix X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projMatrix_transpose,
      projMatrix_mul_self hX]
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (projMatrix X)

/-- Under invertible Gram matrix $X_n^T X_n$, the trace of $\Pi$ equals $p$. -/
theorem trace_projMatrix {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    (projMatrix X).trace = (p : ℝ) := by
  rw [projMatrix_def, Matrix.trace_mul_cycle, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hX, Matrix.trace_one, Fintype.card_fin]

/-- The all-ones matrix $\mathbf{1}\mathbf{1}^T$ is symmetric. -/
theorem onesMatrix_transpose (n : ℕ) : (onesMatrix n)ᵀ = onesMatrix n := by
  ext i j; simp [onesMatrix_def]

/-- The all-ones matrix $\mathbf{1}\mathbf{1}^T$ is positive semidefinite. -/
theorem onesMatrix_posSemidef (n : ℕ) : (onesMatrix n).PosSemidef := by
  let u : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hu : uᴴ * u = onesMatrix n := by
    ext i j
    simp [u, Matrix.mul_apply]
  rw [← hu]
  exact Matrix.posSemidef_conjTranspose_mul_self u

/-- The trace of $\mathbf{1}\mathbf{1}^T \in \mathbb{R}^{n \times n}$ equals $n$. -/
theorem trace_onesMatrix (n : ℕ) : (onesMatrix n).trace = (n : ℝ) := by
  simp [Matrix.trace, onesMatrix_def]

/-- Under invertible Gram matrix $X_n^T X_n$, the combined residual-discrepancy matrix
$M_n = \frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi$ is positive semidefinite. -/
theorem residualDiscrepancyMatrix_posSemidef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    (residualDiscrepancyMatrix X).PosSemidef := by
  rw [residualDiscrepancyMatrix_def]
  exact ((onesMatrix_posSemidef n).smul (by positivity)).add (projMatrix_posSemidef hX)

/-- Under invertible Gram matrix $X_n^T X_n$ and $n > 0$, the trace of
$\frac{1}{n} M_n = \frac{1}{n^2}\mathbf{1}\mathbf{1}^T + \frac{1}{n}\Pi$ equals
$\frac{p+1}{n}$. -/
theorem trace_inv_smul_residualDiscrepancyMatrix {n p : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det) :
    ((n : ℝ)⁻¹ • residualDiscrepancyMatrix X).trace = ((p : ℝ) + 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [residualDiscrepancyMatrix_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_onesMatrix, trace_projMatrix hX, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hn0]
  ring

private lemma norm_toEuclideanLin_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᴴ * A).toEuclideanLin v⟫_ℝ := by
  have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin n) (Fin n) ℝ) v
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (A.toEuclideanLin v) =
      A.toEuclideanLin v := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hone, real_inner_self_eq_norm_sq, Matrix.mul_one] at h1
  exact h1

private lemma conjTranspose_mul_residualDiscrepancySqrt {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det) :
    (residualDiscrepancySqrt X)ᴴ * residualDiscrepancySqrt X =
      residualDiscrepancyMatrix X := by
  have hM_psd : (residualDiscrepancyMatrix X).PosSemidef :=
    residualDiscrepancyMatrix_posSemidef hX
  have hS_herm : (residualDiscrepancySqrt X).IsHermitian := by
    rw [residualDiscrepancySqrt_def]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [hS_herm.eq, residualDiscrepancySqrt_def]
  exact CFC.sqrt_mul_sqrt_self _ hM_psd.nonneg

/-- Quadratic form identity for the residual discrepancy matrix:
for any vector $\varepsilon \in \mathbb{R}^n$ and invertible Gram matrix $X_n^T X_n$,
$$\frac{1}{n} \left\|\left(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
  \varepsilon\right\|_2^2 =
  \left(\frac{1}{n} \sum_{i=1}^n \varepsilon_i\right)^2 +
  \frac{1}{n} \|\Pi \varepsilon\|_2^2.$$ -/
theorem inv_mul_norm_residualDiscrepancySqrt_sq {n p : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det)
    (ε : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖ ^ 2 =
      (vectorMean ε) ^ 2 + (n : ℝ)⁻¹ * ‖(projMatrix X).toEuclideanLin ε‖ ^ 2 := by
  have hS_sq := conjTranspose_mul_residualDiscrepancySqrt hX
  have hPi_sq : (projMatrix X)ᴴ * projMatrix X = projMatrix X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projMatrix_transpose,
      projMatrix_mul_self hX]
  have hnorm_S : ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖ ^ 2 =
      ⟪ε, (residualDiscrepancyMatrix X).toEuclideanLin ε⟫_ℝ := by
    rw [norm_toEuclideanLin_sq, hS_sq]
  have hnorm_Pi : ‖(projMatrix X).toEuclideanLin ε‖ ^ 2 =
      ⟪ε, (projMatrix X).toEuclideanLin ε⟫_ℝ := by
    rw [norm_toEuclideanLin_sq, hPi_sq]
  have hones_inner : ⟪ε, (onesMatrix n).toEuclideanLin ε⟫_ℝ =
      (∑ i : Fin n, ε.ofLp i) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      dotProduct, Matrix.mulVec, onesMatrix_apply, one_mul, ← Finset.mul_sum, sq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hnorm_S, hnorm_Pi, residualDiscrepancyMatrix_def, map_add, LinearMap.add_apply,
    inner_add_right, map_smul, LinearMap.smul_apply, real_inner_smul_right, hones_inner,
    vectorMean_def]
  field_simp [hn0]

/-! ### Lemma 3: Bounding $d_2(F_n, \hat{F}_n)$ -/

/-- Freedman's algebraic centering identity (Freedman 1981, Lemma 2.2, equations (2.3)–(2.4);
equation (26), lines 724–727): for any vectors $u, v \in \mathbb{R}^n$ with $n > 0$,
$$\frac{1}{n} \sum_{i=1}^n (u_i - (v_i - \bar{v}))^2 =
  \bar{u}^2 - (\bar{v} - \bar{u})^2 + \frac{1}{n} \|v - u\|_2^2 \le
  \bar{u}^2 + \frac{1}{n} \|v - u\|_2^2.$$ -/
theorem avg_sq_sub_centerVector_eq {n : ℕ} (hn : 0 < n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (u.ofLp i - (centerVector v).ofLp i) ^ 2 =
      (vectorMean u) ^ 2 - (vectorMean v - vectorMean u) ^ 2 +
        (n : ℝ)⁻¹ * ‖v - u‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_u : ∑ i : Fin n, u.ofLp i = (n : ℝ) * vectorMean u := by
    rw [vectorMean_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hsum_v : ∑ i : Fin n, v.ofLp i = (n : ℝ) * vectorMean v := by
    rw [vectorMean_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hnorm : ‖v - u‖ ^ 2 = ∑ i : Fin n, (v.ofLp i - u.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply]
  have hpoint : ∀ i : Fin n,
      (u.ofLp i - (centerVector v).ofLp i) ^ 2 =
        (v.ofLp i - u.ofLp i) ^ 2 -
          2 * (vectorMean v) * (v.ofLp i - u.ofLp i) + (vectorMean v) ^ 2 := fun i ↦ by
    rw [centerVector_apply]
    ring
  simp_rw [hpoint, hnorm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum_v, hsum_u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- Inequality form of Freedman's centering identity (equation (26), lines 724–727):
$$\frac{1}{n} \sum_{i=1}^n (u_i - (v_i - \bar{v}))^2 \le
  \bar{u}^2 + \frac{1}{n} \|v - u\|_2^2.$$ -/
theorem avg_sq_sub_centerVector_le {n : ℕ} (hn : 0 < n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (u.ofLp i - (centerVector v).ofLp i) ^ 2 ≤
      (vectorMean u) ^ 2 + (n : ℝ)⁻¹ * ‖v - u‖ ^ 2 := by
  rw [avg_sq_sub_centerVector_eq hn u v]
  linarith [sq_nonneg (vectorMean v - vectorMean u)]

/-- For any two vectors $u, v \in \mathbb{R}^n$ with $n > 0$, the squared $2$-Wasserstein distance
between their empirical distributions satisfies
$$d_2(F_n(u), F_n(v))^2 \le \frac{1}{n} \sum_{i=1}^n (u_i - v_i)^2.$$ -/
theorem wassersteinDist_two_empiricalResidualDist_sq_le {n : ℕ} (hn : 0 < n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    wassersteinDist 2 (empiricalResidualDist u) (empiricalResidualDist v) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (u.ofLp i - v.ofLp i) ^ 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hlip := MeasureTheory.lipschitzWith_empiricalMeasureToWassersteinSpace (N := n) (X := ℝ)
  have hdist := hlip.dist_le_mul u v
  have hed : dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 u.ofLp)
      (MeasureTheory.empiricalMeasureToWassersteinSpace 2 v.ofLp) =
      wassersteinDist 2 (empiricalResidualDist u) (empiricalResidualDist v) := by
    rw [TauCeti.WassersteinSpace.dist_def,
      MeasureTheory.coe_empiricalMeasureToWassersteinSpace,
      MeasureTheory.coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      wassersteinDist_def, empiricalResidualDist_def, empiricalResidualDist_def,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  rw [hed] at hdist
  have hnonneg : 0 ≤ wassersteinDist 2 (empiricalResidualDist u) (empiricalResidualDist v) :=
    wassersteinDist_nonneg 2 _ _
  have hsq := mul_self_le_mul_self hnonneg hdist
  have hrhs : (↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) * dist u v) *
      (↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) * dist u v) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (u.ofLp i - v.ofLp i) ^ 2 := by
    have hcoeff : (↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
      rw [NNReal.coe_rpow, NNReal.coe_inv, NNReal.coe_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
      norm_num
    have hdist_sq : dist u v ^ 2 = ∑ i : Fin n, (u.ofLp i - v.ofLp i) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply]
    calc (↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) * dist u v) *
          (↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) * dist u v)
        = ((↑(((n : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) : ℝ) ^ 2) * (dist u v ^ 2) := by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (u.ofLp i - v.ofLp i) ^ 2 := by rw [hcoeff, hdist_sq]
  linarith

/-- Equation (26) in the proof of Lemma 3 (`\label{lem:dineq}`, lines 724–727): for
$y_n = X_n \beta + \varepsilon_n$ and $n > 0$,
$$d_2(F_n, \hat{F}_n)^2 \le
  \left(\frac{1}{n} \mathbf{1}^T \varepsilon_n\right)^2 +
  \frac{1}{n} \|\hat{\varepsilon}_n - \varepsilon_n\|_2^2.$$ -/
theorem wassersteinDist_two_empirical_centered_sq_le {n p : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    wassersteinDist 2 (empiricalResidualDist ε)
        (centeredEmpiricalResidualDist X (linearRegressionData X β ε)) ^ 2 ≤
      (vectorMean ε) ^ 2 +
        (n : ℝ)⁻¹ * ‖estimatedResiduals X (linearRegressionData X β ε) - ε‖ ^ 2 := by
  rw [centeredEmpiricalResidualDist_def, centeredEstimatedResiduals_def]
  exact (wassersteinDist_two_empiricalResidualDist_sq_le hn ε
    (centerVector (estimatedResiduals X (linearRegressionData X β ε)))).trans
    (avg_sq_sub_centerVector_le hn ε (estimatedResiduals X (linearRegressionData X β ε)))

/-- Lemma 3 (`\label{lem:dineq}`, lines 719–729): under invertible Gram matrix $X_n^T X_n$ and
$n > 0$, for $y_n = X_n \beta + \varepsilon_n$,
$$d_2(F_n, \hat{F}_n) \le
  \frac{1}{\sqrt{n}} \left\|\left(\frac{1}{n} \mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
  \varepsilon_n\right\|_2.$$ -/
theorem wassersteinDist_two_empiricalResidualDist_le {n p : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    wassersteinDist 2 (empiricalResidualDist ε)
        (centeredEmpiricalResidualDist X (linearRegressionData X β ε)) ≤
      (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖ := by
  have hsq := (wassersteinDist_two_empirical_centered_sq_le hn X β ε).trans_eq
    (by rw [norm_estimatedResiduals_sub_eq_norm_projMatrix hX β ε,
      ← inv_mul_norm_residualDiscrepancySqrt_sq hn hX ε])
  have hrhs_sq : (n : ℝ)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖ ^ 2 =
      ((Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hrhs_sq] at hsq
  have hb_nn : 0 ≤ (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin ε‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hb_nn)

/-! ### Lemma 4: Bounding $\mathbf{E} d_2(F_n, \hat{F}_n)$ -/

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hint_s : Integrable (fun ω ↦ ∑ j ∈ s, g j ω) P :=
      integrable_finset_sum_aux s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [integral_add (hg i (Finset.mem_insert_self i s)) hint_s,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma inner_toEuclideanLin_expand {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, M i j * (v i * v j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (∑ i : Fin n, (∑ j : Fin n, M i j * v j) * v i) =
    ∑ i : Fin n, ∑ j : Fin n, M i j * (v i * v j)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under Assumption 1, for any matrix $M \in \mathbb{R}^{n \times n}$, the expected
quadratic form of the residual vector $\varepsilon_n(\omega)$ equals $\sigma^2 \mathrm{tr}(M)$:
$$\mathbf{E}[\varepsilon_n^T M \varepsilon_n] =
  \mathrm{tr}(M \, \mathbf{E}[\varepsilon_n \varepsilon_n^T]) = \sigma^2 \, \mathrm{tr}(M).$$ -/
theorem AlphaSubExpNoiseAssumption.integral_inner_toEuclideanLin_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ⟪WithLp.toLp 2 (fun i ↦ ε i ω),
        M.toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))⟫_ℝ ∂P =
      σ ^ 2 * M.trace := by
  have hint_prod : ∀ i j : Fin n, Integrable (fun ω ↦ ε i ω * ε j ω) P := fun i j ↦ by
    have hmem_i : MemLp (ε i) 2 P :=
      (hA.memOrliczPsi i).memLp (by linarith [hA.two_lt_alpha])
        (hA.hasLaw i).aemeasurable.aestronglyMeasurable 2
    have hmem_j : MemLp (ε j) 2 P :=
      (hA.memOrliczPsi j).memLp (by linarith [hA.two_lt_alpha])
        (hA.hasLaw j).aemeasurable.aestronglyMeasurable 2
    exact hmem_i.integrable_mul hmem_j
  simp_rw [inner_toEuclideanLin_expand M (fun i ↦ ε i _)]
  rw [integral_finset_sum_aux Finset.univ (fun i _ ↦ integrable_finset_sum_aux _
    (fun j _ ↦ (hint_prod i j).const_mul (M i j)))]
  have hrow : ∀ i : Fin n,
      ∫ ω, (∑ j : Fin n, M i j * (ε i ω * ε j ω)) ∂P = M i i * σ ^ 2 := fun i ↦ by
    rw [integral_finset_sum_aux Finset.univ (fun j _ ↦ (hint_prod i j).const_mul (M i j))]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      have hsq : (fun ω ↦ ε i ω * ε i ω) = (fun ω ↦ (ε i ω) ^ 2) :=
        funext fun ω ↦ (sq (ε i ω)).symm
      rw [hsq, hA.integral_sq_eq i]
    · intro j _ hji
      rw [integral_const_mul, hA.integral_mul_eq_zero_of_ne hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hrow, ← Finset.sum_mul, mul_comm _ (σ ^ 2)]
  rfl

/-- Equation (27) in the proof of Lemma 4 (`\label{lem:dineq2}`, lines 736–739): under Assumption 1
and invertible Gram matrix $X_n^T X_n$ with $n > 0$,
$$\mathbf{E}\left[\frac{1}{n} \left\|\left(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
  \varepsilon_n\right\|_2^2\right] = \sigma^2 \frac{p+1}{n}.$$ -/
theorem AlphaSubExpNoiseAssumption.integral_inv_mul_norm_residualDiscrepancySqrt_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) :
    ∫ ω, (n : ℝ)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))‖ ^ 2 ∂P =
      σ ^ 2 * (((p : ℝ) + 1) / (n : ℝ)) := by
  have hS_sq := conjTranspose_mul_residualDiscrepancySqrt hX
  have hpoint : ∀ ω : Ω,
      (n : ℝ)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))‖ ^ 2 =
      ⟪WithLp.toLp 2 (fun i ↦ ε i ω),
        ((n : ℝ)⁻¹ • residualDiscrepancyMatrix X).toEuclideanLin
          (WithLp.toLp 2 (fun i ↦ ε i ω))⟫_ℝ := fun ω ↦ by
    rw [norm_toEuclideanLin_sq, hS_sq, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  simp_rw [hpoint, hA.integral_inner_toEuclideanLin_eq,
    trace_inv_smul_residualDiscrepancyMatrix hn hX]

/-- Lemma 4 (`\label{lem:dineq2}`, lines 731–741): under Assumption 1 and invertible Gram matrix
$X_n^T X_n$ with $n > 0$,
$$\mathbf{E}[d_2(F_n, \hat{F}_n)] \le
  \mathbf{E}\left[\frac{1}{\sqrt{n}}
    \left\|\left(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi\right)^{1/2}
    \varepsilon_n\right\|_2\right] \le
  \sigma \sqrt{\frac{p+1}{n}}.$$ -/
theorem integral_wassersteinDist_two_empiricalResidualDist_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) :
    (∫ ω, wassersteinDist 2 (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ε i ω)))
        (centeredEmpiricalResidualDist X
          (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ε i ω)))) ∂P ≤
      ∫ ω, (Real.sqrt n)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin
          (WithLp.toLp 2 (fun i ↦ ε i ω))‖ ∂P) ∧
    (∫ ω, (Real.sqrt n)⁻¹ *
        ‖(residualDiscrepancySqrt X).toEuclideanLin
          (WithLp.toLp 2 (fun i ↦ ε i ω))‖ ∂P ≤
      σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))) := by
  let εVec : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (fun i ↦ ε i ω)
  have hεVec_meas : AEMeasurable εVec P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hA.hasLaw i).aemeasurable)
  let Z : Ω → ℝ := fun ω ↦
    (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (εVec ω)‖
  let W : Ω → ℝ := fun ω ↦
    wassersteinDist 2 (empiricalResidualDist (εVec ω))
      (centeredEmpiricalResidualDist X (linearRegressionData X β (εVec ω)))
  have hZ_cont : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
      (Real.sqrt n)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin e‖) :=
    continuous_const.mul (continuous_norm.comp
      (lipschitzWith_toEuclideanLin (residualDiscrepancySqrt X)).continuous)
  have hZ_aesm : AEStronglyMeasurable Z P :=
    (hZ_cont.measurable.comp_aemeasurable hεVec_meas).aestronglyMeasurable
  have hZ_sq_eq : ∀ ω : Ω, Z ω ^ 2 =
      (n : ℝ)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (εVec ω)‖ ^ 2 := fun ω ↦ by
    dsimp only [Z]
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P := by
    simp_rw [hZ_sq_eq]
    have hS_sq := conjTranspose_mul_residualDiscrepancySqrt hX
    have hexp : (fun ω ↦ (n : ℝ)⁻¹ * ‖(residualDiscrepancySqrt X).toEuclideanLin (εVec ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          ((n : ℝ)⁻¹ • residualDiscrepancyMatrix X) i j * (ε i ω * ε j ω) := by
      funext ω
      rw [norm_toEuclideanLin_sq, hS_sq, ← real_inner_smul_right, ← LinearMap.smul_apply,
        ← map_smul]
      exact inner_toEuclideanLin_expand ((n : ℝ)⁻¹ • residualDiscrepancyMatrix X)
        (fun i ↦ ε i ω)
    rw [hexp]
    refine integrable_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦ ?_
    have hmem_i : MemLp (ε i) 2 P :=
      (hA.memOrliczPsi i).memLp (by linarith [hA.two_lt_alpha])
        (hA.hasLaw i).aemeasurable.aestronglyMeasurable 2
    have hmem_j : MemLp (ε j) 2 P :=
      (hA.memOrliczPsi j).memLp (by linarith [hA.two_lt_alpha])
        (hA.hasLaw j).aemeasurable.aestronglyMeasurable 2
    exact (hmem_i.integrable_mul hmem_j).const_mul _
  have hZ_memLp : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ_aesm).mpr hZ_sq_int
  have hZ_int : Integrable Z P := hZ_memLp.integrable one_le_two
  have : NeZero n := ⟨hn.ne'⟩
  have hW_cont : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
      wassersteinDist 2 (empiricalResidualDist e)
        (centeredEmpiricalResidualDist X (linearRegressionData X β e))) := by
    have h1 : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.empiricalMeasureToWassersteinSpace 2 e.ofLp) :=
      (MeasureTheory.continuous_empiricalMeasureToWassersteinSpace (N := n) (X := ℝ)).comp
        (PiLp.continuous_ofLp 2 _)
    have hcenter_cont : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
        (centeredEstimatedResiduals X (linearRegressionData X β e)).ofLp) := by
      refine continuous_pi fun i ↦ ?_
      simp only [centeredEstimatedResiduals_def, centerVector_apply, vectorMean_def,
        estimatedResiduals_apply, olsEstimator_apply, multipleOlsEstimate_def,
        linearRegressionData_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have h2 : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.empiricalMeasureToWassersteinSpace 2
          (centeredEstimatedResiduals X (linearRegressionData X β e)).ofLp) :=
      (MeasureTheory.continuous_empiricalMeasureToWassersteinSpace (N := n) (X := ℝ)).comp
        hcenter_cont
    have hdist_eq : (fun e : EuclideanSpace ℝ (Fin n) ↦
        wassersteinDist 2 (empiricalResidualDist e)
          (centeredEmpiricalResidualDist X (linearRegressionData X β e))) =
        fun e ↦ dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 e.ofLp)
          (MeasureTheory.empiricalMeasureToWassersteinSpace 2
            (centeredEstimatedResiduals X (linearRegressionData X β e)).ofLp) := by
      funext e
      rw [TauCeti.WassersteinSpace.dist_def,
        MeasureTheory.coe_empiricalMeasureToWassersteinSpace,
        MeasureTheory.coe_empiricalMeasureToWassersteinSpace,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        wassersteinDist_def, centeredEmpiricalResidualDist_def, empiricalResidualDist_def,
        empiricalResidualDist_def,
        TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
        TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
    rw [hdist_eq]
    exact Continuous.dist h1 h2
  have hW_aesm : AEStronglyMeasurable W P :=
    (hW_cont.measurable.comp_aemeasurable hεVec_meas).aestronglyMeasurable
  have hWZ : ∀ ω : Ω, W ω ≤ Z ω := fun ω ↦
    wassersteinDist_two_empiricalResidualDist_le hn hX β (εVec ω)
  have hW_nn : ∀ ω : Ω, 0 ≤ W ω := fun _ ↦ wassersteinDist_nonneg 2 _ _
  have hW_int : Integrable W P :=
    hZ_int.mono' hW_aesm (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (hW_nn ω)]
      exact hWZ ω)
  refine ⟨integral_mono hW_int hZ_int hWZ, ?_⟩
  let m : ℝ := ∫ ω, Z ω ∂P
  have hJensen : m ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    have hnn : 0 ≤ ∫ ω, ((Z ω ^ 2 - 2 * m * Z ω) + m ^ 2) ∂P :=
      integral_nonneg fun ω ↦ by
        have hsq_eq : (Z ω ^ 2 - 2 * m * Z ω) + m ^ 2 = (Z ω - m) ^ 2 := by ring
        rw [hsq_eq]
        exact sq_nonneg (Z ω - m)
    have h1 : ∫ ω, ((Z ω ^ 2 - 2 * m * Z ω) + m ^ 2) ∂P =
        (∫ ω, (Z ω ^ 2 - 2 * m * Z ω) ∂P) + ∫ _ω, m ^ 2 ∂P :=
      integral_add (hZ_sq_int.sub (hZ_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 : ∫ ω, (Z ω ^ 2 - 2 * m * Z ω) ∂P =
        (∫ ω, Z ω ^ 2 ∂P) - ∫ ω, 2 * m * Z ω ∂P :=
      integral_sub hZ_sq_int (hZ_int.const_mul (2 * m))
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    change 0 ≤ (∫ ω, Z ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnn
    linarith
  simp_rw [hZ_sq_eq] at hJensen
  rw [hA.integral_inv_mul_norm_residualDiscrepancySqrt_sq hn hX] at hJensen
  have hrhs_sq : σ ^ 2 * (((p : ℝ) + 1) / (n : ℝ)) =
      (σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hrhs_sq] at hJensen
  have hσ_nn : 0 ≤ σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) :=
    mul_nonneg hA.sigma_nonneg (Real.sqrt_nonneg _)
  exact (Real.le_sqrt_of_sq_le hJensen).trans_eq (Real.sqrt_sq hσ_nn)

end Papers.arxiv_2112_13932
