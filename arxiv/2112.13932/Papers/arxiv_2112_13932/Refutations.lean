module

public import Papers.arxiv_2112_13932.TailRefutations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance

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
# Case 2 Disproofs of Theorem 1 and Case 1 Errata Counterexamples for Printed Radii

Establishes the Case 1 counterexamples separating the second and third unnumbered displays of
Theorem 1 (`Arxiv_LSE_DistRobust.tex`, lines 289 and 290–293) from the exact inversions in
`Concentration.lean`, and proves the Case 2 disproofs of Theorem 1 (`\label{thm:mainconcbound}`,
lines 281–297) of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021),

both with the printed radii (`refute_thm_mainconcbound_printed`) and with the repaired radius
expressions (`refute_thm_mainconcbound_repaired`).

Because the bootstrap empirical distribution $\Phi_k^*(\hat{F}_n)$ and its theoretical limit
$\Phi_{\hat{\beta}_n}(\hat{F}_n)$ are centered at the random OLS estimator $\hat{\beta}_n$,
whereas the target parameter distribution $\Phi_\beta(F)$ is centered at the unknown true parameter
$\beta$, the distance $d_1(\Phi(F), \Phi_k^*(\hat{F}_n))$ includes the parameter estimation error
$\|\hat{\beta}_n - \beta\|_2$ (see `wassersteinDist_paramDist_shift_eq`), which is omitted from
the paper's triangle-inequality reduction and exceeds $\epsilon_1 + \epsilon_2 + \epsilon_3$ with
probability exceeding $\delta$ even under `AlphaSubExpNoiseAssumption`.

## Main results

- `bootstrapRadius2_ne_printed` and `bootstrapRadius3_ne_printed`: Case 1 counterexamples for the
  parenthesis/coefficient typos in Theorem 1's second and third unnumbered displays (lines 289 and
  290–293).
- `refute_thm_mainconcbound_printed`: Case 2 disproof of printed Theorem 1 at fixed $p = 1,
  \alpha = 4$, using $n = 10, k = 1, \delta = \min(2^{-11}, \min(c_1, c_3)) \in (0, 1)$
  (satisfying $\delta < 3c_1, \delta < 3c_3$), $X = \mathbf{1}_{10}$, and scaled Rademacher
  residuals ($\sigma = S, K = 2S$) for large $S$.
- `refute_thm_mainconcbound_repaired`: Case 2 disproof of Theorem 1 even with the corrected radius
  `bootstrapRadius1 + bootstrapRadius2 + bootstrapRadius3`, fixing $p = 1$ and unit Rademacher
  residuals ($F = \text{rademacherScaledMeasure } 1, \sigma = 1, \alpha = 4, K = 2$), with
  $n = 32 w^8, k = w^{12}, \delta = \exp(-w^4) \in (0, 1)$ (satisfying $\delta < 3c_1,
  \delta < 3c_3$, and the large-sample branches $\ln(3c_1\delta^{-1})/c_2 \le k,
  \ln(3c_3\delta^{-1})/c_4 \le n$), and $X = \mathbf{1}_n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### Case 1 Counterexamples for Theorem 1 Printed Radii (Lines 289 and 290–293) -/

/-- Case 1 counterexample separating the exact Proposition 1 inversion `bootstrapRadius2` from
Theorem 1's second unnumbered display `bootstrapRadius2Printed` (line 289), where $\bar{L}
\|\varepsilon_{n1}\|_{\Psi_\alpha}$ is misplaced inside the $1/\alpha$ root. -/
theorem bootstrapRadius2_ne_printed :
    let δ : ℝ := 6 * Real.exp (-1)
    bootstrapRadius2 1 0 1 16 1 4 1 0 δ ≠
      bootstrapRadius2Printed 1 0 1 16 1 4 1 0 δ := by
  dsimp only
  have hlog : Real.log (6 * (6 * Real.exp (-1))⁻¹) = 1 := by
    have hmul : 6 * (6 * Real.exp (-1))⁻¹ = Real.exp 1 := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, Real.exp_neg, inv_inv]
    rw [hmul, Real.log_exp]
  rw [bootstrapRadius2_def, bootstrapRadius2Printed_def, hlog]
  simp only [Nat.cast_one, Real.sqrt_one, one_mul, zero_mul, add_zero, mul_one, div_one]
  rw [Real.one_rpow, mul_one]
  have hr16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  rw [hr16]
  norm_num

/-- Case 1 counterexample separating the exact Theorem 6 inversion `bootstrapRadius3` from
Theorem 1's third unnumbered display `bootstrapRadius3Printed` (lines 290–293), where the
small-sample denominator prints $c_3 n$ instead of $c_4 n$. -/
theorem bootstrapRadius3_ne_printed :
    let δ : ℝ := 3 * Real.exp (-16)
    bootstrapRadius3 1 1 4 1 4 δ ≠ bootstrapRadius3Printed 1 1 4 1 4 δ := by
  dsimp only
  have hlog : Real.log (3 * 1 * (3 * Real.exp (-16))⁻¹) = 16 := by
    have hmul : 3 * 1 * (3 * Real.exp (-16))⁻¹ = Real.exp 16 := by
      rw [mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, Real.exp_neg,
        inv_inv]
    rw [hmul, Real.log_exp]
  rw [bootstrapRadius3_def, bootstrapRadius3Printed_def, hlog]
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, one_mul]
  have hnot : ¬((16 : ℝ) / 4 ≤ 1) := by norm_num
  simp only [hnot, ↓reduceIte]
  have hr4 : (4 : ℝ) ^ (2 / (4 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hr16 : (16 : ℝ) ^ (2 / (4 : ℝ)) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [div_one, show (16 : ℝ) / 4 = 4 by norm_num, hr4, hr16]
  norm_num

/-! ### Common One-Column Design Matrix Helpers -/

private lemma olsEstimator_onesColMatrix {n : ℕ} (hn : 0 < n) (β : EuclideanSpace ℝ (Fin 1))
    (εVec : EuclideanSpace ℝ (Fin n)) :
    (olsEstimator (onesColMatrix n) (linearRegressionData (onesColMatrix n) β εVec)).ofLp 0 =
      β.ofLp 0 + (n : ℝ)⁻¹ * ∑ i : Fin n, εVec.ofLp i := by
  rw [olsEstimator_linearRegressionData (isUnit_det_gramMatrix_onesColMatrix hn),
    WithLp.ofLp_add, Pi.add_apply]
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    olsMatrix_onesColMatrix hn, Matrix.of_apply, ← Finset.mul_sum]

private lemma centeredEstimatedResiduals_onesColMatrix {n : ℕ} (hn : 0 < n)
    (β : EuclideanSpace ℝ (Fin 1)) (εVec : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (centeredEstimatedResiduals (onesColMatrix n)
      (linearRegressionData (onesColMatrix n) β εVec)).ofLp i =
      εVec.ofLp i - vectorMean εVec := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX := isUnit_det_gramMatrix_onesColMatrix hn
  have heHat : estimatedResiduals (onesColMatrix n)
      (linearRegressionData (onesColMatrix n) β εVec) =
      εVec - (projMatrix (onesColMatrix n)).toEuclideanLin εVec :=
    (sub_eq_iff_eq_add.mp (estimatedResiduals_sub_eq_neg_projMatrix hX β εVec)).trans
      (by rw [neg_add_eq_sub])
  have hproj : ∀ j : Fin n,
      ((projMatrix (onesColMatrix n)).toEuclideanLin εVec).ofLp j = vectorMean εVec := fun j ↦ by
    rw [projMatrix_onesColMatrix hn]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_apply, Matrix.mulVec,
      dotProduct, onesMatrix_apply, smul_eq_mul, mul_one, ← Finset.mul_sum, vectorMean_def]
  have he_apply : ∀ j : Fin n,
      (estimatedResiduals (onesColMatrix n)
        (linearRegressionData (onesColMatrix n) β εVec)).ofLp j =
        εVec.ofLp j - vectorMean εVec := fun j ↦ by
    rw [heHat, WithLp.ofLp_sub, Pi.sub_apply, hproj j]
  have hmean_e : vectorMean (estimatedResiduals (onesColMatrix n)
      (linearRegressionData (onesColMatrix n) β εVec)) = 0 := by
    rw [vectorMean_def]
    simp_rw [he_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, vectorMean_def]
    have hdiff : (∑ x : Fin n, εVec.ofLp x) - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ x : Fin n, εVec.ofLp x) =
        0 := by
      rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul, sub_self]
    rw [hdiff, mul_zero]
  rw [centeredEstimatedResiduals_def, centerVector_apply, hmean_e, sub_zero, he_apply i]

private lemma paramDist_onesColMatrix_hasFiniteMoment {n : ℕ} (hn : 0 < n)
    (β : EuclideanSpace ℝ (Fin 1)) {F : Measure ℝ} [IsProbabilityMeasure F]
    {S : ℝ} (hS_nn : 0 ≤ S) (hF_ae : ∀ᵐ x ∂F, |x| ≤ S) :
    TauCeti.HasFiniteMoment 1 (paramDist (onesColMatrix n) β F) := by
  have hpi_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin n ↦ F), ∀ i : Fin n, |v i| ≤ S := by
    rw [Filter.eventually_all]
    exact fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ F)
      i).quasiMeasurePreserving.ae hF_ae
  have hiid_ae : ∀ᵐ ε ∂(iidResidualVecDist n F), ‖ε‖ ≤ Real.sqrt n * S := by
    rw [iidResidualVecDist_def, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    refine hpi_ae.mono fun v hv ↦ ?_
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (Real.sqrt n * S) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖v i‖ ^ 2
          ≤ ∑ _i : Fin n, S ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg hS_nn] using hv i)
        _ = (n : ℝ) * S ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
      β + (olsMatrix (onesColMatrix n)).toEuclideanLin ε) :=
    continuous_const.add
      (olsMatrix (onesColMatrix n)).toEuclideanLin.continuous_of_finiteDimensional
  have hparam_ae : ∀ᵐ z ∂(paramDist (onesColMatrix n) β F),
      z ∈ Metric.closedBall β (‖olsMatrix (onesColMatrix n)‖ * (Real.sqrt n * S)) := by
    rw [paramDist_def, ae_map_iff (p := fun b : EuclideanSpace ℝ (Fin 1) ↦
      b ∈ Metric.closedBall β _) hcont.aemeasurable Metric.isClosed_closedBall.measurableSet]
    refine hiid_ae.mono fun ε hε ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact ((olsMatrix (onesColMatrix n)).l2_opNorm_mulVec ε).trans
      (mul_le_mul_of_nonneg_left hε (norm_nonneg _))
  have hprob : IsProbabilityMeasure (paramDist (onesColMatrix n) β F) := by
    rw [paramDist_def]
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded β Metric.isBounded_closedBall hparam_ae

/-! ### Case 2 Disproof of Printed Theorem 1 (`\label{thm:mainconcbound}`, Lines 281–297) -/

/-- Case 2 disproof of printed Theorem 1 (`\label{thm:mainconcbound}`, lines 281–297):
for fixed dimension $p = 1$ and tail exponent $\alpha = 4$, and for every choice of positive
constants $c_1, c_2, c_3, c_4, c$, with $n = 10, k = 1, \delta = \min(2^{-11}, \min(c_1, c_3))
\in (0, 1)$ (so $\delta < 3 c_1$ and $\delta < 3 c_3$, ensuring positive logarithms in
$\epsilon_1, \epsilon_2, \epsilon_3$), $X = \mathbf{1}_{10}$, and scaled Rademacher residuals
$F = \text{rademacherScaledMeasure } S$ ($\sigma = S, K = 2S$) for sufficiently large $S > 0$,
the printed radius $\epsilon_1 + \epsilon_{2,\text{printed}} + \epsilon_{3,\text{printed}}$
strictly violates $P(d_1(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon) \le \delta$ for every true
parameter $\beta \in \mathbb{R}^1$. -/
theorem refute_thm_mainconcbound_printed :
    ∀ c₁ c₂ c₃ c₄ c : ℝ, 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < c₄ → 0 < c →
      ∃ (n k : ℕ) (hn : 0 < n) (_ : 0 < k)
        (δ : ℝ) (_ : δ ∈ Set.Ioo (0 : ℝ) 1)
        (_ : δ < 3 * c₁ ∧ δ < 3 * c₃)
        (X : Matrix (Fin n) (Fin 1) ℝ) (_ : IsUnit (gramMatrix X).det)
        (S : ℝ) (_ : 0 < S),
        AlphaSubExpNoiseAssumption (rademacherProdMeasure n S) n (fun i ω ↦ ω i)
          (rademacherScaledMeasure S) S 4 (2 * S) ∧
        ∀ β : EuclideanSpace ℝ (Fin 1),
          let L := olsSpectralNorm X
          let Lbar := residualSqrtSpectralNorm X
          let psiNorm := psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
            (rademacherProdMeasure n S)
          let ε := bootstrapRadius1 1 k 4 c₁ c₂ δ +
            bootstrapRadius2Printed n 1 L Lbar psiNorm 4 c S δ +
            bootstrapRadius3Printed n L 4 c₃ c₄ δ
          let Pjoint : Measure ((Fin n → ℝ) × (Fin k → Fin n → Fin n)) :=
            (rademacherProdMeasure n S).prod
              (uniformOn (Set.univ : Set (Fin k → Fin n → Fin n)))
          δ < Pjoint.real {z : (Fin n → ℝ) × (Fin k → Fin n → Fin n) |
            let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z.1 i
            let y := linearRegressionData X β εVec
            let βHat := olsEstimator X y
            let cRes := (centeredEstimatedResiduals X y).ofLp
            let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
              bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
            ε ≤ wassersteinDist 1 (paramDist X β (rademacherScaledMeasure S))
              (empiricalBootstrapParamDist βStar)} := by
  intro c₁ c₂ c₃ c₄ c hc₁ hc₂ hc₃ hc₄ hc
  let n : ℕ := 10
  let δ : ℝ := min ((2 : ℝ) ^ (-11 : ℤ)) (min c₁ c₃)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hc₁ hc₃)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lt_3c₁ : δ < 3 * c₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ_lt_3c₃ : δ < 3 * c₃ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let X : Matrix (Fin 10) (Fin 1) ℝ := onesColMatrix 10
  have hX : IsUnit (gramMatrix X).det := isUnit_det_gramMatrix_onesColMatrix (by norm_num)
  obtain ⟨hL_pos, hL_le⟩ := olsSpectralNorm_onesColMatrix_le (by norm_num : 0 < 10)
  obtain ⟨hLbar_pos, hLbar_le⟩ := residualSqrtSpectralNorm_onesColMatrix_le (by norm_num : 0 < 10)
  have hsqrt10_L : Real.sqrt 10 * olsSpectralNorm X ≤ 1 := by
    have h1 : Real.sqrt 10 * olsSpectralNorm X ≤ Real.sqrt 10 * (Real.sqrt 10)⁻¹ :=
      mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
    rwa [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))] at h1
  have hsqrt_10_2 : Real.sqrt (((1 : ℝ) + 1) / (10 : ℝ)) ≤ 1 / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog6 : 0 ≤ Real.log (6 * δ⁻¹) := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_lt.le
    linarith
  let C_const : ℝ := max (bootstrapRadius1 1 1 4 c₁ c₂ δ +
    bootstrapRadius3Printed 10 (olsSpectralNorm X) 4 c₃ c₄ δ) 0
  let C_A : ℝ := Real.sqrt 10 * olsSpectralNorm X *
    ((residualSqrtSpectralNorm X / (Real.log 2) ^ (1 / 4 : ℝ) * Real.log (6 * δ⁻¹)) / c) ^
      (1 / 4 : ℝ)
  have hC_const_nn : 0 ≤ C_const := le_max_right _ _
  have hC_A_nn : 0 ≤ C_A := by positivity
  let t : ℕ := Nat.ceil (4 * C_const + 4 * C_A) + 4
  have ht4 : 4 ≤ t := by omega
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht4
  let S : ℝ := (t : ℝ) ^ 4
  have hS_pos : 0 < S := by positivity
  have hA := alphaSubExpNoiseAssumption_rademacher 10 hS_pos (by norm_num : (2 : ℝ) < 4)
  refine ⟨10, 1, by norm_num, by norm_num, δ, ⟨hδ_pos, hδ_lt⟩,
    ⟨hδ_lt_3c₁, hδ_lt_3c₃⟩, X, hX, S, hS_pos, hA, fun β ↦ ?_⟩
  dsimp only
  let L := olsSpectralNorm X
  let Lbar := residualSqrtSpectralNorm X
  let psiNorm := psiOrliczNorm 4 (fun ω : Fin 10 → ℝ ↦ ω ⟨0, by norm_num⟩)
    (rademacherProdMeasure 10 S)
  let ε := bootstrapRadius1 1 1 4 c₁ c₂ δ +
    bootstrapRadius2Printed 10 1 L Lbar psiNorm 4 c S δ +
    bootstrapRadius3Printed 10 L 4 c₃ c₄ δ
  have hpsi_eq : psiNorm = S / (Real.log 2) ^ (1 / 4 : ℝ) :=
    psiOrliczNorm_rademacherProdMeasure 10 (by norm_num) hS_pos.le ⟨0, by norm_num⟩
  have hS_rpow : S ^ (1 / 4 : ℝ) = (t : ℝ) := by
    dsimp only [S]
    rw [show (t : ℝ) ^ 4 = (t : ℝ) ^ (4 : ℝ) by norm_cast,
      ← Real.rpow_mul (Nat.cast_nonneg t), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  have hr2_le : bootstrapRadius2Printed 10 1 L Lbar psiNorm 4 c S δ ≤
      C_A * (t : ℝ) + (1 / 2 : ℝ) * S := by
    rw [bootstrapRadius2Printed_def, hpsi_eq]
    have hterm1 : Real.sqrt 10 * L *
        ((Lbar * (S / (Real.log 2) ^ (1 / 4 : ℝ)) * Real.log (6 * δ⁻¹)) / c) ^ (1 / 4 : ℝ) =
        C_A * (t : ℝ) := by
      have hfactor : (Lbar * (S / (Real.log 2) ^ (1 / 4 : ℝ)) * Real.log (6 * δ⁻¹)) / c =
          ((Lbar / (Real.log 2) ^ (1 / 4 : ℝ) * Real.log (6 * δ⁻¹)) / c) * S := by ring
      rw [hfactor, Real.mul_rpow (by positivity) hS_pos.le, hS_rpow]
      dsimp only [C_A, L, Lbar]
      ring
    have hterm2 : Real.sqrt 10 * L * S * Real.sqrt (((1 : ℝ) + 1) / (10 : ℝ)) ≤
        (1 / 2 : ℝ) * S := by
      calc Real.sqrt 10 * L * S * Real.sqrt (((1 : ℝ) + 1) / (10 : ℝ))
          = (Real.sqrt 10 * L) * Real.sqrt (((1 : ℝ) + 1) / (10 : ℝ)) * S := by ring
        _ ≤ 1 * (1 / 2 : ℝ) * S := by
            gcongr
        _ = (1 / 2 : ℝ) * S := by ring
    linarith
  have hε_lt_S : ε < S := by
    have hceil : 4 * C_const + 4 * C_A ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * C_const + 4 * C_A) ≤ t))
    have hc1 : C_const ≤ (t : ℝ) / 4 := by linarith
    have hc2 : C_A ≤ (t : ℝ) / 4 := by linarith
    have hsum13 : bootstrapRadius1 1 1 4 c₁ c₂ δ + bootstrapRadius3Printed 10 L 4 c₃ c₄ δ ≤
        C_const := le_max_left _ _
    have hpoly : C_const + C_A * (t : ℝ) < (1 / 2 : ℝ) * (t : ℝ) ^ 4 := by
      have hsq1 : C_const + C_A * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [hc1, hc2, htR]
      have ht2 : (16 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htR]
      have ht4_eq : (t : ℝ) ^ 4 = ((t : ℝ) ^ 2) ^ 2 := by ring
      have hsq2 : (t : ℝ) ^ 2 < (1 / 2 : ℝ) * (t : ℝ) ^ 4 := by
        nlinarith only [ht2, ht4_eq]
      exact hsq1.trans_lt hsq2
    have hε_add : ε ≤ C_const + (C_A * (t : ℝ) + (1 / 2 : ℝ) * S) := by
      have hε_eq : ε = (bootstrapRadius1 1 1 4 c₁ c₂ δ +
          bootstrapRadius3Printed 10 L 4 c₃ c₄ δ) +
          bootstrapRadius2Printed 10 1 L Lbar psiNorm 4 c S δ := by
        dsimp only [ε]
        ring
      rw [hε_eq]
      exact add_le_add hsum13 hr2_le
    calc ε ≤ C_const + (C_A * (t : ℝ) + (1 / 2 : ℝ) * S) := hε_add
      _ = (C_const + C_A * (t : ℝ)) + (1 / 2 : ℝ) * S := by ring
      _ < (1 / 2 : ℝ) * S + (1 / 2 : ℝ) * S := by
          dsimp only [S] at hpoly ⊢
          linarith only [hpoly]
      _ = S := by ring
  let ν : Measure (Fin 1 → Fin 10 → Fin 10) :=
    uniformOn (Set.univ : Set (Fin 1 → Fin 10 → Fin 10))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let E_all : Set (Fin 10 → ℝ) := {ω : Fin 10 → ℝ | ∀ i : Fin 10, ω i = S}
  have hprob_eq : ((rademacherProdMeasure 10 S).prod ν).real (E_all ×ˢ Set.univ) =
      (1 / 2 : ℝ) ^ 10 := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      rademacherProdMeasure_all_pos 10 hS_pos]
  have hδ_lt_prob : δ < (1 / 2 : ℝ) ^ 10 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hF_ae : ∀ᵐ x ∂(rademacherScaledMeasure S), |x| ≤ S := by
    rw [ae_iff, rademacherScaledMeasure_def]
    have hphi : Measurable (fun x : ℝ ↦ S * x) := (continuous_const_mul S).measurable
    have hset : {a : ℝ | ¬ |a| ≤ S} = {a : ℝ | |a| ≤ S}ᶜ := rfl
    rw [hset, Measure.map_apply hphi
      (measurableSet_le continuous_abs.measurable measurable_const).compl]
    have hc : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1}ᶜ) = 0 := by
      rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
      simp
    refine measure_mono_null (t := {(-1 : ℝ), 1}ᶜ) (fun x hx ↦ ?_) hc
    intro hx2
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred, not_le] at hx
    rcases hx2 with rfl | rfl <;> simp [abs_of_pos hS_pos] at hx
  have hPhi_mom1 : TauCeti.HasFiniteMoment 1 (paramDist X β (rademacherScaledMeasure S)) :=
    paramDist_onesColMatrix_hasFiniteMoment (by norm_num) β hS_pos.le hF_ae
  have hPhi_prob : IsProbabilityMeasure (paramDist X β (rademacherScaledMeasure S)) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin 10) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hPhi_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (paramDist X β (rademacherScaledMeasure S)) :=
    hPhi_mom1.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := (1 : ℝ≥0))
      fun u v ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0)
  have hPhi_mean : ∫ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0
      ∂(paramDist X β (rademacherScaledMeasure S)) = β.ofLp 0 := by
    refine integral_paramDist_affine_eq X β (integrable_id_rademacherScaledMeasure S)
      (integral_id_rademacherScaledMeasure S) (fun x ↦ x.ofLp 0)
      (WithLp.toLp 2 fun _ ↦ 1) fun d ↦ ?_
    simp [dotProduct]
  have hsub : E_all ×ˢ (Set.univ : Set (Fin 1 → Fin 10 → Fin 10)) ⊆
      {z : (Fin 10 → ℝ) × (Fin 1 → Fin 10 → Fin 10) |
        let εVec : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun i ↦ z.1 i
        let y := linearRegressionData X β εVec
        let βHat := olsEstimator X y
        let cRes := (centeredEstimatedResiduals X y).ofLp
        let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun j ↦
          bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
        ε ≤ wassersteinDist 1 (paramDist X β (rademacherScaledMeasure S))
          (empiricalBootstrapParamDist βStar)} := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hz1, _⟩
    have hz1' : ∀ i : Fin 10, z.1 i = S := hz1
    simp only [Set.mem_ofPred]
    let εVec : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun i ↦ z.1 i
    let y := linearRegressionData X β εVec
    let βHat := olsEstimator X y
    let cRes := (centeredEstimatedResiduals X y).ofLp
    let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun j ↦
      bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
    have hcRes_zero : ∀ i : Fin 10, cRes i = 0 := fun i ↦ by
      dsimp only [cRes, y]
      rw [centeredEstimatedResiduals_onesColMatrix (by norm_num : 0 < 10) β εVec i]
      have hmean : vectorMean εVec = S := by
        rw [vectorMean_def]
        have hsum : ∑ j : Fin 10, εVec.ofLp j = 10 * S := by
          calc ∑ j : Fin 10, εVec.ofLp j = ∑ _j : Fin 10, S :=
                Finset.sum_congr rfl fun j _ ↦ by simpa [εVec] using hz1' j
            _ = 10 * S := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        ring
      have hi : εVec.ofLp i = S := by simpa [εVec] using hz1' i
      rw [hi, hmean, sub_self]
    have hβStar_eq : ∀ j : Fin 1, βStar j = βHat := fun j ↦ by
      dsimp only [βStar]
      rw [bootstrapParamEstimate_def, bootstrapData_def,
        olsEstimator_linearRegressionData hX]
      have hεStar : (WithLp.toLp 2 fun i : Fin 10 ↦ cRes (z.2 j i)) = 0 := by
        ext i; simp [hcRes_zero]
      rw [hεStar, map_zero, add_zero]
    have hboot_dirac : empiricalBootstrapParamDist βStar = Measure.dirac βHat := by
      ext s hs
      rw [empiricalBootstrapParamDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
        Measure.dirac_apply' _ hs]
      simp [hβStar_eq]
    have hfin : TauCeti.wassersteinEDist 1
        (paramDist X β (rademacherScaledMeasure S)) (Measure.dirac βHat) ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hPhi_mom1).mp (TauCeti.hasFiniteMoment_dirac 1 βHat)
    have hboot_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
        (Measure.dirac βHat) := integrable_dirac (by simp)
    have hkr := le_wassersteinDist_one_finOne
      (paramDist X β (rademacherScaledMeasure S)) (Measure.dirac βHat)
      hPhi_int hboot_int hfin
    rw [hPhi_mean, integral_dirac] at hkr
    have hβHat0 : βHat.ofLp 0 = β.ofLp 0 + S := by
      dsimp only [βHat, y]
      rw [olsEstimator_onesColMatrix (by norm_num : 0 < 10)]
      have hsum : ∑ j : Fin 10, εVec.ofLp j = 10 * S := by
        calc ∑ j : Fin 10, εVec.ofLp j = ∑ _j : Fin 10, S :=
              Finset.sum_congr rfl fun j _ ↦ by simpa [εVec] using hz1' j
          _ = 10 * S := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      ring
    have hdiff : |β.ofLp 0 - βHat.ofLp 0| = S := by
      rw [hβHat0, show β.ofLp 0 - (β.ofLp 0 + S) = -S by ring, abs_neg, abs_of_pos hS_pos]
    rw [hboot_dirac]
    exact hε_lt_S.le.trans (hdiff.symm.trans_le hkr)
  exact hδ_lt_prob.trans_le (hprob_eq ▸ measureReal_mono hsub)

/-! ### Chebyshev Bootstrap Concentration Helper for Repaired Theorem 1 -/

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

private lemma uniformOn_bootstrap_sum_tail_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin n → ℝ) (hsum0 : ∑ r : Fin n, f r = 0) (hbnd : ∀ r : Fin n, |f r| ≤ 2)
    {t : ℝ} (ht : 0 < t) :
    (uniformOn (Set.univ : Set (Fin k → Fin n → Fin n))).real
      {b | t ≤ |(k * n : ℝ)⁻¹ * ∑ j : Fin k, ∑ i : Fin n, f (b j i)|} ≤
      4 / ((k : ℝ) * (n : ℝ) * t ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let ν : Measure (Fin k → Fin n → Fin n) := uniformOn (Set.univ : Set (Fin k → Fin n → Fin n))
  let μ₀ : Measure (Fin n) := uniformOn (Set.univ : Set (Fin n))
  let π : Measure (Fin k × Fin n → Fin n) := Measure.pi fun _ : Fin k × Fin n ↦ μ₀
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let e : (Fin k × Fin n → Fin n) → (Fin k → Fin n → Fin n) := fun g j i ↦ g (j, i)
  have he_meas : Measurable e :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have he_map : π.map e = ν := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply he_meas (measurableSet_singleton b)]
    have hpre : e ⁻¹' {b} = Set.univ.pi fun p : Fin k × Fin n ↦ {b p.1 p.2} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
        true_implies, e]
      constructor
      · intro h p; exact congr_fun (congr_fun h p.1) p.2
      · intro h; funext j i; exact h (j, i)
    rw [hpre, Measure.pi_pi]
    have hμ₀_atom : ∀ r : Fin n, μ₀ {r} = (n : ℝ≥0∞)⁻¹ := fun r ↦ by
      dsimp only [μ₀]
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, div_eq_mul_inv, one_mul]
    simp_rw [hμ₀_atom]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    dsimp only [ν]
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n k, div_eq_mul_inv, one_mul,
      Nat.cast_pow, ENNReal.inv_pow]
  have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by positivity
  have hpre_eq :
      {b : Fin k → Fin n → Fin n |
        t ≤ |(k * n : ℝ)⁻¹ * ∑ j : Fin k, ∑ i : Fin n, f (b j i)|} =
        {b | (k : ℝ) * (n : ℝ) * t ≤ |∑ j : Fin k, ∑ i : Fin n, f (b j i)|} := by
    ext b
    simp only [Set.mem_ofPred]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hkn_pos), ← div_eq_inv_mul, le_div_iff₀' hkn_pos]
  let S : (Fin k × Fin n → Fin n) → ℝ := fun g ↦ ∑ p : Fin k × Fin n, f (g p)
  have hcoord_memLp : ∀ p : Fin k × Fin n, MemLp (fun g : Fin k × Fin n → Fin n ↦ f (g p)) 2 π :=
    fun p ↦ (memLp_const (2 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun g ↦ by simpa [Real.norm_eq_abs] using hbnd (g p))
  have hS_memLp : MemLp S 2 π :=
    memLp_finsetSum Finset.univ fun p _ ↦ hcoord_memLp p
  have hcoord_mean : ∀ p : Fin k × Fin n,
      ∫ g : Fin k × Fin n → Fin n, f (g p) ∂π = 0 := fun p ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k × Fin n ↦ μ₀) p
    have hmap_int : ∫ g : Fin k × Fin n → Fin n, f (g p) ∂π = ∫ r : Fin n, f r ∂μ₀ := by
      calc ∫ g, f (g p) ∂π = ∫ r, f r ∂(π.map fun g ↦ g p) :=
            (integral_map (measurable_pi_apply p).aemeasurable
              (Measurable.of_discrete.aestronglyMeasurable)).symm
        _ = ∫ r, f r ∂μ₀ := by rw [hmp.map_eq]
    rw [hmap_int, integral_fintype (Integrable.of_finite)]
    have hμ₀_real : ∀ r : Fin n, μ₀.real {r} = (n : ℝ)⁻¹ := fun r ↦ by
      dsimp only [μ₀]
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
    simp_rw [hμ₀_real, smul_eq_mul, ← Finset.mul_sum, hsum0, mul_zero]
  have hS_mean : π[S] = 0 := by
    have hint_sum : π[S] = ∑ p : Fin k × Fin n, ∫ g, f (g p) ∂π :=
      integral_finset_sum_aux Finset.univ fun p _ ↦ (hcoord_memLp p).integrable one_le_two
    simp_rw [hint_sum, hcoord_mean, Finset.sum_const_zero]
  have hf_memLp : MemLp f 2 μ₀ :=
    (memLp_const (2 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun r ↦ by simpa [Real.norm_eq_abs] using hbnd r)
  have hf_var : variance f μ₀ ≤ 4 := by
    have h := variance_le_sq_of_bounded (μ := μ₀) (a := -2) (b := 2)
      (ae_of_all _ fun r ↦ abs_le.mp (hbnd r)) Measurable.of_discrete.aemeasurable
    norm_num at h
    exact h
  have hS_var : variance S π ≤ 4 * ((k : ℝ) * (n : ℝ)) := by
    have hpi := variance_sum_pi (μ := fun _ : Fin k × Fin n ↦ μ₀)
      (X := fun _ r ↦ f r) (fun _ ↦ hf_memLp)
    have hS_eq : (∑ p : Fin k × Fin n, fun g : Fin k × Fin n → Fin n ↦ f (g p)) = S := by
      ext g; simp [S]
    rw [hS_eq] at hpi
    rw [hpi]
    calc ∑ _p : Fin k × Fin n, variance f μ₀
        ≤ ∑ _p : Fin k × Fin n, (4 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hf_var
      _ = ((k * n : ℕ) : ℝ) * 4 := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * ((k : ℝ) * (n : ℝ)) := by push_cast; ring
  have hcheb := meas_ge_le_variance_div_sq hS_memLp (mul_pos hkn_pos ht)
  rw [hS_mean] at hcheb
  simp only [sub_zero] at hcheb
  have hreal_pi : π.real {g | (k : ℝ) * (n : ℝ) * t ≤ |S g|} ≤
      4 / ((k : ℝ) * (n : ℝ) * t ^ 2) := by
    have hden_pos : 0 < ((k : ℝ) * (n : ℝ) * t) ^ 2 := by positivity
    calc π.real {g | (k : ℝ) * (n : ℝ) * t ≤ |S g|}
        ≤ (ENNReal.ofReal (variance S π / ((k : ℝ) * (n : ℝ) * t) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance S π / ((k : ℝ) * (n : ℝ) * t) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) hden_pos.le)
      _ ≤ (4 * ((k : ℝ) * (n : ℝ))) / ((k : ℝ) * (n : ℝ) * t) ^ 2 := by gcongr
      _ = 4 / ((k : ℝ) * (n : ℝ) * t ^ 2) := by
          field_simp [hkn_pos.ne', ht.ne']
  have hpre_map : ν.real {b | (k : ℝ) * (n : ℝ) * t ≤ |∑ j : Fin k, ∑ i : Fin n, f (b j i)|} =
      π.real {g | (k : ℝ) * (n : ℝ) * t ≤ |S g|} := by
    rw [← he_map, measureReal_def, measureReal_def,
      Measure.map_apply he_meas (Set.toFinite _).measurableSet]
    congr 2
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred, S, e, Fintype.sum_prod_type]
  simpa only [ν, hpre_eq, hpre_map] using hreal_pi

private lemma rademacherScaledMeasure_ae_abs_le {S : ℝ} (hS : 0 ≤ S) :
    ∀ᵐ x ∂(rademacherScaledMeasure S), |x| ≤ S := by
  rw [ae_iff, rademacherScaledMeasure_def]
  have hphi : Measurable (fun x : ℝ ↦ S * x) := (continuous_const_mul S).measurable
  have hset : {a : ℝ | ¬ |a| ≤ S} = {a : ℝ | |a| ≤ S}ᶜ := rfl
  rw [hset, Measure.map_apply hphi
    (measurableSet_le continuous_abs.measurable measurable_const).compl]
  have hc : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1}ᶜ) = 0 := by
    rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
    simp
  refine measure_mono_null (t := {(-1 : ℝ), 1}ᶜ) (fun x hx ↦ ?_) hc
  intro hx2
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred, not_le] at hx
  rcases hx2 with rfl | rfl <;> simp [abs_of_nonneg hS] at hx

private lemma empiricalBootstrapParamDist_hasFiniteMoment_one {p k : ℕ} (hk : 0 < k)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasFiniteMoment 1 (empiricalBootstrapParamDist βStar) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hboot_ae : ∀ᵐ x ∂(empiricalBootstrapParamDist βStar),
      x ∈ (Finset.univ.image βStar : Finset (EuclideanSpace ℝ (Fin p))) := by
    rw [ae_iff, empiricalBootstrapParamDist_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply (by measurability)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    simp only [Set.mem_ofPred_eq, Finset.mem_image] at hmem
    exact hmem ⟨j, Finset.mem_univ j, rfl⟩
  have : IsProbabilityMeasure (empiricalBootstrapParamDist βStar) := by
    rw [empiricalBootstrapParamDist_def]; infer_instance
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin p)) hboot_ae

/-! ### Case 2 Disproof of Theorem 1 With Repaired Radii -/

/-- Case 2 disproof of Theorem 1 (`\label{thm:mainconcbound}`, lines 281–297) even after repairing
the typos in the second and third unnumbered displays (lines 289 and 290–293, yielding
`bootstrapRadius1 + bootstrapRadius2 + bootstrapRadius3`): for fixed dimension $p = 1$ and unit
Rademacher residuals ($F = \text{rademacherScaledMeasure } 1, \sigma = 1, \alpha = 4, K = 2$), for
for every choice of positive constants $c_1, c_2, c_3, c_4, c$ and sufficiently large
$w \in \mathbb{N}$ with $n = 32 w^8, k = w^{12}, \delta = \exp(-w^4) \in (0, 1)$ (satisfying
$\delta < 3c_1, \delta < 3c_3$, and the large-sample branches $\ln(3c_1\delta^{-1})/c_2 \le k$ and
$\ln(3c_3\delta^{-1})/c_4 \le n$), and $X = \mathbf{1}_n$, the estimation-center bias
$\|\hat{\beta}_n - \beta\|_2$ causes
$$P\left(d_1(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon_1 + \epsilon_2 + \epsilon_3\right)
  > \delta$$
for every true parameter $\beta \in \mathbb{R}^1$. -/
theorem refute_thm_mainconcbound_repaired :
    ∀ c₁ c₂ c₃ c₄ c : ℝ, 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < c₄ → 0 < c →
      ∃ (n k : ℕ) (hn : 0 < n) (_ : 0 < k)
        (δ : ℝ) (_ : δ ∈ Set.Ioo (0 : ℝ) 1)
        (_ : δ < 3 * c₁ ∧ δ < 3 * c₃)
        (_ : Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) ∧
          Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ))
        (X : Matrix (Fin n) (Fin 1) ℝ) (_ : IsUnit (gramMatrix X).det),
        AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
          (rademacherScaledMeasure 1) 1 4 2 ∧
        ∀ β : EuclideanSpace ℝ (Fin 1),
          let L := olsSpectralNorm X
          let Lbar := residualSqrtSpectralNorm X
          let psiNorm := psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
            (rademacherProdMeasure n 1)
          let ε := bootstrapRadius1 1 k 4 c₁ c₂ δ +
            bootstrapRadius2 n 1 L Lbar psiNorm 4 c 1 δ +
            bootstrapRadius3 n L 4 c₃ c₄ δ
          let Pjoint : Measure ((Fin n → ℝ) × (Fin k → Fin n → Fin n)) :=
            (rademacherProdMeasure n 1).prod
              (uniformOn (Set.univ : Set (Fin k → Fin n → Fin n)))
          δ < Pjoint.real {z : (Fin n → ℝ) × (Fin k → Fin n → Fin n) |
            let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z.1 i
            let y := linearRegressionData X β εVec
            let βHat := olsEstimator X y
            let cRes := (centeredEstimatedResiduals X y).ofLp
            let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
              bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
            ε ≤ wassersteinDist 1 (paramDist X β (rademacherScaledMeasure 1))
              (empiricalBootstrapParamDist βStar)} := by
  intro c₁ c₂ c₃ c₄ c hc₁ hc₂ hc₃ hc₄ hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B₁ : ℝ := (max (Real.log (3 * c₁)) 0 + 1) / c₂
  let B₂ : ℝ := (Real.log 2) ^ (-(1 / 4 : ℝ)) * ((max (Real.log 6) 0 + 1) / c) ^ (1 / 4 : ℝ)
  let B₃ : ℝ := (max (Real.log (3 * c₃)) 0 + 1) / c₄
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have hB₃_nn : 0 ≤ B₃ := by positivity
  let A_tot : ℝ := Real.sqrt B₁ + (1 / 4 : ℝ) * B₂ + 1 / 4 + B₃ / 32
  have hA_tot_nn : 0 ≤ A_tot := by positivity
  let K₀ : ℝ := max (max (-Real.log (3 * c₁)) (-Real.log (3 * c₃))) 0 + 1
  let w : ℕ := Nat.ceil (max (32 * A_tot) (max B₁ (max B₃ K₀))) + 6
  have hw6 : 6 ≤ w := by omega
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hwR : (6 : ℝ) ≤ w := by exact_mod_cast hw6
  let v : ℕ := w ^ 2
  have hv36 : 36 ≤ v := by dsimp [v]; nlinarith only [hw6]
  have hv1 : 1 ≤ v := by omega
  have hv4 : 1 ≤ v ^ 4 := Nat.one_le_pow 4 v hv1
  have hv_pos : (0 : ℝ) < v := by positivity
  let m : ℕ := 16 * v ^ 4
  let n : ℕ := 2 * m
  let r : ℕ := v ^ 3
  let k : ℕ := v ^ 6
  have hm16 : 16 ≤ m := by dsimp [m]; omega
  have hr_le : r ≤ m / 4 := by
    have hpow34 : v ^ 3 ≤ v ^ 4 := Nat.pow_le_pow_right hv1 (by norm_num)
    have h4r : 4 * r ≤ m := by dsimp [m, r]; omega
    omega
  have hn_pos : 0 < n := by dsimp [n, m]; positivity
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hnR_eq : (n : ℝ) = 32 * (w : ℝ) ^ 8 := by dsimp [n, m, v]; push_cast; ring
  have hkR_eq : (k : ℝ) = (w : ℝ) ^ 12 := by dsimp [k, v]; push_cast; ring
  have hvR_eq : (v : ℝ) = (w : ℝ) ^ 2 := by dsimp [v]; push_cast; rfl
  let δ : ℝ := Real.exp (-((w : ℝ) ^ 4))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt : δ < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < (w : ℝ) ^ 4 := by positivity
    linarith only [this]
  let X : Matrix (Fin n) (Fin 1) ℝ := onesColMatrix n
  have hX : IsUnit (gramMatrix X).det := isUnit_det_gramMatrix_onesColMatrix hn_pos
  have hA : AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
      (rademacherScaledMeasure 1) 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher n zero_lt_one (by norm_num)
  obtain ⟨_hL_pos, hL_le⟩ := olsSpectralNorm_onesColMatrix_le hn_pos
  obtain ⟨_hLbar_pos, hLbar_le⟩ := residualSqrtSpectralNorm_onesColMatrix_le hn_pos
  have hsqrt_L : Real.sqrt n * olsSpectralNorm X ≤ 1 := by
    calc Real.sqrt n * olsSpectralNorm X
        ≤ Real.sqrt n * (Real.sqrt n)⁻¹ := mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn_pos))
  have hLbar_w : residualSqrtSpectralNorm X ≤ 1 / (4 * (w : ℝ) ^ 4) := by
    have h2n : 2 / (n : ℝ) = (1 / (4 * (w : ℝ) ^ 4)) ^ 2 := by
      rw [hnR_eq]
      field_simp [hw_pos.ne']
      ring
    exact hLbar_le.trans_eq (by rw [h2n, Real.sqrt_sq (by positivity)])
  have hsqrt_2n : Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) ≤ 1 / (4 * (w : ℝ) ^ 4) := by
    have h2n : (((1 : ℝ) + 1) / (n : ℝ)) = (1 / (4 * (w : ℝ) ^ 4)) ^ 2 := by
      rw [hnR_eq]
      field_simp [hw_pos.ne']
      ring
    rw [h2n, Real.sqrt_sq (by positivity)]
  have hw_ceil : max (32 * A_tot) (max B₁ (max B₃ K₀)) ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ w))
  have hB₁_w : B₁ ≤ (w : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hw_ceil)
  have hB₃_w : B₃ ≤ (w : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw_ceil))
  have hK₀_w : K₀ ≤ (w : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hw_ceil))
  have hw4_ge_w : (w : ℝ) ≤ (w : ℝ) ^ 4 :=
    le_self_pow₀ (by linarith only [hwR]) (by norm_num)
  have hlog_inv : Real.log δ⁻¹ = (w : ℝ) ^ 4 := by
    rw [show δ⁻¹ = Real.exp ((w : ℝ) ^ 4) by simp [δ, Real.exp_neg], Real.log_exp]
  have hlog1_ge1 : 1 ≤ Real.log (3 * c₁ * δ⁻¹) := by
    rw [Real.log_mul (by positivity) (inv_ne_zero hδ_pos.ne'), hlog_inv]
    have hm1 := le_max_left (-Real.log (3 * c₁)) (-Real.log (3 * c₃))
    have hm2 := le_max_left (max (-Real.log (3 * c₁)) (-Real.log (3 * c₃))) 0
    have h1 : -Real.log (3 * c₁) + 1 ≤ K₀ := by dsimp [K₀]; linarith only [hm1, hm2]
    linarith only [h1, hK₀_w, hw4_ge_w]
  have hlog1_pos : 0 ≤ Real.log (3 * c₁ * δ⁻¹) := by linarith only [hlog1_ge1]
  have hδ_lt_3c₁ : δ < 3 * c₁ := by
    have hlt1 : 1 < 3 * c₁ * δ⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 3 * c₁ * δ⁻¹), Real.one_lt_exp_iff]
      linarith only [hlog1_ge1]
    rw [← div_eq_mul_inv] at hlt1
    exact (one_lt_div hδ_pos).mp hlt1
  have hlog1_le : Real.log (3 * c₁ * δ⁻¹) ≤ (c₂ * B₁) * (w : ℝ) ^ 4 := by
    rw [Real.log_mul (by positivity) (inv_ne_zero hδ_pos.ne'), hlog_inv]
    have h1 : Real.log (3 * c₁) ≤ max (Real.log (3 * c₁)) 0 := le_max_left _ _
    have h1w : (1 : ℝ) ≤ (w : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hwR])
    have hc2B : c₂ * B₁ = max (Real.log (3 * c₁)) 0 + 1 := by
      dsimp [B₁]; field_simp [hc₂.ne']
    rw [hc2B]
    nlinarith only [h1, h1w, le_max_right (Real.log (3 * c₁)) 0]
  have hlog6_le : Real.log (6 * δ⁻¹) ≤ (max (Real.log 6) 0 + 1) * (w : ℝ) ^ 4 := by
    rw [Real.log_mul (by norm_num) (inv_ne_zero hδ_pos.ne'), hlog_inv]
    have h1 : Real.log 6 ≤ max (Real.log 6) 0 := le_max_left _ _
    have h1w : (1 : ℝ) ≤ (w : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hwR])
    nlinarith only [h1, h1w, le_max_right (Real.log 6) 0]
  have hlog3_ge1 : 1 ≤ Real.log (3 * c₃ * δ⁻¹) := by
    rw [Real.log_mul (by positivity) (inv_ne_zero hδ_pos.ne'), hlog_inv]
    have hm1 := le_max_right (-Real.log (3 * c₁)) (-Real.log (3 * c₃))
    have hm2 := le_max_left (max (-Real.log (3 * c₁)) (-Real.log (3 * c₃))) 0
    have h1 : -Real.log (3 * c₃) + 1 ≤ K₀ := by dsimp [K₀]; linarith only [hm1, hm2]
    linarith only [h1, hK₀_w, hw4_ge_w]
  have hlog3_pos : 0 ≤ Real.log (3 * c₃ * δ⁻¹) := by linarith only [hlog3_ge1]
  have hδ_lt_3c₃ : δ < 3 * c₃ := by
    have hlt1 : 1 < 3 * c₃ * δ⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 3 * c₃ * δ⁻¹), Real.one_lt_exp_iff]
      linarith only [hlog3_ge1]
    rw [← div_eq_mul_inv] at hlt1
    exact (one_lt_div hδ_pos).mp hlt1
  have hlog3_le : Real.log (3 * c₃ * δ⁻¹) ≤ (c₄ * B₃) * (w : ℝ) ^ 4 := by
    rw [Real.log_mul (by positivity) (inv_ne_zero hδ_pos.ne'), hlog_inv]
    have h1 : Real.log (3 * c₃) ≤ max (Real.log (3 * c₃)) 0 := le_max_left _ _
    have h1w : (1 : ℝ) ≤ (w : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hwR])
    have hc4B : c₄ * B₃ = max (Real.log (3 * c₃)) 0 + 1 := by
      dsimp [B₃]; field_simp [hc₄.ne']
    rw [hc4B]
    nlinarith only [h1, h1w, le_max_right (Real.log (3 * c₃)) 0]
  have hbr1 : Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) := by
    rw [hkR_eq, div_le_iff₀ hc₂, mul_comm _ c₂]
    calc Real.log (3 * c₁ * δ⁻¹) ≤ c₂ * B₁ * (w : ℝ) ^ 4 := hlog1_le
      _ ≤ c₂ * (w : ℝ) * (w : ℝ) ^ 4 := by gcongr
      _ = c₂ * (w : ℝ) ^ 5 := by ring
      _ ≤ c₂ * (w : ℝ) ^ 12 := by
          refine mul_le_mul_of_nonneg_left ?_ hc₂.le
          exact pow_le_pow_right₀ (by linarith only [hwR]) (by omega)
  have hbr3 : Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) := by
    rw [hnR_eq, div_le_iff₀ hc₄, mul_comm _ c₄]
    calc Real.log (3 * c₃ * δ⁻¹) ≤ c₄ * B₃ * (w : ℝ) ^ 4 := hlog3_le
      _ ≤ c₄ * (w : ℝ) * (w : ℝ) ^ 4 := by gcongr
      _ = c₄ * (w : ℝ) ^ 5 := by ring
      _ ≤ c₄ * (32 * (w : ℝ) ^ 8) := by
          refine mul_le_mul_of_nonneg_left ?_ hc₄.le
          have : (w : ℝ) ^ 5 ≤ (w : ℝ) ^ 8 :=
            pow_le_pow_right₀ (by linarith only [hwR]) (by omega)
          linarith only [this, show (0 : ℝ) ≤ (w : ℝ) ^ 8 by positivity]
  have hε₁_le : bootstrapRadius1 1 k 4 c₁ c₂ δ ≤ Real.sqrt B₁ / (w : ℝ) ^ 4 := by
    rw [bootstrapRadius1_def, ite_eq_left hbr1]
    simp only [show max 1 2 = 2 by norm_num, Nat.cast_ofNat]
    have harg_le : Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ)) ≤ B₁ / (w : ℝ) ^ 8 := by
      rw [hkR_eq]
      calc Real.log (3 * c₁ * δ⁻¹) / (c₂ * (w : ℝ) ^ 12)
          ≤ (c₂ * B₁ * (w : ℝ) ^ 4) / (c₂ * (w : ℝ) ^ 12) :=
            div_le_div_of_nonneg_right hlog1_le (by positivity)
        _ = B₁ / (w : ℝ) ^ 8 := by field_simp [hc₂.ne', hw_pos.ne']
    have hrpow : (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / (2 : ℝ)) ≤
        (B₁ / (w : ℝ) ^ 8) ^ (1 / (2 : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg hlog1_pos (by positivity)) harg_le (by norm_num)
    have hsqrt_eq : (B₁ / (w : ℝ) ^ 8) ^ (1 / (2 : ℝ)) = Real.sqrt B₁ / (w : ℝ) ^ 4 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hB₁_nn,
        show (w : ℝ) ^ 8 = ((w : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    exact hrpow.trans_eq hsqrt_eq
  have hε₂_le : bootstrapRadius2 n 1 (olsSpectralNorm X) (residualSqrtSpectralNorm X)
      (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) (rademacherProdMeasure n 1))
      4 c 1 δ ≤ ((1 / 4 : ℝ) * B₂ + 1 / 4) / (w : ℝ) ^ 3 := by
    have hpsi : psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) (rademacherProdMeasure n 1) =
        (Real.log 2) ^ (-(1 / 4 : ℝ)) := by
      rw [psiOrliczNorm_rademacherProdMeasure n (by norm_num) zero_le_one ⟨0, hn_pos⟩,
        one_div, Real.rpow_neg hlog2.le]
    rw [bootstrapRadius2_def, hpsi, Nat.cast_one]
    have hlog6_nn : 0 ≤ Real.log (6 * δ⁻¹) := Real.log_nonneg (by
      have : 1 ≤ δ⁻¹ := one_le_inv₀ hδ_pos |>.mpr hδ_lt.le
      linarith only [this])
    have hlog_pow : (Real.log (6 * δ⁻¹) / c) ^ (1 / 4 : ℝ) ≤
        ((max (Real.log 6) 0 + 1) / c) ^ (1 / 4 : ℝ) * (w : ℝ) := by
      have hdiv : Real.log (6 * δ⁻¹) / c ≤ ((max (Real.log 6) 0 + 1) / c) * (w : ℝ) ^ 4 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlog6_le hc.le
      calc (Real.log (6 * δ⁻¹) / c) ^ (1 / 4 : ℝ)
          ≤ (((max (Real.log 6) 0 + 1) / c) * (w : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hlog6_nn hc.le) hdiv (by norm_num)
        _ = ((max (Real.log 6) 0 + 1) / c) ^ (1 / 4 : ℝ) * ((w : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            norm_cast
        _ = ((max (Real.log 6) 0 + 1) / c) ^ (1 / 4 : ℝ) * (w : ℝ) := by
            rw [← Real.rpow_mul hw_pos.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
    have hterm1 : Real.sqrt n * olsSpectralNorm X *
        (residualSqrtSpectralNorm X * (Real.log 2) ^ (-(1 / 4 : ℝ)) *
          (Real.log (6 * δ⁻¹) / c) ^ (1 / 4 : ℝ)) ≤ ((1 / 4 : ℝ) * B₂) / (w : ℝ) ^ 3 := by
      have h_pow_nn : 0 ≤ (Real.log (6 * δ⁻¹) / c) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (div_nonneg hlog6_nn hc.le) _
      have h_l2_nn : 0 ≤ (Real.log 2) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hlog2.le _
      calc Real.sqrt n * olsSpectralNorm X *
            (residualSqrtSpectralNorm X * (Real.log 2) ^ (-(1 / 4 : ℝ)) *
              (Real.log (6 * δ⁻¹) / c) ^ (1 / 4 : ℝ))
          ≤ 1 * ((1 / (4 * (w : ℝ) ^ 4)) * (Real.log 2) ^ (-(1 / 4 : ℝ)) *
              (((max (Real.log 6) 0 + 1) / c) ^ (1 / 4 : ℝ) * (w : ℝ))) := by
            refine mul_le_mul hsqrt_L ?_
              (mul_nonneg (mul_nonneg _hLbar_pos.le h_l2_nn) h_pow_nn) zero_le_one
            refine mul_le_mul (mul_le_mul_of_nonneg_right hLbar_w h_l2_nn) hlog_pow
              h_pow_nn (by positivity)
        _ = ((1 / 4 : ℝ) * B₂) / (w : ℝ) ^ 3 := by
            dsimp only [B₂]
            field_simp [hw_pos.ne']
    have hterm2 : Real.sqrt n * olsSpectralNorm X * 1 *
        Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) ≤ (1 / 4 : ℝ) / (w : ℝ) ^ 3 := by
      calc Real.sqrt n * olsSpectralNorm X * 1 * Real.sqrt (((1 : ℝ) + 1) / (n : ℝ))
          ≤ 1 * 1 * (1 / (4 * (w : ℝ) ^ 4)) := by gcongr
        _ ≤ (1 / 4 : ℝ) / (w : ℝ) ^ 3 := by
            have hw1 : (1 : ℝ) ≤ w := by linarith only [hwR]
            have hw4 : (w : ℝ) ^ 3 ≤ (w : ℝ) ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
            rw [one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith only [hw4]
    exact (add_le_add hterm1 hterm2).trans_eq (by ring)
  have hε₃_le : bootstrapRadius3 n (olsSpectralNorm X) 4 c₃ c₄ δ ≤ (B₃ / 32) / (w : ℝ) ^ 4 := by
    rw [bootstrapRadius3_def, ite_eq_left hbr3]
    calc Real.sqrt n * olsSpectralNorm X * (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ)))
        ≤ 1 * ((c₄ * B₃ * (w : ℝ) ^ 4) / (c₄ * (32 * (w : ℝ) ^ 8))) := by
          refine mul_le_mul hsqrt_L ?_ (div_nonneg hlog3_pos (by positivity)) zero_le_one
          rw [hnR_eq]
          exact div_le_div_of_nonneg_right hlog3_le (by positivity)
      _ = (B₃ / 32) / (w : ℝ) ^ 4 := by field_simp [hc₄.ne', hw_pos.ne']
  have hε_lt_gap :
      bootstrapRadius1 1 k 4 c₁ c₂ δ +
        bootstrapRadius2 n 1 (olsSpectralNorm X) (residualSqrtSpectralNorm X)
          (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) (rademacherProdMeasure n 1))
          4 c 1 δ +
        bootstrapRadius3 n (olsSpectralNorm X) 4 c₃ c₄ δ < 1 / (32 * (v : ℝ)) := by
    have h1w : (1 : ℝ) ≤ (w : ℝ) := by linarith only [hwR]
    have hw34 : ∀ a : ℝ, 0 ≤ a → a / (w : ℝ) ^ 4 ≤ a / (w : ℝ) ^ 3 := fun a ha ↦ by
      have hw4 : (w : ℝ) ^ 3 ≤ (w : ℝ) ^ 4 := pow_le_pow_right₀ h1w (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hw4 ha
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hmul]
    have hε_bound :
        bootstrapRadius1 1 k 4 c₁ c₂ δ +
          bootstrapRadius2 n 1 (olsSpectralNorm X) (residualSqrtSpectralNorm X)
            (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) (rademacherProdMeasure n 1))
            4 c 1 δ +
          bootstrapRadius3 n (olsSpectralNorm X) 4 c₃ c₄ δ ≤ A_tot / (w : ℝ) ^ 3 := by
      have h1' := hε₁_le.trans (hw34 (Real.sqrt B₁) (Real.sqrt_nonneg _))
      have h3' := hε₃_le.trans (hw34 (B₃ / 32) (by positivity))
      exact (add_le_add (add_le_add h1' hε₂_le) h3').trans_eq (by dsimp only [A_tot]; ring)
    have hA_w : 32 * A_tot < (w : ℝ) := by
      have h32 : 32 * A_tot ≤ max (32 * A_tot) (max B₁ (max B₃ K₀)) := le_max_left _ _
      have hceil_lt : max (32 * A_tot) (max B₁ (max B₃ K₀)) < (w : ℝ) := by
        have := Nat.le_ceil (max (32 * A_tot) (max B₁ (max B₃ K₀)))
        have h6 : (Nat.ceil (max (32 * A_tot) (max B₁ (max B₃ K₀))) : ℝ) + 6 ≤ (w : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (max (32 * A_tot) (max B₁ (max B₃ K₀))) + 6 ≤ w)
        linarith only [this, h6]
      exact h32.trans_lt hceil_lt
    have hstrict : A_tot / (w : ℝ) ^ 3 < 1 / (32 * (v : ℝ)) := by
      rw [hvR_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      calc A_tot * (32 * (w : ℝ) ^ 2) = (32 * A_tot) * (w : ℝ) ^ 2 := by ring
        _ < (w : ℝ) * (w : ℝ) ^ 2 := by gcongr
        _ = 1 * (w : ℝ) ^ 3 := by ring
    exact hε_bound.trans_lt hstrict
  have hprob_sep : δ < ((1 / 2 : ℝ) * ((2 * (m : ℝ) + 1)⁻¹ *
      Real.exp (-(4 * (r : ℝ) ^ 2 / (m : ℝ))))) := by
    have h4r2m : -(4 * (r : ℝ) ^ 2 / (m : ℝ)) = -((w : ℝ) ^ 4) / 4 := by
      dsimp only [m, r, v]
      push_cast
      field_simp [hw_pos.ne']
      ring
    have hm_eq : 2 * (m : ℝ) + 1 = 32 * (w : ℝ) ^ 8 + 1 := by
      dsimp only [m, v]; push_cast; ring
    rw [h4r2m, hm_eq]
    have hx_ge : (1296 : ℝ) ≤ (w : ℝ) ^ 4 := by
      have : (6 : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hwR 4
      linarith only [this]
    have hpoly : 2 * (32 * (w : ℝ) ^ 8 + 1) < Real.exp (3 * (w : ℝ) ^ 4 / 4) := by
      have h3 := Real.pow_div_factorial_le_exp (3 * (w : ℝ) ^ 4 / 4) (by positivity) 3
      have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfact] at h3
      have hpow : (3 * (w : ℝ) ^ 4 / 4) ^ 3 / 6 = (9 / 128 : ℝ) * ((w : ℝ) ^ 4) ^ 3 := by ring
      rw [hpow] at h3
      have hx_cube : 2 * (32 * ((w : ℝ) ^ 4) ^ 2 + 1) <
          (9 / 128 : ℝ) * ((w : ℝ) ^ 4) ^ 3 := by
        have hlin : (65 : ℝ) ≤ (9 / 128 : ℝ) * (w : ℝ) ^ 4 := by linarith only [hx_ge]
        have hmul := mul_le_mul_of_nonneg_right hlin
          (by positivity : (0 : ℝ) ≤ ((w : ℝ) ^ 4) ^ 2)
        have hx2_ge : (2 : ℝ) < ((w : ℝ) ^ 4) ^ 2 := by nlinarith only [hx_ge]
        calc 2 * (32 * ((w : ℝ) ^ 4) ^ 2 + 1)
            = 64 * ((w : ℝ) ^ 4) ^ 2 + 2 := by ring
          _ < 65 * ((w : ℝ) ^ 4) ^ 2 := by linarith only [hx2_ge]
          _ ≤ (9 / 128 : ℝ) * ((w : ℝ) ^ 4) ^ 3 := hmul.trans_eq (by ring)
      have hsq : ((w : ℝ) ^ 4) ^ 2 = (w : ℝ) ^ 8 := by ring
      rw [hsq] at hx_cube
      exact hx_cube.trans_le h3
    have hexp_eq : Real.exp (-((w : ℝ) ^ 4) / 4) =
        Real.exp (-((w : ℝ) ^ 4)) * Real.exp (3 * (w : ℝ) ^ 4 / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq, show δ = Real.exp (-((w : ℝ) ^ 4)) by rfl]
    have hmul_gt : 1 < (1 / 2 : ℝ) * ((32 * (w : ℝ) ^ 8 + 1)⁻¹ *
        Real.exp (3 * (w : ℝ) ^ 4 / 4)) := by
      rw [← mul_assoc]
      have hden_pos : 0 < 2 * (32 * (w : ℝ) ^ 8 + 1) := by positivity
      calc (1 : ℝ) < Real.exp (3 * (w : ℝ) ^ 4 / 4) / (2 * (32 * (w : ℝ) ^ 8 + 1)) :=
            (one_lt_div hden_pos).mpr hpoly
        _ = (1 / 2 : ℝ) * (32 * (w : ℝ) ^ 8 + 1)⁻¹ * Real.exp (3 * (w : ℝ) ^ 4 / 4) := by
            rw [div_eq_mul_inv, mul_inv]
            ring
    calc Real.exp (-((w : ℝ) ^ 4))
        = Real.exp (-((w : ℝ) ^ 4)) * 1 := (mul_one _).symm
      _ < Real.exp (-((w : ℝ) ^ 4)) *
            ((1 / 2 : ℝ) * ((32 * (w : ℝ) ^ 8 + 1)⁻¹ * Real.exp (3 * (w : ℝ) ^ 4 / 4))) :=
          mul_lt_mul_of_pos_left hmul_gt (Real.exp_pos _)
      _ = (1 / 2 : ℝ) * ((32 * (w : ℝ) ^ 8 + 1)⁻¹ *
            (Real.exp (-((w : ℝ) ^ 4)) * Real.exp (3 * (w : ℝ) ^ 4 / 4))) := by ring
  refine ⟨n, k, hn_pos, hk_pos, δ, ⟨hδ_pos, hδ_lt⟩, ⟨hδ_lt_3c₁, hδ_lt_3c₃⟩, ⟨hbr1, hbr3⟩,
    X, hX, hA, fun β ↦ ?_⟩
  dsimp only
  let L := olsSpectralNorm X
  let Lbar := residualSqrtSpectralNorm X
  let psiNorm := psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) (rademacherProdMeasure n 1)
  let ε := bootstrapRadius1 1 k 4 c₁ c₂ δ + bootstrapRadius2 n 1 L Lbar psiNorm 4 c 1 δ +
    bootstrapRadius3 n L 4 c₃ c₄ δ
  let ν : Measure (Fin k → Fin n → Fin n) := uniformOn (Set.univ : Set (Fin k → Fin n → Fin n))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let E_data : Set (Fin n → ℝ) :=
    {ω : Fin n → ℝ | (∀ i : Fin n, ω i = 1 ∨ ω i = -1) ∧ ∑ i : Fin n, ω i = 2 * (r : ℝ)}
  have hE_meas : MeasurableSet E_data := by
    have h1 : MeasurableSet {ω : Fin n → ℝ | ∀ i : Fin n, ω i = 1 ∨ ω i = -1} := by
      have heq : {ω : Fin n → ℝ | ∀ i : Fin n, ω i = 1 ∨ ω i = -1} =
          ⋂ i : Fin n, ((fun ω : Fin n → ℝ ↦ ω i) ⁻¹' ({(1 : ℝ)} ∪ {(-1 : ℝ)})) := by
        ext ω
        simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, Set.mem_union,
          Set.mem_singleton_iff]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_singleton 1 |>.union (measurableSet_singleton (-1))).preimage
          (measurable_pi_apply i)
    have h2 : MeasurableSet {ω : Fin n → ℝ | ∑ i : Fin n, ω i = 2 * (r : ℝ)} :=
      (measurableSet_singleton (2 * (r : ℝ))).preimage
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    exact h1.inter h2
  have hE_prob : ((2 * (m : ℝ) + 1)⁻¹ * Real.exp (-(4 * (r : ℝ) ^ 2 / (m : ℝ)))) ≤
      (rademacherProdMeasure n 1).real E_data :=
    (choose_add_ge_exp hm16 hr_le).trans (rademacherProdMeasure_sum_eq_ge m r (by omega))
  let W : (Fin n → ℝ) → (Fin k → Fin n → Fin n) → ℝ := fun ω b ↦
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ω i
    let y := linearRegressionData X β εVec
    let cRes := (centeredEstimatedResiduals X y).ofLp
    (k * n : ℝ)⁻¹ * ∑ j : Fin k, ∑ i : Fin n, cRes (b j i)
  let S_ev : Set ((Fin n → ℝ) × (Fin k → Fin n → Fin n)) :=
    {z | z.1 ∈ E_data ∧ |W z.1 z.2| < 1 / (32 * (v : ℝ))}
  have hS_meas : MeasurableSet S_ev := by
    have hS_eq : S_ev = ⋃ b : Fin k → Fin n → Fin n,
        (E_data ∩ {ω : Fin n → ℝ | |W ω b| < 1 / (32 * (v : ℝ))}) ×ˢ {b} := by
      ext z
      simp only [S_ev, Set.mem_iUnion, Set.mem_prod, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_ofPred]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨z.2, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨b, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    rw [hS_eq]
    refine MeasurableSet.iUnion fun b ↦ ?_
    refine (hE_meas.inter ?_).prod (measurableSet_singleton b)
    have hW_meas : Measurable (fun ω : Fin n → ℝ ↦ W ω b) := by
      have hcRes_meas : ∀ r₀ : Fin n, Measurable (fun ω : Fin n → ℝ ↦
          (centeredEstimatedResiduals X (linearRegressionData X β
            (WithLp.toLp 2 fun i ↦ ω i))).ofLp r₀) := fun r₀ ↦ by
        have heq : (fun ω : Fin n → ℝ ↦
            (centeredEstimatedResiduals X (linearRegressionData X β
              (WithLp.toLp 2 fun i ↦ ω i))).ofLp r₀) =
            fun ω : Fin n → ℝ ↦ ω r₀ - (n : ℝ)⁻¹ * ∑ i : Fin n, ω i := by
          funext ω
          dsimp only [X]
          rw [centeredEstimatedResiduals_onesColMatrix hn_pos β (WithLp.toLp 2 fun i ↦ ω i) r₀,
            vectorMean_def]
        rw [heq]
        exact (measurable_pi_apply r₀).sub
          ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _)
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦ hcRes_meas (b j i)).const_mul _
    exact measurableSet_lt (continuous_abs.measurable.comp hW_meas) measurable_const
  have hfiber_ge : ∀ ω ∈ E_data, (1 / 2 : ℝ≥0∞) ≤ ν (Prod.mk ω ⁻¹' S_ev) := fun ω hω ↦ by
    have hpre : Prod.mk ω ⁻¹' S_ev =
        {b : Fin k → Fin n → Fin n | |W ω b| < 1 / (32 * (v : ℝ))} := by
      ext b
      simp only [S_ev, Set.mem_preimage, Set.mem_ofPred, hω, true_and]
    rw [hpre]
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ω i
    let y := linearRegressionData X β εVec
    let f : Fin n → ℝ := (centeredEstimatedResiduals X y).ofLp
    have hf_sum0 : ∑ i : Fin n, f i = 0 := by
      have hfi : ∀ i : Fin n, f i = εVec.ofLp i - vectorMean εVec := fun i ↦ by
        dsimp only [f, y, X]
        exact centeredEstimatedResiduals_onesColMatrix hn_pos β εVec i
      simp_rw [hfi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, vectorMean_def]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [mul_inv_cancel_left₀ hn0, sub_self]
    have hf_bnd : ∀ i : Fin n, |f i| ≤ 2 := fun i ↦ by
      dsimp only [f, y, X]
      rw [centeredEstimatedResiduals_onesColMatrix hn_pos β εVec i]
      rcases hω with ⟨hvals, _⟩
      have hωi : |εVec.ofLp i| = 1 := by
        rcases hvals i with h1 | h1 <;> simp only [εVec, h1, abs_one, abs_neg]
      have hmean_le : |vectorMean εVec| ≤ 1 := by
        rw [vectorMean_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum_le : |∑ j : Fin n, εVec.ofLp j| ≤ (n : ℝ) := by
          calc |∑ j : Fin n, εVec.ofLp j|
              ≤ ∑ j : Fin n, |εVec.ofLp j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _j : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
                rcases hvals j with h1 | h1 <;> simp only [εVec, h1, abs_one, abs_neg]
            _ = n := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_one]
        calc (n : ℝ)⁻¹ * |∑ j : Fin n, εVec.ofLp j|
            ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')
      exact (abs_sub _ _).trans (by linarith only [hωi, hmean_le])
    have ht_pos : 0 < 1 / (32 * (v : ℝ)) := by positivity
    have htail := uniformOn_bootstrap_sum_tail_le hn_pos hk_pos f hf_sum0 hf_bnd ht_pos
    have htail_le : 4 / ((k : ℝ) * (n : ℝ) * (1 / (32 * (v : ℝ))) ^ 2) ≤ 1 / 2 := by
      have hkn_eq : (k : ℝ) * (n : ℝ) = 32 * (v : ℝ) ^ 10 := by
        dsimp only [k, n, m]; push_cast; ring
      rw [hkn_eq]
      have hval : 4 / (32 * (v : ℝ) ^ 10 * (1 / (32 * (v : ℝ))) ^ 2) = 128 / (v : ℝ) ^ 8 := by
        field_simp [hv_pos.ne']
        ring
      rw [hval, div_le_iff₀ (by positivity)]
      have hv8 : (256 : ℝ) ≤ (v : ℝ) ^ 8 := by
        have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 2 ≤ v)
        calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
          _ ≤ (v : ℝ) ^ 8 := pow_le_pow_left₀ zero_le_two hv2 8
      linarith only [hv8]
    have hcompl_eq : {b : Fin k → Fin n → Fin n | |W ω b| < 1 / (32 * (v : ℝ))} =
        {b | 1 / (32 * (v : ℝ)) ≤ |(k * n : ℝ)⁻¹ * ∑ j : Fin k, ∑ i : Fin n, f (b j i)|}ᶜ := by
      ext b
      simp only [Set.mem_compl_iff, Set.mem_ofPred, not_le, W, f, y, εVec]
    have hreal_ge : (1 / 2 : ℝ) ≤ ν.real {b | |W ω b| < 1 / (32 * (v : ℝ))} := by
      rw [hcompl_eq, measureReal_compl₀ (Set.toFinite _).measurableSet.nullMeasurableSet,
        probReal_univ]
      linarith only [htail.trans htail_le]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hreal_ge
  have hS_prob : (1 / 2 : ℝ) * (rademacherProdMeasure n 1).real E_data ≤
      ((rademacherProdMeasure n 1).prod ν).real S_ev := by
    have hlint : (1 / 2 : ℝ≥0∞) * (rademacherProdMeasure n 1) E_data ≤
        ((rademacherProdMeasure n 1).prod ν) S_ev := by
      rw [Measure.prod_apply hS_meas]
      calc (1 / 2 : ℝ≥0∞) * (rademacherProdMeasure n 1) E_data
          = ∫⁻ _ω in E_data, (1 / 2 : ℝ≥0∞) ∂(rademacherProdMeasure n 1) := by
            rw [setLIntegral_const, mul_comm]
        _ = ∫⁻ ω, E_data.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) ω ∂(rademacherProdMeasure n 1) :=
            (lintegral_indicator hE_meas _).symm
        _ ≤ ∫⁻ ω, ν (Prod.mk ω ⁻¹' S_ev) ∂(rademacherProdMeasure n 1) := by
            refine lintegral_mono fun ω ↦ ?_
            by_cases hω : ω ∈ E_data
            · simp only [Set.indicator_of_mem hω]
              exact hfiber_ge ω hω
            · simp only [Set.indicator_of_notMem hω, zero_le]
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hlint
    rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at hreal
    exact hreal
  have hF1_ae : ∀ᵐ x ∂(rademacherScaledMeasure 1), |x| ≤ 1 :=
    rademacherScaledMeasure_ae_abs_le zero_le_one
  have hPhi_mom1 : TauCeti.HasFiniteMoment 1 (paramDist X β (rademacherScaledMeasure 1)) :=
    paramDist_onesColMatrix_hasFiniteMoment hn_pos β zero_le_one hF1_ae
  have hPhi_prob : IsProbabilityMeasure (paramDist X β (rademacherScaledMeasure 1)) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hPhi_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (paramDist X β (rademacherScaledMeasure 1)) :=
    hPhi_mom1.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := (1 : ℝ≥0))
      fun u v ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0)
  have hPhi_mean : ∫ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0
      ∂(paramDist X β (rademacherScaledMeasure 1)) = β.ofLp 0 := by
    refine integral_paramDist_affine_eq X β (integrable_id_rademacherScaledMeasure 1)
      (integral_id_rademacherScaledMeasure 1) (fun x ↦ x.ofLp 0)
      (WithLp.toLp 2 fun _ ↦ 1) fun d ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, dotProduct, Fin.sum_univ_one, one_mul]
  have hsub : S_ev ⊆
      {z : (Fin n → ℝ) × (Fin k → Fin n → Fin n) |
        let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z.1 i
        let y := linearRegressionData X β εVec
        let βHat := olsEstimator X y
        let cRes := (centeredEstimatedResiduals X y).ofLp
        let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
          bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
        ε ≤ wassersteinDist 1 (paramDist X β (rademacherScaledMeasure 1))
          (empiricalBootstrapParamDist βStar)} := by
    intro z hz
    rcases hz with ⟨hz1, hz2⟩
    rcases hz1 with ⟨_hvals, hsum⟩
    simp only [Set.mem_ofPred]
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z.1 i
    let y := linearRegressionData X β εVec
    let βHat := olsEstimator X y
    let cRes := (centeredEstimatedResiduals X y).ofLp
    let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
      bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
    have hboot_mom1 : TauCeti.HasFiniteMoment 1 (empiricalBootstrapParamDist βStar) :=
      empiricalBootstrapParamDist_hasFiniteMoment_one hk_pos βStar
    have hboot_prob : IsProbabilityMeasure (empiricalBootstrapParamDist βStar) := by
      rw [empiricalBootstrapParamDist_def]; infer_instance
    have hfin : TauCeti.wassersteinEDist 1
        (paramDist X β (rademacherScaledMeasure 1)) (empiricalBootstrapParamDist βStar) ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hPhi_mom1).mp hboot_mom1
    have hboot_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
        (empiricalBootstrapParamDist βStar) :=
      hboot_mom1.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := (1 : ℝ≥0))
        fun u v ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0)
    have hboot_mean : ∫ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0
        ∂(empiricalBootstrapParamDist βStar) = βHat.ofLp 0 + W z.1 z.2 := by
      rw [empiricalBootstrapParamDist_def,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      have hcoord : ∀ j : Fin k, (βStar j).ofLp 0 =
          βHat.ofLp 0 + (n : ℝ)⁻¹ * ∑ i : Fin n, cRes (z.2 j i) := fun j ↦ by
        dsimp only [βStar, X]
        rw [bootstrapParamEstimate_def, bootstrapData_def,
          olsEstimator_onesColMatrix hn_pos βHat]
      simp_rw [smul_eq_mul, hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
      congr 1
      dsimp only [W, cRes, y, εVec]
      simp only [← Finset.mul_sum]
      ring
    have hβHat_diff : βHat.ofLp 0 - β.ofLp 0 = 1 / (16 * (v : ℝ)) := by
      dsimp only [βHat, y]
      rw [olsEstimator_onesColMatrix hn_pos β]
      have hsum' : ∑ i : Fin n, εVec.ofLp i = 2 * (r : ℝ) := hsum
      rw [hsum']
      dsimp only [n, m, r]
      push_cast
      field_simp [hv_pos.ne']
      ring
    have hmean_diff : (1 / (32 * (v : ℝ))) ≤
        |(∫ x, x.ofLp 0 ∂(paramDist X β (rademacherScaledMeasure 1))) -
          (∫ x, x.ofLp 0 ∂(empiricalBootstrapParamDist βStar))| := by
      rw [hPhi_mean, hboot_mean]
      have heq : β.ofLp 0 - (βHat.ofLp 0 + W z.1 z.2) =
          -(1 / (16 * (v : ℝ)) + W z.1 z.2) := by
        linarith only [hβHat_diff]
      rw [heq, abs_neg]
      have htri : (1 / (16 * (v : ℝ))) - |W z.1 z.2| ≤ |1 / (16 * (v : ℝ)) + W z.1 z.2| := by
        have := abs_add_le (1 / (16 * (v : ℝ)) + W z.1 z.2) (-W z.1 z.2)
        rw [add_neg_cancel_right, abs_neg, abs_of_pos (by positivity : 0 < 1 / (16 * (v : ℝ)))]
          at this
        linarith only [this]
      have hhalf : (1 / (32 * (v : ℝ))) = 1 / (16 * (v : ℝ)) - 1 / (32 * (v : ℝ)) := by ring
      linarith only [htri, hz2, hhalf]
    have hkr := le_wassersteinDist_one_finOne
      (paramDist X β (rademacherScaledMeasure 1)) (empiricalBootstrapParamDist βStar)
      hPhi_int hboot_int hfin
    exact hε_lt_gap.le.trans (hmean_diff.trans hkr)
  have hlow : δ < ((rademacherProdMeasure n 1).prod ν).real S_ev :=
    hprob_sep.trans_le ((mul_le_mul_of_nonneg_left hE_prob (by norm_num)).trans hS_prob)
  exact hlow.trans_le (measureReal_mono hsub)

end Papers.arxiv_2112_13932
