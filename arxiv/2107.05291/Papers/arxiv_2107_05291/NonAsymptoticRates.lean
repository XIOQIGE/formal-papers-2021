module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.NonAsymptoticPreconditioner

import Papers.arxiv_2107_05291.AsymptoticNormality
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Non-Asymptotic Convergence Rates (`theo:rates-nonasymp`)

Formalization of Theorem `theo:rates-nonasymp` (`\eqref{eq:nonasymp1}`, `\eqref{eq:nonasymp2}`,
`\eqref{eq:nonasymp3}`) and the plug-in Lyapunov rate (`\eqref{eq:ratephifast}`) for *A stochastic
Gauss-Newton algorithm for regularized semi-discrete optimal transport* (`arXiv:2107.05291`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Step 2b (Repaired `\eqref{eq:UBmax2}` and fast iterate rate, `\eqref{eq:nonasymp1}` part 1)**:
   combining the Schur resolvent identity (`proj_inv_sub_pinv_eq`),
   `frobenius_norm_schurProjMat_sub_gradCov_le`, `exists_eigMax_sgnS_inv_le_rpow`, and
   `sgnSBar_mse_rate` proves `E[λ_max(P_J S̄_n⁻¹ P_J)²] ≤ C_ε` uniformly in `n ≥ 1`
   (`exists_integral_eigMax_proj_sgnSBar_inv_sq_le`), upgrading the Lyapunov drift via
   `rpow_recursion_bound` to `E[Φ(Û_n)] ≤ C / n^(1 - α)` (`integral_lyapPhi_sgnV_le_rpow`) and
   `E[‖V̂_n - v*‖²] ≤ C / n^(1 - α)` (`sgnV_mse_rate`).
2. **Step 3 (Excess risk `\eqref{eq:nonasymp2}` and `L¹` risk `\eqref{eq:nonasymp3}`)**:
   martingale-difference zero expectation gives `|E[Ŵ_n] - W_ε(μ, ν)| ≤ c_ε / n^(1 - α)` under
   `L¹` cost (`sgn_nonAsymptoticRates_basic`), and `L²` martingale-difference orthogonality gives
   `E[|Ŵ_n - W_ε(μ, ν)|] ≤ c_ε / √n` under `L²` cost (`sgn_nonAsymptoticRates`).

## Source correspondence

* Section 3.4 (`theo:rates-nonasymp`, `\eqref{eq:nonasymp1}`, `\eqref{eq:nonasymp2}`,
  `\eqref{eq:nonasymp3}`) and Section 6.4 (`\eqref{eq:ratephifast}`, `\eqref{eq:Phip_fast}`,
  repaired `\eqref{eq:UBmax2}`, `\eqref{eq:Wn-decomposition}`) of `arXiv:2107.05291`.

## Formalization Notes

* `\eqref{eq:UBmax2}` and `\eqref{eq:Phip_fast}` assert `E[λ_max(S̄_n⁻¹)²] ≤ C_ε` using
  `S̄_n⁻¹ - G_*⁻ = G_*⁻ (G_* - S̄_n) S̄_n⁻¹`, which fails on `v_J` (refuted in `Errata.lean`);
  we formalize the repaired bound `exists_integral_eigMax_proj_sgnSBar_inv_sq_le` on
  `P_J S̄_n⁻¹ P_J`, which yields the exact claimed non-asymptotic rates in Theorem
  `theo:rates-nonasymp`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Matrix Scaling, Measurability, and Repaired `\eqref{eq:UBmax2}` -/

section ProjectedInverseL2Bound

private lemma sgnSBar_inv_eq_smul {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ = (n : ℝ) • (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS_pd := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω
  have hS_unit : IsUnit (sgnS c ε ν Xseq V₀ α γ β n ω).det :=
    isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have hmul : sgnSBar c ε ν Xseq V₀ α γ β n ω *
      ((n : ℝ) • (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) = 1 := by
    rw [sgnSBar_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_ne,
      one_smul, Matrix.mul_nonsing_inv _ hS_unit]
  exact Matrix.inv_eq_right_inv hmul

private lemma eigMax_smul_of_posSemidef {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    eigMax (t • A) = t * eigMax A := by
  open scoped Matrix.Norms.L2Operator in
  rw [← l2_opNorm_eq_eigMax_of_posSemidef hJ (hA.smul ht),
    ← l2_opNorm_eq_eigMax_of_posSemidef hJ hA, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

private lemma proj_sgnSBar_inv_posSemidef {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).PosSemidef := by
  have hSBar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).smul
      (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have heq : projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J =
      (projJ J)ᴴ * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
  rw [heq]
  exact hSBar_pd.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)

private lemma eigMax_proj_sgnSBar_inv_eq_mul {X Ω : Type*} {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) {ν : Fin J → ℝ} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) =
      (n : ℝ) * eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) := by
  have hPn_psd : (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).PosSemidef := by
    have heq : projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J =
        (projJ J)ᴴ * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
    rw [heq]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef.conjTranspose_mul_mul_same
      (projJ J)
  have hmat : projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J =
      (n : ℝ) • (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) := by
    rw [sgnSBar_inv_eq_smul c ε Xseq V₀ α hγ β hn ω, Matrix.mul_smul, Matrix.smul_mul]
  rw [hmat, eigMax_smul_of_posSemidef hJ hPn_psd (Nat.cast_nonneg n)]

private lemma eigMax_proj_sgnSBar_inv_le_nat {X Ω : Type*} {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) {ν : Fin J → ℝ} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤ (n : ℝ) := by
  rw [eigMax_proj_sgnSBar_inv_eq_mul hJ c ε Xseq V₀ α hγ β hn ω]
  have h1 : eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤ 1 :=
    (eigMax_projJ_conj_le hJ
      (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef).trans
      (eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β n ω)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)

private lemma measurable_mat_mul_rates {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A B : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B) :
    Measurable[m] (fun ω ↦ A ω * B ω) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (hA.eval_matrix (i := i) (j := k)).mul (hB.eval_matrix (i := k) (j := j))

private lemma integrable_eigMax_proj_sgnSBar_inv_sq {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦
      (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2) μProb := by
  have hadpS : Measurable (sgnS c ε ν Xseq V₀ α γ β n) :=
    (adapted_sgnS c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).mono (ℱ.le n) le_rfl
  have hSBar_meas : Measurable (sgnSBar c ε ν Xseq V₀ α γ β n) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [sgnSBar_def, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (hadpS.eval_matrix (i := i) (j := j))
  have hP_meas : Measurable
      (fun ω ↦ projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) :=
    measurable_mat_mul_rates
      (measurable_mat_mul_rates measurable_const (TauCeti.measurable_matrix_inv.comp hSBar_meas))
      measurable_const
  have hsm : AEStronglyMeasurable (fun ω ↦
      (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2) μProb :=
    (((continuous_eigMax.pow 2).measurable.comp hP_meas).stronglyMeasurable).aestronglyMeasurable
  refine Integrable.of_bound hsm ((n : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀
    (eigMax_nonneg_of_posSemidef hJ (proj_sgnSBar_inv_posSemidef c ε Xseq V₀ α hγ β hn ω))
    (eigMax_proj_sgnSBar_inv_le_nat hJ c ε Xseq V₀ α hγ β hn ω) 2

private lemma eigMax_proj_inv_le_resolvent {J : ℕ} (hJ : 0 < J) {A G : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosDef) (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) :
    open scoped Matrix.Norms.Frobenius in
    eigMax (projJ J * A⁻¹ * projJ J) ≤
      eigMax G.covariancePseudoInverse +
        eigMax G.covariancePseudoInverse * ‖G - schurProjMat A‖ *
          eigMax (projJ J * A⁻¹ * projJ J) := by
  have hFrob : Real.sqrt (∑ i : Fin J, ∑ j : Fin J, ((G - schurProjMat A) i j) ^ 2) =
      (by open scoped Matrix.Norms.Frobenius in exact ‖G - schurProjMat A‖) := by
    open scoped Matrix.Norms.Frobenius in
    exact (frobenius_norm_eq_sqrt_sum_sq (G - schurProjMat A)).symm
  open scoped Matrix.Norms.L2Operator in
  have hC_psd : (projJ J * A⁻¹ * projJ J).PosSemidef := by
    have heq : projJ J * A⁻¹ * projJ J = (projJ J)ᴴ * A⁻¹ * projJ J := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
    rw [heq]; exact hA.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)
  have hGinv_psd : G.covariancePseudoInverse.PosSemidef := posSemidef_covariancePseudoInverse G
  have hres := proj_inv_sub_pinv_eq hA hG hGv hGpos
  open scoped Matrix.Norms.L2Operator in
  have hGinv_norm : ‖G.covariancePseudoInverse‖ = eigMax G.covariancePseudoInverse :=
    l2_opNorm_eq_eigMax_of_posSemidef hJ hGinv_psd
  open scoped Matrix.Norms.L2Operator in
  have hC_norm : ‖projJ J * A⁻¹ * projJ J‖ = eigMax (projJ J * A⁻¹ * projJ J) :=
    l2_opNorm_eq_eigMax_of_posSemidef hJ hC_psd
  open scoped Matrix.Norms.L2Operator in
  have htri : ‖projJ J * A⁻¹ * projJ J‖ ≤ ‖G.covariancePseudoInverse‖ +
      ‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖ * ‖projJ J * A⁻¹ * projJ J‖ := by
    calc ‖projJ J * A⁻¹ * projJ J‖
        = ‖G.covariancePseudoInverse +
            (projJ J * A⁻¹ * projJ J - G.covariancePseudoInverse)‖ := by abel_nf
      _ ≤ ‖G.covariancePseudoInverse‖ +
            ‖projJ J * A⁻¹ * projJ J - G.covariancePseudoInverse‖ := norm_add_le _ _
      _ = ‖G.covariancePseudoInverse‖ +
            ‖G.covariancePseudoInverse * (G - schurProjMat A) *
              (projJ J * A⁻¹ * projJ J)‖ := by rw [hres]
      _ ≤ ‖G.covariancePseudoInverse‖ +
            ‖G.covariancePseudoInverse * (G - schurProjMat A)‖ *
              ‖projJ J * A⁻¹ * projJ J‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖G.covariancePseudoInverse‖ +
            (‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖) *
              ‖projJ J * A⁻¹ * projJ J‖ := by gcongr; exact norm_mul_le _ _
  open scoped Matrix.Norms.L2Operator in
  have hl2_le : ‖G - schurProjMat A‖ ≤
      (by open scoped Matrix.Norms.Frobenius in exact ‖G - schurProjMat A‖) := by
    rw [← hFrob]
    exact l2_opNorm_le_sqrt_sum_sq (G - schurProjMat A)
  open scoped Matrix.Norms.L2Operator in
  have hprod : ‖G.covariancePseudoInverse‖ * ‖G - schurProjMat A‖ * ‖projJ J * A⁻¹ * projJ J‖ ≤
      eigMax G.covariancePseudoInverse *
        (by open scoped Matrix.Norms.Frobenius in exact ‖G - schurProjMat A‖) *
        eigMax (projJ J * A⁻¹ * projJ J) := by
    rw [hGinv_norm, hC_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl2_le (eigMax_nonneg_of_posSemidef hJ hGinv_psd))
      (eigMax_nonneg_of_posSemidef hJ hC_psd)
  open scoped Matrix.Norms.L2Operator in
  rw [hC_norm, hGinv_norm] at htri hprod
  linarith

/-- **Repaired `\eqref{eq:UBmax2}`**: for `0 < α < 1/2`, `0 ≤ β`, `4β < 1 - 2α`, and `0 < γ`,
the second moment of the largest eigenvalue of the projected inverse `P_J S̄_n⁻¹ P_J` is
uniformly bounded in `n ≥ 1`. -/
theorem exists_integral_eigMax_proj_sgnSBar_inv_sq_le {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ∂μProb ≤ C := by
  open scoped Matrix.Norms.Frobenius in
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ1 : β < 1 := by linarith
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  obtain ⟨C_S, hCS_pos, hCS⟩ := sgnSBar_mse_rate c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ4
    hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos
    hPhi0_int
  obtain ⟨N₁, K_S, _, h1N₁, hKS_pos, hKS_le⟩ :=
    exists_eigMax_sgnS_inv_le_rpow hJ c ε hν Xseq V₀ α hγ hβ0 hβ1
  obtain ⟨C_schur, N_S, hCschur_nn, h1NS, hschur_le⟩ :=
    frobenius_norm_schurProjMat_sub_gradCov_le hJ c ε μ hν hν_sum hc_aem Xseq V₀ α hγ hβ0 hβ1 vStar
  let N₀ : ℕ := max N₁ N_S
  let L_G : ℝ := eigMax G.covariancePseudoInverse
  have hLG_nn : 0 ≤ L_G := eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  let A₀ : ℝ := L_G + L_G * K_S * C_schur
  let B₀ : ℝ := L_G * K_S
  let C_tail : ℝ := 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * C_S
  let C : ℝ := max 1 (max ((N₀ : ℝ) ^ 2) C_tail)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hE_int := integrable_eigMax_proj_sgnSBar_inv_sq hJ c ε μProb ν Xseq V₀ α hγ.le β hc_meas
    hX_meas hV0_meas hn
  by_cases hnN : n ≤ N₀
  · have hpt : ∀ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ≤
        (N₀ : ℝ) ^ 2 := fun ω ↦ by
      have h1 : eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤ (N₀ : ℝ) :=
        (eigMax_proj_sgnSBar_inv_le_nat hJ c ε Xseq V₀ α hγ.le β hn ω).trans
          (Nat.cast_le.mpr hnN)
      exact pow_le_pow_left₀
        (eigMax_nonneg_of_posSemidef hJ (proj_sgnSBar_inv_posSemidef c ε Xseq V₀ α hγ.le β hn ω))
        h1 2
    calc ∫ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ∂μProb
        ≤ ∫ _ω : Ω, ((N₀ : ℝ) ^ 2) ∂μProb := integral_mono hE_int (integrable_const _) hpt
      _ = (N₀ : ℝ) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  · have hN0_le : N₀ ≤ n := le_of_not_ge hnN
    have hn_N1 : N₁ ≤ n := (le_max_left N₁ N_S).trans hN0_le
    have hn_NS : N_S ≤ n := (le_max_right N₁ N_S).trans hN0_le
    have hpt : ∀ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ≤
        2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (n : ℝ) ^ (2 * β) *
          ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2 := fun ω ↦ by
      have hSBar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
        rw [sgnSBar_def]
        exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).smul (inv_pos.mpr hn_pos)
      have hC_nn : 0 ≤ eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) :=
        eigMax_nonneg_of_posSemidef hJ (proj_sgnSBar_inv_posSemidef c ε Xseq V₀ α hγ.le β hn ω)
      have hC_le_pow : eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
          K_S * (n : ℝ) ^ β := by
        rw [eigMax_proj_sgnSBar_inv_eq_mul hJ c ε Xseq V₀ α hγ.le β hn ω]
        have h1 : eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
            K_S * (n : ℝ) ^ (-(1 - β)) :=
          (eigMax_projJ_conj_le hJ
            (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef).trans
            (hKS_le n hn_N1 ω)
        calc (n : ℝ) * eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)
            ≤ (n : ℝ) * (K_S * (n : ℝ) ^ (-(1 - β))) :=
              mul_le_mul_of_nonneg_left h1 hn_pos.le
          _ = K_S * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - β))) := by
              rw [Real.rpow_one]; ring
          _ = K_S * (n : ℝ) ^ β := by
              rw [← Real.rpow_add hn_pos]; congr 2; ring
      have hres := eigMax_proj_inv_le_resolvent hJ hSBar_pd hG_psd hGv hGpos
      have hsch := hschur_le n ω hn_NS
      have hnβ_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
      have hlin : eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
          A₀ + B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ := by
        have h1 : L_G * ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ α γ β n ω)‖ *
              eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
            L_G * (‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ + C_schur / (n : ℝ) ^ β) *
              (K_S * (n : ℝ) ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsch hLG_nn) hC_le_pow hC_nn
            (mul_nonneg hLG_nn (by positivity))
        have h2 : L_G * (‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ + C_schur / (n : ℝ) ^ β) *
              (K_S * (n : ℝ) ^ β) =
            L_G * K_S * C_schur + B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ := by
          dsimp only [B₀]; field_simp [hnβ_pos.ne']; ring
        dsimp only [A₀, L_G] at hres h1 h2 ⊢
        linarith
      have hsq := pow_le_pow_left₀ hC_nn hlin 2
      have h2β : ((n : ℝ) ^ β) ^ 2 = (n : ℝ) ^ (2 * β) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hquad : (A₀ + B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖) ^ 2 ≤
          2 * A₀ ^ 2 + 2 * (B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖) ^ 2 := by
        nlinarith [sq_nonneg (A₀ - B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖)]
      have h2 : (B₀ * (n : ℝ) ^ β * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖) ^ 2 =
          B₀ ^ 2 * (n : ℝ) ^ (2 * β) * ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2 := by
        rw [mul_pow, mul_pow, h2β]
      linarith
    have hS_int := integrable_frobenius_sq_sgnSBar_sub c ε μProb μ hν hν_sum Xseq V₀ α γ β hc_meas
      hX_meas hV0_meas vStar n
    have hdom_int : Integrable (fun ω ↦
        2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (n : ℝ) ^ (2 * β) *
          ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2) μProb :=
      (integrable_const _).add (hS_int.const_mul _)
    have hint := integral_mono hE_int hdom_int hpt
    rw [integral_add (integrable_const _) (hS_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul] at hint
    have hrate := hCS n hn
    have hn2β_pos : (0 : ℝ) < (n : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos hn_pos (2 * β)
    have hprod_le : (2 * B₀ ^ 2 * (n : ℝ) ^ (2 * β)) *
        ∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2 ∂μProb ≤ 2 * B₀ ^ 2 * C_S := by
      calc (2 * B₀ ^ 2 * (n : ℝ) ^ (2 * β)) *
            ∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2 ∂μProb
          ≤ (2 * B₀ ^ 2 * (n : ℝ) ^ (2 * β)) * (C_S / (n : ℝ) ^ (2 * β)) :=
            mul_le_mul_of_nonneg_left hrate (by positivity)
        _ = 2 * B₀ ^ 2 * C_S := by field_simp [hn2β_pos.ne']
    have hCtail_le : C_tail ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [C_tail] at hCtail_le
    linarith

end ProjectedInverseL2Bound

/-! ### 2. Fast Lyapunov Rate (`\eqref{eq:ratephifast}`) and Iterate MSE (`\eqref{eq:nonasymp1}`) -/

section FastIterateRate

/-- **Plug-in Lyapunov rate (`\eqref{eq:ratephifast}`)**: for `0 < α < 1/2`, `0 ≤ β`,
`4β < 1 - 2α`, and `0 < γ`, there exists `C > 0` such that `E[Φ(Û_n)] ≤ C / n^(1 - α)` for all
`n ≥ 1`. -/
theorem integral_lyapPhi_sgnV_le_rpow {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β n ω)) ∂μProb ≤
        C / (n : ℝ) ^ (1 - α) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hαβ : α + β < 1 / 2 := by linarith
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  obtain ⟨m, _, hm_pos, _, hm_kl⟩ :=
    kl_inequality_general c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
  obtain ⟨n₀, c_ε, _, hc_ε_pos, hcond_step⟩ := condExp_lyapPhi_sgnV_succ_le_proj c hε μProb μ hν
    hν_sum Xseq V₀ hα0.le hα1 hβ0 hαβ hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth
    hvStar_orth hvStar_min hGpos hPhi0_int hm_pos (fun u hu hne ↦ (hm_kl u hu hne).1)
  obtain ⟨C_max, hCmax_pos, hCmax⟩ := exists_integral_eigMax_proj_sgnSBar_inv_sq_le c hε μProb μ hν
    hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ4 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth
    hvStar_orth hvStar_min hGpos hPhi0_int
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  let C_min : ℝ := 1 + (4 + 2 * γ * Mν)
  have hC_min_pos : 0 < C_min := by positivity
  let c₁ : ℝ := m * orthLambdaMin G / (2 * C_min)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := c_ε * C_max
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let u : ℕ → ℝ := fun n ↦
    ∫ ω, lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) ∂μProb
  have hPhi_nn : ∀ n ω, 0 ≤ lyapPhi (hTilde c ε μ ν vStar)
      (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) := fun n ω ↦ by
    rw [lyapPhi_def]
    exact mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min _) (Real.exp_pos _).le
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ integral_nonneg (hPhi_nn n)
  let N_rec : ℕ := max n₀ 1
  have hrec : ∀ n ≥ N_rec,
      u (n + 1) ≤ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n + c₂ * (n : ℝ) ^ (-(2 - 2 * α)) :=
    fun n hn ↦ by
      have hn_n0 : n₀ ≤ n := (le_max_left n₀ 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right n₀ 1).trans hn
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hPhi_int_n := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
        hc_meas hc_int hX_meas hV0_meas hvStar_min hPhi0_int n
      have hE_int := integrable_eigMax_proj_sgnSBar_inv_sq hJ c ε μProb ν Xseq V₀ α hγ.le β
        hc_meas hX_meas hV0_meas hn1
      have hdom_int : Integrable (fun ω ↦
          (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c_ε * (n : ℝ) ^ (-(2 - 2 * α)) *
            (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2) μProb :=
        (hPhi_int_n.const_mul _).add (hE_int.const_mul _)
      have hmono_ae : μProb[fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
          (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)) | ℱ n] ≤ᵐ[μProb]
          fun ω ↦ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c_ε * (n : ℝ) ^ (-(2 - 2 * α)) *
            (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 := by
        filter_upwards [hcond_step n hn_n0] with ω hω
        have hmin_ge : (C_min * (n : ℝ))⁻¹ ≤ eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
          have h1 := eigMin_sgnS_inv_ge hJ c ε hν hν_sum Xseq V₀ α hγ.le β hβ0 n ω
          have hden : 1 + (4 + 2 * γ * Mν) * (n : ℝ) ≤ C_min * (n : ℝ) := by
            dsimp only [C_min]; nlinarith [hn_ge1]
          exact (inv_anti₀ (by positivity) hden).trans h1
        have hcoeff_ge : c₁ * (n : ℝ) ^ (-(1 - α)) ≤
            (m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2 := by
          have hrp : (n : ℝ) ^ (-(1 - α)) = (n : ℝ) ^ α * (n : ℝ)⁻¹ := by
            rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]
          rw [hrp]
          calc c₁ * ((n : ℝ) ^ α * (n : ℝ)⁻¹)
              = (m * (n : ℝ) ^ α * orthLambdaMin G * (C_min * (n : ℝ))⁻¹) / 2 := by
                dsimp only [c₁]; field_simp [hC_min_pos.ne', hn_pos.ne']
            _ ≤ (m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmin_ge (by positivity)) (by norm_num)
        have hlin_le : (1 - (m * (n : ℝ) ^ α * orthLambdaMin G *
            eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) ≤
            (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) :=
          mul_le_mul_of_nonneg_right (by linarith) (hPhi_nn n ω)
        have hscale : (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 =
            ((n : ℝ) ^ 2)⁻¹ *
              (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 := by
          rw [eigMax_proj_sgnSBar_inv_eq_mul hJ c ε Xseq V₀ α hγ.le β hn1 ω, mul_pow]
          field_simp [hn_pos.ne']
        have hrp2 : (n : ℝ) ^ (2 * α) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 - 2 * α)) := by
          rw [show -(2 - 2 * α) = 2 * α - 2 by ring, Real.rpow_sub hn_pos,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
        have hdrift : c_ε * (n : ℝ) ^ (2 * α) *
            (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 =
            c_ε * (n : ℝ) ^ (-(2 - 2 * α)) *
              (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 := by
          rw [hscale, ← hrp2]; ring
        rw [hdrift] at hω
        exact hω.trans (add_le_add hlin_le le_rfl)
      have hint_mono := integral_mono_ae integrable_condExp hdom_int hmono_ae
      rw [integral_condExp (ℱ.le n), integral_add (hPhi_int_n.const_mul _) (hE_int.const_mul _),
        integral_const_mul, integral_const_mul] at hint_mono
      have hterm2 : (c_ε * (n : ℝ) ^ (-(2 - 2 * α))) *
          ∫ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ∂μProb ≤
          c₂ * (n : ℝ) ^ (-(2 - 2 * α)) := by
        calc (c_ε * (n : ℝ) ^ (-(2 - 2 * α))) *
              ∫ ω, (eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ∂μProb
            ≤ (c_ε * (n : ℝ) ^ (-(2 - 2 * α))) * C_max :=
              mul_le_mul_of_nonneg_left (hCmax n hn1) (by positivity)
          _ = c₂ * (n : ℝ) ^ (-(2 - 2 * α)) := by dsimp only [c₂]; ring
      dsimp only [u]
      linarith
  have hb_gt : 1 - α < 2 - 2 * α := by linarith
  obtain ⟨C, hC_pos, hC⟩ :=
    rpow_recursion_bound hα0 (by linarith : α < 1) hc₁_pos hb_gt hrec
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  simpa only [show 2 - 2 * α - (1 - α) = 1 - α by ring] using hC n hn

/-- **Iterate MSE rate (`\eqref{eq:nonasymp1}` part 1)**: for `0 < α < 1/2`, `0 ≤ β`,
`4β < 1 - 2α`, and `0 < γ`, there exists `C_V > 0` such that
`E[‖V̂_n - v*‖²] ≤ C_V / n^(1 - α)` for all `n ≥ 1`. -/
theorem sgnV_mse_rate {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    ∃ C_V > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤ C_V / (n : ℝ) ^ (1 - α) := by
  obtain ⟨C_Φ, hCΦ_pos, hCΦ⟩ := integral_lyapPhi_sgnV_le_rpow c hε μProb μ hν hν_sum Xseq V₀
    hα0 hα1 hβ0 hαβ4 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth
    hvStar_min hGpos hPhi0_int
  obtain ⟨C_v, hCv_pos, hCv⟩ := norm_sgnV_sub_sq_le_lyapPhi c hε μ hν hν_sum hc_int Xseq V₀ α γ β
    hV0_orth hvStar_orth hvStar_min hGpos
  refine ⟨C_v * C_Φ, mul_pos hCv_pos hCΦ_pos, fun n hn ↦ ?_⟩
  have hV_int := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
    hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int n
  have hPhi_int := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
    hX_meas hV0_meas hvStar_min hPhi0_int n
  have hint_le : ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤
      C_v * ∫ ω, lyapPhi (hTilde c ε μ ν vStar)
        ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
          (sgnV c ε ν Xseq V₀ α γ β n ω)) ∂μProb := by
    have h1 := integral_mono hV_int (hPhi_int.const_mul C_v) (hCv n)
    rwa [integral_const_mul] at h1
  calc ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb
      ≤ C_v * ∫ ω, lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β n ω)) ∂μProb := hint_le
    _ ≤ C_v * (C_Φ / (n : ℝ) ^ (1 - α)) := mul_le_mul_of_nonneg_left (hCΦ n hn) hCv_pos.le
    _ = (C_v * C_Φ) / (n : ℝ) ^ (1 - α) := by ring

end FastIterateRate

/-! ### 3. Step 3: Excess Risk (`\eqref{eq:nonasymp2}`), `L¹` Risk (`\eqref{eq:nonasymp3}`),
and Theorem `theo:rates-nonasymp` -/

section CostRatesAndMainTheorem

private lemma avg_mse_sum_le {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) {α C_V : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCV : 0 ≤ C_V)
    (ha_rate : ∀ k : ℕ, 1 ≤ k → a k ≤ C_V / (k : ℝ) ^ (1 - α)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, a (k - 1) ≤ C / (n : ℝ) ^ (1 - α) := by
  let B : ℝ := max (a 0) (2 * C_V)
  have hB_nn : 0 ≤ B := (ha_nn 0).trans (le_max_left _ _)
  let C : ℝ := max 1 (B / α)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ k ∈ Finset.Icc 1 n, a (k - 1) ≤ B * (k : ℝ) ^ (-(1 - α)) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [Nat.sub_self, Nat.cast_one, Real.one_rpow, mul_one]
      exact le_max_left _ _
    · have hkm1_ge1 : 1 ≤ k - 1 := by omega
      have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr hkm1_ge1
      have h2km1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
        have hnat : k ≤ 2 * (k - 1) := by omega
        exact_mod_cast hnat
      have hpow_le : (k : ℝ) ^ (1 - α) ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ (1 - α) := by
        have h1 := Real.rpow_le_rpow hk_pos.le h2km1 (by linarith : 0 ≤ 1 - α)
        rw [Real.mul_rpow (by norm_num) hkm1_pos.le] at h1
        have h2pow : (2 : ℝ) ^ (1 - α) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - α ≤ 1)
        exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hkm1_pos.le _))
      have hdiv : C_V / ((k - 1 : ℕ) : ℝ) ^ (1 - α) ≤ (2 * C_V) / (k : ℝ) ^ (1 - α) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hkm1_pos _) (Real.rpow_pos_of_pos hk_pos _)]
        calc C_V * (k : ℝ) ^ (1 - α) ≤ C_V * (2 * ((k - 1 : ℕ) : ℝ) ^ (1 - α)) :=
              mul_le_mul_of_nonneg_left hpow_le hCV
          _ = 2 * C_V * ((k - 1 : ℕ) : ℝ) ^ (1 - α) := by ring
      calc a (k - 1) ≤ C_V / ((k - 1 : ℕ) : ℝ) ^ (1 - α) := ha_rate (k - 1) hkm1_ge1
        _ ≤ (2 * C_V) / (k : ℝ) ^ (1 - α) := hdiv
        _ ≤ B / (k : ℝ) ^ (1 - α) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk_pos.le _)
        _ = B * (k : ℝ) ^ (-(1 - α)) := by rw [div_eq_mul_inv, Real.rpow_neg hk_pos.le]
  have hsum : ∑ k ∈ Finset.Icc 1 n, a (k - 1) ≤ B * ((n : ℝ) ^ α / α) := by
    calc ∑ k ∈ Finset.Icc 1 n, a (k - 1)
        ≤ ∑ k ∈ Finset.Icc 1 n, B * (k : ℝ) ^ (-(1 - α)) := Finset.sum_le_sum hterm
      _ = B * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(1 - α)) := by rw [← Finset.mul_sum]
      _ ≤ B * ((n : ℝ) ^ (1 - (1 - α)) / (1 - (1 - α))) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le (by linarith) (by linarith) n) hB_nn
      _ = B * ((n : ℝ) ^ α / α) := by congr 2 <;> ring
  have hid : (n : ℝ)⁻¹ * (B * ((n : ℝ) ^ α / α)) = (B / α) / (n : ℝ) ^ (1 - α) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
    have hna : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
    field_simp [hn_pos.ne', hα0.ne', hna]
  calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, a (k - 1)
      ≤ (n : ℝ)⁻¹ * (B * ((n : ℝ) ^ α / α)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = (B / α) / (n : ℝ) ^ (1 - α) := hid
    _ ≤ C / (n : ℝ) ^ (1 - α) :=
        div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)

private lemma integrable_norm_sgnV_sub {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (k : ℕ) :
    Integrable (fun ω ↦ ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖) μProb := by
  have hsq := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
    hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas k
  have hsm : AEStronglyMeasurable (fun ω ↦ ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖) μProb :=
    (((hadpV.mono (ℱ.le k)).sub stronglyMeasurable_const).norm).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hsm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖ - 1)]

private lemma integrable_hEps_step {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (k : ℕ) :
    Integrable (fun ω ↦ hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) μProb := by
  have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas k
  have hm_step : Measurable (fun ω ↦
      hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) :=
    measurable_hEps_comp c ε ν hc_meas ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
      (hadpV.mono (ℱ.le k) le_rfl)
  have hstar_int : Integrable (fun ω ↦ hEps c ε ν (Xseq (k + 1) ω) vStar) μProb := by
    have h1 := integrable_hEps hJ c hε μ hν hc_int vStar
    rw [← hX_law k] at h1
    exact h1.comp_measurable ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
  have hV_int := integrable_norm_sgnV_sub c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
    hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
  refine (hstar_int.abs.add (hV_int.const_mul 2)).mono'
    hm_step.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have hdiff := abs_hEps_sub_le hJ c hε hν hν_sum (Xseq (k + 1) ω)
    (sgnV c ε ν Xseq V₀ α γ β k ω) vStar
  rw [abs_sub_comm, norm_sub_rev] at hdiff
  have htri : |hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)| ≤
      |hEps c ε ν (Xseq (k + 1) ω) vStar| +
        |hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
          hEps c ε ν (Xseq (k + 1) ω) vStar| := by
    simpa [add_sub_cancel] using abs_add_le (hEps c ε ν (Xseq (k + 1) ω) vStar)
      (hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
        hEps c ε ν (Xseq (k + 1) ω) vStar)
  linarith

private lemma integrable_HEps_sub_step {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (k : ℕ) :
    Integrable (fun ω ↦
      HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar) μProb := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hcont : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas k
  have hsm : AEStronglyMeasurable (fun ω ↦
      HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar) μProb :=
    ((hcont.comp_stronglyMeasurable (hadpV.mono (ℱ.le k))).sub
      stronglyMeasurable_const).aestronglyMeasurable
  have hsq := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
    hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
  refine (hsq.const_mul (1 / (2 * ε))).mono' hsm (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar :=
    sub_nonneg.mpr (hvStar_min (Set.mem_univ _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa only [one_div, inv_mul_eq_div] using
    HEps_sub_min_le c hε μ hν hν_sum hc_int hvStar_min (sgnV c ε ν Xseq V₀ α γ β k ω)

private lemma condExp_hEps_step {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (k : ℕ) :
    μProb[fun ω ↦ hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) | ℱ k] =ᵐ[μProb]
      fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) := by
  have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas k
  have hF_meas : Measurable (Function.uncurry (hEps c ε ν)) :=
    measurable_hEps_comp c ε ν hc_meas measurable_fst measurable_snd
  have hint := integrable_hEps_step hJ c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
    hX_meas hX_law hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
  have hcond := condExp_comp_of_indep (ℱ.le k) ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
    (hX_law k) (hX_indep k) hadpV hF_meas hint
  simpa only [HEps_def] using hcond

/-- **Non-asymptotic rates (`\eqref{eq:nonasymp1}` and `\eqref{eq:nonasymp2}`)** under `L¹` cost
integrability: for `0 < α < 1/2`, `0 ≤ β`, `4β < 1 - 2α`, `0 < γ`, `0 ≤ c`, and
`E[Φ(Û_0)] < ∞`, there exists `c_ε > 0` such that for all `n ≥ 1`:
1. `E[‖V̂_n - v*‖²] ≤ c_ε / n^(1 - α)`,
2. `E[‖S̄_n - G_*‖_F²] ≤ c_ε / n^(2β)`,
3. `|E[Ŵ_n] - W_ε(μ, ν)| ≤ c_ε / n^(1 - α)`. -/
theorem sgn_nonAsymptoticRates_basic {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    open scoped Matrix.Norms.Frobenius in
    ∃ c_ε > 0, ∀ n : ℕ, 1 ≤ n →
      (∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤ c_ε / (n : ℝ) ^ (1 - α)) ∧
      (∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb ≤
        c_ε / (n : ℝ) ^ (2 * β)) ∧
      (|(∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν| ≤
        c_ε / (n : ℝ) ^ (1 - α)) := by
  open scoped Matrix.Norms.Frobenius in
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  obtain ⟨C_V, hCV_pos, hCV⟩ := sgnV_mse_rate c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ4 hγ
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int
  obtain ⟨C_S, hCS_pos, hCS⟩ := sgnSBar_mse_rate c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ4
    hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos
    hPhi0_int
  let a : ℕ → ℝ := fun k ↦ ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖ ^ 2 ∂μProb
  obtain ⟨C_avg, hCavg_pos, hCavg⟩ := avg_mse_sum_le (a := a)
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hα0 (by linarith) hCV_pos.le hCV
  let C_W : ℝ := C_avg / (2 * ε)
  let c_ε : ℝ := max (max C_V C_S) C_W
  have hc_pos : 0 < c_ε := hCV_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hOT : primalOTCost c ε μ ν = -HEps c ε μ ν vStar :=
    primalOTCost_eq_neg_HEps_minimizer c hε μ hν hν_sum hc_nonneg hc_int hvStar_min
  refine ⟨c_ε, hc_pos, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (hCV n hn).trans (div_le_div_of_nonneg_right
      ((le_max_left C_V C_S).trans (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (hCS n hn).trans (div_le_div_of_nonneg_right
      ((le_max_right C_V C_S).trans (le_max_left _ _)) (Real.rpow_nonneg hn_pos.le _))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep_int : ∀ k ∈ Finset.Icc 1 n,
        Integrable (fun ω ↦ hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)) μProb :=
      fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h1 := integrable_hEps_step hJ c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
          hX_meas hX_law hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int (k - 1)
        rwa [Nat.sub_add_cancel hk1] at h1
    have hEW : ∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb =
        -((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) ∂μProb) := by
      simp_rw [sgnW_def]
      rw [integral_neg, integral_const_mul, integral_finsetSum _ hstep_int]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcond := condExp_hEps_step hJ c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
        hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int (k - 1)
      have hint_ce := integral_condExp (μ := μProb) (ℱ.le (k - 1))
        (f := fun ω ↦ hEps c ε ν (Xseq (k - 1 + 1) ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω))
      have heq_int : ∫ ω, hEps c ε ν (Xseq (k - 1 + 1) ω)
            (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) ∂μProb =
          ∫ ω, HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) ∂μProb := by
        rw [← hint_ce]
        exact integral_congr_ae hcond
      rwa [Nat.sub_add_cancel hk1] at heq_int
    have hdiff_eq : (∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν =
        -((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) -
            HEps c ε μ ν vStar) ∂μProb) := by
      rw [hEW, hOT]
      have hsub_sum : ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) - HEps c ε μ ν vStar) ∂μProb =
          (∑ k ∈ Finset.Icc 1 n,
            ∫ ω, HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) ∂μProb) -
          (n : ℝ) * HEps c ε μ ν vStar := by
        have hterm_eq : ∀ k ∈ Finset.Icc 1 n,
            ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) - HEps c ε μ ν vStar) ∂μProb =
            (∫ ω, HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) ∂μProb) -
              HEps c ε μ ν vStar := fun k _ ↦ by
          have hsub_int := integrable_HEps_sub_step c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
            hc_meas hc_int hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int (k - 1)
          have hH_int : Integrable (fun ω ↦
              HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)) μProb :=
            (hsub_int.add (integrable_const (HEps c ε μ ν vStar))).congr
              (ae_of_all _ fun ω ↦ by simp)
          rw [integral_sub hH_int (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul]
        have hcard : n + 1 - 1 = n := by omega
        rw [hcard]
      rw [hsub_sum]
      field_simp [hn_pos.ne']
      ring
    rw [hdiff_eq, abs_neg]
    have hnn_sum : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) - HEps c ε μ ν vStar) ∂μProb :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦
        integral_nonneg fun ω ↦ sub_nonneg.mpr (hvStar_min (Set.mem_univ _)))
    rw [abs_of_nonneg hnn_sum]
    have hsum_le : ∑ k ∈ Finset.Icc 1 n,
        ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) - HEps c ε μ ν vStar) ∂μProb ≤
        (1 / (2 * ε)) * ∑ k ∈ Finset.Icc 1 n, a (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsub_int := integrable_HEps_sub_step c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
        hc_meas hc_int hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int (k - 1)
      have hsq_int := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
        hc_meas hc_int hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int (k - 1)
      have h1 := integral_mono hsub_int (hsq_int.const_mul (1 / (2 * ε))) fun ω ↦ by
        simpa only [one_div, inv_mul_eq_div] using
          HEps_sub_min_le c hε μ hν hν_sum hc_int hvStar_min (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)
      rwa [integral_const_mul] at h1
    calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) - HEps c ε μ ν vStar) ∂μProb
        ≤ (1 / (2 * ε)) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, a (k - 1)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
          linarith
      _ ≤ (1 / (2 * ε)) * (C_avg / (n : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (hCavg n hn) (by positivity)
      _ = C_W / (n : ℝ) ^ (1 - α) := by dsimp only [C_W]; ring
      _ ≤ c_ε / (n : ℝ) ^ (1 - α) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)

private lemma memLp_sum_range {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_L2 : ∀ k, MemLp (ξ k) 2 μProb) :
    ∀ n : ℕ, MemLp (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) 2 μProb := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have heq : (fun ω ↦ ∑ k ∈ Finset.range (m + 1), ξ k ω) =
        (fun ω ↦ ∑ k ∈ Finset.range m, ξ k ω) + ξ m :=
      funext fun ω ↦ Finset.sum_range_succ (fun k ↦ ξ k ω) m
    rw [heq]
    exact ih.add (hξ_L2 m)

private lemma integral_sum_martingale_sq {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {ℱ : Filtration ℕ m0}
    {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μProb)
    (hξ_mart : ∀ k, μProb[ξ k | ℱ k] =ᵐ[μProb] 0) :
    ∀ n : ℕ, ∫ ω, (∑ k ∈ Finset.range n, ξ k ω) ^ 2 ∂μProb =
      ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μProb := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, ξ k ω
    have hS_sm : StronglyMeasurable[ℱ m] S := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k hk ↦ ?_
      exact (hξ_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    have hS_L2 : MemLp S 2 μProb := memLp_sum_range hξ_L2 m
    have hS_sq : Integrable (fun ω ↦ S ω ^ 2) μProb :=
      (hS_L2.integrable_mul hS_L2).congr (ae_of_all _ fun ω ↦ by simp [sq])
    have hξ_sq : Integrable (fun ω ↦ ξ m ω ^ 2) μProb :=
      ((hξ_L2 m).integrable_mul (hξ_L2 m)).congr (ae_of_all _ fun ω ↦ by simp [sq])
    have hSξ_int : Integrable (fun ω ↦ S ω * ξ m ω) μProb := hS_L2.integrable_mul (hξ_L2 m)
    have hcross : ∫ ω, S ω * ξ m ω ∂μProb = 0 := by
      have hce : μProb[fun ω ↦ S ω * ξ m ω | ℱ m] =ᵐ[μProb]
          fun ω ↦ S ω * μProb[ξ m | ℱ m] ω :=
        condExp_mul_of_stronglyMeasurable_left hS_sm hSξ_int ((hξ_L2 m).integrable one_le_two)
      have hce0 : μProb[fun ω ↦ S ω * ξ m ω | ℱ m] =ᵐ[μProb] 0 := by
        filter_upwards [hce, hξ_mart m] with ω h1 h2
        simp [h1, h2]
      rw [← integral_condExp (ℱ.le m), integral_congr_ae hce0]
      simp
    have hexpand : (fun ω ↦ (∑ k ∈ Finset.range (m + 1), ξ k ω) ^ 2) =
        fun ω ↦ (S ω ^ 2 + 2 * (S ω * ξ m ω)) + ξ m ω ^ 2 := by
      ext ω
      rw [Finset.sum_range_succ]
      dsimp only [S]
      ring
    have h12 : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * ξ m ω)) μProb :=
      hS_sq.add (hSξ_int.const_mul 2)
    rw [hexpand, integral_add h12 hξ_sq, integral_add hS_sq (hSξ_int.const_mul 2),
      integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_range_succ, ih]

/-- **Theorem `theo:rates-nonasymp` (`\eqref{eq:nonasymp1}`, `\eqref{eq:nonasymp2}`,
`\eqref{eq:nonasymp3}`)**: under `0 < α < 1/2`, `0 ≤ β`, `4β < 1 - 2α`, `0 < γ`, `0 ≤ c`,
`∫ c(x, y_j)² dμ(x) < ∞`, and `E[Φ(Û_0)] < ∞`, there exists `c_ε > 0` such that for all `n ≥ 1`:
1. `E[‖V̂_n - v*‖²] ≤ c_ε / n^(1 - α)`,
2. `E[‖S̄_n - G_*‖_F²] ≤ c_ε / n^(2β)`,
3. `|E[Ŵ_n] - W_ε(μ, ν)| ≤ c_ε / n^(1 - α)`,
4. `E[|Ŵ_n - W_ε(μ, ν)|] ≤ c_ε / √n`. -/
theorem sgn_nonAsymptoticRates {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_sq_int : ∀ j, Integrable (fun x ↦ c x j ^ 2) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    open scoped Matrix.Norms.Frobenius in
    ∃ c_ε > 0, ∀ n : ℕ, 1 ≤ n →
      (∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤ c_ε / (n : ℝ) ^ (1 - α)) ∧
      (∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb ≤
        c_ε / (n : ℝ) ^ (2 * β)) ∧
      (|(∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν| ≤
        c_ε / (n : ℝ) ^ (1 - α)) ∧
      (∫ ω, |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν| ∂μProb ≤
        c_ε / Real.sqrt (n : ℝ)) := by
  open scoped Matrix.Norms.Frobenius in
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ := fun j ↦
    (memLp_two_iff_integrable_sq (hc_meas j).stronglyMeasurable.aestronglyMeasurable).mpr
      (hc_sq_int j)
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ (hc_L2 j).integrable one_le_two
  obtain ⟨C₁, hC1_pos, hC1⟩ := sgn_nonAsymptoticRates_basic c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1
    hβ0 hαβ4 hγ hc_nonneg hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth
    hvStar_min hGpos hPhi0_int
  have hOT : primalOTCost c ε μ ν = -HEps c ε μ ν vStar :=
    primalOTCost_eq_neg_HEps_minimizer c hε μ hν hν_sum hc_nonneg hc_int hvStar_min
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) -
      hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)
  have hcontH : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  have hξ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦ by
    have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas k
    have hV_kp1 : Measurable[ℱ (k + 1)] (sgnV c ε ν Xseq V₀ α γ β k) :=
      hadpV.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have h1 : Measurable[ℱ (k + 1)] (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω)) :=
      hcontH.measurable.comp hV_kp1
    have h2 : Measurable[ℱ (k + 1)]
        (fun ω ↦ hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) :=
      measurable_hEps_comp c ε ν hc_meas (hX_meas k) hV_kp1
    exact (h1.sub h2).stronglyMeasurable
  let hStar : ℝ := HEps c ε μ ν vStar
  have hstar_L2_x : MemLp (fun x ↦ hEps c ε ν x vStar - hStar) 2 μ :=
    (memLp_two_hEps hJ c hε μ hν hc_L2 vStar).sub (memLp_const _)
  have hstar_sq_int_x : Integrable (fun x ↦ (hEps c ε ν x vStar - hStar) ^ 2) μ :=
    (hstar_L2_x.integrable_mul hstar_L2_x).congr (ae_of_all _ fun x ↦ by simp [sq])
  let σ₀_sq : ℝ := ∫ x, (hEps c ε ν x vStar - hStar) ^ 2 ∂μ
  have hσ0_nn : 0 ≤ σ₀_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hV_sq_unif : ∀ k, ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖ ^ 2 ∂μProb ≤
      max (∫ ω, ‖V₀ ω - vStar‖ ^ 2 ∂μProb) C₁ := fun k ↦ by
    rcases k with _ | m
    · simp only [sgnV_zero]; exact le_max_left _ _
    · have h1 := (hC1 (m + 1) (Nat.succ_pos m)).1
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - α) :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) (by linarith)
      have hle : C₁ / ((m + 1 : ℕ) : ℝ) ^ (1 - α) ≤ C₁ := by
        simpa only [div_one] using div_le_div_of_nonneg_left hC1_pos.le one_pos hge1
      exact (h1.trans hle).trans (le_max_right _ _)
  let M_V : ℝ := max (∫ ω, ‖V₀ ω - vStar‖ ^ 2 ∂μProb) C₁
  have hMV_nn : 0 ≤ M_V := hC1_pos.le.trans (le_max_right _ _)
  let M_ξ : ℝ := 2 * σ₀_sq + 32 * M_V
  have hMξ_nn : 0 ≤ M_ξ := by positivity
  have hξ_sq_pt : ∀ k ω, (ξ k ω) ^ 2 ≤
      2 * (hEps c ε ν (Xseq (k + 1) ω) vStar - hStar) ^ 2 +
        32 * ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖ ^ 2 := fun k ω ↦ by
    have h1 := abs_hEps_sub_le hJ c hε hν hν_sum (Xseq (k + 1) ω)
      (sgnV c ε ν Xseq V₀ α γ β k ω) vStar
    have h2 := abs_HEps_sub_le c hε μ hν hν_sum hc_int (sgnV c ε ν Xseq V₀ α γ β k ω) vStar
    rw [abs_sub_comm, norm_sub_rev] at h1 h2
    have hsplit : ξ k ω = (hStar - hEps c ε ν (Xseq (k + 1) ω) vStar) +
        ((HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - hStar) -
          (hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
            hEps c ε ν (Xseq (k + 1) ω) vStar)) := by dsimp only [ξ, hStar]; ring
    have habs : |ξ k ω| ≤ |hEps c ε ν (Xseq (k + 1) ω) vStar - hStar| +
        4 * ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖ := by
      rw [hsplit]
      have ha := abs_add_le (hStar - hEps c ε ν (Xseq (k + 1) ω) vStar)
        ((HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - hStar) -
          (hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
            hEps c ε ν (Xseq (k + 1) ω) vStar))
      have hb := abs_sub (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - hStar)
        (hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
          hEps c ε ν (Xseq (k + 1) ω) vStar)
      rw [abs_sub_comm] at ha
      dsimp only [hStar] at ha hb ⊢
      linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (|hEps c ε ν (Xseq (k + 1) ω) vStar - hStar| -
      4 * ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖),
      sq_abs (hEps c ε ν (Xseq (k + 1) ω) vStar - hStar)]
  have hξ_L2 : ∀ k, MemLp (ξ k) 2 μProb := fun k ↦ by
    have hstar_k : Integrable (fun ω ↦
        (hEps c ε ν (Xseq (k + 1) ω) vStar - hStar) ^ 2) μProb := by
      have h1 : Integrable (fun x ↦ (hEps c ε ν x vStar - hStar) ^ 2)
          (Measure.map (Xseq (k + 1)) μProb) := (hX_law k).symm ▸ hstar_sq_int_x
      exact h1.comp_measurable ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
    have hV_k := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
      hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    refine (memLp_two_iff_integrable_sq
      ((hξ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr ?_
    refine ((hstar_k.const_mul 2).add (hV_k.const_mul 32)).mono'
      ((((hξ_meas k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Pi.add_apply] using hξ_sq_pt k ω
  have hξ_sq_le : ∀ k, ∫ ω, (ξ k ω) ^ 2 ∂μProb ≤ M_ξ := fun k ↦ by
    have hstar_k : Integrable (fun ω ↦
        (hEps c ε ν (Xseq (k + 1) ω) vStar - hStar) ^ 2) μProb := by
      have h1 : Integrable (fun x ↦ (hEps c ε ν x vStar - hStar) ^ 2)
          (Measure.map (Xseq (k + 1)) μProb) := (hX_law k).symm ▸ hstar_sq_int_x
      exact h1.comp_measurable ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
    have hV_k := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
      hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    have hξ_sq_int : Integrable (fun ω ↦ (ξ k ω) ^ 2) μProb :=
      ((hξ_L2 k).integrable_mul (hξ_L2 k)).congr (ae_of_all _ fun ω ↦ by simp [sq])
    have hmono := integral_mono hξ_sq_int ((hstar_k.const_mul 2).add (hV_k.const_mul 32))
      (hξ_sq_pt k)
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hstar_k.const_mul 2) (hV_k.const_mul 32), integral_const_mul,
      integral_const_mul] at hmono
    have hstar_eq : ∫ ω, (hEps c ε ν (Xseq (k + 1) ω) vStar - hStar) ^ 2 ∂μProb =
        σ₀_sq := by
      dsimp only [σ₀_sq]
      have haesm : AEStronglyMeasurable (fun x ↦ (hEps c ε ν x vStar - hStar) ^ 2)
          (Measure.map (Xseq (k + 1)) μProb) :=
        (hX_law k).symm ▸ (hstar_L2_x.aestronglyMeasurable.pow 2)
      rw [← hX_law k]
      exact (integral_map ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable haesm).symm
    rw [hstar_eq] at hmono
    have hVk_le := hV_sq_unif k
    dsimp only [M_ξ, M_V] at hmono hVk_le ⊢
    linarith
  have hξ_mart : ∀ k, μProb[ξ k | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
    have hsub_int := integrable_HEps_sub_step c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas
      hc_int hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    have hH_int : Integrable (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω)) μProb :=
      (hsub_int.add (integrable_const (HEps c ε μ ν vStar))).congr
        (ae_of_all _ fun ω ↦ by simp)
    have hh_int := integrable_hEps_step hJ c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
      hX_meas hX_law hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    have hH_sm : StronglyMeasurable[ℱ k]
        (fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω)) :=
      hcontH.comp_stronglyMeasurable (stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas
        hV0_meas k)
    have h1 := condExp_sub hH_int hh_int (ℱ k)
    have h2 : μProb[fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) | ℱ k] =
        fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) hH_sm hH_int
    have h3 := condExp_hEps_step hJ c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
      hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    filter_upwards [h1, h3] with ω hω1 hω3
    change μProb[(fun ω ↦ HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω)) -
      (fun ω ↦ hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) | ℱ k] ω = 0
    rw [hω1, Pi.sub_apply, h2, hω3, sub_self]
  let c_ε : ℝ := max C₁ (Real.sqrt M_ξ + C₁)
  have hc_pos : 0 < c_ε := hC1_pos.trans_le (le_max_left _ _)
  refine ⟨c_ε, hc_pos, fun n hn ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (hC1 n hn).1.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (hC1 n hn).2.1.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (hC1 n hn).2.2.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let M_n : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω
    let B_n : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n,
      (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar)
    have hdecomp : ∀ ω, sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν =
        (n : ℝ)⁻¹ * M_n ω - (n : ℝ)⁻¹ * B_n ω := fun ω ↦ by
      rw [sgnW_def, hOT]
      have hsum_shift : ∑ k ∈ Finset.Icc 1 n,
            hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) =
          ∑ k ∈ Finset.range n,
            hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
      rw [hsum_shift]
      have hdiff_sum : M_n ω - B_n ω =
          (n : ℝ) * HEps c ε μ ν vStar -
            ∑ k ∈ Finset.range n,
              hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) := by
        dsimp only [M_n, B_n, ξ]
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k ∈ Finset.range n,
            (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) -
              hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) -
            (HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) - HEps c ε μ ν vStar) =
            HEps c ε μ ν vStar -
              hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      calc -((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) -
            -HEps c ε μ ν vStar
          = (n : ℝ)⁻¹ * ((n : ℝ) * HEps c ε μ ν vStar -
              ∑ k ∈ Finset.range n,
                hEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) := by
            field_simp [hn_pos.ne']; ring
        _ = (n : ℝ)⁻¹ * (M_n ω - B_n ω) := by rw [hdiff_sum]
        _ = (n : ℝ)⁻¹ * M_n ω - (n : ℝ)⁻¹ * B_n ω := by ring
    have hM_L2 : MemLp M_n 2 μProb := memLp_sum_range hξ_L2 n
    have hM_int : Integrable M_n μProb := hM_L2.integrable one_le_two
    have hM_sq : Integrable (fun ω ↦ M_n ω ^ 2) μProb :=
      (hM_L2.integrable_mul hM_L2).congr (ae_of_all _ fun ω ↦ by simp [sq])
    have hB_int : Integrable B_n μProb :=
      integrable_finsetSum (Finset.range n) fun k _ ↦
        integrable_HEps_sub_step c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
          hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int k
    have hB_nn : ∀ ω, 0 ≤ B_n ω := fun ω ↦ Finset.sum_nonneg fun k _ ↦
      sub_nonneg.mpr (hvStar_min (Set.mem_univ _))
    have hW_abs_int : Integrable (fun ω ↦
        |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν|) μProb := by
      have heq : (fun ω ↦ |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν|) =
          fun ω ↦ |(n : ℝ)⁻¹ * M_n ω - (n : ℝ)⁻¹ * B_n ω| :=
        funext fun ω ↦ congrArg abs (hdecomp ω)
      rw [heq]
      exact ((hM_int.const_mul _).sub (hB_int.const_mul _)).abs
    have htri_int : ∫ ω, |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν| ∂μProb ≤
        (n : ℝ)⁻¹ * (∫ ω, |M_n ω| ∂μProb) + (n : ℝ)⁻¹ * (∫ ω, B_n ω ∂μProb) := by
      have hpt : ∀ ω, |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν| ≤
          (n : ℝ)⁻¹ * |M_n ω| + (n : ℝ)⁻¹ * B_n ω := fun ω ↦ by
        rw [hdecomp ω]
        calc |(n : ℝ)⁻¹ * M_n ω - (n : ℝ)⁻¹ * B_n ω|
            ≤ |(n : ℝ)⁻¹ * M_n ω| + |(n : ℝ)⁻¹ * B_n ω| := abs_sub _ _
          _ = (n : ℝ)⁻¹ * |M_n ω| + (n : ℝ)⁻¹ * B_n ω := by
              rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
                abs_of_nonneg (hB_nn ω)]
      have h1 := integral_mono hW_abs_int ((hM_int.abs.const_mul _).add (hB_int.const_mul _)) hpt
      simp only [Pi.add_apply] at h1
      rwa [integral_add (hM_int.abs.const_mul _) (hB_int.const_mul _),
        integral_const_mul, integral_const_mul] at h1
    have hM_bound : (n : ℝ)⁻¹ * (∫ ω, |M_n ω| ∂μProb) ≤ Real.sqrt M_ξ / Real.sqrt (n : ℝ) := by
      have hcs := sq_integral_abs_le_integral_sq hM_int hM_sq
      have horth := integral_sum_martingale_sq hξ_meas hξ_L2 hξ_mart n
      have hsum_le : ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μProb ≤ (n : ℝ) * M_ξ := by
        calc ∑ k ∈ Finset.range n, ∫ ω, (ξ k ω) ^ 2 ∂μProb
            ≤ ∑ _k ∈ Finset.range n, M_ξ := Finset.sum_le_sum fun k _ ↦ hξ_sq_le k
          _ = (n : ℝ) * M_ξ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsq_le : (∫ ω, |M_n ω| ∂μProb) ^ 2 ≤ (n : ℝ) * M_ξ := by
        dsimp only [M_n] at hcs ⊢; linarith
      have habs_le : ∫ ω, |M_n ω| ∂μProb ≤ Real.sqrt (n : ℝ) * Real.sqrt M_ξ := by
        have hnn : 0 ≤ ∫ ω, |M_n ω| ∂μProb := integral_nonneg fun _ ↦ abs_nonneg _
        calc ∫ ω, |M_n ω| ∂μProb
            = Real.sqrt ((∫ ω, |M_n ω| ∂μProb) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt ((n : ℝ) * M_ξ) := Real.sqrt_le_sqrt hsq_le
          _ = Real.sqrt (n : ℝ) * Real.sqrt M_ξ := Real.sqrt_mul hn_pos.le M_ξ
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc (n : ℝ)⁻¹ * ∫ ω, |M_n ω| ∂μProb
          ≤ (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt M_ξ) :=
            mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hn_pos.le)
        _ = Real.sqrt M_ξ / Real.sqrt (n : ℝ) := by
            have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            field_simp [hn_pos.ne', hsqrt_pos.ne']
            linarith [congrArg (Real.sqrt M_ξ * ·) hnsq]
    have hB_bound : (n : ℝ)⁻¹ * (∫ ω, B_n ω ∂μProb) ≤ C₁ / Real.sqrt (n : ℝ) := by
      have hEB_eq : (n : ℝ)⁻¹ * (∫ ω, B_n ω ∂μProb) =
          |((∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν)| := by
        have hEM : ∫ ω, M_n ω ∂μProb = 0 := by
          dsimp only [M_n]
          rw [integral_finsetSum _ fun k _ ↦ (hξ_L2 k).integrable one_le_two]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← integral_condExp (ℱ.le k), integral_congr_ae (hξ_mart k)]
          simp
        have hEW_sub : (∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν =
            -((n : ℝ)⁻¹ * ∫ ω, B_n ω ∂μProb) := by
          have h1 : (∫ ω, sgnW c ε ν Xseq V₀ α γ β n ω ∂μProb) - primalOTCost c ε μ ν =
              ∫ ω, (sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν) ∂μProb := by
            have hW_int : Integrable (fun ω ↦ sgnW c ε ν Xseq V₀ α γ β n ω) μProb := by
              have hdecomp' : (fun ω ↦ sgnW c ε ν Xseq V₀ α γ β n ω) = fun ω ↦
                  ((n : ℝ)⁻¹ * M_n ω - (n : ℝ)⁻¹ * B_n ω) + primalOTCost c ε μ ν :=
                funext fun ω ↦ by linarith [hdecomp ω]
              rw [hdecomp']
              exact ((hM_int.const_mul _).sub (hB_int.const_mul _)).add (integrable_const _)
            rw [integral_sub hW_int (integrable_const _), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
          rw [h1]
          simp_rw [hdecomp]
          rw [integral_sub (hM_int.const_mul _) (hB_int.const_mul _), integral_const_mul,
            integral_const_mul, hEM, mul_zero, zero_sub]
        rw [hEW_sub, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (integral_nonneg hB_nn))]
      rw [hEB_eq]
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 - α) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      exact (hC1 n hn).2.2.trans
        (div_le_div_of_nonneg_left hC1_pos.le (Real.sqrt_pos.mpr hn_pos) hsqrt_le)
    calc ∫ ω, |sgnW c ε ν Xseq V₀ α γ β n ω - primalOTCost c ε μ ν| ∂μProb
        ≤ (n : ℝ)⁻¹ * (∫ ω, |M_n ω| ∂μProb) + (n : ℝ)⁻¹ * (∫ ω, B_n ω ∂μProb) := htri_int
      _ ≤ Real.sqrt M_ξ / Real.sqrt (n : ℝ) + C₁ / Real.sqrt (n : ℝ) :=
          add_le_add hM_bound hB_bound
      _ = (Real.sqrt M_ξ + C₁) / Real.sqrt (n : ℝ) := by ring
      _ ≤ c_ε / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end CostRatesAndMainTheorem

end Papers.arxiv_2107_05291
