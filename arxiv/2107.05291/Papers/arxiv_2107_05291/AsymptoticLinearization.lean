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

public import Papers.arxiv_2107_05291.AsymptoticSpectral

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# SGN Linearization (`\eqref{eq:maindecVhatn}`) and Remainder Negligibility

Linearization of the stochastic Gauss–Newton iterates around `v*` (`\eqref{eq:maindecVhatn}` of
Section 6.3, `subsec:an-conv-proof`) and almost sure negligibility of the deterministic initial
transient and Taylor/inverse remainder (`\eqref{eq:RnCLT}`) in `arXiv:2107.05291`:

1. **Linearization recursion (`sgnAsympU_succ_eq`, `sgnAsympU_eq_pMat_sub_Qfull_sub_DeltaVec`)**:
   exact decomposition `Û_{n+1} = P_0^n Û_1 - Q_{n+1}^{full} - Δ_n` for `n ≥ 1`.
2. **Initial and remainder decay (`tendsto_sqrt_mul_pMat_sgnAsympU_one_zero`,
   `ae_tendsto_sqrt_mul_sgnAsympDeltaVec_zero`)**: almost sure decay `√n P_0^n Û_1 → 0` and
   `√n Δ_n → 0` under `0 < β < 1/2` and `1/2 < orthLambdaMin Γ_*`.

## Source correspondence

* Section 6.3 (`subsec:an-conv-proof`, `\eqref{eq:decVhatn3}`, `\eqref{eq:maindecVhatn}`,
  `\eqref{eq:RnCLT}`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. SGN Linearization Processes (`\eqref{eq:maindecVhatn}`) -/

section LinearizationDefs

/-- Linearized SGN state `Û_n = G_*^{1/2} (V̂_n - v*)` (`\eqref{eq:decVhatn3}`) for `α = 0`. -/
noncomputable def sgnAsympU {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin J) :=
  (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)

/-- Martingale noise increment `ε_{k+1} = ∇_v h_ε(X_{k+1}, V̂_k) - ∇ H_ε(V̂_k)` (`α = 0`). -/
noncomputable def sgnAsympNoise {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin J) :=
  gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
    gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)

/-- Empirical preconditioning transfer matrix `A_k = G_*^{1/2} P_J S̄_k⁻¹ P_J`
(`\eqref{eq:defAn}`). -/
noncomputable def sgnAsympAmat {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  CFC.sqrt (gradCov c ε μ ν vStar) *
    (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J)

/-- Inverse-error matrix `B_k = G_*^{1/2} P_J (S̄_k⁻¹ - G_*⁻) P_J ∇² H_ε(v*)`
(`\eqref{eq:defBn}`). -/
noncomputable def sgnAsympBmat {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  CFC.sqrt (gradCov c ε μ ν vStar) *
    (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J -
      (gradCov c ε μ ν vStar).covariancePseudoInverse) *
    hessHEps c ε μ ν vStar

/-- Remainder vector `T_k = A_k δ_k + B_k (V̂_k - v*)` (`\eqref{eq:decVhatn3}`). -/
noncomputable def sgnAsympTvec {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
      (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
        (hessHEps c ε μ ν vStar).toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)) +
    (sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
      (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)

/-- Full martingale term `Q_{n+1} = ∑_{k=1}^n k⁻¹ P_k^n A_k ε_{k+1}` (`\eqref{eq:maindecVhatn}`). -/
noncomputable def sgnAsympQfull {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
    ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
      (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))

/-- Asymptotically equivalent martingale term
`Q_{n+1}^{clean} = ∑_{k=1}^n k⁻¹ P_k^n G_*^{-1/2} ε_{k+1}`. -/
noncomputable def sgnAsympQclean {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  let G := gradCov c ε μ ν vStar
  let Γ := gammaMatrix G (hessHEps c ε μ ν vStar)
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
    ((CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
      (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))

/-- Linearization remainder `Δ_n = ∑_{k=1}^n k⁻¹ P_k^n T_k` (`\eqref{eq:Deltanrate}`). -/
noncomputable def sgnAsympDeltaVec {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
    (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω)

theorem sgnAsympU_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J)) (n : ℕ) (ω : Ω) :
    sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω =
      (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
        (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) := rfl

theorem sgnAsympNoise_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (k : ℕ) (ω : Ω) :
    sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω =
      gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
        gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) := rfl

theorem sgnAsympAmat_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) :
    sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω =
      CFC.sqrt (gradCov c ε μ ν vStar) *
        (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J) := rfl

theorem sgnAsympBmat_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) :
    sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω =
      CFC.sqrt (gradCov c ε μ ν vStar) *
        (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J -
          (gradCov c ε μ ν vStar).covariancePseudoInverse) *
        hessHEps c ε μ ν vStar := rfl

theorem sgnAsympTvec_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (k : ℕ) (ω : Ω) :
    sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω =
      (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
            (hessHEps c ε μ ν vStar).toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)) +
        (sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar) := rfl

theorem sgnAsympQfull_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ •
        (pMat (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) k n).toEuclideanLin
          ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
            (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := rfl

theorem sgnAsympQclean_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ •
        (pMat (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) k n).toEuclideanLin
          ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin
            (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := rfl

theorem sgnAsympDeltaVec_def {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ •
        (pMat (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)) k n).toEuclideanLin
          (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω) := rfl

end LinearizationDefs

/-! ### 2. Measurability, Noise Moment Control, and Linearization Identity -/

section MeasurabilityAndRecursion

private lemma toEuclideanLin_mul_apply_lin {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma measurable_const_mul_mat_lin {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    (C : Matrix (Fin J) (Fin J) ℝ) {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) :
    Measurable[m] (fun ω ↦ C * A ω) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (hA.eval_matrix (i := l) (j := j))

private lemma measurable_mat_mul_const_lin {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (C : Matrix (Fin J) (Fin J) ℝ) :
    Measurable[m] (fun ω ↦ A ω * C) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (hA.eval_matrix (i := i) (j := l)).mul measurable_const

private lemma measurable_mat_toEuclideanLin_pair_lin {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} {v : Ω → EuclideanSpace ℝ (Fin J)}
    (hA : Measurable[m] A) (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hcomp : ∀ i : Fin J, Measurable[m] (fun ω ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hA.eval_matrix (i := i) (j := j)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv)
  have heq : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) := by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcomp)

lemma sgnAsympAmat_measurable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (vStar : EuclideanSpace ℝ (Fin J)) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) :
    Measurable[ℱ k] (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k) := by
  have hp := measurable_proj_sgnSBar_inv c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  exact measurable_const_mul_mat_lin (CFC.sqrt (gradCov c ε μ ν vStar)) hp

lemma sgnAsympNoise_stronglyMeasurable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (sgnAsympNoise c ε μ ν Xseq V₀ γ β k) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  have hV_k1 : Measurable[ℱ (k + 1)] (sgnV c ε ν Xseq V₀ 0 γ β k) :=
    hadpV.mono (ℱ.mono k.le_succ) le_rfl
  have h1 := (measurable_gradhEps_comp c ε ν hc_meas (hX_meas k) hV_k1).stronglyMeasurable
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  exact h1.sub (hcont_g.comp_stronglyMeasurable hV_k1.stronglyMeasurable)

lemma sgnAsympQfull_stronglyMeasurable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    StronglyMeasurable[ℱ (n + 1)] (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n) := by
  let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
  change StronglyMeasurable[ℱ (n + 1)] fun ω ↦
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
      ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
  refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun k hk ↦ ?_
  have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hk).2
  have hA := (sgnAsympAmat_measurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas k).mono
    (ℱ.mono (k.le_succ.trans hkn)) le_rfl
  have hN := ((sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
    hX_meas hV0_meas k).mono (ℱ.mono hkn)).measurable
  have hm := measurable_const_mul_mat_lin ((k : ℝ)⁻¹ • pMat Γ k n) hA
  have hvec := measurable_mat_toEuclideanLin_pair_lin hm hN
  have heq : (fun ω ↦
        ((k : ℝ)⁻¹ • pMat Γ k n * sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) =
      fun ω ↦ (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
        ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := by
    ext ω i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  exact heq ▸ hvec.stronglyMeasurable

lemma sgnAsympQclean_stronglyMeasurable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    StronglyMeasurable[ℱ (n + 1)] (sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n) := by
  let G := gradCov c ε μ ν vStar
  let Γ := gammaMatrix G (hessHEps c ε μ ν vStar)
  change StronglyMeasurable[ℱ (n + 1)] fun ω ↦
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
      ((CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
  refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun k hk ↦ ?_
  have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hk).2
  have hN := (sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
    hX_meas hV0_meas k).mono (ℱ.mono hkn)
  let L : EuclideanSpace ℝ (Fin J) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
    ((k : ℝ)⁻¹ • ((pMat Γ k n).toEuclideanLin.comp
      (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin)).toContinuousLinearMap
  exact L.continuous.comp_stronglyMeasurable hN

lemma sgnAsympU_stronglyMeasurable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (vStar : EuclideanSpace ℝ (Fin J)) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    StronglyMeasurable[ℱ n] (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n) := by
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas n
  let L : EuclideanSpace ℝ (Fin J) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
    (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin.toContinuousLinearMap
  exact L.continuous.comp_stronglyMeasurable
    (hadpV.stronglyMeasurable.sub stronglyMeasurable_const)

lemma norm_sgnAsympNoise_le {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (k : ℕ) (ω : Ω) :
    ‖sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω‖ ≤ 4 := by
  calc ‖gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
          gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖
      ≤ ‖gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖ +
          ‖gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖ := norm_sub_le _ _
    _ ≤ 2 + 2 := add_le_add (norm_gradhEps_le c ε hν hν_sum _ _)
          (norm_gradHEps_le c ε μ hν hν_sum _)
    _ = 4 := by norm_num

lemma condExp_sgnAsympNoise_eq_zero {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) :
    μProb[sgnAsympNoise c ε μ ν Xseq V₀ γ β k | ℱ k] =ᵐ[μProb] 0 := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  let F : X → EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) := fun x v ↦ gradhEps c ε ν x v
  have hF_meas : Measurable (Function.uncurry F) := measurable_gradhEps c ε ν hc_meas
  have hX_amb : Measurable (Xseq (k + 1)) := (hX_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hV_amb : Measurable (sgnV c ε ν Xseq V₀ 0 γ β k) := hadpV.mono (ℱ.le k) le_rfl
  have hF_int : Integrable
      (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb :=
      (hF_meas.comp (hX_amb.prodMk hV_amb)).stronglyMeasurable.aestronglyMeasurable
    exact Integrable.of_bound hsm 2 (ae_of_all _ fun ω ↦ norm_gradhEps_le c ε hν hν_sum _ _)
  have hcf := condExp_comp_of_indep (ℱ.le k) hX_amb (hX_law k) (hX_indep k) hadpV hF_meas hF_int
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  have hg_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)) :=
    hcont_g.comp_stronglyMeasurable hadpV.stronglyMeasurable
  have hg_int : Integrable
      (fun ω ↦ gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb :=
    Integrable.of_bound (hg_sm.mono (ℱ.le k)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ norm_gradHEps_le c ε μ hν hν_sum _)
  have hcg := condExp_of_stronglyMeasurable (ℱ.le k) hg_sm hg_int
  have hsub := condExp_sub hF_int hg_int (ℱ k)
  filter_upwards [hsub, hcf] with ω hs hc
  have h_eq : sgnAsympNoise c ε μ ν Xseq V₀ γ β k =
      (fun ω' ↦ F (Xseq (k + 1) ω') (sgnV c ε ν Xseq V₀ 0 γ β k ω')) -
        fun ω' ↦ gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω') := rfl
  change μProb[sgnAsympNoise c ε μ ν Xseq V₀ γ β k | ℱ k] ω = 0
  rw [h_eq, hs]
  dsimp only [Pi.sub_apply]
  rw [hc, hcg, ← gradHEps_def, sub_self]

private lemma gradCov_psd_vJ {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J)) :
    (gradCov c ε μ ν vStar).PosSemidef ∧ (gradCov c ε μ ν vStar).mulVec (vJ J).ofLp = 0 :=
  ⟨gradCov_posSemidef c ε μ hν hν_sum hc_meas vStar,
    gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar⟩

private lemma gammaMatrix_spectral_setup {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J)) (hH_psd : (hessHEps c ε μ ν vStar).PosSemidef) :
    let G := gradCov c ε μ ν vStar
    let Γ := gammaMatrix G (hessHEps c ε μ ν vStar)
    Γ.IsHermitian ∧ Γ.mulVec (vJ J).ofLp = 0 ∧ Γ.PosSemidef :=
  let G := gradCov c ε μ ν vStar
  have hG_psd := gradCov_posSemidef c ε μ hν hν_sum hc_meas vStar
  have hGv := gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar
  ⟨gammaMatrix_isHermitian G hH_psd.isHermitian,
    gammaMatrix_mulVec_vJ (hessHEps c ε μ ν vStar) hG_psd.isHermitian hGv,
    gammaMatrix_posSemidef G hH_psd⟩

/-- One-step linearization recursion `\eqref{eq:decVhatn3}` for `n ≥ 1`. -/
lemma sgnAsympU_succ_eq {X Ω : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    {n : ℕ} (hn1 : 1 ≤ n) (ω : Ω) :
    let G := gradCov c ε μ ν vStar
    let H := hessHEps c ε μ ν vStar
    let Γ := gammaMatrix G H
    sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω =
      (fMat Γ n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) -
        (n : ℝ)⁻¹ • (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β n ω) -
        (n : ℝ)⁻¹ • sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar n ω := by
  let G := gradCov c ε μ ν vStar
  let H := hessHEps c ε μ ν vStar
  let Γ := gammaMatrix G H
  obtain ⟨hG_psd, hGv⟩ := gradCov_psd_vJ c ε μ hν hν_sum hc_meas vStar
  have hn0 : n ≠ 0 := by omega
  have hsucc := sgnV_succ_eq_sub_projJ hJ c ε hν hν_sum Xseq V₀ 0 γ β hV0_orth n ω
  have hSbar_pd : (sgnSBar c ε ν Xseq V₀ 0 γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ 0 hγ β n ω).smul
      (inv_pos.mpr (Nat.cast_pos.mpr hn1))
  have hSinv : (sgnS c ε ν Xseq V₀ 0 γ β n ω)⁻¹ =
      (n : ℝ)⁻¹ • (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ := by
    have h1 : (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * sgnSBar c ε ν Xseq V₀ 0 γ β n ω = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSbar_pd.det_pos.ne')
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← sgnSBar_def, h1]
  have hV_rec : sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar =
      (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) -
        (n : ℝ)⁻¹ • (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J).toEuclideanLin
          (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω)) := by
    rw [hsucc, Real.rpow_zero, one_smul, hSinv, Matrix.mul_smul, Matrix.smul_mul, map_smul,
      LinearMap.smul_apply]
    abel
  have hgrad_split : gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω) =
      gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β n ω) +
        sgnAsympNoise c ε μ ν Xseq V₀ γ β n ω := by
    dsimp only [sgnAsympNoise]; abel
  have hgradH_split : gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β n ω) =
      H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) +
        (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β n ω) -
          H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)) := by
    abel
  have hV_from_U : (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
      (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) = sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar := by
    dsimp only [sgnAsympU]
    rw [show (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
        ((CFC.sqrt G).toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)) =
        (CFC.sqrt G.covariancePseudoInverse * CFC.sqrt G).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) from by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
    rw [cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG_psd hGv hGpos]
    exact (projJ_mulVec_eq_self_iff hJ _).mpr (Submodule.sub_mem _
      (sgnV_mem_vJOrth hJ c ε ν Xseq V₀ 0 γ β hV0_orth n ω) hvStar_orth)
  have hA_H : (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω).toEuclideanLin
      (H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)) =
      Γ.toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) +
        (sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar n ω).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) := by
    have hmat : sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω * H =
        CFC.sqrt G * G.covariancePseudoInverse * H +
          sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar n ω := by
      dsimp only [sgnAsympAmat, sgnAsympBmat, G, H]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have h1 : (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω).toEuclideanLin
        (H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)) =
        (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω * H).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) :=
      (toEuclideanLin_mul_apply_lin _ _ _).symm
    rw [h1, hmat, map_add, LinearMap.add_apply]
    congr 1
    rw [← hV_from_U]
    dsimp only [Γ]
    rw [← cfc_sqrt_mul_pinv_mul_mul_cfc_sqrt_pinv H hG_psd hGv hGpos]
    exact (toEuclideanLin_mul_apply_lin _ _ _).symm
  have hPU : (projJ J).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) =
      sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω := by
    dsimp only [sgnAsympU]
    rw [← toEuclideanLin_mul_apply_lin, projJ_mul_cfc_sqrt hG_psd hGv]
  have hfU : (fMat Γ n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) =
      sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω -
        (n : ℝ)⁻¹ • Γ.toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω) := by
    rw [fMat_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hPU]
  have hcompose : (CFC.sqrt G).toEuclideanLin
      ((projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J).toEuclideanLin
        (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω))) =
      (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar n ω).toEuclideanLin
        (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω)) := by
    dsimp only [sgnAsympAmat, G]
    exact (toEuclideanLin_mul_apply_lin _ _ _).symm
  dsimp only [sgnAsympTvec]
  conv_lhs =>
    dsimp only [sgnAsympU]
    rw [hV_rec, map_sub, map_smul, hcompose, hgrad_split, map_add]
    arg 2; arg 2; arg 1; rw [hgradH_split, map_add, hA_H]
  change sgnAsympU c ε μ ν Xseq V₀ γ β vStar n ω - _ = _
  dsimp only [Γ, G, H] at hfU
  rw [hfU]
  module

/-- **SGN Linearization `\eqref{eq:maindecVhatn}`**: for all `1 ≤ n` and `ω`,
`Û_{n+1} = P_0^n Û_1 - Q_{n+1} - Δ_n`. -/
theorem sgnAsympU_eq_pMat_sub_Qfull_sub_DeltaVec {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hH_psd : (hessHEps c ε μ ν vStar).PosSemidef)
    (hΓpos : 0 < orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    {n : ℕ} (hn1 : 1 ≤ n) (ω : Ω) :
    let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
    sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω =
      (pMat Γ 0 n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω) -
        sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω -
        sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω := by
  let G := gradCov c ε μ ν vStar
  let H := hessHEps c ε μ ν vStar
  let Γ := gammaMatrix G H
  obtain ⟨hG_psd, hGv⟩ := gradCov_psd_vJ c ε μ hν hν_sum hc_meas vStar
  obtain ⟨hΓ_herm, hΓv, -⟩ := gammaMatrix_spectral_setup c ε μ hν hν_sum hc_meas vStar hH_psd
  have hproj_A : ∀ k, projJ J * sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω =
      sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω := fun k ↦ by
    dsimp only [sgnAsympAmat]
    rw [← Matrix.mul_assoc, projJ_mul_cfc_sqrt hG_psd hGv]
  have hproj_T : ∀ k, (projJ J).toEuclideanLin
      (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω) =
      sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω := fun k ↦ by
    have hPB : projJ J * sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω =
        sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω := by
      dsimp only [sgnAsympBmat]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projJ_mul_cfc_sqrt hG_psd hGv]
    dsimp only [sgnAsympTvec]
    rw [map_add, ← toEuclideanLin_mul_apply_lin, hproj_A k,
      ← toEuclideanLin_mul_apply_lin, hPB]
  induction n, hn1 using Nat.le_induction with
  | base =>
    have hstep1 := sgnAsympU_succ_eq hJ c ε μ hν hν_sum hc_meas Xseq V₀ hγ β hV0_orth hvStar_orth
      hGpos le_rfl ω
    have hp01 : fMat Γ 1 = pMat Γ 0 1 := by
      have hp00 : pMat Γ 0 0 = projJ J := pMat_self hΓ_herm hΓv hΓpos 0
      have hm := fMat_mul_pMat hΓ_herm hΓv hΓpos (k := 0) (n := 0) le_rfl
      have hp1 : pMat Γ 0 1 = fMat Γ 1 * projJ J := by rw [← hm, hp00]
      have hfp : fMat Γ 1 * projJ J = fMat Γ 1 := by
        rw [fMat_def, Matrix.sub_mul, Matrix.smul_mul, projJ_mul_projJ hJ,
          mul_projJ_eq_self_of_mulVec_vJ hΓv]
      exact hfp.symm.trans hp1.symm
    have hp11 : pMat Γ 1 1 = projJ J := pMat_self hΓ_herm hΓv hΓpos 1
    dsimp only [sgnAsympQfull, sgnAsympDeltaVec]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul]
    rw [hp11, ← hp01]
    have hA1 : (projJ J).toEuclideanLin
        ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar 1 ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β 1 ω)) =
        (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar 1 ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β 1 ω) := by
      rw [← toEuclideanLin_mul_apply_lin, hproj_A 1]
    rw [hA1, hproj_T 1]
    simpa [one_smul] using hstep1
  | succ m hm ih =>
    have hstep := sgnAsympU_succ_eq hJ c ε μ hν hν_sum hc_meas Xseq V₀ hγ β hV0_orth hvStar_orth
      hGpos (Nat.le_succ_of_le hm) ω
    rw [hstep, ih]
    have hlin_p0 : (fMat Γ (m + 1)).toEuclideanLin
        ((pMat Γ 0 m).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω)) =
        (pMat Γ 0 (m + 1)).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω) := by
      rw [← toEuclideanLin_mul_apply_lin, fMat_mul_pMat hΓ_herm hΓv hΓpos (Nat.zero_le m)]
    have hlin_Q : (fMat Γ (m + 1)).toEuclideanLin
        (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar m ω) =
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ • (pMat Γ k (m + 1)).toEuclideanLin
          ((sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
            (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := by
      dsimp only [sgnAsympQfull]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      change (fMat Γ (m + 1)).toEuclideanLin ((k : ℝ)⁻¹ • (pMat Γ k m).toEuclideanLin _) = _
      rw [map_smul, ← toEuclideanLin_mul_apply_lin, fMat_mul_pMat hΓ_herm hΓv hΓpos hkm]
    have hlin_D : (fMat Γ (m + 1)).toEuclideanLin
        (sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar m ω) =
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ • (pMat Γ k (m + 1)).toEuclideanLin
          (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω) := by
      dsimp only [sgnAsympDeltaVec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      change (fMat Γ (m + 1)).toEuclideanLin ((k : ℝ)⁻¹ • (pMat Γ k m).toEuclideanLin _) = _
      rw [map_smul, ← toEuclideanLin_mul_apply_lin, fMat_mul_pMat hΓ_herm hΓv hΓpos hkm]
    have hIcc_Q : sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar (m + 1) ω =
        (fMat Γ (m + 1)).toEuclideanLin (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar m ω) +
          ((m + 1 : ℕ) : ℝ)⁻¹ •
            (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar (m + 1) ω).toEuclideanLin
              (sgnAsympNoise c ε μ ν Xseq V₀ γ β (m + 1) ω) := by
      dsimp only [sgnAsympQfull]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      change ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ • (pMat Γ k (m + 1)).toEuclideanLin _ +
          ((m + 1 : ℕ) : ℝ)⁻¹ • (pMat Γ (m + 1) (m + 1)).toEuclideanLin _ =
        (fMat Γ (m + 1)).toEuclideanLin (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar m ω) + _
      rw [← hlin_Q]
      congr 2
      rw [pMat_self hΓ_herm hΓv hΓpos (m + 1), ← toEuclideanLin_mul_apply_lin, hproj_A (m + 1)]
    have hIcc_D : sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar (m + 1) ω =
        (fMat Γ (m + 1)).toEuclideanLin (sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar m ω) +
          ((m + 1 : ℕ) : ℝ)⁻¹ • sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar (m + 1) ω := by
      dsimp only [sgnAsympDeltaVec]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      change ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ • (pMat Γ k (m + 1)).toEuclideanLin _ +
          ((m + 1 : ℕ) : ℝ)⁻¹ • (pMat Γ (m + 1) (m + 1)).toEuclideanLin _ =
        (fMat Γ (m + 1)).toEuclideanLin (sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar m ω) + _
      rw [← hlin_D, pMat_self hΓ_herm hΓv hΓpos (m + 1), hproj_T (m + 1)]
    rw [map_sub, map_sub, hlin_p0, hIcc_Q, hIcc_D]
    abel

end MeasurabilityAndRecursion

/-! ### 3. Transient and Remainder Decay (`\eqref{eq:RnCLT}`) -/

section RemainderDecay

/-- Pointwise convergence `(√n) • P_0^n Û_1 → 0` for every sample `ω` when
`1/2 < orthLambdaMin Γ`. -/
theorem tendsto_sqrt_mul_pMat_sgnAsympU_one_zero {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hH_psd : (hessHEps c ε μ ν vStar).PosSemidef)
    (hΓ_gt : 1 / 2 < orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    (ω : Ω) :
    let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ)) •
        (pMat Γ 0 n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω))
      atTop (𝓝 0) := by
  let Γ := gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
  obtain ⟨hΓ_herm, hΓv, hΓ_psd⟩ := gammaMatrix_spectral_setup c ε μ hν hν_sum hc_meas vStar hH_psd
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  let ρ : ℝ := (1 / 2 + orthLambdaMin Γ) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_half : 1 / 2 < ρ := by dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ orthLambdaMin Γ := by dsimp only [ρ]; linarith
  obtain ⟨κ, hκ0, hκ⟩ := norm_pMat_toEuclideanLin_le hΓ_herm hΓv hΓ_psd hΓpos hρ0 hρ_le
  let C : ℝ := κ * ‖sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω‖
  have hbound : ∀ n : ℕ, ‖(Real.sqrt (n : ℝ)) •
      (pMat Γ 0 n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω)‖ ≤
      C * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := fun n ↦ by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hp := hκ 0 n (Nat.zero_le n) (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω)
    have hpow1 : (((0 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by simp
    rw [hpow1, Real.inv_rpow hnp1_pos.le, ← Real.rpow_neg hnp1_pos.le] at hp
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hn_nn (by linarith) (by norm_num)
    calc Real.sqrt (n : ℝ) * ‖(pMat Γ 0 n).toEuclideanLin _‖
        ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (κ * ((n : ℝ) + 1) ^ (-ρ) * ‖_‖) :=
          mul_le_mul hsqrt_le hp (norm_nonneg _) (by positivity)
      _ = C * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-ρ)) := by
          dsimp only [C]; ring
      _ = C * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := by
          rw [← Real.rpow_add hnp1_pos, show (1 / 2 : ℝ) + (-ρ) = 1 / 2 - ρ by ring]
  have hneg : 0 < -(1 / 2 - ρ) := by linarith
  have hrhs : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (1 / 2 - ρ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop hneg).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def, neg_neg, mul_zero] using ht.const_mul C
  exact squeeze_zero_norm hbound hrhs

/-- Almost sure decay `√n Δ_n → 0` (`\eqref{eq:RnCLT}`) under `0 < β < 1/2`, `0 < γ`,
`0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`, and `V₀ ∈ L¹(μProb)`. -/
theorem ae_tendsto_sqrt_mul_sgnAsympDeltaVec_zero {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    ∀ᵐ ω ∂μProb,
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ)) •
        sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω) atTop (𝓝 0) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let H := hessHEps c ε μ ν vStar
  let Γ := gammaMatrix G H
  have hH_psd : H.PosSemidef := hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar
  obtain ⟨hΓ_herm, hΓv, hΓ_psd⟩ := gammaMatrix_spectral_setup c ε μ hν hν_sum hc_aem vStar hH_psd
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  let mTop : ℝ := min (orthLambdaMin Γ) (1 / 2 + β)
  have hmTop_gt : 1 / 2 < mTop := lt_min hΓ_gt (by linarith)
  let ρ : ℝ := (1 / 2 + mTop) / 2
  let δ : ℝ := (mTop - ρ) / 2
  let δ₀ : ℝ := min δ ((1 / 2 - β) / 2)
  have hρ_half : 1 / 2 < ρ := by dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ_le : ρ ≤ orthLambdaMin Γ :=
    (by dsimp only [ρ]; linarith [hmTop_gt] : ρ ≤ mTop).trans (min_le_left _ _)
  have hδ0 : 0 < δ := by dsimp only [δ, ρ]; linarith
  have hδ₀0 : 0 < δ₀ := lt_min hδ0 (by linarith)
  have hexp_le : 2 * δ₀ - 1 ≤ -(1 / 2 + β - δ) := by
    have h1 : δ₀ ≤ (1 / 2 - β) / 2 := min_le_right _ _
    linarith [hδ0]
  let s : ℝ := 3 / 2 + β - ρ - δ
  have hgap : 1 < s := by
    dsimp only [s, δ, ρ]
    have hm : mTop ≤ 1 / 2 + β := min_le_right _ _
    linarith
  have hs_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow_inv.mpr hgap).congr fun k ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg k)]
  let S_sum : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-s)
  have hSsum_nn : 0 ≤ S_sum := tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  obtain ⟨κ, hκ0, hκ⟩ := norm_pMat_toEuclideanLin_le hΓ_herm hΓv hΓ_psd hΓpos hρ0 hρ_le
  obtain ⟨B_log, hBlog1, hBlog⟩ := bounded_rpow_neg_mul_sqrt_log hδ0
  obtain ⟨B_log0, hBlog01, hBlog0⟩ := bounded_rpow_neg_mul_sqrt_log hδ₀0
  have hV_rate := ae_norm_sq_sgnV_sub_le_log_div_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
    hvStar_min hGpos hΓ_gt
  have hPinv_rate := ae_frobenius_norm_proj_sgnSBar_inv_sub_le_of_half_lt_gamma c hε μProb μ hν
    hν_sum Xseq V₀ hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth
    hvStar_orth hvStar_min hGpos hΓ_gt
  let Gsqrt := CFC.sqrt G
  have hGsqrt_psd : Gsqrt.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have heig_Gsqrt : 0 ≤ eigMax Gsqrt := eigMax_nonneg_of_posSemidef hJ hGsqrt_psd
  have heig_H : 0 ≤ eigMax H := eigMax_nonneg_of_posSemidef hJ hH_psd
  filter_upwards [hV_rate, hPinv_rate] with ω ⟨C_V, hCV0, hCV⟩ ⟨C_P, hCP0, hCP⟩
  let Pinv : ℕ → Matrix (Fin J) (Fin J) ℝ := fun k ↦
    projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J
  have hPinv_op : ∃ R_P > 0, ∀ k : ℕ, 1 ≤ k →
      ∀ v : EuclideanSpace ℝ (Fin J), ‖(Pinv k).toEuclideanLin v‖ ≤ R_P * ‖v‖ := by
    let R_P : ℝ := eigMax G.covariancePseudoInverse + C_P
    refine ⟨R_P, by
      have := eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
      linarith, fun k hk1 v ↦ ?_⟩
    have h1 : ‖(Pinv k - G.covariancePseudoInverse).toEuclideanLin v‖ ≤ C_P * ‖v‖ := by
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hrpow_le : (k : ℝ) ^ (-β) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hk_r hβ0.le)
      have hfrob : Real.sqrt (∑ i : Fin J, ∑ j : Fin J,
          ((Pinv k - G.covariancePseudoInverse) i j) ^ 2) ≤ C_P := by
        open scoped Matrix.Norms.Frobenius in
        have hcp := hCP k hk1
        have hfr : Real.sqrt (∑ i : Fin J, ∑ j : Fin J,
            ((Pinv k - G.covariancePseudoInverse) i j) ^ 2) =
            ‖Pinv k - G.covariancePseudoInverse‖ := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        rw [hfr]
        exact hcp.trans (mul_le_of_le_one_right hCP0.le hrpow_le)
      exact (l2_toEuclideanLin_le_sqrt_sum_sq _ v).trans (mul_le_mul_of_nonneg_right hfrob
        (norm_nonneg v))
    have h2 : ‖G.covariancePseudoInverse.toEuclideanLin v‖ ≤
        eigMax G.covariancePseudoInverse * ‖v‖ :=
      norm_mulVec_le_eigMax_mul hJ (posSemidef_covariancePseudoInverse G) v
    have hsplit : (Pinv k).toEuclideanLin v =
        (Pinv k - G.covariancePseudoInverse).toEuclideanLin v +
          G.covariancePseudoInverse.toEuclideanLin v := by
      rw [map_sub, LinearMap.sub_apply, sub_add_cancel]
    rw [hsplit]
    calc ‖(Pinv k - G.covariancePseudoInverse).toEuclideanLin v +
            G.covariancePseudoInverse.toEuclideanLin v‖
        ≤ ‖(Pinv k - G.covariancePseudoInverse).toEuclideanLin v‖ +
            ‖G.covariancePseudoInverse.toEuclideanLin v‖ := norm_add_le _ _
      _ ≤ C_P * ‖v‖ + eigMax G.covariancePseudoInverse * ‖v‖ := add_le_add h1 h2
      _ = R_P * ‖v‖ := by dsimp only [R_P]; ring
  obtain ⟨R_P, hRP0, hRP⟩ := hPinv_op
  let C_T : ℝ := eigMax Gsqrt * R_P * (Real.sqrt 2 / (2 * ε ^ 2)) * C_V * B_log0 ^ 2 +
    eigMax Gsqrt * C_P * eigMax H * Real.sqrt C_V * B_log
  let C_fin : ℝ := max (max C_T 1) ‖sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar 1 ω‖
  have hCT_nn : 0 ≤ C_T := by positivity
  have hCfin_pos : 0 < C_fin := by positivity
  have hT_bd : ∀ k : ℕ, 1 ≤ k →
      ‖sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω‖ ≤
        C_fin * (k : ℝ) ^ (-(1 / 2 + β - δ)) := fun k hk1 ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    by_cases hk2 : k = 1
    · subst hk2; simp only [Nat.cast_one, Real.one_rpow, mul_one]; exact le_max_right _ _
    have hk_ge2 : 2 ≤ k := by omega
    have hk_r1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hV2 : ‖sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar‖ ^ 2 ≤ C_V * (Real.log (k : ℝ) / (k : ℝ)) :=
      hCV k hk_ge2
    have hV1 : ‖sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar‖ ≤
        Real.sqrt C_V * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) := by
      have hsq := Real.sqrt_le_sqrt hV2
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCV0.le] at hsq
      exact hsq
    have hlog_inv : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log hk_pos (by linarith)
    have hsqrt_log_gen : ∀ {t B : ℝ}, (∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (-t) * Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ B) →
        Real.sqrt (Real.log (k : ℝ)) ≤ B * (k : ℝ) ^ t := fun {t B} hB ↦ by
      have h1 : Real.sqrt (Real.log ((k : ℝ) + 2)) ≤ B * (k : ℝ) ^ t := by
        have hb := hB k hk1
        rw [Real.rpow_neg hk_pos.le] at hb
        calc Real.sqrt (Real.log ((k : ℝ) + 2))
            = (k : ℝ) ^ t * ((k : ℝ) ^ t)⁻¹ * Real.sqrt (Real.log ((k : ℝ) + 2)) := by
              field_simp [(Real.rpow_pos_of_pos hk_pos t).ne']
          _ = (k : ℝ) ^ t * (((k : ℝ) ^ t)⁻¹ * Real.sqrt (Real.log ((k : ℝ) + 2))) := by ring
          _ ≤ (k : ℝ) ^ t * B := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hk_pos.le t)
          _ = B * (k : ℝ) ^ t := by ring
      exact (Real.sqrt_le_sqrt hlog_inv).trans h1
    have hsqrt_log : Real.sqrt (Real.log (k : ℝ)) ≤ B_log * (k : ℝ) ^ δ :=
      hsqrt_log_gen (fun n hn ↦ hBlog n hn)
    have hsqrt_log0 : Real.sqrt (Real.log (k : ℝ)) ≤ B_log0 * (k : ℝ) ^ δ₀ :=
      hsqrt_log_gen (fun n hn ↦ hBlog0 n hn)
    have hA_term : ‖(sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
            H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar))‖ ≤
        eigMax Gsqrt * R_P * (Real.sqrt 2 / (2 * ε ^ 2)) *
          (C_V * (Real.log (k : ℝ) / (k : ℝ))) := by
      have hTay : ‖gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
            H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)‖ ≤
          (Real.sqrt 2 / (2 * ε ^ 2)) * ‖sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar‖ ^ 2 :=
        norm_gradHEps_sub_hessHEps_le_of_eq_zero c hε μ hν hν_sum hc_aem hgrad0 _
      have hmat_A : (sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin =
          Gsqrt.toEuclideanLin.comp (Pinv k).toEuclideanLin := by
        ext v i
        simp [sgnAsympAmat, Gsqrt, Pinv, G, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hmat_A, LinearMap.comp_apply]
      calc ‖Gsqrt.toEuclideanLin ((Pinv k).toEuclideanLin _)‖
          ≤ eigMax Gsqrt * ‖(Pinv k).toEuclideanLin _‖ := norm_mulVec_le_eigMax_mul hJ hGsqrt_psd _
        _ ≤ eigMax Gsqrt * (R_P * ‖_‖) := mul_le_mul_of_nonneg_left (hRP k hk1 _) heig_Gsqrt
        _ ≤ eigMax Gsqrt * (R_P * ((Real.sqrt 2 / (2 * ε ^ 2)) *
              ‖sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTay hRP0.le) heig_Gsqrt
        _ ≤ eigMax Gsqrt * (R_P * ((Real.sqrt 2 / (2 * ε ^ 2)) *
              (C_V * (Real.log (k : ℝ) / (k : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hV2 (by positivity)) hRP0.le) heig_Gsqrt
        _ = _ := by ring
    have hB_term : ‖(sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)‖ ≤
        eigMax Gsqrt * C_P * eigMax H * Real.sqrt C_V *
          ((k : ℝ) ^ (-β) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) := by
      have hfrob : Real.sqrt (∑ i : Fin J, ∑ j : Fin J,
          ((Pinv k - G.covariancePseudoInverse) i j) ^ 2) ≤ C_P * (k : ℝ) ^ (-β) := by
        open scoped Matrix.Norms.Frobenius in
        have hfr : Real.sqrt (∑ i : Fin J, ∑ j : Fin J,
            ((Pinv k - G.covariancePseudoInverse) i j) ^ 2) =
            ‖Pinv k - G.covariancePseudoInverse‖ := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        rw [hfr]; exact hCP k hk1
      have hmat_B : (sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin =
          Gsqrt.toEuclideanLin.comp ((Pinv k - G.covariancePseudoInverse).toEuclideanLin.comp
            H.toEuclideanLin) := by
        ext v i
        simp [sgnAsympBmat, Gsqrt, Pinv, G, H, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hmat_B, LinearMap.comp_apply, LinearMap.comp_apply]
      calc ‖Gsqrt.toEuclideanLin ((Pinv k - G.covariancePseudoInverse).toEuclideanLin
              (H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)))‖
          ≤ eigMax Gsqrt * ‖(Pinv k - G.covariancePseudoInverse).toEuclideanLin
              (H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar))‖ :=
            norm_mulVec_le_eigMax_mul hJ hGsqrt_psd _
        _ ≤ eigMax Gsqrt * (C_P * (k : ℝ) ^ (-β) *
              ‖H.toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β k ω - vStar)‖) :=
            mul_le_mul_of_nonneg_left
              ((l2_toEuclideanLin_le_sqrt_sum_sq _ _).trans (mul_le_mul_of_nonneg_right hfrob
                (norm_nonneg _))) heig_Gsqrt
        _ ≤ eigMax Gsqrt * (C_P * (k : ℝ) ^ (-β) *
              (eigMax H * (Real.sqrt C_V * Real.sqrt (Real.log (k : ℝ) / (k : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((norm_mulVec_le_eigMax_mul hJ hH_psd _).trans (mul_le_mul_of_nonneg_left hV1 heig_H))
              (by positivity)) heig_Gsqrt
        _ = _ := by ring
    have hlog_div1 : Real.log (k : ℝ) / (k : ℝ) ≤
        B_log0 ^ 2 * (k : ℝ) ^ (-(1 / 2 + β - δ)) := by
      have hsq : Real.log (k : ℝ) ≤ B_log0 ^ 2 * (k : ℝ) ^ (2 * δ₀) := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_log0 2
        rw [Real.sq_sqrt (Real.log_nonneg hk_r1), mul_pow,
          ← Real.rpow_natCast ((k : ℝ) ^ δ₀) 2, ← Real.rpow_mul hk_pos.le] at h1
        simpa only [Nat.cast_ofNat, mul_comm δ₀ 2] using h1
      have hdiv : Real.log (k : ℝ) / (k : ℝ) ≤ B_log0 ^ 2 * (k : ℝ) ^ (2 * δ₀ - 1) := by
        calc Real.log (k : ℝ) / (k : ℝ)
            ≤ (B_log0 ^ 2 * (k : ℝ) ^ (2 * δ₀)) * (k : ℝ)⁻¹ :=
              div_le_div_of_nonneg_right hsq hk_pos.le
          _ = B_log0 ^ 2 * ((k : ℝ) ^ (2 * δ₀) * (k : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
          _ = B_log0 ^ 2 * (k : ℝ) ^ (2 * δ₀ - 1) := by
              rw [← Real.rpow_add hk_pos, sub_eq_add_neg]
      exact hdiv.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hk_r1 hexp_le) (sq_nonneg _))
    have hlog_div2 : (k : ℝ) ^ (-β) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) ≤
        B_log * (k : ℝ) ^ (-(1 / 2 + β - δ)) := by
      have hsq : Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) =
          (k : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (k : ℝ)) := by
        rw [Real.sqrt_div (Real.log_nonneg hk_r1), div_eq_mul_inv, Real.sqrt_eq_rpow (k : ℝ),
          ← Real.rpow_neg hk_pos.le, mul_comm]
      have hexp : (k : ℝ) ^ (-β) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ δ =
          (k : ℝ) ^ (-(1 / 2 + β - δ)) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        congr 1; ring
      rw [hsq]
      calc (k : ℝ) ^ (-β) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (k : ℝ)))
          ≤ (k : ℝ) ^ (-β) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (B_log * (k : ℝ) ^ δ)) := by gcongr
        _ = B_log * ((k : ℝ) ^ (-β) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ δ) := by ring
        _ = B_log * (k : ℝ) ^ (-(1 / 2 + β - δ)) := by rw [hexp]
    have hsum_AB : ‖sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω‖ ≤
        C_T * (k : ℝ) ^ (-(1 / 2 + β - δ)) := by
      dsimp only [sgnAsympTvec]
      calc ‖(sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin _ +
              (sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin _‖
          ≤ ‖(sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin _‖ +
              ‖(sgnAsympBmat c ε μ ν Xseq V₀ γ β vStar k ω).toEuclideanLin _‖ := norm_add_le _ _
        _ ≤ eigMax Gsqrt * R_P * (Real.sqrt 2 / (2 * ε ^ 2)) *
              (C_V * (B_log0 ^ 2 * (k : ℝ) ^ (-(1 / 2 + β - δ)))) +
              eigMax Gsqrt * C_P * eigMax H * Real.sqrt C_V *
              (B_log * (k : ℝ) ^ (-(1 / 2 + β - δ))) :=
            add_le_add (hA_term.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_div1 hCV0.le) (by positivity)))
              (hB_term.trans (mul_le_mul_of_nonneg_left hlog_div2 (by positivity)))
        _ = C_T * (k : ℝ) ^ (-(1 / 2 + β - δ)) := by dsimp only [C_T]; ring
    exact hsum_AB.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hk_pos.le _))
  let C_all : ℝ := κ * 2 ^ ρ * C_fin * S_sum
  have hbound : ∀ n : ℕ, ‖(Real.sqrt (n : ℝ)) •
      sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω‖ ≤
      C_all * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := fun n ↦ by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hΔ_bd : ‖sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω‖ ≤
        C_all * ((n : ℝ) + 1) ^ (-ρ) := by
      dsimp only [sgnAsympDeltaVec]
      calc ‖∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ •
              (pMat Γ k n).toEuclideanLin (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω)‖
          ≤ ∑ k ∈ Finset.Icc 1 n, ‖(k : ℝ)⁻¹ •
              (pMat Γ k n).toEuclideanLin (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n,
              (κ * 2 ^ ρ * C_fin * ((n : ℝ) + 1) ^ (-ρ)) * (k : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hk_r1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
            have hp := hκ k n hkn (sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω)
            have hkp1_le : ((k : ℝ) + 1) ^ ρ ≤ 2 ^ ρ * (k : ℝ) ^ ρ := by
              rw [← Real.mul_rpow zero_le_two hk_pos.le]
              exact Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
            have hdiv_rpow : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ ≤
                2 ^ ρ * (k : ℝ) ^ ρ * ((n : ℝ) + 1) ^ (-ρ) := by
              rw [Real.div_rpow (by positivity) hnp1_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hnp1_pos.le]
              exact mul_le_mul_of_nonneg_right hkp1_le (Real.rpow_nonneg hnp1_pos.le _)
            have hk_exp : (k : ℝ)⁻¹ * (k : ℝ) ^ ρ * (k : ℝ) ^ (-(1 / 2 + β - δ)) =
                (k : ℝ) ^ (-s) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
              congr 1; dsimp only [s]; ring
            calc (k : ℝ)⁻¹ * ‖(pMat Γ k n).toEuclideanLin _‖
                ≤ (k : ℝ)⁻¹ * (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ *
                    ‖sgnAsympTvec c ε μ ν Xseq V₀ γ β vStar k ω‖) :=
                  mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hk_pos.le)
              _ ≤ (k : ℝ)⁻¹ * (κ * (2 ^ ρ * (k : ℝ) ^ ρ * ((n : ℝ) + 1) ^ (-ρ)) *
                    (C_fin * (k : ℝ) ^ (-(1 / 2 + β - δ)))) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul
                    (mul_le_mul_of_nonneg_left hdiv_rpow hκ0.le) (hT_bd k hk1)
                    (norm_nonneg _) (by positivity)) (inv_nonneg.mpr hk_pos.le)
              _ = (κ * 2 ^ ρ * C_fin * ((n : ℝ) + 1) ^ (-ρ)) *
                    ((k : ℝ)⁻¹ * (k : ℝ) ^ ρ * (k : ℝ) ^ (-(1 / 2 + β - δ))) := by ring
              _ = (κ * 2 ^ ρ * C_fin * ((n : ℝ) + 1) ^ (-ρ)) * (k : ℝ) ^ (-s) := by rw [hk_exp]
        _ = (κ * 2 ^ ρ * C_fin * ((n : ℝ) + 1) ^ (-ρ)) *
              ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-s) := by rw [← Finset.mul_sum]
        _ ≤ (κ * 2 ^ ρ * C_fin * ((n : ℝ) + 1) ^ (-ρ)) * S_sum :=
            mul_le_mul_of_nonneg_left
              (hs_sum.sum_le_tsum (Finset.Icc 1 n) fun k _ ↦
                Real.rpow_nonneg (Nat.cast_nonneg k) _)
              (by positivity)
        _ = C_all * ((n : ℝ) + 1) ^ (-ρ) := by dsimp only [C_all]; ring
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hn_nn (by linarith) (by norm_num)
    calc Real.sqrt (n : ℝ) * ‖sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω‖
        ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (C_all * ((n : ℝ) + 1) ^ (-ρ)) :=
          mul_le_mul hsqrt_le hΔ_bd (norm_nonneg _) (by positivity)
      _ = C_all * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-ρ)) := by ring
      _ = C_all * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := by
          rw [← Real.rpow_add hnp1_pos, show (1 / 2 : ℝ) + (-ρ) = 1 / 2 - ρ by ring]
  have hneg : 0 < -(1 / 2 - ρ) := by linarith
  have hrhs : Tendsto (fun n : ℕ ↦ C_all * ((n : ℝ) + 1) ^ (1 / 2 - ρ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop hneg).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def, neg_neg, mul_zero] using ht.const_mul C_all
  exact squeeze_zero_norm hbound hrhs

end RemainderDecay

end Papers.arxiv_2107_05291
