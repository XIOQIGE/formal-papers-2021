module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03905.Defs
public import Papers.arxiv_2111_03905.PseudoLikelihood
public import Papers.arxiv_2111_03905.FisherTensor
public import Papers.arxiv_2111_03905.SchurEntropy
public import Papers.arxiv_2111_03905.ChristoffelFormulas
public import Papers.arxiv_2111_03905.LengthEnergy
public import Papers.arxiv_2111_03905.DiscreteArcLength

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete Counterexamples to Compiled-Source Discrepancies in `arXiv:2111.03905v1`

This module formalizes concrete, genuine-carrier counterexamples (retaining all standing and
local hypotheses intact) for all six compiled-source discrepancies in Alexandre L. M. Levada's
*Geodesic curves in Gaussian random field manifolds* (`elsarticle-template.tex`,
`arXiv:2111.03905v1`), alongside explicit comparison to the repaired theorems proved under
standard Lean axioms:

1. **Erratum 1 — Pseudo-likelihood fifth natural parameter `c₅`
   (`elsarticle-template.tex:126, 132`)**:
   - Compiled `c₅ = -β / (2 σ²)` (`paperPseudoLikelihoodC5`) misses a factor of `β` relative to
     `-β² / (2 σ²)` (`gmrfNaturalParam`); refuted both algebraically
     (`erratum_pseudoLikelihood_c5_ne`) and on the `5 × 5` torus `ZMod 5 × ZMod 5` with `Δ = 8`
     (`erratum_pseudoLikelihood_zmod5_counterexample`, comparing with
     `log_gmrfPseudoLikelihood_eq_dotProduct`).
2. **Erratum 2 — Fisher metric `g₂₂` missing `1/4` factor on `β⁴`
   (`elsarticle-template.tex:294, 381`) and propagated partials (`elsarticle-template.tex:491,
   502`)**:
   - Refuted on the genuine non-diagonal `Fin 8` Schur witness (`witnessSigmaM`, `witnessRho`,
     `witnessTheta`) via `erratum_fisher22_counterexample`,
     `erratum_dSigma2_fisher22_counterexample`, and `erratum_dBeta_fisher22_counterexample`
     (comparing with `integral_gmrfScore_11`, `hasDerivAt_gmrfFisher22_var`, and
     `hasDerivAt_gmrfFisher22_beta`).
3. **Erratum 3 — Spurious `β` factor in `∂_β g₃₃` (`elsarticle-template.tex:504`)**:
   - Refuted on the genuine non-diagonal `Fin 8` Schur witness via
     `erratum_dBeta_fisher33_counterexample` (comparing with `hasDerivAt_gmrfFisher33_beta`).
4. **Erratum 4 — Energy missing square (`elsarticle-template.tex:436`), length–energy inequality
   missing square on `L` (`elsarticle-template.tex:442`), and constant-speed vs. unit-speed
   conflation (`elsarticle-template.tex:443`)**:
   - Proves `paperCurveEnergy_eq_half_pathELength` (`E_paper(γ) = L(γ) / 2`) on any Riemannian
     manifold, refutes the unsquared length–energy inequality for both `paperCurveEnergy` and true
     `TauCeti.Manifold.energy` on general Riemannian manifolds and on canonical
     `EuclideanSpace ℝ (Fin 3)` (`erratum_paperCurveEnergy_length_counterexample`,
     `erratum_trueEnergy_unsquared_length_counterexample`, comparing with
     `riemannian_pathELength_sq_le_two_mul_energy`), and exhibits non-unit constant-speed equality
     (`erratum_const_speed_not_unit_speed_equality`).
5. **Erratum 5 — Geodesic ODE minus sign (`elsarticle-template.tex:458-460`)**:
   - Refuted via the exact geodesic curve `t ↦ ![0, Real.exp t, 0]` at `t = 0` inside
     `gmrfSchurDomain` (`erratum_geodesic_ode_sign_counterexample`).
6. **Erratum 6 — Algorithm 1 stage corruption (`elsarticle-template.tex:619-647`) and Euclidean
   discrete arc length (`elsarticle-template.tex:647, 725`)**:
   - Refuted at `witnessTheta` via `erratum_alg1_stage2_ne_rk4Stage2` (comparing `paperAlg1Stage2`
     with `rk4Stage2 (secondOrderVF ...)` with exact nonzero acceleration components) and
     `erratum_euclidean_length_ne_riemannian` (comparing `paperEuclideanDiscreteLength` with
     `rk4DiscreteRiemannLength (gmrfFisherBilin ...) ...`).

## Main declarations

- `Papers.arxiv_2111_03905.erratum_pseudoLikelihood_c5_ne`,
  `erratum_pseudoLikelihood_zmod5_counterexample`: Erratum 1 disproofs (`c₅`).
- `Papers.arxiv_2111_03905.erratum_fisher22_counterexample`,
  `erratum_dSigma2_fisher22_counterexample`, `erratum_dBeta_fisher22_counterexample`,
  `erratum_dBeta_fisher33_counterexample`: Errata 2–3 disproofs (`g₂₂`, `∂_{σ²} g₂₂`, `∂_β g₂₂`,
  `∂_β g₃₃`).
- `Papers.arxiv_2111_03905.paperCurveEnergy_eq_half_pathELength`,
  `erratum_paperCurveEnergy_length_counterexample`,
  `erratum_trueEnergy_unsquared_length_counterexample`,
  `erratum_const_speed_not_unit_speed_equality`: Erratum 4 disproofs (`E`, `L ≤ 2 (b - a) E`,
  constant vs. unit speed).
- `Papers.arxiv_2111_03905.erratum_geodesic_ode_sign_counterexample`: Erratum 5 ODE sign
  disproof.
- `Papers.arxiv_2111_03905.erratum_alg1_stage2_ne_rk4Stage2`,
  `erratum_euclidean_length_ne_riemannian`: Erratum 6 Algorithm 1 and Euclidean arc-length
  disproofs.

## Source correspondence

- Compiled discrepancies across Sections 2, 3, and 4 (`elsarticle-template.tex:126, 132, 294,
  381, 436, 442, 443, 458-460, 491, 502, 504, 619-647, 725`).

## Formalization notes

- Formalizes genuine-carrier counterexamples for all six compiled-source discrepancies described in
  `Papers/arxiv_2111_03905/README.md` (`## Formalization Notes`).
-/

public section

open Matrix Real MeasureTheory ProbabilityTheory Bundle Filter
open scoped BigOperators ContDiff Manifold Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Erratum 1: Pseudo-likelihood fifth natural parameter `c₅` -/

section Erratum1PseudoLikelihood

/-- Compiled-source five-component natural parameter vector `c_paper(θ)` using the erroneous
fifth natural parameter `paperPseudoLikelihoodC5 θ = -β / (2 σ²)` in slot `4`. -/
noncomputable def paperNaturalParam (Δ : ℕ) (θ : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![ (θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ)),
     -(1 / (2 * θ 1)),
     θ 2 / θ 1,
     -((θ 2 * θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ))),
     paperPseudoLikelihoodC5 θ ]

/-- Definitional unfolding of `paperNaturalParam`. -/
lemma paperNaturalParam_def (Δ : ℕ) (θ : Fin 3 → ℝ) :
    paperNaturalParam Δ θ =
      ![ (θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ)),
         -(1 / (2 * θ 1)),
         θ 2 / θ 1,
         -((θ 2 * θ 0 / θ 1) * (1 - θ 2 * (Δ : ℝ))),
         paperPseudoLikelihoodC5 θ ] := by rfl

/-- Fifth coordinate of `paperNaturalParam` equals `paperPseudoLikelihoodC5`. -/
@[simp, grind =] lemma paperNaturalParam_four (Δ : ℕ) (θ : Fin 3 → ℝ) :
    paperNaturalParam Δ θ 4 = paperPseudoLikelihoodC5 θ := by rfl

/-- The compiled-source fifth natural parameter `-β / (2 σ²)` disagrees with the exact fifth
natural parameter `-β² / (2 σ²)` whenever `σ² ≠ 0`, `β ≠ 0`, and `β ≠ 1`. -/
theorem erratum_pseudoLikelihood_c5_ne (Δ : ℕ) {θ : Fin 3 → ℝ}
    (hvar : θ 1 ≠ 0) (hb0 : θ 2 ≠ 0) (hb1 : θ 2 ≠ 1) :
    paperPseudoLikelihoodC5 θ ≠ gmrfNaturalParam Δ θ 4 := by
  rw [paperPseudoLikelihoodC5_def, gmrfNaturalParam_def]
  dsimp
  intro h
  have hdiv : θ 2 / (2 * θ 1) = (θ 2) ^ 2 / (2 * θ 1) := by linarith
  have hden : 2 * θ 1 ≠ 0 := mul_ne_zero two_ne_zero hvar
  have hmul : θ 2 * (2 * θ 1) = (θ 2) ^ 2 * (2 * θ 1) := (div_eq_div_iff hden hden).mp hdiv
  have hsq : θ 2 = (θ 2) ^ 2 := mul_right_cancel₀ hden hmul
  have hfac : θ 2 * (1 - θ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hb0 h0
  · exact hb1 (by linarith)

/-- The parameter vector `(μ, σ², β) = (0, 1, 2)` lies in `gmrfParamOpen 8` (`0 < 1` and
`1 - 2 * 8 = -15 ≠ 0`). -/
theorem zmod5_witness_mem_gmrfParamOpen : gmrfParamVec 0 1 2 ∈ gmrfParamOpen 8 := by
  rw [mem_gmrfParamOpen_iff]
  norm_num

/-- **Erratum 1 counterexample (`ZMod 5 × ZMod 5`, `Δ = 8`)**: on the `5 × 5` periodic torus
with second-order neighborhood `latticeNbr2 5 5`, parameter
`θ = gmrfParamVec 0 1 2 ∈ gmrfParamOpen 8`, and constant unit configuration `x = fun _ ↦ 1`,
the compiled `paperNaturalParam` exponential-family formula disagrees with
`Real.log (gmrfPseudoLikelihood (latticeNbr2 5 5) θ x)` (unlike the repaired
`log_gmrfPseudoLikelihood_eq_dotProduct`). -/
theorem erratum_pseudoLikelihood_zmod5_counterexample :
    Real.log (gmrfPseudoLikelihood (latticeNbr2 5 5) (gmrfParamVec 0 1 2)
        (fun _ : ZMod 5 × ZMod 5 ↦ (1 : ℝ))) ≠
      paperNaturalParam 8 (gmrfParamVec 0 1 2) ⬝ᵥ
          gmrfSuffStat (latticeNbr2 5 5) (fun _ : ZMod 5 × ZMod 5 ↦ (1 : ℝ)) +
        gmrfLogPartition 25 8 (gmrfParamVec 0 1 2) := by
  set θ : Fin 3 → ℝ := gmrfParamVec 0 1 2
  set x : ZMod 5 × ZMod 5 → ℝ := fun _ ↦ (1 : ℝ)
  have hvar : 0 < θ 1 := by simp [θ]
  have hcard : ∀ p : ZMod 5 × ZMod 5, (latticeNbr2 5 5 p).card = 8 :=
    fun p ↦ latticeNbr2_card (by omega) (by omega) p
  have hdim : Fintype.card (ZMod 5 × ZMod 5) = 25 := by
    rw [Fintype.card_prod, ZMod.card]
  have htrue := log_gmrfPseudoLikelihood_eq_dotProduct hvar hcard x
  rw [hdim] at htrue
  rw [htrue]
  have hsuff4 : gmrfSuffStat (latticeNbr2 5 5) x 4 = 1600 := by
    rw [gmrfSuffStat_def]
    dsimp [x]
    simp only [mul_one, Finset.sum_const, hcard, nsmul_eq_mul, Finset.card_univ, hdim]
    norm_num
  have hdiff :
      gmrfNaturalParam 8 θ ⬝ᵥ gmrfSuffStat (latticeNbr2 5 5) x -
        paperNaturalParam 8 θ ⬝ᵥ gmrfSuffStat (latticeNbr2 5 5) x = -1600 := by
    simp only [dotProduct, Fin.sum_univ_five, gmrfNaturalParam_def, paperNaturalParam_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, paperPseudoLikelihoodC5_def]
    have h4 :
        -((θ 2) ^ 2 / (2 * θ 1)) * gmrfSuffStat (latticeNbr2 5 5) x 4 -
          -(θ 2 / (2 * θ 1)) * gmrfSuffStat (latticeNbr2 5 5) x 4 = -1600 := by
      rw [hsuff4, show θ 1 = 1 from by simp [θ], show θ 2 = 2 from by simp [θ]]
      norm_num
    linarith
  intro heq
  linarith

end Erratum1PseudoLikelihood

/-! ### 2. Erratum 2: Fisher metric `g₂₂` and its partial derivatives -/

section Erratum2Fisher22

private lemma vecEntrySum_witnessRho : vecEntrySum witnessRho = 8 / 5 := by
  rw [vecEntrySum_def]
  simp only [witnessRho_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

private lemma matEntrySum_witnessSigmaM : matEntrySum witnessSigmaM = 16 := by
  rw [matEntrySum_def]
  simp only [witnessSigmaM_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

private lemma witnessTheta_eq_gmrfParamVec :
    (witnessTheta : Fin 3 → ℝ) =
      gmrfParamVec (witnessTheta 0) (witnessTheta 1) (witnessTheta 2) := by
  ext i
  fin_cases i <;> simp

/-- **Erratum 2 counterexample (Fisher entry `g₂₂`)**: on the genuine non-diagonal `Fin 8` Schur
witness `(witnessRho, witnessSigmaM, witnessTheta)`, the exact score-variance integral
`E[(∂_{σ²} log p)²]` disagrees with the compiled-source formula `paperFisher22` (which omits the
`1 / 4` factor on `β⁴`), whereas `integral_gmrfScore_11` matches `gmrfFisher22`. -/
theorem erratum_fisher22_counterexample :
    ∫ x : EuclideanSpace ℝ (Unit ⊕ Fin 8),
        gmrfScoreVec 8 witnessTheta (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 ^ 2
      ∂multivariateGaussian (WithLp.toLp 2 fun _ : Unit ⊕ Fin 8 ↦ witnessTheta 0)
        (patchCovMatrix (witnessTheta 1) witnessRho witnessSigmaM) ≠
      paperFisher22 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM) witnessTheta := by
  have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
  have hvar : 0 < witnessTheta 1 := by simp [witnessTheta_one]
  have hS : (patchCovMatrix (witnessTheta 1) witnessRho witnessSigmaM).PosSemidef := by
    simpa only [witnessTheta_one] using witnessPatchCov_posDef.posSemidef
  have hint :=
    integral_gmrfScore_11 (witnessTheta : Fin 3 → ℝ) witnessRho witnessSigmaM hvar hS
  simp only [hcard] at hint
  have hsq :
      (fun x : EuclideanSpace ℝ (Unit ⊕ Fin 8) ↦
          gmrfScoreVec 8 witnessTheta (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 ^ 2) =
        fun x : EuclideanSpace ℝ (Unit ⊕ Fin 8) ↦
          gmrfScoreVec 8 witnessTheta (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 *
            gmrfScoreVec 8 witnessTheta (x (Sum.inl ())) (fun j ↦ x (Sum.inr j)) 1 := by
    ext x
    ring
  rw [hsq, hint, gmrfFisher22_def, paperFisher22_def, vecEntrySum_witnessRho,
    matEntrySum_witnessSigmaM, witnessTheta_one, witnessTheta_two]
  norm_num

/-- Compiled-source partial derivative `∂_{σ²} g₂₂` propagating the missing `1/4` factor into
`+3 * β⁴` instead of `+(3/4) * β⁴`. -/
noncomputable def paperDSigma2Fisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 3) + (3 / (θ 1) ^ 4) * (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) -
    (4 / (θ 1) ^ 5) *
      (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + 3 * (θ 2) ^ 4 * R₂ ^ 2)

/-- Definitional unfolding of `paperDSigma2Fisher22`. -/
lemma paperDSigma2Fisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    paperDSigma2Fisher22 R₁ R₂ θ =
      -(1 / (θ 1) ^ 3) + (3 / (θ 1) ^ 4) * (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) -
        (4 / (θ 1) ^ 5) *
          (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + 3 * (θ 2) ^ 4 * R₂ ^ 2) := by
  rfl

/-- Compiled-source partial derivative `∂_β g₂₂` propagating the missing `1/4` factor into
`+12 * β³` instead of `+3 * β³`. -/
noncomputable def paperDBetaFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 3) * (2 * R₁ - 2 * θ 2 * R₂) +
    (1 / (θ 1) ^ 4) * (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 12 * (θ 2) ^ 3 * R₂ ^ 2)

/-- Definitional unfolding of `paperDBetaFisher22`. -/
lemma paperDBetaFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    paperDBetaFisher22 R₁ R₂ θ =
      -(1 / (θ 1) ^ 3) * (2 * R₁ - 2 * θ 2 * R₂) +
        (1 / (θ 1) ^ 4) *
          (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 12 * (θ 2) ^ 3 * R₂ ^ 2) := by
  rfl

/-- **Erratum 2 counterexample (propagated `∂_{σ²} g₂₂`)**: on the non-diagonal `Fin 8` Schur
witness, `paperDSigma2Fisher22` cannot be the derivative of `gmrfFisher22` with respect to `σ²`
(by `HasDerivAt.unique` against `hasDerivAt_gmrfFisher22_var`). -/
theorem erratum_dSigma2_fisher22_counterexample :
    ¬ HasDerivAt
        (fun s : ℝ ↦
          gmrfFisher22 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            (gmrfParamVec (witnessTheta 0) s (witnessTheta 2)))
        (paperDSigma2Fisher22 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
          witnessTheta)
        (witnessTheta 1) := by
  intro h
  have htrue := hasDerivAt_gmrfFisher22_var (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
    (witnessTheta 0) (by simp [witnessTheta_one] : witnessTheta 1 ≠ 0) (witnessTheta 2)
  have heq := h.unique htrue
  rw [← witnessTheta_eq_gmrfParamVec] at heq
  rw [paperDSigma2Fisher22_def, dSigma2_gmrfFisher22_def, vecEntrySum_witnessRho,
    matEntrySum_witnessSigmaM, witnessTheta_one, witnessTheta_two] at heq
  norm_num at heq

/-- **Erratum 2 counterexample (propagated `∂_β g₂₂`)**: on the non-diagonal `Fin 8` Schur
witness, `paperDBetaFisher22` cannot be the derivative of `gmrfFisher22` with respect to `β`
(by `HasDerivAt.unique` against `hasDerivAt_gmrfFisher22_beta`). -/
theorem erratum_dBeta_fisher22_counterexample :
    ¬ HasDerivAt
        (fun b : ℝ ↦
          gmrfFisher22 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            (gmrfParamVec (witnessTheta 0) (witnessTheta 1) b))
        (paperDBetaFisher22 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM) witnessTheta)
        (witnessTheta 2) := by
  intro h
  have htrue := hasDerivAt_gmrfFisher22_beta (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
    (witnessTheta 0) (witnessTheta 1) (witnessTheta 2)
  have heq := h.unique htrue
  rw [← witnessTheta_eq_gmrfParamVec] at heq
  rw [paperDBetaFisher22_def, dBeta_gmrfFisher22_def, vecEntrySum_witnessRho,
    matEntrySum_witnessSigmaM, witnessTheta_one, witnessTheta_two] at heq
  norm_num at heq

end Erratum2Fisher22

/-! ### 3. Erratum 3: Spurious `β` factor in `∂_β g₃₃` -/

section Erratum3DBetaFisher33

/-- Compiled-source partial derivative `∂_β g₃₃` containing a spurious factor of `β` in the
first term `6 * β * R₁ * R₂`. -/
noncomputable def paperDBetaFisher33 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 2) * (6 * θ 2 * R₁ * R₂ - 6 * θ 2 * R₂ ^ 2)

/-- Definitional unfolding of `paperDBetaFisher33`. -/
lemma paperDBetaFisher33_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    paperDBetaFisher33 R₁ R₂ θ =
      -(1 / (θ 1) ^ 2) * (6 * θ 2 * R₁ * R₂ - 6 * θ 2 * R₂ ^ 2) := by rfl

/-- **Erratum 3 counterexample (`∂_β g₃₃`)**: on the non-diagonal `Fin 8` Schur witness (where
`R₁ = 8/5 ≠ 0`, `R₂ = 16 ≠ 0`, `β = 1/16 ≠ 1`, `σ² = 1 ≠ 0`), `paperDBetaFisher33` cannot be the
derivative of `gmrfFisher33` with respect to `β` (by `HasDerivAt.unique` against
`hasDerivAt_gmrfFisher33_beta`). -/
theorem erratum_dBeta_fisher33_counterexample :
    ¬ HasDerivAt
        (fun b : ℝ ↦
          gmrfFisher33 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            (gmrfParamVec (witnessTheta 0) (witnessTheta 1) b))
        (paperDBetaFisher33 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM) witnessTheta)
        (witnessTheta 2) := by
  intro h
  have htrue := hasDerivAt_gmrfFisher33_beta (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
    (witnessTheta 0) (witnessTheta 1) (witnessTheta 2)
  have heq := h.unique htrue
  rw [← witnessTheta_eq_gmrfParamVec] at heq
  rw [paperDBetaFisher33_def, dBeta_gmrfFisher33_def, vecEntrySum_witnessRho,
    matEntrySum_witnessSigmaM, witnessTheta_one, witnessTheta_two] at heq
  norm_num at heq

end Erratum3DBetaFisher33

/-! ### 4. Erratum 4: Curve energy, length–energy inequality, and constant speed -/

section Erratum4LengthEnergy

/-- Compiled-source curve energy `(1 / 2) * ∫ t in a..b, ‖γ'(t)‖` omitting the square on the
Riemannian speed `‖γ'(t)‖`. -/
noncomputable def paperCurveEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in a..b, ‖TauCeti.Manifold.curveVelocity I γ t‖

/-- Function-level unfolding of `paperCurveEnergy`. -/
lemma paperCurveEnergy_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    paperCurveEnergy I (M := M) =
      fun γ a b ↦ (1 / 2 : ℝ) * ∫ t in a..b, ‖TauCeti.Manifold.curveVelocity I γ t‖ := by rfl

/-- Pointwise unfolding of `paperCurveEnergy`. -/
lemma paperCurveEnergy_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (γ : ℝ → M) (a b : ℝ) :
    paperCurveEnergy I γ a b =
      (1 / 2 : ℝ) * ∫ t in a..b, ‖TauCeti.Manifold.curveVelocity I γ t‖ := by rfl

/-- For any `C¹` curve `γ` on `[a, b]` (`a ≤ b`) in any Riemannian manifold, `paperCurveEnergy`
collapses identically to `(1 / 2) * (Manifold.pathELength I γ a b).toReal`. -/
theorem paperCurveEnergy_eq_half_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) :
    paperCurveEnergy I γ a b = (1 / 2 : ℝ) * (Manifold.pathELength I γ a b).toReal := by
  rw [paperCurveEnergy_apply, riemannian_pathELength_toReal_eq_integral_speed hab hγ]
  congr 1
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [Set.uIoo_of_le hab] at ht
  have hmem : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hmem]

/-- On any Riemannian manifold, any `C¹` curve on `[a, b]` with positive length and `b - a < 1`
violates the compiled-source inequality `L(γ) ≤ 2 * (b - a) * E_paper(γ)`. -/
theorem erratum_paperCurveEnergy_length_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hL : 0 < (Manifold.pathELength I γ a b).toReal) (hba : b - a < 1) :
    ¬ ((Manifold.pathELength I γ a b).toReal ≤
        2 * (b - a) * paperCurveEnergy I γ a b) := by
  rw [paperCurveEnergy_eq_half_pathELength hab hγ]
  nlinarith

/-- On any Riemannian manifold, any constant-speed `C¹` curve on `[a, b]` with
`0 < c * (b - a) < 1` violates the unsquared inequality `L(γ) ≤ 2 * (b - a) * E(γ)` even for the
true Riemannian energy `TauCeti.Manifold.energy` (whereas `L(γ) ^ 2 ≤ 2 * (b - a) * E(γ)` holds by
`riemannian_pathELength_sq_le_two_mul_energy`). -/
theorem erratum_trueEnergy_unsquared_length_of_const_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b))
    (hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c)
    (hpos : 0 < c * (b - a)) (hlt : c * (b - a) < 1) :
    ¬ ((Manifold.pathELength I γ a b).toReal ≤
        2 * (b - a) * TauCeti.Manifold.energy I γ a b) := by
  have hc : 0 ≤ c := by
    have hba : 0 < b - a := by
      by_contra hle
      have : b - a = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr hab)
      rw [this, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact (mul_pos_iff_of_pos_right hba).mp hpos |>.le
  obtain ⟨hL, _, hEq⟩ := riemannian_const_speed_length_energy hab hγ hc hspeed
  rw [← hEq, hL]
  nlinarith

/-- On any Riemannian manifold, any `C¹` curve on `[a, b]` (`a < b`) with non-unit constant speed
`c ≥ 0`, `c ≠ 1` attains equality `L(γ) ^ 2 = 2 * (b - a) * E(γ)` without having unit speed. -/
theorem erratum_const_speed_equality_of_ne_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc a b)) (hc : 0 ≤ c) (hc1 : c ≠ 1)
    (hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ = c) :
    (Manifold.pathELength I γ a b).toReal ^ 2 =
        2 * (b - a) * TauCeti.Manifold.energy I γ a b ∧
      ∀ t ∈ Set.Icc a b, ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc a b) t‖ ≠ 1 := by
  refine ⟨(riemannian_const_speed_length_energy hab hγ hc hspeed).2.2, fun t ht h1 ↦ ?_⟩
  exact hc1 ((hspeed t ht).symm.trans h1)

private def affineXCurve (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c * t, (1 : ℝ), 0]

private lemma affineXCurve_eq (c t : ℝ) :
    affineXCurve c t =
      WithLp.toLp 2 ![0, (1 : ℝ), 0] + t • WithLp.toLp 2 ![c, 0, 0] := by
  ext i
  fin_cases i <;> simp [affineXCurve, mul_comm]

private lemma affineXCurve_contMDiffOn (c a b : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (affineXCurve c) (Set.Icc a b) := by
  have hfn : affineXCurve c =
      fun t : ℝ ↦ WithLp.toLp 2 ![0, (1 : ℝ), 0] + t • WithLp.toLp 2 ![c, 0, 0] :=
    funext (affineXCurve_eq c)
  rw [hfn]
  have hcd : ContDiff ℝ 1
      (fun t : ℝ ↦ WithLp.toLp 2 ![0, (1 : ℝ), 0] + t • WithLp.toLp 2 ![c, 0, 0]) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact contMDiffOn_iff_contDiffOn.mpr hcd.contDiffOn

private lemma affineXCurve_speed (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (affineXCurve c) (Set.Icc a b) t‖ = |c| := by
  intro t ht
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, 0, 0]
  have hd : HasDerivAt (affineXCurve c) v₀ t := by
    rw [hasDerivAt_iff_tendsto]
    have hzero :
        (fun s : ℝ ↦ ‖s - t‖⁻¹ * ‖affineXCurve c s - affineXCurve c t - (s - t) • v₀‖) =
          fun _ ↦ 0 := by
      ext s
      have hsub : affineXCurve c s - affineXCurve c t - (s - t) • v₀ = 0 := by
        ext i
        fin_cases i
        · simp [affineXCurve, v₀]; ring
        · simp [affineXCurve, v₀]
        · simp [affineXCurve, v₀]
      simp [hsub]
    rw [hzero]
    exact tendsto_const_nhds
  have hdw : derivWithin (affineXCurve c) (Set.Icc a b) t = v₀ :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [norm_tangentSpace_vectorSpace, TauCeti.Manifold.curveVelocityWithin_eq_derivWithin, hdw]
  change ‖v₀‖ = |c|
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [v₀, Real.sqrt_sq_eq_abs]

private lemma euclidean3_isContRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ω)

/-- **Erratum 4 counterexample (`paperCurveEnergy`)**: on `EuclideanSpace ℝ (Fin 3)`, the
unit-speed line segment `γ(t) = (t, 1, 0)` on `[0, 1/2]` has `L(γ) = 1/2` and
`paperCurveEnergy = 1/4`, so `L(γ) = 1/2 > 1/4 = 2 * (1/2 - 0) * paperCurveEnergy`. -/
theorem erratum_paperCurveEnergy_length_counterexample :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![t, (1 : ℝ), 0]
    ¬ ((Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 (1 / 2)).toReal ≤
        2 * ((1 / 2 : ℝ) - 0) *
          paperCurveEnergy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 (1 / 2)) := by
  intro γ
  let _ := euclidean3_isContRiemannianBundle
  have hγeq : γ = affineXCurve 1 := by
    ext t i
    fin_cases i <;> simp [γ, affineXCurve]
  rw [hγeq]
  have hspeed := affineXCurve_speed 1 (a := 0) (b := 1 / 2) (by norm_num)
  simp only [abs_one] at hspeed
  have hL := (riemannian_const_speed_length_energy (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (affineXCurve_contMDiffOn 1 0 (1 / 2)) zero_le_one
    hspeed).1
  exact erratum_paperCurveEnergy_length_of_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (affineXCurve_contMDiffOn 1 0 (1 / 2)) (by linarith) (by norm_num)

/-- **Erratum 4 counterexample (unsquared `L` with true `TauCeti.Manifold.energy`)**: on
`EuclideanSpace ℝ (Fin 3)`, `γ(t) = (t / 2, 1, 0)` on `[0, 1]` has `L(γ) = 1/2` and true energy
`E(γ) = 1/8`, so `L(γ) = 1/2 > 1/4 = 2 * (1 - 0) * E(γ)`, whereas
`riemannian_pathELength_sq_le_two_mul_energy` proves `L(γ) ^ 2 ≤ 2 * (1 - 0) * E(γ)`. -/
theorem erratum_trueEnergy_unsquared_length_counterexample :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![t / 2, (1 : ℝ), 0]
    (Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 1).toReal = 1 / 2 ∧
      TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 1 = 1 / 8 ∧
      ¬ ((Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 1).toReal ≤
          2 * ((1 : ℝ) - 0) *
            TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 1) := by
  intro γ
  let _ := euclidean3_isContRiemannianBundle
  have hγeq : γ = affineXCurve (1 / 2) := by
    ext t i
    fin_cases i <;> simp [γ, affineXCurve, div_eq_mul_inv, mul_comm]
  rw [hγeq]
  have hspeed := affineXCurve_speed (1 / 2) (a := 0) (b := 1) (by norm_num)
  rw [abs_of_pos (by norm_num)] at hspeed
  obtain ⟨hL, hE, _⟩ := riemannian_const_speed_length_energy (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (by norm_num : (0 : ℝ) ≤ 1) (affineXCurve_contMDiffOn (1 / 2) 0 1) (by norm_num) hspeed
  refine ⟨by linarith, by linarith, ?_⟩
  exact erratum_trueEnergy_unsquared_length_of_const_speed (by norm_num : (0 : ℝ) ≤ 1)
    (affineXCurve_contMDiffOn (1 / 2) 0 1) hspeed (by norm_num) (by norm_num)

/-- **Erratum 4 counterexample (constant speed vs. unit speed)**: on `EuclideanSpace ℝ (Fin 3)`,
`γ(t) = (2 * t, 1, 0)` on `[0, 2]` has constant speed `2 ≠ 1` yet attains exact equality
`L(γ) ^ 2 = 2 * (2 - 0) * E(γ)`. -/
theorem erratum_const_speed_not_unit_speed_equality :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![2 * t, (1 : ℝ), 0]
    (∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        γ (Set.Icc 0 2) t‖ = 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          γ (Set.Icc 0 2) t‖ ≠ 1) ∧
      (Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 2).toReal ^ 2 =
        2 * ((2 : ℝ) - 0) * TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 2 := by
  intro γ
  let _ := euclidean3_isContRiemannianBundle
  have hγeq : γ = affineXCurve 2 := rfl
  rw [hγeq]
  have hspeed := affineXCurve_speed 2 (a := 0) (b := 2) (by norm_num)
  rw [abs_of_pos (by norm_num)] at hspeed
  obtain ⟨hEq, hne⟩ := erratum_const_speed_equality_of_ne_one (by norm_num : (0 : ℝ) ≤ 2)
    (affineXCurve_contMDiffOn 2 0 2) (by norm_num) (by norm_num) hspeed
  exact ⟨hspeed, hne, hEq⟩

end Erratum4LengthEnergy

/-! ### 5. Erratum 5: Geodesic ODE minus sign -/

section Erratum5GeodesicSign

/-- Compiled-source geodesic ODE residual `θ''_k - ∑_{i,j} Γ_{ij}^k θ'_i θ'_j` with the
erroneous minus sign instead of `+ ∑_{i,j} Γ_{ij}^k θ'_i θ'_j`. -/
noncomputable def paperGeodesicSignResidual (Δ : ℕ) (R₁ R₂ : ℝ)
    (θ θ' θ'' : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  θ'' k - ∑ i : Fin 3, ∑ j : Fin 3, gmrfChristoffel Δ R₁ R₂ θ i j k * θ' i * θ' j

/-- Definitional unfolding of `paperGeodesicSignResidual`. -/
lemma paperGeodesicSignResidual_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ θ' θ'' : Fin 3 → ℝ) (k : Fin 3) :
    paperGeodesicSignResidual Δ R₁ R₂ θ θ' θ'' k =
      θ'' k - ∑ i : Fin 3, ∑ j : Fin 3, gmrfChristoffel Δ R₁ R₂ θ i j k * θ' i * θ' j := by
  rfl

private lemma expCurve_eq_smul (s : ℝ) :
    (![0, Real.exp s, 0] : Fin 3 → ℝ) = Real.exp s • (![0, (1 : ℝ), 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma expCurve_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ))
      (![0, Real.exp t, 0] : Fin 3 → ℝ) t := by
  have hfn : (fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ)) =
      fun s : ℝ ↦ Real.exp s • (![0, (1 : ℝ), 0] : Fin 3 → ℝ) :=
    funext expCurve_eq_smul
  rw [hfn, expCurve_eq_smul t]
  exact (Real.hasDerivAt_exp t).smul_const (![0, (1 : ℝ), 0] : Fin 3 → ℝ)

private lemma expCurve_deriv :
    deriv (fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ)) =
      fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ) := by
  ext t i
  exact congrFun (expCurve_hasDerivAt t).deriv i

/-- **Erratum 5 counterexample (`geodesic ODE minus sign`)**: along the smooth curve
`γ(t) = ![0, Real.exp t, 0]` at `t = 0` with `ρ = 0`, `sigmaM = witnessSigmaM`, `R₁ = 0`,
`R₂ = matEntrySum witnessSigmaM = 16`, and `Δ = 8`, `γ(0)` lies in `gmrfSchurDomain` and solves
every component of the true geodesic ODE `θ''_k + ∑ Γ θ'_i θ'_j = 0`, whereas the compiled-source
minus-sign residual `paperGeodesicSignResidual` evaluates to `2 ≠ 0` at `k = 1`. -/
theorem erratum_geodesic_ode_sign_counterexample :
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![0, Real.exp t, 0]
    let ρ₀ : Fin 8 → ℝ := fun _ ↦ 0
    WithLp.toLp 2 (γ 0) ∈ gmrfSchurDomain ρ₀ witnessSigmaM ∧
      (patchCovMatrix ((γ 0) 1) ρ₀ witnessSigmaM).PosDef ∧
      (∀ k : Fin 3,
        deriv (deriv γ) 0 k +
          ∑ i : Fin 3, ∑ j : Fin 3,
            gmrfChristoffel 8 (vecEntrySum ρ₀) (matEntrySum witnessSigmaM) (γ 0) i j k *
              deriv γ 0 i * deriv γ 0 j = 0) ∧
      paperGeodesicSignResidual 8 (vecEntrySum ρ₀) (matEntrySum witnessSigmaM)
          (γ 0) (deriv γ 0) (deriv (deriv γ) 0) 1 = 2 := by
  intro γ ρ₀
  have hγ0 : γ 0 = gmrfParamVec 0 1 0 := by
    ext i
    fin_cases i <;> simp [γ]
  have hd1 : deriv γ 0 = ![0, (1 : ℝ), 0] := by
    change deriv (fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ)) 0 = ![0, 1, 0]
    rw [expCurve_deriv]
    ext i
    fin_cases i <;> simp
  have hd2 : deriv (deriv γ) 0 = ![0, (1 : ℝ), 0] := by
    change deriv (deriv (fun s : ℝ ↦ (![0, Real.exp s, 0] : Fin 3 → ℝ))) 0 = ![0, 1, 0]
    rw [expCurve_deriv, expCurve_deriv]
    ext i
    fin_cases i <;> simp
  have hR₁ : vecEntrySum ρ₀ = 0 := by simp [vecEntrySum_def, ρ₀]
  have hR₂ : matEntrySum witnessSigmaM = 16 := matEntrySum_witnessSigmaM
  have hdom : WithLp.toLp 2 (γ 0) ∈ gmrfSchurDomain ρ₀ witnessSigmaM := by
    rw [mem_gmrfSchurDomain_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ρ₀ = 0 := rfl
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]
      simp [γ]
    · simp [γ]
  have hpos : (patchCovMatrix ((γ 0) 1) ρ₀ witnessSigmaM).PosDef := by
    rw [patchCovMatrix_posDef_iff]
    refine ⟨witnessSigmaM_posDef, ?_⟩
    have h0 : ρ₀ = 0 := rfl
    rw [h0, Matrix.mulVec_zero, dotProduct_zero]
    simp [γ]
  have hsum : ∀ k : Fin 3,
      (∑ i : Fin 3, ∑ j : Fin 3,
        gmrfChristoffel 8 (vecEntrySum ρ₀) (matEntrySum witnessSigmaM) (γ 0) i j k *
          deriv γ 0 i * deriv γ 0 j) =
      gmrfChristoffel 8 0 16 (gmrfParamVec 0 1 0) 1 1 k := by
    intro k
    rw [hR₁, hR₂, hγ0, hd1]
    simp [Fin.sum_univ_three]
  refine ⟨hdom, hpos, fun k ↦ ?_, ?_⟩
  · rw [hsum k, hd2]
    fin_cases k <;> dsimp
    · simp [gmrfChristoffel_110]
    · rw [gmrfChristoffel_111_beta_zero 8 (by norm_num : (16 : ℝ) ≠ 0) 0 one_ne_zero]
      norm_num
    · simp [gmrfChristoffel_112_beta_zero]
  · rw [paperGeodesicSignResidual_def, hsum 1, hd2,
      gmrfChristoffel_111_beta_zero 8 (by norm_num : (16 : ℝ) ≠ 0) 0 one_ne_zero]
    norm_num

end Erratum5GeodesicSign

/-! ### 6. Erratum 6: Algorithm 1 stage corruption and Euclidean arc length -/

section Erratum6Algorithm1

/-- Compiled-source second stage of the RK4 geodesic algorithm passing `δ = k₁ = α` into the
velocity update `α + (h / 2) • δ` (and freezing Christoffel evaluations at `θ`). -/
noncomputable def paperAlg1Stage2
    (accel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (θ α : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let δ := α
  (α + (h / 2) • δ, accel θ (α + (h / 2) • δ))

/-- Definitional unfolding of `paperAlg1Stage2`. -/
lemma paperAlg1Stage2_def
    (accel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    paperAlg1Stage2 accel = fun h θ α ↦
      (α + (h / 2) • α, accel θ (α + (h / 2) • α)) := by rfl

/-- Pointwise unfolding of `paperAlg1Stage2`. -/
lemma paperAlg1Stage2_apply
    (accel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (θ α : EuclideanSpace ℝ (Fin 3)) :
    paperAlg1Stage2 accel h θ α = (α + (h / 2) • α, accel θ (α + (h / 2) • α)) := by rfl

/-- Compiled-source discrete arc length summing Euclidean velocity norms `‖α_k‖ * h` instead of
Riemannian metric speeds `√(g(θ_k)(α_k, α_k)) * h`. -/
noncomputable def paperEuclideanDiscreteLength
    (vf : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (a b : ℝ) (n : ℕ) (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin (n + 1),
    ‖(rk4Trajectory vf (uniformStep a b n) a (θ₀, α₀) k).2‖ * uniformStep a b n

/-- Definitional unfolding of `paperEuclideanDiscreteLength`. -/
lemma paperEuclideanDiscreteLength_def
    (vf : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    paperEuclideanDiscreteLength vf = fun a b n θ₀ α₀ ↦
      ∑ k : Fin (n + 1),
        ‖(rk4Trajectory vf (uniformStep a b n) a (θ₀, α₀) k).2‖ * uniformStep a b n := by rfl

/-- Pointwise unfolding of `paperEuclideanDiscreteLength`. -/
lemma paperEuclideanDiscreteLength_apply
    (vf : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (a b : ℝ) (n : ℕ) (θ₀ α₀ : EuclideanSpace ℝ (Fin 3)) :
    paperEuclideanDiscreteLength vf a b n θ₀ α₀ =
      ∑ k : Fin (n + 1),
        ‖(rk4Trajectory vf (uniformStep a b n) a (θ₀, α₀) k).2‖ * uniformStep a b n := by rfl

private lemma gmrfGeodesicAccel_witnessTheta_e1_one :
    gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
      witnessTheta ![0, (1 : ℝ), 0] 1 = 60122 / 69901 := by
  rw [gmrfGeodesicAccel_apply]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        gmrfChristoffel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            witnessTheta i j 1 *
          (![0, (1 : ℝ), 0] : Fin 3 → ℝ) i * (![0, (1 : ℝ), 0] : Fin 3 → ℝ) j) =
        gmrfChristoffel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
          witnessTheta 1 1 1 := by
    simp [Fin.sum_univ_three]
  rw [hsum, gmrfChristoffel_111, dSigma2_gmrfFisher22_def, dSigma2_gmrfFisher23_def,
    dBeta_gmrfFisher22_def, gmrfInvFisher22_def, gmrfInvFisher23_def, gmrfFisher22_def,
    gmrfFisher23_def, gmrfFisher33_def, vecEntrySum_witnessRho, matEntrySum_witnessSigmaM,
    witnessTheta_one, witnessTheta_two]
  norm_num

private lemma gmrfGeodesicAccel_witnessTheta_e1_two :
    gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
      witnessTheta ![0, (1 : ℝ), 0] 2 = -(275 / 69901) := by
  rw [gmrfGeodesicAccel_apply]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        gmrfChristoffel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            witnessTheta i j 2 *
          (![0, (1 : ℝ), 0] : Fin 3 → ℝ) i * (![0, (1 : ℝ), 0] : Fin 3 → ℝ) j) =
        gmrfChristoffel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
          witnessTheta 1 1 2 := by
    simp [Fin.sum_univ_three]
  rw [hsum, gmrfChristoffel_112, dSigma2_gmrfFisher22_def, dSigma2_gmrfFisher23_def,
    dBeta_gmrfFisher22_def, gmrfInvFisher23_def, gmrfInvFisher33_def, gmrfFisher22_def,
    gmrfFisher23_def, gmrfFisher33_def, vecEntrySum_witnessRho, matEntrySum_witnessSigmaM,
    witnessTheta_one, witnessTheta_two]
  norm_num

/-- **Erratum 6a counterexample (RK4 stage corruption)**: at the non-diagonal `Fin 8` Schur
witness `witnessTheta` with initial velocity `α₀ = WithLp.toLp 2 ![0, 1, 0]` and step `h = 1`,
`paperAlg1Stage2` disagrees with the true coupled RK4 stage `rk4Stage2 (secondOrderVF ...)`
(the true geodesic acceleration at `(witnessTheta, α₀)` has components `60122 / 69901 ≠ 1` and
`-275 / 69901 ≠ 0`). -/
theorem erratum_alg1_stage2_ne_rk4Stage2 :
    let accel : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun θ α ↦ WithLp.toLp 2
        (gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM) θ α)
    let α₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 : ℝ), 0]
    accel witnessTheta α₀ 1 = 60122 / 69901 ∧
      accel witnessTheta α₀ 2 = -(275 / 69901) ∧
      paperAlg1Stage2 accel 1 witnessTheta α₀ ≠
        rk4Stage2 (secondOrderVF accel) 1 0 (witnessTheta, α₀) := by
  intro accel α₀
  have hα₀ : (α₀ : Fin 3 → ℝ) = ![0, (1 : ℝ), 0] := by
    ext i
    fin_cases i <;> rfl
  have ha1 : accel witnessTheta α₀ 1 = 60122 / 69901 := by
    change gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
      witnessTheta α₀ 1 = 60122 / 69901
    rw [hα₀]
    exact gmrfGeodesicAccel_witnessTheta_e1_one
  have ha2 : accel witnessTheta α₀ 2 = -(275 / 69901) := by
    change gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
      witnessTheta α₀ 2 = -(275 / 69901)
    rw [hα₀]
    exact gmrfGeodesicAccel_witnessTheta_e1_two
  refine ⟨ha1, ha2, fun heq ↦ ?_⟩
  have hfst := congrArg (fun p ↦ p.1 2) heq
  rw [paperAlg1Stage2_apply, rk4Stage2_secondOrderVF, rk4Stage1_secondOrderVF] at hfst
  dsimp at hfst
  change α₀ 2 + (1 / 2 : ℝ) * α₀ 2 = α₀ 2 + (1 / 2 : ℝ) * accel witnessTheta α₀ 2 at hfst
  have hα2 : α₀ 2 = 0 := rfl
  rw [hα2, ha2] at hfst
  norm_num at hfst

/-- **Erratum 6b counterexample (Euclidean vs. Riemannian discrete length)**: at `n = 0`, `a = 0`,
`b = 1`, `θ₀ = witnessTheta`, and `α₀ = WithLp.toLp 2 ![1, 0, 0]`, the compiled-source Euclidean
length equals `1` whereas `rk4DiscreteRiemannLength` equals `Real.sqrt (69 / 320) ≠ 1`. -/
theorem erratum_euclidean_length_ne_riemannian :
    let vf := secondOrderVF (fun θ α : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2
        (gmrfGeodesicAccel 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM) θ α))
    let α₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    paperEuclideanDiscreteLength vf 0 1 0 witnessTheta α₀ = 1 ∧
      rk4DiscreteRiemannLength
          (gmrfFisherBilin 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM))
          vf 0 1 0 witnessTheta α₀ = Real.sqrt (69 / 320) ∧
      paperEuclideanDiscreteLength vf 0 1 0 witnessTheta α₀ ≠
        rk4DiscreteRiemannLength
          (gmrfFisherBilin 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM))
          vf 0 1 0 witnessTheta α₀ := by
  intro vf α₀
  have hstep : uniformStep 0 1 0 = 1 := by
    rw [uniformStep_apply]
    norm_num
  have hEuc : paperEuclideanDiscreteLength vf 0 1 0 witnessTheta α₀ = 1 := by
    rw [paperEuclideanDiscreteLength_apply, Fin.sum_univ_succ, Fintype.sum_empty, add_zero,
      Fin.val_zero, rk4Trajectory_zero, hstep, mul_one]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [α₀]
  have hRiem :
      rk4DiscreteRiemannLength
          (gmrfFisherBilin 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM))
          vf 0 1 0 witnessTheta α₀ = Real.sqrt (69 / 320) := by
    rw [rk4DiscreteRiemannLength_apply, Fin.sum_univ_succ, Fintype.sum_empty, add_zero,
      Fin.val_zero, rk4Trajectory_zero, hstep, mul_one, gmrfFisherBilin_apply]
    have hdot :
        (α₀ : Fin 3 → ℝ) ⬝ᵥ
          (gmrfFisherMatrix 8 (vecEntrySum witnessRho) (matEntrySum witnessSigmaM)
            witnessTheta *ᵥ (α₀ : Fin 3 → ℝ)) = 69 / 320 := by
      have hα₀ : (α₀ : Fin 3 → ℝ) = ![(1 : ℝ), 0, 0] := by
        ext i
        fin_cases i <;> rfl
      rw [hα₀]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, one_mul,
        gmrfFisherMatrix_00, gmrfFisher11_def, vecEntrySum_witnessRho, matEntrySum_witnessSigmaM,
        witnessTheta_one, witnessTheta_two]
      norm_num
    rw [hdot]
  refine ⟨hEuc, hRiem, ?_⟩
  rw [hEuc, hRiem]
  have hlt : Real.sqrt (69 / 320) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  exact hlt.ne'

end Erratum6Algorithm1

end Papers.arxiv_2111_03905
