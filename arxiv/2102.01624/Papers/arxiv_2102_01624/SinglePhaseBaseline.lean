module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2102_01624.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Single-Phase Multicasting Baselines and Orthogonal Array Beamforming (`arXiv:2102.01624v1`)

Single-phase multi-antenna multicasting benchmarks and closed-form statistical precoding,
formalized under standard Lean axioms:

1. **Single-phase multicast capacity (`\eqref{eq:P_multicast}`–`\eqref{eq:P_multicast1}`)**:
   `Papers.«arxiv-2102.01624».subsetMinQuadForm`, `Papers.«arxiv-2102.01624».singlePhaseRate`,
   `Papers.«arxiv-2102.01624».multicastCapacity`,
   `Papers.«arxiv-2102.01624».multicastCapacity_eq_logb`, and
   `Papers.«arxiv-2102.01624».exists_isMaxOn_singlePhaseRate`.
2. **Perfect-CSIT MAM baseline and repaired Lemma 1 (`\label{lem:baseline}`,
   `\eqref{eq:Sigma_bsl}`–`\eqref{eq:r_bsl}`)**: `Papers.«arxiv-2102.01624».mamCov`,
   `Papers.«arxiv-2102.01624».mamRate`, `Papers.«arxiv-2102.01624».topGainFinset`,
   `Papers.«arxiv-2102.01624».quadForm_le_norm_sq_of_isTransmitCov`,
   `Papers.«arxiv-2102.01624».continuous_max_subsetMinQuadForm`,
   `Papers.«arxiv-2102.01624».integrable_subsetMinQuadForm_mamCov`,
   `Papers.«arxiv-2102.01624».exp_min_quadForm_le_min_exp`,
   `Papers.«arxiv-2102.01624».max_exp_quadForm_le`,
   `Papers.«arxiv-2102.01624».maxMin_exp_quadForm_topGainFinset`,
   `Papers.«arxiv-2102.01624».statSubsetOpt_topGainFinset_of_exchangeable`,
   `Papers.«arxiv-2102.01624».iidGaussianChannel`,
   `Papers.«arxiv-2102.01624».integral_toMatrix_outerSelf_iidGaussianChannel`, and
   `Papers.«arxiv-2102.01624».statSubsetOpt_topGainFinset_gaussian`.
3. **Statistical-CSIT SMAM baseline and Proposition 2
   (`\eqref{eq:r_opt_bl}`–`\eqref{eq:gamma_aorth}`, `\label{prop:aorth}`,
   `\label{ap:Gamma_orth}`)**: `Papers.«arxiv-2102.01624».smamOutageRate`,
   `Papers.«arxiv-2102.01624».IsOrthArrayFamily`, `Papers.«arxiv-2102.01624».isOrthArrayFamily_dft`,
   `Papers.«arxiv-2102.01624».orthArrayCov`, `Papers.«arxiv-2102.01624».orthArrayCov_isMinOn`,
   `Papers.«arxiv-2102.01624».orthArrayCov_maximizes_smamOutageRate`,
   `Papers.«arxiv-2102.01624».arrayGramMatrix`, `Papers.«arxiv-2102.01624».orthArrayCov_matrixKKT`,
   and `Papers.«arxiv-2102.01624».orthArrayCov_isKKTPoint`.

## Source correspondence

- Section 2.2 (`\label{subsec:baseline}`, `\eqref{eq:P_multicast}`–`\eqref{eq:P_multicast1}`):
  `subsetMinQuadForm`, `singlePhaseRate`, `multicastCapacity`, `multicastCapacity_eq_logb`,
  `exists_isMaxOn_singlePhaseRate`.
- Section 3.1 (`\label{subsec:D2D-MAM_bl}`, `\label{lem:baseline}`,
  `\eqref{eq:Sigma_bsl}`–`\eqref{eq:r_bsl}`): `mamCov`, `mamRate`, `topGainFinset`,
  `exp_min_quadForm_le_min_exp`, `max_exp_quadForm_le`, `maxMin_exp_quadForm_topGainFinset`,
  `statSubsetOpt_topGainFinset_of_exchangeable`, `iidGaussianChannel`,
  `integral_toMatrix_outerSelf_iidGaussianChannel`, `statSubsetOpt_topGainFinset_gaussian`.
- Section 4.1 (`\label{sec:D2D-SMAM_bl}`, `\eqref{eq:r_opt_bl}`–`\eqref{eq:p1_bl}`):
  `smamOutageRate`, `prod_statPhaseOneProb_ge_iff`.
- Section 4.2 & Appendix A (`\label{prop:aorth}`, `\label{ap:Gamma_orth}`,
  `\eqref{eq:aorth}`–`\eqref{eq:gamma_aorth}`, `\eqref{eq:440A}`–`\eqref{eq:KKT_verify2}`):
  `IsOrthArrayFamily`, `isOrthArrayFamily_dft`, `orthArrayCov`, `orthArrayCov_isMinOn`,
  `orthArrayCov_maximizes_smamOutageRate`, `arrayGramMatrix`, `orthArrayCov_matrixKKT`,
  `orthArrayCov_isKKTPoint`.

## Source discrepancies

Lemma 1 (`\label{lem:baseline}`) is formalized in its repaired forms; see
`Papers/arxiv-2102.01624/Errata.lean` for counterexamples to the unedited statement and proof.
-/

public section

open Filter MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Frobenius
  Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Single-Phase Multicast Capacity and Attainment
(`\eqref{eq:P_multicast}`–`\eqref{eq:P_multicast1}`) -/

section SinglePhaseCapacity

/-- Minimum quadratic channel gain $\min_{k \in \mathcal{U}} \mathbf{h}_k^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{h}_k$ over a nonempty UE subset `U`. -/
noncomputable def subsetMinQuadForm {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  U.inf' hU fun k ↦ quadForm Γ (h k)

/-- Definitional unfolding of `subsetMinQuadForm`. -/
theorem subsetMinQuadForm_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) (Γ : Matrix.HermFrobenius (Fin M)) :
    subsetMinQuadForm h U hU Γ = U.inf' hU fun k ↦ quadForm Γ (h k) := by rfl

/-- Nonnegativity of `subsetMinQuadForm` on the PSD cone. -/
theorem subsetMinQuadForm_nonneg {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ.toMatrix.PosSemidef) : 0 ≤ subsetMinQuadForm h U hU Γ := by
  rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
  exact fun k _ ↦ quadForm_nonneg hΓ (h k)

/-- Continuity of `Γ ↦ subsetMinQuadForm h U hU Γ` on `Matrix.HermFrobenius (Fin M)`. -/
@[fun_prop] theorem continuous_subsetMinQuadForm {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (U : Finset (Fin K)) (hU : U.Nonempty) :
    Continuous (subsetMinQuadForm h U hU) := by
  induction hU using Finset.Nonempty.cons_induction with
  | singleton k =>
      have hfun : subsetMinQuadForm h {k} (Finset.singleton_nonempty k) =
          fun Γ ↦ quadForm Γ (h k) := by ext Γ; simp [subsetMinQuadForm_def]
      rw [hfun]; exact continuous_quadForm (h k)
  | cons k s hk hs ih =>
      have hfun : subsetMinQuadForm h (Finset.cons k s hk) (Finset.cons_nonempty hk) =
          fun Γ ↦ min (quadForm Γ (h k)) (subsetMinQuadForm h s hs Γ) := by
        ext Γ; rw [subsetMinQuadForm_def, subsetMinQuadForm_def, Finset.inf'_cons hs]
      rw [hfun]; exact (continuous_quadForm (h k)).min ih

/-- Attainment of the maximum of `subsetMinQuadForm h U hU` over `transmitCovSet M`. -/
theorem exists_isMaxOn_subsetMinQuadForm {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) :
    ∃ Γ ∈ transmitCovSet M, IsMaxOn (subsetMinQuadForm h U hU) (transmitCovSet M) Γ :=
  (isCompact_transmitCovSet M).exists_isMaxOn ⟨0, (mem_transmitCovSet_iff _).mpr isTransmitCov_zero⟩
    (continuous_subsetMinQuadForm h U hU).continuousOn

/-- Single-phase multicast rate $\min_{k \in \mathcal{K}} \log_2(1 + \xi_0
\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k)$. -/
noncomputable def singlePhaseRate {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (hK : 0 < K) (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  (Finset.univ : Finset (Fin K)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    fun k ↦ phaseOneRate ξ₀ (h k) Γ

/-- Definitional unfolding of `singlePhaseRate`. -/
theorem singlePhaseRate_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (hK : 0 < K) (Γ : Matrix.HermFrobenius (Fin M)) :
    singlePhaseRate ξ₀ h hK Γ =
      (Finset.univ : Finset (Fin K)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        fun k ↦ phaseOneRate ξ₀ (h k) Γ := by rfl

/-- Equivalence between the minimum-of-logarithms and logarithm-of-minimum forms of the
single-phase multicast rate for `0 ≤ ξ₀` and `Γ succeq 0`. -/
theorem singlePhaseRate_eq_logb {M K : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (hK : 0 < K)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    singlePhaseRate ξ₀ h hK Γ =
      Real.logb 2 (1 + ξ₀ *
        subsetMinQuadForm h Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) Γ) := by
  let hU : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  change singlePhaseRate ξ₀ h hK Γ = Real.logb 2 (1 + ξ₀ * subsetMinQuadForm h Finset.univ hU Γ)
  apply le_antisymm
  · rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (mul_nonneg hξ (subsetMinQuadForm_nonneg h Finset.univ hU hΓ))))]
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' hU (fun k ↦ quadForm Γ (h k))
    have hinf_le : singlePhaseRate ξ₀ h hK Γ ≤ phaseOneRate ξ₀ (h k₀) Γ :=
      Finset.inf'_le (fun k ↦ phaseOneRate ξ₀ (h k) Γ) (Finset.mem_univ k₀)
    rw [phaseOneRate_def] at hinf_le
    have hpos0 : 0 < 1 + ξ₀ * quadForm Γ (h k₀) :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hξ (quadForm_nonneg hΓ _)))
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos0] at hinf_le
    rw [subsetMinQuadForm_def, hk₀]; exact hinf_le
  · rw [singlePhaseRate_def, Finset.le_inf'_iff]
    intro k _
    have hmin_le : subsetMinQuadForm h Finset.univ hU Γ ≤ quadForm Γ (h k) :=
      Finset.inf'_le (fun j ↦ quadForm Γ (h j)) (Finset.mem_univ k)
    have hx1 : 0 < 1 + ξ₀ * subsetMinQuadForm h Finset.univ hU Γ :=
      lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (mul_nonneg hξ (subsetMinQuadForm_nonneg h Finset.univ hU hΓ)))
    have hx2 : 0 < 1 + ξ₀ * quadForm Γ (h k) :=
      lt_of_lt_of_le hx1 (add_le_add_right (mul_le_mul_of_nonneg_left hmin_le hξ) 1)
    rw [phaseOneRate_def]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hx1 hx2).mpr
      (add_le_add_right (mul_le_mul_of_nonneg_left hmin_le hξ) 1)

private lemma singlePhaseRate_le_of_subsetMinQuadForm_le {M K : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (hK : 0 < K)
    {Γ Γ' : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef)
    (hΓ' : Γ'.toMatrix.PosSemidef)
    (hle : subsetMinQuadForm h Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) Γ' ≤
      subsetMinQuadForm h Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) Γ) :
    singlePhaseRate ξ₀ h hK Γ' ≤ singlePhaseRate ξ₀ h hK Γ := by
  let hU : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  rw [singlePhaseRate_eq_logb hξ h hK hΓ, singlePhaseRate_eq_logb hξ h hK hΓ']
  have hx1 : 0 < 1 + ξ₀ * subsetMinQuadForm h Finset.univ hU Γ' :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (mul_nonneg hξ (subsetMinQuadForm_nonneg h Finset.univ hU hΓ')))
  have hx2 : 0 < 1 + ξ₀ * subsetMinQuadForm h Finset.univ hU Γ :=
    lt_of_lt_of_le hx1 (add_le_add_right (mul_le_mul_of_nonneg_left hle hξ) 1)
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hx1 hx2).mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hle hξ) 1)

/-- Single-phase multicast capacity $C(\mathbf{H}) = \max_{\mathbf{\Gamma} \succeq \mathbf{0} :
\mathrm{tr}(\mathbf{\Gamma}) \le 1} \min_{k \in \mathcal{K}} \log_2(1 + \xi_0
\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k)$. -/
noncomputable def multicastCapacity {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (hK : 0 < K) : ℝ :=
  sSup ((singlePhaseRate ξ₀ h hK) '' transmitCovSet M)

/-- Definitional unfolding of `multicastCapacity`. -/
theorem multicastCapacity_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (hK : 0 < K) :
    multicastCapacity ξ₀ h hK = sSup ((singlePhaseRate ξ₀ h hK) '' transmitCovSet M) := by rfl

/-- Attainment of single-phase multicast capacity `multicastCapacity` over `transmitCovSet M`. -/
theorem exists_isMaxOn_singlePhaseRate {M K : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (hK : 0 < K) :
    ∃ Γ ∈ transmitCovSet M, IsMaxOn (singlePhaseRate ξ₀ h hK) (transmitCovSet M) Γ := by
  have hU : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  obtain ⟨Γ, hΓ, hmax⟩ := exists_isMaxOn_subsetMinQuadForm h Finset.univ hU
  have hΓ_psd : Γ.toMatrix.PosSemidef :=
    ((isTransmitCov_iff _).mp ((mem_transmitCovSet_iff _).mp hΓ)).1
  refine ⟨Γ, hΓ, fun Γ' hΓ' ↦ singlePhaseRate_le_of_subsetMinQuadForm_le hξ h hK hΓ_psd
    ((isTransmitCov_iff _).mp ((mem_transmitCovSet_iff _).mp hΓ')).1 (hmax hΓ')⟩

/-- Closed-form equivalence for single-phase multicast capacity:
$C(\mathbf{H}) = \log_2\big(1 + \xi_0 \max_{\mathbf{\Gamma} \succeq \mathbf{0} :
\mathrm{tr}(\mathbf{\Gamma}) \le 1} \min_{k \in \mathcal{K}} \mathbf{h}_k^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{h}_k\big)$. -/
theorem multicastCapacity_eq_logb {M K : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (hK : 0 < K) :
    multicastCapacity ξ₀ h hK =
      Real.logb 2 (1 + ξ₀ *
        sSup ((subsetMinQuadForm h Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)) ''
          transmitCovSet M)) := by
  have hU : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  obtain ⟨Γ, hΓ, hmax⟩ := exists_isMaxOn_subsetMinQuadForm h Finset.univ hU
  have hΓ_psd : Γ.toMatrix.PosSemidef :=
    ((isTransmitCov_iff _).mp ((mem_transmitCovSet_iff _).mp hΓ)).1
  have hne : (transmitCovSet M).Nonempty := ⟨0, (mem_transmitCovSet_iff _).mpr isTransmitCov_zero⟩
  have hsup_q : sSup ((subsetMinQuadForm h Finset.univ hU) '' transmitCovSet M) =
      subsetMinQuadForm h Finset.univ hU Γ :=
    le_antisymm (csSup_le (Set.Nonempty.image _ hne) (by rintro _ ⟨Γ', hΓ', rfl⟩; exact hmax hΓ'))
      (le_csSup (isCompact_transmitCovSet M |>.image
        (continuous_subsetMinQuadForm h Finset.univ hU)).bddAbove ⟨Γ, hΓ, rfl⟩)
  have hmax_rate : IsMaxOn (singlePhaseRate ξ₀ h hK) (transmitCovSet M) Γ := fun Γ' hΓ' ↦
    singlePhaseRate_le_of_subsetMinQuadForm_le hξ h hK hΓ_psd
      ((isTransmitCov_iff _).mp ((mem_transmitCovSet_iff _).mp hΓ')).1 (hmax hΓ')
  have hbdd_rate : BddAbove ((singlePhaseRate ξ₀ h hK) '' transmitCovSet M) :=
    ⟨singlePhaseRate ξ₀ h hK Γ, by rintro _ ⟨Γ', hΓ', rfl⟩; exact hmax_rate hΓ'⟩
  have hsup_r : multicastCapacity ξ₀ h hK = singlePhaseRate ξ₀ h hK Γ :=
    le_antisymm (csSup_le (Set.Nonempty.image _ hne)
      (by rintro _ ⟨Γ', hΓ', rfl⟩; exact hmax_rate hΓ'))
      (le_csSup hbdd_rate ⟨Γ, hΓ, rfl⟩)
  rw [hsup_r, hsup_q, singlePhaseRate_eq_logb hξ h hK hΓ_psd]

end SinglePhaseCapacity

/-! ### 2. Multi-Antenna Multicasting (MAM) Baseline and Repaired Lemma 1
(`\label{lem:baseline}`) -/

section MAMAndLemma1

/-- Optimal transmit covariance $\mathbf{\Gamma}_1 = \arg\max_{\mathbf{\Gamma} \succeq \mathbf{0} :
\mathrm{tr}(\mathbf{\Gamma}) \le 1} \min_{k \in \mathcal{U}} \mathbf{h}_k^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{h}_k$ for the single-phase MAM baseline. -/
noncomputable def mamCov {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) : Matrix.HermFrobenius (Fin M) :=
  Classical.choose (exists_isMaxOn_subsetMinQuadForm h U hU)

/-- Definitional unfolding of `mamCov`. -/
theorem mamCov_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) :
    mamCov h U hU = Classical.choose (exists_isMaxOn_subsetMinQuadForm h U hU) := by rfl

/-- Feasibility of `mamCov h U hU` in `transmitCovSet M`. -/
theorem isTransmitCov_mamCov {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) : IsTransmitCov (mamCov h U hU) :=
  (mem_transmitCovSet_iff _).mp (Classical.choose_spec (exists_isMaxOn_subsetMinQuadForm h U hU)).1

/-- Global optimality of `mamCov h U hU` over `transmitCovSet M`. -/
theorem mamCov_isMaxOn {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) :
    IsMaxOn (subsetMinQuadForm h U hU) (transmitCovSet M) (mamCov h U hU) :=
  (Classical.choose_spec (exists_isMaxOn_subsetMinQuadForm h U hU)).2

/-- Achievable multicast rate $r_1 = \log_2\big(1 + \xi_0 \min_{k \in \mathcal{U}}
\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma}_1 \mathbf{h}_k\big)$ of the MAM baseline. -/
noncomputable def mamRate {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) : ℝ :=
  Real.logb 2 (1 + ξ₀ * subsetMinQuadForm h U hU (mamCov h U hU))

/-- Definitional unfolding of `mamRate`. -/
theorem mamRate_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) :
    mamRate ξ₀ h U hU =
      Real.logb 2 (1 + ξ₀ * subsetMinQuadForm h U hU (mamCov h U hU)) := by rfl

/-- Nonnegativity of `mamRate` when `0 ≤ ξ₀`. -/
theorem mamRate_nonneg {M K : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (U : Finset (Fin K)) (hU : U.Nonempty) :
    0 ≤ mamRate ξ₀ h U hU := by
  rw [mamRate_def]
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (mul_nonneg hξ
    (subsetMinQuadForm_nonneg h U hU ((isTransmitCov_iff _).mp (isTransmitCov_mamCov h U hU)).1)))

/-- Descending comparator on `Fin K` by channel power gains `γ`, breaking ties by index. -/
def gainDescRel {K : ℕ} (γ : Fin K → ℝ) (i j : Fin K) : Prop :=
  γ j < γ i ∨ (γ j = γ i ∧ i ≤ j)

/-- Definitional unfolding of `gainDescRel`. -/
theorem gainDescRel_def {K : ℕ} (γ : Fin K → ℝ) (i j : Fin K) :
    gainDescRel γ i j = (γ j < γ i ∨ (γ j = γ i ∧ i ≤ j)) := by rfl

/-- Equivalence characterizing `gainDescRel`. -/
@[simp, grind =] theorem gainDescRel_iff {K : ℕ} (γ : Fin K → ℝ) (i j : Fin K) :
    gainDescRel γ i j ↔ γ j < γ i ∨ (γ j = γ i ∧ i ≤ j) := by rfl

/-- Classical decidability instance for `gainDescRel`. -/
noncomputable instance instDecidableRelGainDescRel {K : ℕ} (γ : Fin K → ℝ) :
    DecidableRel (gainDescRel γ) := by
  classical
  exact fun i j ↦ inferInstanceAs (Decidable (γ j < γ i ∨ (γ j = γ i ∧ i ≤ j)))

/-- Transitivity of `gainDescRel`. -/
instance instIsTransGainDescRel {K : ℕ} (γ : Fin K → ℝ) :
    IsTrans (Fin K) (gainDescRel γ) where
  trans i j k hij hjk := by
    rw [gainDescRel_iff] at hij hjk ⊢
    rcases hij with h1 | ⟨e1, l1⟩ <;> rcases hjk with h2 | ⟨e2, l2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e2.trans e1, l1.trans l2⟩

/-- Antisymmetry of `gainDescRel`. -/
instance instStdAntisymmGainDescRel {K : ℕ} (γ : Fin K → ℝ) :
    Std.Antisymm (gainDescRel γ) where
  antisymm i j hij hji := by
    rw [gainDescRel_iff] at hij hji
    rcases hij with h1 | ⟨e1, l1⟩ <;> rcases hji with h2 | ⟨e2, l2⟩
    · exact (lt_asymm h1 h2).elim
    · exact (ne_of_lt h1 e2.symm).elim
    · exact (ne_of_lt h2 e1.symm).elim
    · exact le_antisymm l1 l2

/-- Totality of `gainDescRel`. -/
instance instStdTotalGainDescRel {K : ℕ} (γ : Fin K → ℝ) :
    Std.Total (gainDescRel γ) where
  total i j := by
    simp only [gainDescRel_iff]
    rcases lt_trichotomy (γ j) (γ i) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)

/-- Canonical subset of `m` UEs with the highest average channel power gains `γ`. -/
noncomputable def topGainFinset {K : ℕ} (γ : Fin K → ℝ) (m : ℕ) : Finset (Fin K) :=
  (((Finset.univ : Finset (Fin K)).sort (gainDescRel γ)).take m).toFinset

/-- Definitional unfolding of `topGainFinset`. -/
theorem topGainFinset_def {K : ℕ} (γ : Fin K → ℝ) (m : ℕ) :
    topGainFinset γ m =
      (((Finset.univ : Finset (Fin K)).sort (gainDescRel γ)).take m).toFinset := by rfl

/-- Cardinality of `topGainFinset γ m` equals `m` whenever `m ≤ K`. -/
theorem card_topGainFinset {K : ℕ} (γ : Fin K → ℝ) {m : ℕ} (hm : m ≤ K) :
    (topGainFinset γ m).card = m := by
  let L := (Finset.univ : Finset (Fin K)).sort (gainDescRel γ)
  rw [topGainFinset_def, List.toFinset_card_of_nodup
    (Finset.univ.sort_nodup (gainDescRel γ)).take, List.length_take,
    Finset.length_sort, Finset.card_fin, Nat.min_eq_left hm]

/-- Every UE inside `topGainFinset γ m` has average power gain at least every UE outside it. -/
theorem topGainFinset_spec {K : ℕ} (γ : Fin K → ℝ) (m : ℕ)
    {i j : Fin K} (hi : i ∈ topGainFinset γ m) (hj : j ∉ topGainFinset γ m) :
    γ j ≤ γ i := by
  let L := (Finset.univ : Finset (Fin K)).sort (gainDescRel γ)
  rw [topGainFinset_def] at hi hj
  have hi_take : i ∈ L.take m := List.mem_toFinset.1 hi
  have hj_not_take : j ∉ L.take m := fun h ↦ hj (List.mem_toFinset.2 h)
  have hj_L : j ∈ L := (Finset.mem_sort (gainDescRel γ)).2 (Finset.mem_univ j)
  obtain ⟨p, hp_lt, hp_eq⟩ := List.mem_iff_getElem.1 hi_take
  obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.1 hj_L
  have hp_lt_m : p < m := (lt_min_iff.1 (by simpa using hp_lt)).1
  have hp_lt_L : p < L.length := (lt_min_iff.1 (by simpa using hp_lt)).2
  have hq_ge_m : m ≤ q := by
    by_contra! hqm
    apply hj_not_take
    rw [List.mem_iff_getElem]
    exact ⟨q, by simp [hq_lt, hqm], by simpa using hq_eq⟩
  have hrel := (List.pairwise_iff_getElem.1 (Finset.univ.pairwise_sort (gainDescRel γ)))
    p q hp_lt_L hq_lt (lt_of_lt_of_le hp_lt_m hq_ge_m)
  have hi' : L[p] = i := by simpa using hp_eq
  have hj' : L[q] = j := by simpa using hq_eq
  rw [hi', hj', gainDescRel_iff] at hrel
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma norm_outerSelf_le_norm_sq {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    ‖Matrix.HermFrobenius.outerSelf v‖ ≤ ‖v‖ ^ 2 := by
  have hsq : ‖Matrix.HermFrobenius.outerSelf v‖ ^ 2 ≤ (‖v‖ ^ 2) ^ 2 := by
    simpa [hermTrace_outerSelf] using
      norm_sq_le_hermTrace_sq (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v)
  by_contra! hlt
  have : (‖v‖ ^ 2) ^ 2 < ‖Matrix.HermFrobenius.outerSelf v‖ ^ 2 := by
    nlinarith [norm_nonneg (Matrix.HermFrobenius.outerSelf v), sq_nonneg ‖v‖]
  linarith

/-- Quadratic gain domination on the feasible transmit covariance set:
$\mathbf{v}^{\mathrm{H}} \mathbf{\Gamma} \mathbf{v} \le \|\mathbf{v}\|^2$ whenever
$\mathbf{\Gamma} \succeq \mathbf{0}$ and $\mathrm{tr}(\mathbf{\Gamma}) \le 1$. -/
theorem quadForm_le_norm_sq_of_isTransmitCov {M : ℕ} {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : IsTransmitCov Γ) (v : EuclideanSpace ℂ (Fin M)) : quadForm Γ v ≤ ‖v‖ ^ 2 := by
  calc quadForm Γ v
      = inner ℝ Γ (Matrix.HermFrobenius.outerSelf v) := quadForm_def Γ v
    _ ≤ ‖Γ‖ * ‖Matrix.HermFrobenius.outerSelf v‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖Matrix.HermFrobenius.outerSelf v‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_isTransmitCov hΓ) (norm_nonneg _)
    _ = ‖Matrix.HermFrobenius.outerSelf v‖ := one_mul _
    _ ≤ ‖v‖ ^ 2 := norm_outerSelf_le_norm_sq v

private lemma continuous_outerSelf {M : ℕ} :
    Continuous (Matrix.HermFrobenius.outerSelf (n := Fin M)) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun v : EuclideanSpace ℂ (Fin M) ↦
      ‖Matrix.HermFrobenius.outerSelf v - Matrix.HermFrobenius.outerSelf v₀‖ ^ 2)
      (𝓝 v₀) (𝓝 0) := by
    simp_rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, map_sub, Matrix.sub_apply,
      Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
    have hsum : Tendsto (fun v : EuclideanSpace ℂ (Fin M) ↦
        ∑ i : Fin M, ∑ j : Fin M,
          Complex.normSq (v.ofLp i * star (v.ofLp j) - v₀.ofLp i * star (v₀.ofLp j)))
        (𝓝 v₀)
        (𝓝 (∑ i : Fin M, ∑ j : Fin M,
          Complex.normSq (v₀.ofLp i * star (v₀.ofLp j) - v₀.ofLp i * star (v₀.ofLp j)))) := by
      refine tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun i _ ↦
        tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun j _ ↦ ?_
      have hc : Continuous fun v : EuclideanSpace ℂ (Fin M) ↦
          Complex.normSq (v.ofLp i * star (v.ofLp j) - v₀.ofLp i * star (v₀.ofLp j)) :=
        Complex.continuous_normSq.comp
          (((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j).star).sub
            continuous_const)
      exact hc.continuousAt.tendsto
    simpa using hsum
  have hcomp : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun v : EuclideanSpace ℂ (Fin M) ↦
      ‖Matrix.HermFrobenius.outerSelf v - Matrix.HermFrobenius.outerSelf v₀‖ ^ 2) =
      fun v ↦ ‖Matrix.HermFrobenius.outerSelf v - Matrix.HermFrobenius.outerSelf v₀‖ := by
    ext v; exact Real.sqrt_sq (norm_nonneg _)
  rw [← hcomp]
  simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- Continuity of `v ↦ quadForm Γ v` on `EuclideanSpace ℂ (Fin M)`. -/
@[fun_prop] theorem continuous_quadForm_right {M : ℕ} (Γ : Matrix.HermFrobenius (Fin M)) :
    Continuous (fun v : EuclideanSpace ℂ (Fin M) ↦ quadForm Γ v) := by
  simp_rw [quadForm_def]; exact continuous_const.inner continuous_outerSelf

private lemma subsetMinQuadForm_sub_le_sum_outerSelf {M K : ℕ}
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (g₁ g₂ : Fin K → EuclideanSpace ℂ (Fin M))
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : IsTransmitCov Γ) :
    subsetMinQuadForm g₁ U hU Γ - subsetMinQuadForm g₂ U hU Γ ≤
      ∑ k ∈ U, ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
        Matrix.HermFrobenius.outerSelf (g₂ k)‖ := by
  let S : ℝ := ∑ j ∈ U, ‖Matrix.HermFrobenius.outerSelf (g₁ j) -
    Matrix.HermFrobenius.outerSelf (g₂ j)‖
  change subsetMinQuadForm g₁ U hU Γ - subsetMinQuadForm g₂ U hU Γ ≤ S
  rw [subsetMinQuadForm_def, subsetMinQuadForm_def, sub_le_iff_le_add',
    ← sub_le_iff_le_add, Finset.le_inf'_iff]
  intro k hk
  have h1 : quadForm Γ (g₁ k) - quadForm Γ (g₂ k) ≤
      ‖Matrix.HermFrobenius.outerSelf (g₁ k) - Matrix.HermFrobenius.outerSelf (g₂ k)‖ := by
    rw [quadForm_def, quadForm_def, ← inner_sub_right]
    calc inner ℝ Γ (Matrix.HermFrobenius.outerSelf (g₁ k) -
          Matrix.HermFrobenius.outerSelf (g₂ k))
        ≤ ‖Γ‖ * ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
            Matrix.HermFrobenius.outerSelf (g₂ k)‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
            Matrix.HermFrobenius.outerSelf (g₂ k)‖ :=
            mul_le_mul_of_nonneg_right (norm_le_one_of_isTransmitCov hΓ) (norm_nonneg _)
      _ = ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
            Matrix.HermFrobenius.outerSelf (g₂ k)‖ := one_mul _
  have h2 : ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
      Matrix.HermFrobenius.outerSelf (g₂ k)‖ ≤ S :=
    Finset.single_le_sum (f := fun j ↦ ‖Matrix.HermFrobenius.outerSelf (g₁ j) -
      Matrix.HermFrobenius.outerSelf (g₂ j)‖) (fun _ _ ↦ norm_nonneg _) hk
  have h3 : (U.inf' hU fun j ↦ quadForm Γ (g₁ j)) ≤ quadForm Γ (g₁ k) :=
    Finset.inf'_le (fun j ↦ quadForm Γ (g₁ j)) hk
  exact sub_le_iff_le_add.mpr (h3.trans (sub_le_iff_le_add'.mp (h1.trans h2)))

/-- Continuity of the optimal single-phase minimum quadratic gain
$\mathbf{h} \mapsto \max_{\mathbf{\Gamma} \succeq \mathbf{0} : \mathrm{tr}(\mathbf{\Gamma})
\le 1} \min_{k \in \mathcal{U}} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k$. -/
@[fun_prop] theorem continuous_max_subsetMinQuadForm {M K : ℕ}
    (U : Finset (Fin K)) (hU : U.Nonempty) :
    Continuous (fun h : Fin K → EuclideanSpace ℂ (Fin M) ↦
      subsetMinQuadForm h U hU (mamCov h U hU)) := by
  have hone_side (g₁ g₂ : Fin K → EuclideanSpace ℂ (Fin M)) :
      subsetMinQuadForm g₁ U hU (mamCov g₁ U hU) -
        subsetMinQuadForm g₂ U hU (mamCov g₂ U hU) ≤
        ∑ k ∈ U, ‖Matrix.HermFrobenius.outerSelf (g₁ k) -
          Matrix.HermFrobenius.outerSelf (g₂ k)‖ := by
    have h1 := subsetMinQuadForm_sub_le_sum_outerSelf U hU g₁ g₂ (isTransmitCov_mamCov g₁ U hU)
    have h2 : subsetMinQuadForm g₂ U hU (mamCov g₁ U hU) ≤
        subsetMinQuadForm g₂ U hU (mamCov g₂ U hU) :=
      mamCov_isMaxOn g₂ U hU ((mem_transmitCovSet_iff _).mpr (isTransmitCov_mamCov g₁ U hU))
    exact (sub_le_sub_left h2 _).trans h1
  rw [continuous_iff_continuousAt]
  intro h₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun h ↦ ∑ k ∈ U, ‖Matrix.HermFrobenius.outerSelf (h k) -
      Matrix.HermFrobenius.outerSelf (h₀ k)‖)
    (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨hone_side h h₀, by simpa only [norm_sub_rev] using hone_side h₀ h⟩
  · have ht : Tendsto (fun h : Fin K → EuclideanSpace ℂ (Fin M) ↦
        ∑ k ∈ U, ‖Matrix.HermFrobenius.outerSelf (h k) -
          Matrix.HermFrobenius.outerSelf (h₀ k)‖) (𝓝 h₀)
        (𝓝 (∑ k ∈ U, ‖Matrix.HermFrobenius.outerSelf (h₀ k) -
          Matrix.HermFrobenius.outerSelf (h₀ k)‖)) :=
      tendsto_finsetSum U fun k _ ↦
        ((continuous_outerSelf.comp (continuous_apply k)).sub
          continuous_const).norm.continuousAt.tendsto
    simpa using ht

/-- Integrability of `ω ↦ quadForm Γ (f ω)` when `f` is square-integrable (`MemLp f 2 μ`). -/
theorem integrable_quadForm_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (Γ : Matrix.HermFrobenius (Fin M)) {f : Ω → EuclideanSpace ℂ (Fin M)}
    (hf : MemLp f 2 μ) : Integrable (fun ω ↦ quadForm Γ (f ω)) μ := by
  have hsq : Integrable (fun ω ↦ ‖Γ‖ * ‖f ω‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul ‖Γ‖
  refine hsq.mono' ((continuous_quadForm_right Γ).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, quadForm_def]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_outerSelf_le_norm_sq (f ω)) (norm_nonneg Γ))

/-- Integrability of `ω ↦ subsetMinQuadForm (H ω) U hU Γ` when each `k ∈ U` channel is in
$L^2(\mu)$. -/
theorem integrable_subsetMinQuadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} (H : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) (Γ : Matrix.HermFrobenius (Fin M))
    (hH : ∀ k ∈ U, MemLp (fun ω ↦ H ω k) 2 μ) :
    Integrable (fun ω ↦ subsetMinQuadForm (H ω) U hU Γ) μ := by
  induction hU using Finset.Nonempty.cons_induction with
  | singleton k =>
      have hfun : (fun ω ↦ subsetMinQuadForm (H ω) {k} (Finset.singleton_nonempty k) Γ) =
          fun ω ↦ quadForm Γ (H ω k) := by ext ω; simp [subsetMinQuadForm_def]
      rw [hfun]; exact integrable_quadForm_of_memLp Γ (hH k (Finset.mem_singleton_self k))
  | cons k s hk hs ih =>
      have hfun : (fun ω ↦ subsetMinQuadForm (H ω) (Finset.cons k s hk)
          (Finset.cons_nonempty hk) Γ) =
          (fun ω ↦ quadForm Γ (H ω k)) ⊓ (fun ω ↦ subsetMinQuadForm (H ω) s hs Γ) := by
        ext ω; simp only [subsetMinQuadForm_def, Finset.inf'_cons hs]; rfl
      rw [hfun]
      exact (integrable_quadForm_of_memLp Γ (hH k (Finset.mem_cons_self k s))).inf
        (ih fun j hj ↦ hH j (Finset.mem_cons_of_mem hj))

/-- Integrability of the pointwise optimal minimum quadratic gain
$\omega \mapsto \max_{\mathbf{\Gamma} \succeq \mathbf{0} : \mathrm{tr}(\mathbf{\Gamma}) \le 1}
\min_{k \in \mathcal{U}} \mathbf{h}_k(\omega)^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{h}_k(\omega)$ when all channels lie in $L^2(\mu)$. -/
theorem integrable_subsetMinQuadForm_mamCov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} (H : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) (hH : ∀ k, MemLp (fun ω ↦ H ω k) 2 μ) :
    Integrable (fun ω ↦ subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU)) μ := by
  have hH_aem : AEMeasurable H μ :=
    aemeasurable_pi_iff.mpr fun k ↦ (hH k).aestronglyMeasurable.aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU)) μ :=
    ((continuous_max_subsetMinQuadForm U hU).measurable.comp_aemeasurable
      hH_aem).aestronglyMeasurable
  obtain ⟨k₀, hk₀⟩ := id hU
  have hk₀_int : Integrable (fun ω ↦ ‖H ω k₀‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hH k₀).aestronglyMeasurable).mp (hH k₀)
  refine hk₀_int.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hΓ : IsTransmitCov (mamCov (H ω) U hU) := isTransmitCov_mamCov (H ω) U hU
  have hnonneg : 0 ≤ subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU) :=
    subsetMinQuadForm_nonneg (H ω) U hU ((isTransmitCov_iff _).mp hΓ).1
  have hle : subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU) ≤ ‖H ω k₀‖ ^ 2 := by
    calc subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU)
        ≤ quadForm (mamCov (H ω) U hU) (H ω k₀) := by
            rw [subsetMinQuadForm_def]
            exact Finset.inf'_le (fun k ↦ quadForm (mamCov (H ω) U hU) (H ω k)) hk₀
      _ ≤ ‖H ω k₀‖ ^ 2 := quadForm_le_norm_sq_of_isTransmitCov hΓ (H ω k₀)
  rw [Real.norm_of_nonneg hnonneg]; exact hle

/-- Measure-theoretic Jensen inequality for `min_{k ∈ U}` at a fixed transmit covariance `Γ`. -/
theorem exp_min_quadForm_le_min_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} (H : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) (Γ : Matrix.HermFrobenius (Fin M))
    (hH : ∀ k ∈ U, MemLp (fun ω ↦ H ω k) 2 μ) :
    (∫ ω, subsetMinQuadForm (H ω) U hU Γ ∂μ) ≤
      U.inf' hU fun k ↦ ∫ ω, quadForm Γ (H ω k) ∂μ := by
  rw [Finset.le_inf'_iff]
  intro k hk
  refine integral_mono (integrable_subsetMinQuadForm H U hU Γ hH)
    (integrable_quadForm_of_memLp Γ (hH k hk)) fun ω ↦ ?_
  rw [subsetMinQuadForm_def]; exact Finset.inf'_le (fun j ↦ quadForm Γ (H ω j)) hk

/-- Measure-theoretic Jensen inequality for `max_{Γ ∈ transmitCovSet M}`. -/
theorem max_exp_quadForm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} (H : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (U : Finset (Fin K)) (hU : U.Nonempty) {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ ∈ transmitCovSet M) (hH : ∀ k, MemLp (fun ω ↦ H ω k) 2 μ) :
    (∫ ω, subsetMinQuadForm (H ω) U hU Γ ∂μ) ≤
      ∫ ω, subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU) ∂μ :=
  integral_mono (integrable_subsetMinQuadForm H U hU Γ fun k _ ↦ hH k)
    (integrable_subsetMinQuadForm_mamCov H U hU hH) fun ω ↦ mamCov_isMaxOn (H ω) U hU hΓ

/-- **Max-Min Expected SNR Optimality**:
When $\mathbb{E}[\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k] = \gamma_k
\mathrm{tr}(\mathbf{\Gamma})$ with $\gamma_k \ge 0$ (`M ≥ 1`), the max-min expected SNR over any
subset `U` of cardinality `m` (`1 ≤ m ≤ K`) is bounded above by that over `topGainFinset γ m`. -/
theorem maxMin_exp_quadForm_topGainFinset {M K m : ℕ} [NeZero M] (hm_pos : 0 < m)
    (hm_le : m ≤ K) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (U : Finset (Fin K)) (hU_card : U.card = m) (Γ : Matrix.HermFrobenius (Fin M))
    (hΓ : Γ ∈ transmitCovSet M) :
    (U.inf' (Finset.card_pos.mp (hU_card ▸ hm_pos)) fun k ↦ γ k * hermTrace Γ) ≤
      let T := topGainFinset γ m
      let hT : T.Nonempty := Finset.card_pos.mp ((card_topGainFinset γ hm_le).trans_gt hm_pos)
      let Γ_iso : Matrix.HermFrobenius (Fin M) :=
        ((1 / (M : ℝ)) : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
      T.inf' hT fun k ↦ γ k * hermTrace Γ_iso := by
  extract_lets T hT Γ_iso
  have hΓ_cov : IsTransmitCov Γ := (mem_transmitCovSet_iff Γ).mp hΓ
  have htr_iso : hermTrace Γ_iso = 1 := by
    dsimp [Γ_iso]
    rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      Matrix.trace_one, Fintype.card_fin]
    simp [NeZero.ne M]
  have htr_le : hermTrace Γ ≤ 1 := ((isTransmitCov_iff _).mp hΓ_cov).2
  have htr_nonneg : 0 ≤ hermTrace Γ := hermTrace_nonneg ((isTransmitCov_iff _).mp hΓ_cov).1
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hT (fun k ↦ γ k * hermTrace Γ_iso)
  have hle_k₀ :
      (U.inf' (Finset.card_pos.mp (hU_card ▸ hm_pos)) fun k ↦ γ k * hermTrace Γ) ≤ γ k₀ := by
    by_cases hk₀U : k₀ ∈ U
    · calc (U.inf' (Finset.card_pos.mp (hU_card ▸ hm_pos)) fun k ↦ γ k * hermTrace Γ)
          ≤ γ k₀ * hermTrace Γ := Finset.inf'_le (fun k ↦ γ k * hermTrace Γ) hk₀U
        _ ≤ γ k₀ * 1 := mul_le_mul_of_nonneg_left htr_le (hγ k₀)
        _ = γ k₀ := mul_one _
    · have hex : ∃ u ∈ U, u ∉ T := by
        by_contra! hsub
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hU_card, card_topGainFinset γ hm_le])
        exact hk₀U (heq ▸ hk₀_mem)
      obtain ⟨u, huU, huT⟩ := hex
      calc (U.inf' (Finset.card_pos.mp (hU_card ▸ hm_pos)) fun k ↦ γ k * hermTrace Γ)
          ≤ γ u * hermTrace Γ := Finset.inf'_le (fun k ↦ γ k * hermTrace Γ) huU
        _ ≤ γ k₀ * hermTrace Γ :=
              mul_le_mul_of_nonneg_right (topGainFinset_spec γ m hk₀_mem huT) htr_nonneg
        _ ≤ γ k₀ * 1 := mul_le_mul_of_nonneg_left htr_le (hγ k₀)
        _ = γ k₀ := mul_one _
  calc (U.inf' (Finset.card_pos.mp (hU_card ▸ hm_pos)) fun k ↦ γ k * hermTrace Γ)
      ≤ γ k₀ := hle_k₀
    _ = γ k₀ * hermTrace Γ_iso := by rw [htr_iso, mul_one]
    _ = T.inf' hT fun k ↦ γ k * hermTrace Γ_iso := hk₀_eq.symm

private lemma quadForm_sqrt_smul {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Γ : Matrix.HermFrobenius (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    quadForm Γ ((Real.sqrt c : ℂ) • v) = c * quadForm Γ v := by
  rw [quadForm_eq_re_dotProduct, quadForm_eq_re_dotProduct]
  have hmul : star ((Real.sqrt c : ℂ) • v).ofLp ⬝ᵥ
      Γ.toMatrix.mulVec ((Real.sqrt c : ℂ) • v).ofLp =
      (c : ℂ) * (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def,
      Matrix.mulVec_smul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsqrt : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    calc starRingEnd ℂ ((Real.sqrt c : ℂ) * v.ofLp a) *
          ((Real.sqrt c : ℂ) * (Γ.toMatrix.mulVec v.ofLp a))
        = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
            (starRingEnd ℂ (v.ofLp a) * (Γ.toMatrix.mulVec v.ofLp a)) := by
              simp only [map_mul, Complex.conj_ofReal]; ring
      _ = (c : ℂ) * (starRingEnd ℂ (v.ofLp a) * (Γ.toMatrix.mulVec v.ofLp a)) := by rw [hsqrt]
  rw [hmul, Complex.re_ofReal_mul]

/-- **Statistical Optimality for Exchangeable Normalized Channels**:
When $\mathbf{h}_k(\omega) = \sqrt{\gamma_k} \tilde{\mathbf{h}}_k(\omega)$ with $\gamma_k \ge 0$,
$\tilde{\mathbf{h}}_k \in L^2(\mu)$, and $(\tilde{\mathbf{h}}_k)$ is exchangeable in law across
$k \in \mathrm{Fin}\,K$ under `μ.map Htilde`, choosing `topGainFinset γ m` maximizes
$\mathbb{E}[\max_{\mathbf{\Gamma}} \min_{k \in U} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{h}_k]$ over all subsets `U` of cardinality `m` (`1 ≤ m ≤ K`). -/
theorem statSubsetOpt_topGainFinset_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M K m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ K)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (Htilde : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (hLp : ∀ k, MemLp (fun ω ↦ Htilde ω k) 2 μ)
    (hexch : ∀ i j : Fin K,
      Measure.map (fun h k ↦ h (Equiv.swap i j k)) (μ.map Htilde) = μ.map Htilde) :
    let val : ∀ U : Finset (Fin K), U.Nonempty → ℝ := fun U hU ↦
      ∫ ω, subsetMinQuadForm (fun k ↦ (Real.sqrt (γ k) : ℂ) • Htilde ω k) U hU
        (mamCov (fun k ↦ (Real.sqrt (γ k) : ℂ) • Htilde ω k) U hU) ∂μ
    ∀ (U : Finset (Fin K)) (hU_card : U.card = m),
      val U (Finset.card_pos.mp (hU_card ▸ hm_pos)) ≤
        val (topGainFinset γ m)
          (Finset.card_pos.mp ((card_topGainFinset γ hm_le).trans_gt hm_pos)) := by
  extract_lets val
  intro U hU_card
  have hHtilde_aem : AEMeasurable Htilde μ :=
    aemeasurable_pi_iff.mpr fun k ↦ (hLp k).aestronglyMeasurable.aemeasurable
  let T : Finset (Fin K) := topGainFinset γ m
  have hT_card : T.card = m := card_topGainFinset γ hm_le
  have hswap_step : ∀ (S : Finset (Fin K)) (hS : S.Nonempty) (i j : Fin K)
      (hi : i ∈ S) (hj : j ∉ S) (hij_gain : γ i ≤ γ j),
      val S hS ≤ val (insert j (S.erase i)) (Finset.insert_nonempty j (S.erase i)) := by
    intro S hS i j hi hj hij_gain
    let S' : Finset (Fin K) := insert j (S.erase i)
    have hS' : S'.Nonempty := Finset.insert_nonempty j (S.erase i)
    let τ : Equiv.Perm (Fin K) := Equiv.swap i j
    let swapH : (Fin K → EuclideanSpace ℂ (Fin M)) → (Fin K → EuclideanSpace ℂ (Fin M)) :=
      fun h k ↦ h (τ k)
    let F : (Fin K → EuclideanSpace ℂ (Fin M)) → ℝ := fun hvec ↦
      subsetMinQuadForm (fun k ↦ (Real.sqrt (γ k) : ℂ) • hvec k) S' hS'
        (mamCov (fun k ↦ (Real.sqrt (γ k) : ℂ) • hvec k) S' hS')
    have hswapH_meas : Measurable swapH :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (τ k)
    have hF_meas : Measurable F :=
      ((continuous_max_subsetMinQuadForm S' hS').comp
        (continuous_pi fun k ↦ Continuous.smul
          (continuous_const : Continuous fun _ : Fin K → EuclideanSpace ℂ (Fin M) ↦
            (Real.sqrt (γ k) : ℂ)) (continuous_apply k))).measurable
    have hinv : val S' hS' = ∫ ω, F (swapH (Htilde ω)) ∂μ := by
      calc val S' hS'
          = ∫ ω, F (Htilde ω) ∂μ := rfl
        _ = ∫ h, F h ∂(μ.map Htilde) :=
              (integral_map hHtilde_aem hF_meas.aestronglyMeasurable).symm
        _ = ∫ h, F h ∂(Measure.map swapH (μ.map Htilde)) := by rw [hexch i j]
        _ = ∫ h, F (swapH h) ∂(μ.map Htilde) :=
              integral_map hswapH_meas.aemeasurable hF_meas.aestronglyMeasurable
        _ = ∫ ω, F (swapH (Htilde ω)) ∂μ :=
              integral_map hHtilde_aem (hF_meas.comp hswapH_meas).aestronglyMeasurable
    rw [hinv]
    refine integral_mono
      (integrable_subsetMinQuadForm_mamCov _ S hS fun k ↦ (hLp k).const_smul (Real.sqrt (γ k) : ℂ))
      (integrable_subsetMinQuadForm_mamCov _ S' hS'
        fun k ↦ (hLp (τ k)).const_smul (Real.sqrt (γ k) : ℂ)) fun ω ↦ ?_
    let hS_vec : Fin K → EuclideanSpace ℂ (Fin M) :=
      fun k ↦ (Real.sqrt (γ k) : ℂ) • Htilde ω k
    let hT_vec : Fin K → EuclideanSpace ℂ (Fin M) :=
      fun k ↦ (Real.sqrt (γ k) : ℂ) • Htilde ω (τ k)
    let Γ₀ := mamCov hS_vec S hS
    have hΓ₀_cov : IsTransmitCov Γ₀ := isTransmitCov_mamCov hS_vec S hS
    have hmin_le : subsetMinQuadForm hS_vec S hS Γ₀ ≤ subsetMinQuadForm hT_vec S' hS' Γ₀ := by
      rw [subsetMinQuadForm_def, subsetMinQuadForm_def, Finset.le_inf'_iff]
      intro k hk
      rcases Finset.mem_insert.1 hk with hkj | hk_erase
      · rw [hkj]
        have hqi : quadForm Γ₀ (hS_vec i) ≤ quadForm Γ₀ (hT_vec j) := by
          dsimp only [hT_vec]; rw [Equiv.swap_apply_right i j]
          change quadForm Γ₀ ((Real.sqrt (γ i) : ℂ) • Htilde ω i) ≤
            quadForm Γ₀ ((Real.sqrt (γ j) : ℂ) • Htilde ω i)
          rw [quadForm_sqrt_smul (hγ i), quadForm_sqrt_smul (hγ j)]
          exact mul_le_mul_of_nonneg_right hij_gain
            (quadForm_nonneg ((isTransmitCov_iff _).mp hΓ₀_cov).1 _)
        exact (Finset.inf'_le (fun u ↦ quadForm Γ₀ (hS_vec u)) hi).trans hqi
      · obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk_erase
        have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hkS)
        have hkeq : hT_vec k = hS_vec k := by
          simp [hT_vec, hS_vec, τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hkeq]; exact Finset.inf'_le (fun u ↦ quadForm Γ₀ (hS_vec u)) hkS
    exact hmin_le.trans (mamCov_isMaxOn hT_vec S' hS' ((mem_transmitCovSet_iff Γ₀).mpr hΓ₀_cov))
  have hind : ∀ n : ℕ, ∀ (S : Finset (Fin K)) (hS_card : S.card = m), (S \ T).card = n →
      val S (Finset.card_pos.mp (hS_card.symm ▸ hm_pos)) ≤
        val T (Finset.card_pos.mp (hT_card.symm ▸ hm_pos)) := by
    intro n
    induction n with
    | zero =>
        intro S hS_card hdiff0
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hdiff0
        have heq := Finset.eq_of_subset_of_card_le hdiff0 (by omega)
        subst heq; exact le_rfl
    | succ n ih =>
        intro S hS_card hdiff_succ
        obtain ⟨i, hi_diff⟩ := Finset.card_pos.mp (by omega : 0 < (S \ T).card)
        obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.1 hi_diff
        have hTdiff_ne : (T \ S).Nonempty := by
          by_contra! hsub
          rw [Finset.sdiff_eq_empty_iff_subset] at hsub
          exact hiT ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hiS)
        obtain ⟨j, hj_diff⟩ := hTdiff_ne
        obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.1 hj_diff
        let S' : Finset (Fin K) := insert j (S.erase i)
        have hS'_card : S'.card = m := by
          rw [Finset.card_insert_of_notMem (fun hm ↦ hjS (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem hiS, hS_card]; omega
        have hS'_diff : (S' \ T).card = n := by
          have hsdiff_eq : S' \ T = (S \ T).erase i := by
            ext x; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            by_cases hxj : x = j
            · subst hxj; simp [hjT]
            · simp only [hxj, false_or]; tauto
          rw [hsdiff_eq, Finset.card_erase_of_mem hi_diff, hdiff_succ]; omega
        exact (hswap_step S _ i j hiS hjS (topGainFinset_spec γ m hjT hiT)).trans
          (ih S' hS'_card hS'_diff)
  exact hind (U \ T).card U hU_card rfl

/-- Canonical independent proper complex Gaussian channel family
$\mathbf{h}_k(\mathbf{z}) = \sqrt{\gamma_k}\,\mathbf{z}_k$ for
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{K \times M})$. -/
noncomputable def iidGaussianChannel {M K : ℕ} (γ : Fin K → ℝ)
    (z : Fin K × Fin M → ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  (Real.sqrt (γ k) : ℂ) • WithLp.toLp 2 (fun m ↦ z (k, m))

/-- Definitional unfolding of `iidGaussianChannel`. -/
theorem iidGaussianChannel_def {M K : ℕ} (γ : Fin K → ℝ)
    (z : Fin K × Fin M → ℂ) (k : Fin K) :
    iidGaussianChannel γ z k =
      (Real.sqrt (γ k) : ℂ) • WithLp.toLp 2 (fun m ↦ z (k, m)) := by rfl

/-- Entrywise evaluation of `iidGaussianChannel`. -/
@[simp, grind =] theorem iidGaussianChannel_apply {M K : ℕ} (γ : Fin K → ℝ)
    (z : Fin K × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    (iidGaussianChannel γ z k).ofLp m = (Real.sqrt (γ k) : ℂ) * z (k, m) := by rfl

/-- Covariance matrix identity for `iidGaussianChannel`:
$\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}]_{ij} = \gamma_k \delta_{ij}$ for
$\gamma_k \ge 0$ under `stdComplexGaussianMeasure (Fin K × Fin M)`. -/
theorem integral_toMatrix_outerSelf_iidGaussianChannel {M K : ℕ} {γ : Fin K → ℝ}
    {k : Fin K} (hγk : 0 ≤ γ k) (i j : Fin M) :
    (∫ z, (Matrix.HermFrobenius.outerSelf (iidGaussianChannel γ z k)).toMatrix i j
        ∂stdComplexGaussianMeasure (Fin K × Fin M)) =
      if i = j then (γ k : ℂ) else 0 := by
  have hfn : (fun z : Fin K × Fin M → ℂ ↦
      (Matrix.HermFrobenius.outerSelf (iidGaussianChannel γ z k)).toMatrix i j) =
      fun z ↦ (γ k : ℂ) * (z (k, i) * star (z (k, j))) := by
    ext z
    simp only [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
      iidGaussianChannel_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hsqrt : (Real.sqrt (γ k) : ℂ) * (Real.sqrt (γ k) : ℂ) = (γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγk]
    calc (Real.sqrt (γ k) : ℂ) * z (k, i) *
          (starRingEnd ℂ (z (k, j)) * (Real.sqrt (γ k) : ℂ))
        = ((Real.sqrt (γ k) : ℂ) * (Real.sqrt (γ k) : ℂ)) *
            (z (k, i) * starRingEnd ℂ (z (k, j))) := by ring
      _ = (γ k : ℂ) * (z (k, i) * starRingEnd ℂ (z (k, j))) := by rw [hsqrt]
  have hmom : (∫ z : Fin K × Fin M → ℂ, z (k, i) * star (z (k, j))
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ)) =
      (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) (k, i) (k, j) := by
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ)
        (Matrix.PosSemidef.one : (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ).PosSemidef)
        (k, i) (k, j)
  rw [hfn, integral_const_mul, stdComplexGaussianMeasure_def, hmom]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Statistical Optimality for Independent Proper Complex Gaussian Channels**:
Under `stdComplexGaussianMeasure (Fin K × Fin M)` with $\gamma_k \ge 0$, selecting
`topGainFinset γ m` maximizes
$\mathbb{E}[\max_{\mathbf{\Gamma}} \min_{k \in U} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{h}_k]$ over all subsets `U` of cardinality `m` (`1 ≤ m ≤ K`). -/
theorem statSubsetOpt_topGainFinset_gaussian {M K m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ K)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (U : Finset (Fin K)) (hU_card : U.card = m) :
    let hU : U.Nonempty := Finset.card_pos.mp (hU_card ▸ hm_pos)
    let T := topGainFinset γ m
    let hT : T.Nonempty := Finset.card_pos.mp ((card_topGainFinset γ hm_le).trans_gt hm_pos)
    (∫ z, subsetMinQuadForm (iidGaussianChannel γ z) U hU
        (mamCov (iidGaussianChannel γ z) U hU) ∂stdComplexGaussianMeasure (Fin K × Fin M)) ≤
      ∫ z, subsetMinQuadForm (iidGaussianChannel γ z) T hT
        (mamCov (iidGaussianChannel γ z) T hT) ∂stdComplexGaussianMeasure (Fin K × Fin M) := by
  extract_lets hU T hT
  let Htilde : (Fin K × Fin M → ℂ) → Fin K → EuclideanSpace ℂ (Fin M) :=
    fun z k ↦ WithLp.toLp 2 (fun m ↦ z (k, m))
  have hHtilde_cont : Continuous Htilde :=
    continuous_pi fun k ↦ (EuclideanSpace.equiv (Fin M) ℂ).symm.continuous.comp
      (continuous_pi fun m ↦ continuous_apply (k, m))
  have hLp (k : Fin K) :
      MemLp (fun z ↦ Htilde z k) 2 (stdComplexGaussianMeasure (Fin K × Fin M)) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_apply k).comp hHtilde_cont).aestronglyMeasurable).mpr ?_
    simp_rw [EuclideanSpace.norm_sq_eq]
    refine integrable_finsetSum Finset.univ fun m _ ↦ ?_
    simpa [stdComplexGaussianMeasure_def, Htilde] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
        (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) (k, m)
  have hexch (i j : Fin K) :
      Measure.map (fun h k ↦ h (Equiv.swap i j k))
        ((stdComplexGaussianMeasure (Fin K × Fin M)).map Htilde) =
        (stdComplexGaussianMeasure (Fin K × Fin M)).map Htilde := by
    let swapCoord : Fin K × Fin M → Fin K × Fin M := fun p ↦ (Equiv.swap i j p.1, p.2)
    let fswap : (Fin K → EuclideanSpace ℂ (Fin M)) → (Fin K → EuclideanSpace ℂ (Fin M)) :=
      fun h k ↦ h (Equiv.swap i j k)
    let cswap : (Fin K × Fin M → ℂ) → (Fin K × Fin M → ℂ) := fun z ↦ z ∘ swapCoord
    have hswap_meas : Measurable fswap := Measurable.of_eval fun k ↦ measurable_pi_apply _
    have hcswap_meas : Measurable cswap :=
      Measurable.of_eval fun p ↦ measurable_pi_apply (swapCoord p)
    have hcomp : fswap ∘ Htilde = Htilde ∘ cswap := rfl
    change Measure.map fswap ((stdComplexGaussianMeasure (Fin K × Fin M)).map Htilde) = _
    rw [Measure.map_map hswap_meas hHtilde_cont.measurable, hcomp,
      ← Measure.map_map hHtilde_cont.measurable hcswap_meas]
    congr 1
    change Measure.map (fun z ↦ z ∘ swapCoord) (stdComplexGaussianMeasure (Fin K × Fin M)) = _
    rw [stdComplexGaussianMeasure_def, map_comp_properComplexGaussianMeasure 0
      (Matrix.PosSemidef.one : (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ).PosSemidef)
      swapCoord]
    have h0 : (0 : Fin K × Fin M → ℂ) ∘ swapCoord = 0 := rfl
    have hsub :
        (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ).submatrix swapCoord swapCoord = 1 := by
      ext p q; simp [Matrix.submatrix_apply, Matrix.one_apply, swapCoord, Prod.ext_iff]
    rw [h0, hsub]
  exact statSubsetOpt_topGainFinset_of_exchangeable hm_pos hm_le hγ Htilde hLp hexch U hU_card

end MAMAndLemma1

/-! ### 3. SMAM Baseline (`\eqref{eq:r_opt_bl}`–`\eqref{eq:p1_bl}`) and Proposition 2
(`\label{prop:aorth}`, `\label{ap:Gamma_orth}`) -/

section SMAMAndProposition2

/-- Outage multicast rate $R_{\mathrm{O},1}(r_1, \mathbf{\Gamma}_1) =
\log_2\big(1 + \xi_0 \log\big(\frac{1}{1 - \epsilon}\big) \big(\sum_{k \in \mathcal{K}}
\frac{1}{\gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma}_1 \mathbf{a}_k}\big)^{-1}\big)$
for the single-phase SMAM baseline. -/
noncomputable def smamOutageRate (ξ₀ ε : ℝ) {K : ℕ} (γ aGa : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + ξ₀ * Real.log (1 / (1 - ε)) * (∑ k : Fin K, 1 / (γ k * aGa k))⁻¹)

/-- Definitional unfolding of `smamOutageRate`. -/
theorem smamOutageRate_def (ξ₀ ε : ℝ) {K : ℕ} (γ aGa : Fin K → ℝ) :
    smamOutageRate ξ₀ ε γ aGa =
      Real.logb 2 (1 + ξ₀ * Real.log (1 / (1 - ε)) * (∑ k : Fin K, 1 / (γ k * aGa k))⁻¹) := by
  rfl

/-- Exact equivalence between the single-phase statistical outage constraint
$\prod_{k \in \mathcal{K}} \mathrm{P}_{k,1}(r, \mathbf{\Gamma}_1) \ge 1 - \epsilon$ and
$r \le R_{\mathrm{O},1}(r_1, \mathbf{\Gamma}_1)$. -/
theorem prod_statPhaseOneProb_ge_iff {K : ℕ} (hK : 0 < K) {ξ₀ ε r : ℝ}
    (hξ : 0 < ξ₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hr : 0 < r)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k) :
    1 - ε ≤ (∏ k : Fin K, statPhaseOneProb ξ₀ (γ k) (aGa k) r) ↔
      r ≤ smamOutageRate ξ₀ ε γ aGa := by
  let invSum : ℝ := ∑ k : Fin K, 1 / (γ k * aGa k)
  have hprod_eq : (∏ k : Fin K, statPhaseOneProb ξ₀ (γ k) (aGa k) r) =
      Real.exp (-((2 ^ r - 1) * (invSum / ξ₀))) := by
    have hterm (k : Fin K) :
        statPhaseOneProb ξ₀ (γ k) (aGa k) r =
          Real.exp (-((2 ^ r - 1) / (ξ₀ * γ k * aGa k))) := by
      have hs : 0 < ξ₀ * γ k * aGa k := mul_pos (mul_pos hξ (hγ k)) (ha k)
      rw [statPhaseOneProb_def, ite_eq_right (not_le.mpr hr), ite_eq_right (not_le.mpr hs)]
    simp_rw [hterm, ← Real.exp_sum]
    congr 1
    simp only [invSum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_pos : 0 < invSum :=
    Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (mul_pos (hγ k) (ha k)))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - ε)) :=
    Real.log_nonneg ((one_le_div h1mε_pos).mpr (by linarith))
  have harg_pos : 0 < 1 + ξ₀ * Real.log (1 / (1 - ε)) * invSum⁻¹ :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hξ.le hlog_nonneg) (inv_nonneg.mpr hS_pos.le)))
  rw [hprod_eq, smamOutageRate_def, Real.le_logb_iff_rpow_le (by norm_num) harg_pos,
    ← Real.log_le_log_iff h1mε_pos (Real.exp_pos _), Real.log_exp]
  have hlog_inv : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by rw [one_div, Real.log_inv]
  change Real.log (1 - ε) ≤ -((2 ^ r - 1) * (invSum / ξ₀)) ↔
    2 ^ r ≤ 1 + ξ₀ * Real.log (1 / (1 - ε)) * invSum⁻¹
  rw [hlog_inv]
  have hrhs : (-Real.log (1 - ε)) / (invSum / ξ₀) =
      ξ₀ * -Real.log (1 - ε) * invSum⁻¹ := by field_simp [hξ.ne', hS_pos.ne']
  constructor
  · intro hle
    have hmul : (2 ^ r - 1) * (invSum / ξ₀) ≤ -Real.log (1 - ε) := by linarith
    have hdiv := (le_div_iff₀ (div_pos hS_pos hξ)).mpr hmul
    linarith
  · intro hle
    have hdiv : 2 ^ r - 1 ≤ (-Real.log (1 - ε)) / (invSum / ξ₀) := by linarith
    have hmul := (le_div_iff₀ (div_pos hS_pos hξ)).1 hdiv
    linarith

/-- Orthogonal array-response condition:
$\sum_{k \in \mathrm{Fin}\,M} \mathbf{a}_k \mathbf{a}_k^{\mathrm{H}} = M \mathbf{I}_M$. -/
def IsOrthArrayFamily {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M)) : Prop :=
  (∑ k : Fin M, Matrix.HermFrobenius.outerSelf (a k)) =
    (M : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one

/-- Definitional unfolding of `IsOrthArrayFamily`. -/
theorem isOrthArrayFamily_def {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M)) :
    IsOrthArrayFamily a =
      ((∑ k : Fin M, Matrix.HermFrobenius.outerSelf (a k)) =
        (M : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) := by rfl

/-- Equivalence characterizing `IsOrthArrayFamily`. -/
@[simp, grind =] theorem isOrthArrayFamily_iff {M : ℕ}
    (a : Fin M → EuclideanSpace ℂ (Fin M)) :
    IsOrthArrayFamily a ↔
      (∑ k : Fin M, Matrix.HermFrobenius.outerSelf (a k)) =
        (M : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by rfl

/-- Shifted-DFT virtual steering angles $\theta_k = \arccos(2k/M - 1)$ (`M ≥ 1`) satisfy
$\cos\theta_k = 2k/M - 1$. -/
theorem cos_arccos_shiftedDft {M : ℕ} [NeZero M] (k : Fin M) :
    Real.cos (Real.arccos (2 * (k : ℝ) / M - 1)) = 2 * (k : ℝ) / M - 1 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk_lt : (k : ℝ) < M := Nat.cast_lt.mpr k.isLt
  have hlo : -1 ≤ 2 * (k : ℝ) / M - 1 := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) / M := div_nonneg (mul_nonneg zero_le_two hk_nn) hM.le
    linarith
  have hhi : 2 * (k : ℝ) / M - 1 ≤ 1 := by
    have : 2 * (k : ℝ) / M ≤ 2 := (div_le_iff₀ hM).mpr (by linarith)
    linarith
  exact Real.cos_arccos hlo hhi

/-- Shifted-DFT steering vectors $\cos\theta_k = \frac{2k}{M} - 1$ (`M ≥ 1`) satisfy
`IsOrthArrayFamily`. -/
theorem isOrthArrayFamily_dft {M : ℕ} [NeZero M] {θ : Fin M → ℝ}
    (hcos : ∀ k : Fin M, Real.cos (θ k) = 2 * (k : ℝ) / M - 1) :
    IsOrthArrayFamily (fun k : Fin M ↦ ulaArrayVector M (θ k)) := by
  have hMpos : (0 : ℂ) ≠ M := (Nat.cast_ne_zero.mpr (NeZero.ne M)).symm
  rw [isOrthArrayFamily_iff]; ext i j
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    Matrix.vecMulVec_apply, Pi.star_apply, ulaArrayVector_apply, Complex.real_smul,
    Complex.star_def, ← Complex.exp_conj]
  have hterm (k : Fin M) :
      Complex.exp (-Complex.I * Real.pi * (i : ℝ) * Real.cos (θ k)) *
        Complex.exp (starRingEnd ℂ (-Complex.I * Real.pi * (j : ℝ) * Real.cos (θ k))) =
        Complex.exp (Real.pi * Complex.I * ((i : ℂ) - (j : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / M)) ^ (k : ℕ) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    simp only [hcos k, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast; field_simp [hMpos]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.one_apply_ne hij, mul_zero]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / M)
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / M) =
          (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hMpos]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : ((j : ℂ) - (i : ℂ)) / M = n := mul_right_cancel₀ hpi (by
        calc (((j : ℂ) - (i : ℂ)) / M) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / M := by ring
          _ = n * (2 * Real.pi * Complex.I) := hn)
      have hjieq : (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
        push_cast; field_simp [hMpos] at hratio; linear_combination hratio
      have hjiZ : (j : ℤ) - (i : ℤ) = n * (M : ℤ) := Int.cast_injective hjieq
      have hlt : |(j : ℤ) - (i : ℤ)| < M := by rw [abs_sub_lt_iff]; constructor <;> omega
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [zero_mul, sub_eq_zero, Int.ofNat_inj] at hjiZ
        exact hij (Fin.ext hjiZ.symm)
      · have habs : (M : ℤ) ≤ |n * (M : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
          exact le_mul_of_one_le_left (Int.natCast_nonneg M) (Int.one_le_abs hn0)
        rw [← hjiZ] at habs; omega
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) M, geom_sum_eq hζne M, hζM, sub_self, zero_div,
      mul_zero]

/-- From `IsOrthArrayFamily a` (`M ≥ 1`), the array vectors satisfy
$\mathbf{a}_k^{\mathrm{H}} \mathbf{a}_j = M \delta_{kj}$. -/
theorem inner_eq_of_isOrthArrayFamily {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a) (k j : Fin M) :
    inner ℂ (a k) (a j) = if k = j then (M : ℂ) else 0 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hMc : (0 : ℂ) ≠ M := (Nat.cast_ne_zero.mpr (NeZero.ne M)).symm
  let c : ℂ := ((1 / Real.sqrt M : ℝ) : ℂ)
  have hc2 : c * star c = ((1 / (M : ℝ) : ℝ) : ℂ) := by
    simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [one_div_mul_one_div, Real.mul_self_sqrt hMpos.le]
  let B : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i col ↦ c * (a col).ofLp i
  have hBBH : B * Matrix.conjTranspose B = 1 := by
    ext p q; rw [Matrix.mul_apply]
    have hentry : (∑ col : Fin M, B p col * (Matrix.conjTranspose B) col q) =
        (c * star c) * ((∑ col : Fin M, Matrix.HermFrobenius.outerSelf (a col)).toMatrix p q) := by
      simp only [B, Matrix.of_apply, Matrix.conjTranspose_apply, map_sum, Matrix.sum_apply,
        Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
        star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun col _ ↦ by ring
    rw [hentry, (isOrthArrayFamily_iff a).mp ha, map_smul, Matrix.smul_apply,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Complex.real_smul, hc2]
    by_cases hpq : p = q
    · subst hpq; simp only [Matrix.one_apply_eq, mul_one, ← Complex.ofReal_mul]
      norm_cast; field_simp [hMpos.ne']
    · simp [Matrix.one_apply_ne hpq]
  have hdet : IsUnit B.det := isUnit_iff_exists_inv.2
    ⟨(Matrix.conjTranspose B).det, by rw [← Matrix.det_mul, hBBH, Matrix.det_one]⟩
  have hBHB : Matrix.conjTranspose B * B = 1 := by
    rw [← Matrix.inv_eq_right_inv hBBH]; exact Matrix.nonsing_inv_mul B hdet
  have hentry_kj := congrFun (congrFun hBHB k) j; rw [Matrix.mul_apply] at hentry_kj
  have hinner_kj :
      inner ℂ (a k) (a j) = ∑ i : Fin M, starRingEnd ℂ ((a k).ofLp i) * (a j).ofLp i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply]; ring
  have hsum_kj : (∑ i : Fin M, (Matrix.conjTranspose B) k i * B i j) =
      (c * star c) * inner ℂ (a k) (a j) := by
    rw [hinner_kj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul, Complex.star_def]; ring
  rw [hsum_kj, hc2] at hentry_kj
  have hinv : ((1 / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left rfl]; simp only [Matrix.one_apply_eq] at hentry_kj
    apply mul_left_cancel₀ hinv; rw [hentry_kj]; push_cast; field_simp [hMc]
  · rw [ite_eq_right hkj]; simp only [Matrix.one_apply_ne hkj] at hentry_kj
    exact (mul_eq_zero.mp hentry_kj).resolve_left hinv

/-- Sum of `quadForm Γ (a k)` over an orthogonal array family equals `M * hermTrace Γ`. -/
theorem sum_quadForm_of_isOrthArrayFamily {M : ℕ}
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    (Γ : Matrix.HermFrobenius (Fin M)) :
    (∑ k : Fin M, quadForm Γ (a k)) = (M : ℝ) * hermTrace Γ := by
  simp_rw [quadForm_def]
  rw [← inner_sum, (isOrthArrayFamily_iff a).mp ha, inner_smul_right, hermTrace_def,
    Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    Matrix.mul_one]

/-- Normalization factor $\nu_{\mathcal{K}} = \sum_{k \in \mathcal{K}} \frac{1}{\sqrt{\gamma_k}}$
for orthogonal array beamforming. -/
noncomputable def orthArrayNorm {M : ℕ} (γ : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, 1 / Real.sqrt (γ k)

/-- Definitional unfolding of `orthArrayNorm`. -/
theorem orthArrayNorm_def {M : ℕ} (γ : Fin M → ℝ) :
    orthArrayNorm γ = ∑ k : Fin M, 1 / Real.sqrt (γ k) := by rfl

private lemma orthArrayNorm_pos {M : ℕ} [NeZero M] {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) :
    0 < orthArrayNorm γ :=
  Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (hγ k)))
    ⟨⟨0, NeZero.pos M⟩, Finset.mem_univ _⟩

/-- Closed-form optimal transmit covariance $\mathbf{\Gamma}_1 = \frac{1}{M \nu_{\mathcal{K}}}
\sum_{k \in \mathcal{K}} \frac{1}{\sqrt{\gamma_k}} \mathbf{a}_k \mathbf{a}_k^{\mathrm{H}}$
under orthogonal array responses. -/
noncomputable def orthArrayCov {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M))
    (γ : Fin M → ℝ) : Matrix.HermFrobenius (Fin M) :=
  (1 / ((M : ℝ) * orthArrayNorm γ) : ℝ) •
    ∑ k : Fin M, (1 / Real.sqrt (γ k) : ℝ) • Matrix.HermFrobenius.outerSelf (a k)

/-- Definitional unfolding of `orthArrayCov`. -/
theorem orthArrayCov_def {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M))
    (γ : Fin M → ℝ) :
    orthArrayCov a γ = (1 / ((M : ℝ) * orthArrayNorm γ) : ℝ) •
      ∑ k : Fin M, (1 / Real.sqrt (γ k) : ℝ) • Matrix.HermFrobenius.outerSelf (a k) := by rfl

/-- Trace of `orthArrayCov a γ` equals `1` when `M ≥ 1`, `IsOrthArrayFamily a`, and `γ k > 0`. -/
theorem hermTrace_orthArrayCov {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) : hermTrace (orthArrayCov a γ) = 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν_pos : 0 < orthArrayNorm γ := orthArrayNorm_pos hγ
  have hnorm_sq (k : Fin M) : ‖a k‖ ^ 2 = M := by
    have hin := inner_eq_of_isOrthArrayFamily ha k k
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at hin
    exact Complex.ofReal_injective (by simpa using hin)
  rw [orthArrayCov_def, hermTrace_smul, hermTrace_def, map_sum, Matrix.trace_sum, Complex.re_sum]
  have hterm (k : Fin M) :
      (((1 / Real.sqrt (γ k) : ℝ) • Matrix.HermFrobenius.outerSelf (a k)).toMatrix.trace).re =
        (1 / Real.sqrt (γ k)) * M := by
    rw [← hermTrace_def, hermTrace_smul, hermTrace_outerSelf, hnorm_sq k]
  simp_rw [hterm, ← Finset.sum_mul, ← orthArrayNorm_def]
  field_simp [hMpos.ne', hν_pos.ne']

/-- Feasibility of `orthArrayCov a γ` in `transmitCovSet M`. -/
theorem isTransmitCov_orthArrayCov {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) : IsTransmitCov (orthArrayCov a γ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν_pos : 0 < orthArrayNorm γ := orthArrayNorm_pos hγ
  rw [isTransmitCov_iff]; refine ⟨?_, (hermTrace_orthArrayCov ha hγ).le⟩
  rw [orthArrayCov_def, map_smul, map_sum]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  rw [map_smul]
  exact (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (a k)).smul (by positivity)

/-- Quadratic form evaluation
`quadForm (orthArrayCov a γ) (a k) = M / (orthArrayNorm γ * √(γ k))`. -/
theorem quadForm_orthArrayCov {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) (k : Fin M) :
    quadForm (orthArrayCov a γ) (a k) = (M : ℝ) / (orthArrayNorm γ * Real.sqrt (γ k)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν_pos : 0 < orthArrayNorm γ := orthArrayNorm_pos hγ
  have hsq_pos : 0 < Real.sqrt (γ k) := Real.sqrt_pos.mpr (hγ k)
  rw [orthArrayCov_def, quadForm_smul_left, quadForm_def, sum_inner]
  have hterm (j : Fin M) :
      inner ℝ ((1 / Real.sqrt (γ j) : ℝ) • Matrix.HermFrobenius.outerSelf (a j))
          (Matrix.HermFrobenius.outerSelf (a k)) =
        if j = k then (M : ℝ) ^ 2 / Real.sqrt (γ k) else 0 := by
    rw [inner_smul_left, ← quadForm_def, quadForm_outerSelf, inner_eq_of_isOrthArrayFamily ha j k]
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, Complex.norm_natCast, conj_trivial]; ring
    · simp [hjk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [hMpos.ne', hν_pos.ne', hsq_pos.ne']

/-- Objective value $\sum_{k \in \mathcal{K}} \frac{1}{\gamma_k \mathbf{a}_k^{\mathrm{H}}
\mathbf{\Gamma}_1 \mathbf{a}_k} = \frac{\nu_{\mathcal{K}}^2}{M}$ at `orthArrayCov a γ`. -/
theorem orthArrayCov_invSum_eq {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) :
    (∑ k : Fin M, 1 / (γ k * quadForm (orthArrayCov a γ) (a k))) =
      orthArrayNorm γ ^ 2 / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν_pos : 0 < orthArrayNorm γ := orthArrayNorm_pos hγ
  have hterm (k : Fin M) :
      1 / (γ k * quadForm (orthArrayCov a γ) (a k)) =
        (orthArrayNorm γ / M) * (1 / Real.sqrt (γ k)) := by
    rw [quadForm_orthArrayCov ha hγ k]
    have hs_pos : 0 < Real.sqrt (γ k) := Real.sqrt_pos.mpr (hγ k)
    field_simp [hMpos.ne', hν_pos.ne', (hγ k).ne', hs_pos.ne']
    rw [Real.sq_sqrt (hγ k).le]
  simp_rw [hterm, ← Finset.mul_sum, ← orthArrayNorm_def]; ring

/-- **Global Optimality for Orthogonal Array Beamforming**:
Under orthogonal array responses `IsOrthArrayFamily a` (`M ≥ 1`) and `γ k > 0`,
`orthArrayCov a γ` globally minimizes $\sum_{k \in \mathcal{K}} \frac{1}{\gamma_k
\mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_k}$ over feasible transmit covariances
with `0 < quadForm Γ (a k)`. -/
theorem orthArrayCov_isMinOn {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : IsTransmitCov Γ)
    (hpos : ∀ k, 0 < quadForm Γ (a k)) :
    (∑ k : Fin M, 1 / (γ k * quadForm (orthArrayCov a γ) (a k))) ≤
      ∑ k : Fin M, 1 / (γ k * quadForm Γ (a k)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have htr_le : hermTrace Γ ≤ 1 := ((isTransmitCov_iff _).mp hΓ).2
  rw [orthArrayCov_invSum_eq ha hγ, div_le_iff₀ hMpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun k ↦ 1 / Real.sqrt (γ k * quadForm Γ (a k))) (fun k ↦ Real.sqrt (quadForm Γ (a k)))
  have hprod : (∑ k : Fin M, (1 / Real.sqrt (γ k * quadForm Γ (a k))) *
      Real.sqrt (quadForm Γ (a k))) = orthArrayNorm γ := by
    rw [orthArrayNorm_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.sqrt_mul (hγ k).le]
    have hsq_pos : 0 < Real.sqrt (quadForm Γ (a k)) := Real.sqrt_pos.mpr (hpos k)
    field_simp [hsq_pos.ne']
  have hsq1 : (∑ k : Fin M, (1 / Real.sqrt (γ k * quadForm Γ (a k))) ^ 2) =
      ∑ k : Fin M, 1 / (γ k * quadForm Γ (a k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [one_div, inv_pow, Real.sq_sqrt (mul_pos (hγ k) (hpos k)).le, one_div]
  have hsq2 : (∑ k : Fin M, (Real.sqrt (quadForm Γ (a k))) ^ 2) = (M : ℝ) * hermTrace Γ := by
    rw [← sum_quadForm_of_isOrthArrayFamily ha Γ]
    exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hpos k).le
  rw [hprod, hsq1, hsq2] at hcs
  have hsum_nonneg : 0 ≤ ∑ k : Fin M, 1 / (γ k * quadForm Γ (a k)) :=
    Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr (mul_pos (hγ k) (hpos k)).le
  calc orthArrayNorm γ ^ 2
      ≤ (∑ k : Fin M, 1 / (γ k * quadForm Γ (a k))) * ((M : ℝ) * hermTrace Γ) := hcs
    _ ≤ (∑ k : Fin M, 1 / (γ k * quadForm Γ (a k))) * ((M : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr_le hMpos.le) hsum_nonneg
    _ = (∑ k : Fin M, 1 / (γ k * quadForm Γ (a k))) * M := by ring

/-- **Unconditional Outage Rate Optimality for Orthogonal Array Beamforming**:
For any feasible transmit covariance `Γ` (`IsTransmitCov Γ`, without an a priori positivity
assumption on `quadForm Γ (a k)`), if `1 - ε ≤ ∏ k, statPhaseOneProb ξ₀ (γ k) (quadForm Γ (a k)) r`
at `r > 0`, then `r ≤ smamOutageRate ξ₀ ε γ (fun k ↦ quadForm (orthArrayCov a γ) (a k))`. -/
theorem orthArrayCov_maximizes_smamOutageRate {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) {ξ₀ ε r : ℝ} (hξ : 0 < ξ₀)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hr : 0 < r)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : IsTransmitCov Γ)
    (hout : 1 - ε ≤ ∏ k : Fin M, statPhaseOneProb ξ₀ (γ k) (quadForm Γ (a k)) r) :
    r ≤ smamOutageRate ξ₀ ε γ (fun k ↦ quadForm (orthArrayCov a γ) (a k)) := by
  have hpos : ∀ k : Fin M, 0 < quadForm Γ (a k) := by
    by_contra! hk
    obtain ⟨k₀, hk₀⟩ := hk
    have hsn : ξ₀ * γ k₀ * quadForm Γ (a k₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hξ (hγ k₀)).le hk₀
    have hp0 : statPhaseOneProb ξ₀ (γ k₀) (quadForm Γ (a k₀)) r = 0 := by
      rw [statPhaseOneProb_def, ite_eq_right (not_le.mpr hr), ite_eq_left hsn]
    have hprod0 := Finset.prod_eq_zero
      (f := fun k ↦ statPhaseOneProb ξ₀ (γ k) (quadForm Γ (a k)) r) (Finset.mem_univ k₀) hp0
    linarith
  have hr_le : r ≤ smamOutageRate ξ₀ ε γ (fun k ↦ quadForm Γ (a k)) :=
    (prod_statPhaseOneProb_ge_iff (NeZero.pos M) hξ hε0 hε1 hr hγ hpos).mp hout
  have hmin := orthArrayCov_isMinOn ha hγ hΓ hpos
  let S_opt : ℝ := ∑ k : Fin M, 1 / (γ k * quadForm (orthArrayCov a γ) (a k))
  let S_Γ : ℝ := ∑ k : Fin M, 1 / (γ k * quadForm Γ (a k))
  have hS_opt_pos : 0 < S_opt := by
    dsimp [S_opt]; rw [orthArrayCov_invSum_eq ha hγ]
    exact div_pos (sq_pos_of_pos (orthArrayNorm_pos hγ)) (Nat.cast_pos.mpr (NeZero.pos M))
  have hS_Γ_pos : 0 < S_Γ := lt_of_lt_of_le hS_opt_pos hmin
  have hinv_le : S_Γ⁻¹ ≤ S_opt⁻¹ := inv_anti₀ hS_opt_pos hmin
  have hcoeff_nonneg : 0 ≤ ξ₀ * Real.log (1 / (1 - ε)) :=
    mul_nonneg hξ.le (Real.log_nonneg ((one_le_div (sub_pos.mpr hε1)).mpr (by linarith)))
  have harg1_pos : 0 < 1 + ξ₀ * Real.log (1 / (1 - ε)) * S_Γ⁻¹ :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (mul_nonneg hcoeff_nonneg (inv_nonneg.mpr hS_Γ_pos.le)))
  have hstep : 1 + ξ₀ * Real.log (1 / (1 - ε)) * S_Γ⁻¹ ≤
      1 + ξ₀ * Real.log (1 / (1 - ε)) * S_opt⁻¹ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hinv_le hcoeff_nonneg) 1
  have hrate_le :
      smamOutageRate ξ₀ ε γ (fun k ↦ quadForm Γ (a k)) ≤
        smamOutageRate ξ₀ ε γ (fun k ↦ quadForm (orthArrayCov a γ) (a k)) := by
    rw [smamOutageRate_def, smamOutageRate_def]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      harg1_pos (lt_of_lt_of_le harg1_pos hstep)).mpr hstep
  exact hr_le.trans hrate_le

/-- Array response Gram matrix $\mathbf{\Phi}_{kj} = |\mathbf{a}_k^{\mathrm{H}}
\mathbf{a}_j|^2$ for `a : Fin K → EuclideanSpace ℂ (Fin M)`. -/
noncomputable def arrayGramMatrix {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ ‖inner ℂ (a k) (a j)‖ ^ 2

/-- Definitional unfolding of `arrayGramMatrix`. -/
theorem arrayGramMatrix_def {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M)) :
    arrayGramMatrix a = Matrix.of fun k j ↦ ‖inner ℂ (a k) (a j)‖ ^ 2 := by rfl

/-- Entrywise evaluation of `arrayGramMatrix`. -/
@[simp, grind =] theorem arrayGramMatrix_apply {K M : ℕ}
    (a : Fin K → EuclideanSpace ℂ (Fin M)) (k j : Fin K) :
    arrayGramMatrix a k j = ‖inner ℂ (a k) (a j)‖ ^ 2 := by rfl

/-- Symmetry of `arrayGramMatrix a`. -/
theorem arrayGramMatrix_isSymm {K M : ℕ} (a : Fin K → EuclideanSpace ℂ (Fin M)) :
    (arrayGramMatrix a).IsSymm := by
  ext k j; simp only [Matrix.transpose_apply, arrayGramMatrix_apply]; rw [norm_inner_symm]

/-- Diagonal entries of `arrayGramMatrix a` equal `M ^ 2` when `‖a k‖ ^ 2 = M`. -/
theorem arrayGramMatrix_diag {K M : ℕ} {a : Fin K → EuclideanSpace ℂ (Fin M)} {k : Fin K}
    (hk : ‖a k‖ ^ 2 = M) : arrayGramMatrix a k k = (M : ℝ) ^ 2 := by
  rw [arrayGramMatrix_apply, inner_self_eq_norm_sq_to_K, norm_pow]; simp [hk]

/-- Under `IsOrthArrayFamily a` (`M ≥ 1`), `arrayGramMatrix a = (M : ℝ) ^ 2 • 1`. -/
theorem arrayGramMatrix_eq_of_isOrthArrayFamily {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a) :
    arrayGramMatrix a = ((M : ℝ) ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext k j
  rw [arrayGramMatrix_apply, inner_eq_of_isOrthArrayFamily ha k j, Matrix.smul_apply, smul_eq_mul]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Inverse of `arrayGramMatrix a` under `IsOrthArrayFamily a` (`M ≥ 1`). -/
theorem inv_arrayGramMatrix_eq_of_isOrthArrayFamily {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a) :
    (arrayGramMatrix a)⁻¹ = ((1 / (M : ℝ) ^ 2) : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [arrayGramMatrix_eq_of_isOrthArrayFamily ha]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    show (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) = 1 by field_simp [hM], one_smul]

/-- KKT weight-matrix verification identity for an orthogonal array family (`M ≥ 1`):
$\sum_{k \in \mathrm{Fin}\,M} \frac{1}{M^2} \mathbf{a}_k \mathbf{a}_k^{\mathrm{H}} =
\frac{1}{M} \mathbf{I}_M$. -/
theorem sum_inv_sq_smul_outerSelf_of_isOrthArrayFamily {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a) :
    (∑ k : Fin M, ((1 / (M : ℝ) ^ 2) : ℝ) • Matrix.HermFrobenius.outerSelf (a k)) =
      (1 / (M : ℝ) : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [← Finset.smul_sum, (isOrthArrayFamily_iff a).mp ha, smul_smul]; congr 1; field_simp [hM]

/-- **Matrix KKT System**:
At $\mathbf{\Gamma}_1 = \mathrm{orthArrayCov}\,a\,\gamma$ with dual multiplier
$\mu = \frac{\nu_{\mathcal{K}}^2}{M} \ge 0$ and $\mathbf{\Psi} = \mathbf{0}$, matrix KKT
stationarity, primal feasibility, dual nonnegativity, and complementary slackness all hold. -/
theorem orthArrayCov_matrixKKT {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) :
    let Γ₁ := orthArrayCov a γ
    let μ : ℝ := orthArrayNorm γ ^ 2 / M
    let Ψ : Matrix.HermFrobenius (Fin M) := 0
    (∑ k : Fin M, (1 / (γ k * quadForm Γ₁ (a k) ^ 2) : ℝ) •
        Matrix.HermFrobenius.outerSelf (a k)) =
      μ • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one - Ψ ∧
      IsTransmitCov Γ₁ ∧ (0 ≤ μ ∧ Ψ.toMatrix.PosSemidef) ∧
      (μ * (hermTrace Γ₁ - 1) = 0 ∧ Ψ.toMatrix * Γ₁.toMatrix = 0) := by
  extract_lets Γ₁ μ Ψ
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hν_pos : 0 < orthArrayNorm γ := orthArrayNorm_pos hγ
  refine ⟨?_, isTransmitCov_orthArrayCov ha hγ, ⟨by positivity, Matrix.PosSemidef.zero⟩,
    ⟨?_, by simp [Ψ]⟩⟩
  · have hcoeff (k : Fin M) :
        (1 / (γ k * quadForm Γ₁ (a k) ^ 2) : ℝ) = orthArrayNorm γ ^ 2 / (M : ℝ) ^ 2 := by
      dsimp [Γ₁]; rw [quadForm_orthArrayCov ha hγ k]
      have hs_pos : 0 < Real.sqrt (γ k) := Real.sqrt_pos.mpr (hγ k)
      field_simp [hMpos.ne', hν_pos.ne', (hγ k).ne', hs_pos.ne']
      rw [Real.sq_sqrt (hγ k).le]
    rw [isOrthArrayFamily_def] at ha; dsimp [Ψ, μ]
    simp_rw [hcoeff, ← Finset.smul_sum, ha, smul_smul, sub_zero]
    congr 1; field_simp [hMpos.ne']
  · dsimp [Γ₁]; rw [hermTrace_orthArrayCov ha hγ, sub_self, mul_zero]

/-- Smooth nonlinear program on `Matrix.HermFrobenius (Fin M)` minimizing
$\sum_{k \in \mathrm{Fin}\,M} (\gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{a}_k)^{-1}$ subject to $1 - \mathrm{tr}(\mathbf{\Gamma}) \ge 0$. -/
noncomputable def smamTraceProgram {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M))
    (γ : Fin M → ℝ) : NonlinearProgram (Matrix.HermFrobenius (Fin M)) Empty Unit where
  obj Γ := ∑ k : Fin M, (γ k * quadForm Γ (a k))⁻¹
  eqCon := Empty.elim
  ineqCon _ Γ := 1 - hermTrace Γ

/-- Definitional unfolding of `smamTraceProgram`. -/
theorem smamTraceProgram_def {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M)) (γ : Fin M → ℝ) :
    smamTraceProgram a γ = NonlinearProgram.mk
      (fun Γ ↦ ∑ k : Fin M, (γ k * quadForm Γ (a k))⁻¹)
      Empty.elim (fun _ Γ ↦ 1 - hermTrace Γ) := by rfl

/-- Objective evaluation of `smamTraceProgram`. -/
@[simp, grind =] theorem smamTraceProgram_obj {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M))
    (γ : Fin M → ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    (smamTraceProgram a γ).obj Γ = ∑ k : Fin M, (γ k * quadForm Γ (a k))⁻¹ := by rfl

/-- Equality constraint unfolding of `smamTraceProgram`. -/
theorem smamTraceProgram_eqCon {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M)) (γ : Fin M → ℝ) :
    (smamTraceProgram a γ).eqCon = Empty.elim := by rfl

/-- Inequality constraint evaluation of `smamTraceProgram`. -/
@[simp, grind =] theorem smamTraceProgram_ineqCon {M : ℕ} (a : Fin M → EuclideanSpace ℂ (Fin M))
    (γ : Fin M → ℝ) (j : Unit) (Γ : Matrix.HermFrobenius (Fin M)) :
    (smamTraceProgram a γ).ineqCon j Γ = 1 - hermTrace Γ := by rfl

/-- **KKT Point Theorem**:
`orthArrayCov a γ` is a KKT point (`Optimization.NonlinearProgram.IsKKTPoint`) of
`smamTraceProgram a γ` with trace multiplier `μ = orthArrayNorm γ ^ 2 / M`. -/
theorem orthArrayCov_isKKTPoint {M : ℕ} [NeZero M]
    {a : Fin M → EuclideanSpace ℂ (Fin M)} (ha : IsOrthArrayFamily a)
    {γ : Fin M → ℝ} (hγ : ∀ k, 0 < γ k) :
    (smamTraceProgram a γ).IsKKTPoint (orthArrayCov a γ) Empty.elim
      (fun _ ↦ orthArrayNorm γ ^ 2 / M) := by
  let Γ₁ := orthArrayCov a γ; let μ : ℝ := orthArrayNorm γ ^ 2 / M
  rw [NonlinearProgram.isKKTPoint_iff]
  refine ⟨⟨isEmptyElim, fun _ ↦ ?_⟩, fun _ ↦ by positivity, fun _ ↦ ?_, ?_⟩
  · change 0 ≤ 1 - hermTrace Γ₁; rw [hermTrace_orthArrayCov ha hγ, sub_self]
  · change μ * (1 - hermTrace Γ₁) = 0; rw [hermTrace_orthArrayCov ha hγ, sub_self, mul_zero]
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hq_pos (k : Fin M) : 0 < quadForm Γ₁ (a k) := by
      dsimp [Γ₁]; rw [quadForm_orthArrayCov ha hγ k]
      exact div_pos hMpos (mul_pos (orthArrayNorm_pos hγ) (Real.sqrt_pos.mpr (hγ k)))
    have hf_term (k : Fin M) :
        HasFDerivAt (fun Γ : Matrix.HermFrobenius (Fin M) ↦ (γ k * quadForm Γ (a k))⁻¹)
          (-(1 / (γ k * quadForm Γ₁ (a k) ^ 2)) •
            innerSL ℝ (Matrix.HermFrobenius.outerSelf (a k))) Γ₁ := by
      have hfun : (fun Γ : Matrix.HermFrobenius (Fin M) ↦ quadForm Γ (a k)) =
          innerSL ℝ (Matrix.HermFrobenius.outerSelf (a k)) := by
        ext Γ; change quadForm Γ (a k) = inner ℝ (Matrix.HermFrobenius.outerSelf (a k)) Γ
        rw [quadForm_def, real_inner_comm]
      have hlin := (by rw [hfun]; exact (innerSL ℝ _).hasFDerivAt :
        HasFDerivAt (fun Γ ↦ quadForm Γ (a k)) _ Γ₁).const_mul (γ k)
      have hcomp := (hasDerivAt_inv (mul_pos (hγ k) (hq_pos k)).ne').comp_hasFDerivAt Γ₁ hlin
      have hcoeff_eq : (-((γ k * quadForm Γ₁ (a k)) ^ 2)⁻¹) * γ k =
          -(1 / (γ k * quadForm Γ₁ (a k) ^ 2)) := by field_simp [(hγ k).ne', (hq_pos k).ne']
      rwa [smul_smul, hcoeff_eq] at hcomp
    have hf_obj : fderiv ℝ (smamTraceProgram a γ).obj Γ₁ =
        ∑ k : Fin M, -(1 / (γ k * quadForm Γ₁ (a k) ^ 2)) •
          innerSL ℝ (Matrix.HermFrobenius.outerSelf (a k)) := by
      convert (HasFDerivAt.fun_sum fun k _ ↦ hf_term k).fderiv; rfl
    let oneH : Matrix.HermFrobenius (Fin M) :=
      Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    have hf_ineq : fderiv ℝ ((smamTraceProgram a γ).ineqCon ()) Γ₁ = -(innerSL ℝ oneH) := by
      have hfun : (smamTraceProgram a γ).ineqCon () = fun Γ ↦ 1 - innerSL ℝ oneH Γ := by
        ext Γ; change 1 - hermTrace Γ = 1 - inner ℝ oneH Γ
        rw [hermTrace_def, real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul,
          Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one]
      rw [hfun]; simpa using ((hasFDerivAt_const 1 Γ₁).fun_sub (innerSL ℝ oneH).hasFDerivAt).fderiv
    have hkkt_mat := (orthArrayCov_matrixKKT ha hγ).1
    simp only [Fintype.sum_empty, Fintype.sum_unique, sub_zero]
    change fderiv ℝ (smamTraceProgram a γ).obj Γ₁ -
      μ • fderiv ℝ ((smamTraceProgram a γ).ineqCon ()) Γ₁ = 0
    rw [hf_obj, hf_ineq]; ext Γ
    have h_inner (x : Matrix.HermFrobenius (Fin M)) : (innerSL ℝ x) Γ = inner ℝ x Γ := by rfl
    simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_neg, FunLike.coe_smul, zero_apply,
      Pi.sub_apply, Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h_inner]
    have hlin_comb : (∑ k : Fin M, -(1 / (γ k * quadForm Γ₁ (a k) ^ 2)) *
        inner ℝ (Matrix.HermFrobenius.outerSelf (a k)) Γ) - μ * -inner ℝ oneH Γ =
        inner ℝ (μ • oneH - ∑ k : Fin M, (1 / (γ k * quadForm Γ₁ (a k) ^ 2) : ℝ) •
          Matrix.HermFrobenius.outerSelf (a k)) Γ := by
      rw [inner_sub_left, inner_smul_left, sum_inner]
      simp only [inner_smul_left, conj_trivial, neg_mul, Finset.sum_neg_distrib]; ring
    rw [hlin_comb, hkkt_mat]; simp [μ, oneH]

end SMAMAndProposition2

end Papers.arxiv_2102_01624
