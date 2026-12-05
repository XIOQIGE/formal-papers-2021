module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Gujrati, "A Novel Trick to Overcome
   the Phase Space Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the
   Free Expansion", arXiv:2102.06122 (v1), https://arxiv.org/abs/2102.06122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06122.BasicConcepts
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Microstate Non-Equilibrium Thermodynamics: Ensembles, Microworks, and Trajectories

This module formalizes Section IV of P. D. Gujrati, *A Novel Trick to Overcome the Phase Space
Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the Free Expansion*
(`arXiv:2102.06122v1`).

## Main declarations

- `Papers.arxiv_2102_06122.gibbsEntropy`, `Papers.arxiv_2102_06122.tsumGibbsEntropy`,
  `Papers.arxiv_2102_06122.gibbsEntropy_pmf_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2102_06122.ensembleAvg`, `Papers.arxiv_2102_06122.tsumEnsembleAvg`,
  `Papers.arxiv_2102_06122.microEntropy`, `Papers.arxiv_2102_06122.microPressure`: Gibbs
  statistical entropy bridged to `InformationTheory.pmfShannonEntropyReal`, ensemble averages,
  and microstate entropy and pressure.
- `Papers.arxiv_2102_06122.macroHeatRateFromEnsemble`,
  `Papers.arxiv_2102_06122.macroWorkRateFromEnsemble`,
  `Papers.arxiv_2102_06122.hasDerivAt_ensembleAvg_firstLaw`,
  `Papers.arxiv_2102_06122.macroHeatRateFromEnsemble_add_const`,
  `Papers.arxiv_2102_06122.microHeatRate`, `Papers.arxiv_2102_06122.hasDerivAt_gibbsEntropy`,
  `Papers.arxiv_2102_06122.temp_mul_deriv_gibbsEntropy_eq_ensembleAvg_microHeatRate`: first-law
  product-rule decomposition, uniform shift invariance, and unambiguous microheat.
- `Papers.arxiv_2102_06122.genMicroWorkRate_eq_neg_deriv`,
  `Papers.arxiv_2102_06122.ensembleAvg_genMicroWorkRate`,
  `Papers.arxiv_2102_06122.exchMicroEnergyRate`, `Papers.arxiv_2102_06122.irrevMicroEnergyRate`,
  `Papers.arxiv_2102_06122.genMicroWorkRate_volInternal`,
  `Papers.arxiv_2102_06122.irrevMicroWorkRateVolInternal`,
  `Papers.arxiv_2102_06122.exchMicroWorkRate_ne_neg_microEnergyRate`: microstate work-energy
  identity, $(V, \xi)$ microwork decomposition, and exchange versus microenergy distinction.
- `Papers.arxiv_2102_06122.netMicroWork`, `Papers.arxiv_2102_06122.netMicroWork_eq_sub`,
  `Papers.arxiv_2102_06122.netMicroWork_path_independent`,
  `Papers.arxiv_2102_06122.exists_processes_same_endpoints_ne_macroWork`: path independence of
  cumulative microwork and process dependence of cumulative macrowork.
- `Papers.arxiv_2102_06122.errata_corollary2_microWork_neg_counterexample`,
  `Papers.arxiv_2102_06122.spontaneous_isolated_macroWork_nonneg`,
  `Papers.arxiv_2102_06122.exists_microWork_nonneg_of_weighted_nonneg`,
  `Papers.arxiv_2102_06122.netMicroWork_nonneg_of_energy_le`: spontaneous isolated dissipated
  work counterexample and repaired macroscopic, witness, and pointwise results.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- `\label{StatisticalEntropy}`, `\label{Average-O}`–`\label{microheat}` (lines 274–281,
  1345–1543): `gibbsEntropy`, `tsumGibbsEntropy`, `gibbsEntropy_pmf_eq_pmfShannonEntropyReal`,
  `ensembleAvg`, `tsumEnsembleAvg`, `microEntropy`, `microPressure`, `macroHeatRateFromEnsemble`,
  `macroWorkRateFromEnsemble`, `hasDerivAt_ensembleAvg_firstLaw`,
  `macroHeatRateFromEnsemble_add_const`, `naiveMicroHeatRate`, `microHeatRate`,
  `hasDerivAt_gibbsEntropy`, `temp_mul_deriv_gibbsEntropy_eq_ensembleAvg_microHeatRate`,
  `genMicroWorkRate_eq_neg_deriv`, `ensembleAvg_genMicroWorkRate`, `exchMicroEnergyRate`,
  `irrevMicroEnergyRate`.
- `\label{GeneralizedWork-Reduced}`,
  `\label{FreeExpansion-Macrowork}` (lines 1544–1567): `microPressureVolInternal`,
  `microAffinityVolInternal`, `genMicroWorkRate_volInternal`, `exchMicroWorkRateVolInternal`,
  `irrevMicroWorkRateVolInternal`, `genMicroWorkRate_volInternal_sub_exch`,
  `irrevMicroWorkRateVolInternal_isolated`, `irrevMicroWorkRateVolInternal_freeExpansion`.
- `\label{micro-works}`–`\label{Remark-IncorrectIdentification-Energy}` (lines 1569–1716):
  `netMicroWork`, `netMicroWork_eq_sub`, `netMicroWork_eq_sub_add`,
  `netMicroWork_path_independent`, `exists_processes_same_endpoints_ne_macroWork`,
  `errata_corollary2_microWork_neg_counterexample`, `spontaneous_isolated_macroWork_nonneg`,
  `exists_microWork_nonneg_of_weighted_nonneg`, `netMicroWork_nonneg_of_energy_le`,
  `exchMicroWorkRate_ne_neg_microEnergyRate`.

## Formalization Notes

In `arXiv:2102.06122v1` (`\label{Corollary-SpontaneousEnergyDecrease}`, lines 1679–1699), the
statement asserts that for every spontaneous process in an isolated system, every individual
microstate satisfies $\Delta_{\mathrm{i}} W_k \ge 0$ in addition to $\Delta_{\mathrm{i}} W \ge 0$.
In a spontaneous isolated partition relaxation of a two-chamber box, the macroscopic entropy
strictly increases ($\Delta_{\mathrm{i}} W > 0$) while microstates excited in the shrinking
chamber gain energy ($\Delta_{\mathrm{i}} W_k < 0$); see
`errata_corollary2_microWork_neg_counterexample` and the repaired results
`spontaneous_isolated_macroWork_nonneg`, `exists_microWork_nonneg_of_weighted_nonneg`, and
`netMicroWork_nonneg_of_energy_le`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06122

noncomputable section

open scoped BigOperators
open MeasureTheory Set

/-! ### 1. Gibbs statistical entropy and ensemble averages -/

section GibbsAndAverages

/-- Finite Gibbs statistical entropy $S = -\sum_k p_k \ln p_k$. -/
def gibbsEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ := ∑ k : ι, Real.negMulLog (p k)

lemma gibbsEntropy_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    gibbsEntropy p = ∑ k : ι, Real.negMulLog (p k) := rfl

/-- Countable Gibbs statistical entropy $S = -\sum'_k p_k \ln p_k$. -/
def tsumGibbsEntropy {ι : Type*} (p : ι → ℝ) : ℝ := ∑' k : ι, Real.negMulLog (p k)

lemma tsumGibbsEntropy_def {ι : Type*} (p : ι → ℝ) :
    tsumGibbsEntropy p = ∑' k : ι, Real.negMulLog (p k) := rfl

/-- On a finite microstate space, `tsumGibbsEntropy` coincides with `gibbsEntropy`. -/
@[simp, grind =]
theorem tsumGibbsEntropy_eq_gibbsEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    tsumGibbsEntropy p = gibbsEntropy p := by
  rw [tsumGibbsEntropy_def, gibbsEntropy_def, tsum_fintype]

/-- For any `PMF` on a finite type, `gibbsEntropy` equals
`InformationTheory.pmfShannonEntropyReal`. -/
@[simp]
theorem gibbsEntropy_pmf_eq_pmfShannonEntropyReal {ι : Type*} [Fintype ι] (P : PMF ι) :
    gibbsEntropy (fun k ↦ (P k).toReal) = InformationTheory.pmfShannonEntropyReal P := by
  rw [gibbsEntropy_def, InformationTheory.pmfShannonEntropyReal_def]

/-- Thermodynamic ensemble average $\langle O \rangle = \sum_k p_k O_k$ on a finite type. -/
def ensembleAvg {ι : Type*} [Fintype ι] (p O : ι → ℝ) : ℝ := ∑ k : ι, p k * O k

lemma ensembleAvg_def {ι : Type*} [Fintype ι] (p O : ι → ℝ) :
    ensembleAvg p O = ∑ k : ι, p k * O k := rfl

/-- Countable thermodynamic ensemble average $\langle O \rangle = \sum'_k p_k O_k$. -/
def tsumEnsembleAvg {ι : Type*} (p O : ι → ℝ) : ℝ := ∑' k : ι, p k * O k

lemma tsumEnsembleAvg_def {ι : Type*} (p O : ι → ℝ) :
    tsumEnsembleAvg p O = ∑' k : ι, p k * O k := rfl

/-- On a finite microstate space, `tsumEnsembleAvg` coincides with `ensembleAvg`. -/
@[simp, grind =]
theorem tsumEnsembleAvg_eq_ensembleAvg {ι : Type*} [Fintype ι] (p O : ι → ℝ) :
    tsumEnsembleAvg p O = ensembleAvg p O := by
  rw [tsumEnsembleAvg_def, ensembleAvg_def, tsum_fintype]

/-- Microstate entropy $S_k = -\ln p_k$ associated with microstate probability $p_k$. -/
def microEntropy (pk : ℝ) : ℝ := -Real.log pk

lemma microEntropy_def (pk : ℝ) : microEntropy pk = -Real.log pk := rfl

/-- Microstate pressure $P_k = -\partial E_k / \partial V$ of a volume-dependent microenergy. -/
def microPressure (Ek : ℝ → ℝ) (V : ℝ) : ℝ := -deriv Ek V

lemma microPressure_def (Ek : ℝ → ℝ) (V : ℝ) : microPressure Ek V = -deriv Ek V := rfl

/-- The ensemble average of `microEntropy (p k)` equals `gibbsEntropy p`. -/
@[simp, grind =]
theorem ensembleAvg_microEntropy_eq_gibbsEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    ensembleAvg p (fun k ↦ microEntropy (p k)) = gibbsEntropy p := by
  rw [ensembleAvg_def, gibbsEntropy_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [microEntropy_def, Real.negMulLog]; ring

end GibbsAndAverages

/-! ### 2. First-law decomposition, shift invariance, and unambiguous microheat -/

section EnsembleFirstLaw

/-- Generalized macroheat rate $dQ/dt = \sum_k p_k' E_k$ from probability variation at fixed
microenergies. -/
def macroHeatRateFromEnsemble {ι : Type*} [Fintype ι] (p' Ek : ι → ℝ) : ℝ := ∑ k : ι, p' k * Ek k

lemma macroHeatRateFromEnsemble_def {ι : Type*} [Fintype ι] (p' Ek : ι → ℝ) :
    macroHeatRateFromEnsemble p' Ek = ∑ k : ι, p' k * Ek k := rfl

/-- Generalized macrowork rate $dW/dt = -\sum_k p_k E_k'$ from microenergy variation at fixed
probabilities. -/
def macroWorkRateFromEnsemble {ι : Type*} [Fintype ι] (p Ek' : ι → ℝ) : ℝ := -∑ k : ι, p k * Ek' k

lemma macroWorkRateFromEnsemble_def {ι : Type*} [Fintype ι] (p Ek' : ι → ℝ) :
    macroWorkRateFromEnsemble p Ek' = -∑ k : ι, p k * Ek' k := rfl

/-- For nonzero probabilities, `macroHeatRateFromEnsemble` equals the ensemble average
$\langle E \, d\eta / dt \rangle$ where $d\eta_k / dt = p_k' / p_k$. -/
theorem macroHeatRateFromEnsemble_eq_ensembleAvg_logDeriv {ι : Type*} [Fintype ι]
    {p p' Ek : ι → ℝ} (hp : ∀ k, p k ≠ 0) :
    macroHeatRateFromEnsemble p' Ek = ensembleAvg p (fun k ↦ Ek k * (p' k / p k)) := by
  rw [macroHeatRateFromEnsemble_def, ensembleAvg_def]
  exact Finset.sum_congr rfl fun k _ ↦ by have := hp k; field_simp

/-- Product-rule first-law decomposition $dE/dt = dQ/dt - dW/dt$ for the ensemble average energy
$E(t) = \sum_k p_k(t) E_k(t)$. -/
theorem hasDerivAt_ensembleAvg_firstLaw {ι : Type*} [Fintype ι]
    {p Ek : ι → ℝ → ℝ} {p' Ek' : ι → ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivAt (p k) (p' k) t) (hE : ∀ k, HasDerivAt (Ek k) (Ek' k) t) :
    HasDerivAt (fun s ↦ ensembleAvg (fun k ↦ p k s) (fun k ↦ Ek k s))
      (macroHeatRateFromEnsemble p' (fun k ↦ Ek k t) -
        macroWorkRateFromEnsemble (fun k ↦ p k t) Ek') t := by
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hp k).fun_mul (hE k)
  change HasDerivAt (fun s ↦ ∑ k : ι, p k s * Ek k s) _ t
  convert hsum using 1
  rw [Finset.sum_add_distrib, macroHeatRateFromEnsemble_def, macroWorkRateFromEnsemble_def]; ring

/-- Differentiating probability normalization $\sum_k p_k(s) = 1$ yields $\sum_k p_k' = 0$. -/
private lemma sum_deriv_eq_zero_of_sum_eq_one {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {p' : ι → ℝ} {t : ℝ}
    (hnorm : ∀ s, ∑ k : ι, p k s = 1) (hp : ∀ k, HasDerivAt (p k) (p' k) t) :
    ∑ k : ι, p' k = 0 :=
  (HasDerivAt.fun_sum fun k _ ↦ hp k).unique <| by
    simpa only [hnorm] using hasDerivAt_const t (1 : ℝ)

/-- Shifting every microenergy $E_k \mapsto E_k + c$ leaves `macroWorkRateFromEnsemble`
invariant unconditionally. -/
theorem macroWorkRateFromEnsemble_shift_invariant {ι : Type*} [Fintype ι]
    {Ek : ι → ℝ → ℝ} {Ek' : ι → ℝ} {t c : ℝ}
    (hE : ∀ k, HasDerivAt (Ek k) (Ek' k) t) (p : ι → ℝ) :
    macroWorkRateFromEnsemble p (fun k ↦ deriv (fun s ↦ Ek k s + c) t) =
      macroWorkRateFromEnsemble p Ek' := by
  rw [macroWorkRateFromEnsemble_def, macroWorkRateFromEnsemble_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [((hE k).add_const c).deriv]

/-- Shifting every microenergy $E_k \mapsto E_k + c$ leaves `macroHeatRateFromEnsemble` invariant
whenever probability conservation holds ($\sum_k p_k' = 0$). -/
theorem macroHeatRateFromEnsemble_add_const {ι : Type*} [Fintype ι]
    {p' Ek : ι → ℝ} (c : ℝ) (hsum : ∑ k : ι, p' k = 0) :
    macroHeatRateFromEnsemble p' (fun k ↦ Ek k + c) = macroHeatRateFromEnsemble p' Ek := by
  rw [macroHeatRateFromEnsemble_def, macroHeatRateFromEnsemble_def]
  have hsplit : ∑ k : ι, p' k * (Ek k + c) = (∑ k : ι, p' k * Ek k) + (∑ k : ι, p' k) * c := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hsum, zero_mul, add_zero]

/-- Naive microheat rate $dQ_k'/dt = E_k \dot{\eta}_k$ from $dQ = \langle E \, d\eta \rangle$. -/
def naiveMicroHeatRate (Ek η' : ℝ) : ℝ := Ek * η'

lemma naiveMicroHeatRate_def (Ek η' : ℝ) : naiveMicroHeatRate Ek η' = Ek * η' := rfl

/-- Under a uniform shift $E_k \mapsto E_k + c$, `naiveMicroHeatRate` shifts by $c \dot{\eta}_k$. -/
theorem naiveMicroHeatRate_add_const (Ek c η' : ℝ) :
    naiveMicroHeatRate (Ek + c) η' = naiveMicroHeatRate Ek η' + c * η' := by
  rw [naiveMicroHeatRate_def, naiveMicroHeatRate_def]; ring

/-- Unambiguous microheat rate $dQ_k/dt = -T (\ln p_k + 1) (p_k' / p_k)$ from $dQ = T \, dS$. -/
def microHeatRate (T pk pk' : ℝ) : ℝ := -T * (Real.log pk + 1) * (pk' / pk)

lemma microHeatRate_def (T pk pk' : ℝ) :
    microHeatRate T pk pk' = -T * (Real.log pk + 1) * (pk' / pk) := rfl

/-- Derivative of the finite Gibbs statistical entropy $S(t) = -\sum_k p_k(t) \ln p_k(t)$ at
strictly positive probabilities. -/
theorem hasDerivAt_gibbsEntropy {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {p' : ι → ℝ} {t : ℝ}
    (hp_pos : ∀ k, 0 < p k t) (hp : ∀ k, HasDerivAt (p k) (p' k) t) :
    HasDerivAt (fun s ↦ gibbsEntropy (fun k ↦ p k s))
      (-∑ k : ι, (Real.log (p k t) + 1) * p' k) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ k : ι, Real.negMulLog (p k s))
      (∑ k : ι, (-Real.log (p k t) - 1) * p' k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_negMulLog (hp_pos k).ne').comp t (hp k)
  change HasDerivAt (fun s ↦ ∑ k : ι, Real.negMulLog (p k s)) _ t
  convert hsum using 1
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Under probability conservation ($\sum_k p_k' = 0$), the Gibbs entropy derivative simplifies to
$-\sum_k (\ln p_k) p_k'$. -/
theorem hasDerivAt_gibbsEntropy_of_sum_deriv_zero {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {p' : ι → ℝ} {t : ℝ}
    (hp_pos : ∀ k, 0 < p k t) (hp : ∀ k, HasDerivAt (p k) (p' k) t)
    (hsum : ∑ k : ι, p' k = 0) :
    HasDerivAt (fun s ↦ gibbsEntropy (fun k ↦ p k s))
      (-∑ k : ι, Real.log (p k t) * p' k) t := by
  convert hasDerivAt_gibbsEntropy hp_pos hp using 1
  have hsplit : ∑ k : ι, (Real.log (p k t) + 1) * p' k =
      (∑ k : ι, Real.log (p k t) * p' k) + ∑ k : ι, p' k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hsum, add_zero]

/-- Clausius ensemble-average identity $T \, dS/dt = \langle dQ_k / dt \rangle$ connecting the
Gibbs entropy derivative to `microHeatRate`. -/
theorem temp_mul_deriv_gibbsEntropy_eq_ensembleAvg_microHeatRate {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {p' : ι → ℝ} {t : ℝ} (T : ℝ)
    (hp_pos : ∀ k, 0 < p k t) (hp : ∀ k, HasDerivAt (p k) (p' k) t) :
    T * deriv (fun s ↦ gibbsEntropy (fun k ↦ p k s)) t =
      ensembleAvg (fun k ↦ p k t) (fun k ↦ microHeatRate T (p k t) (p' k)) := by
  rw [(hasDerivAt_gibbsEntropy hp_pos hp).deriv, ensembleAvg_def, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hne : p k t ≠ 0 := (hp_pos k).ne'; rw [microHeatRate_def]; field_simp

end EnsembleFirstLaw

/-! ### 3. Microstate work-energy identity and exchange/irreversible splits -/

section MicroWorkIdentity

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Along a differentiable work-parameter path $z(t)$, the derivative of $-E_k(z(s))$ equals
`genMicroWorkRate Ek (zParam t) zParam'`. -/
theorem hasDerivAt_neg_microEnergy_eq_genMicroWorkRate {Ek : Z → ℝ} {zParam : ℝ → Z}
    {zParam' : Z} {t : ℝ}
    (hE : DifferentiableAt ℝ Ek (zParam t)) (hz : HasDerivAt zParam zParam' t) :
    HasDerivAt (fun s ↦ -Ek (zParam s)) (genMicroWorkRate Ek (zParam t) zParam') t := by
  simpa only [neg_neg] using (hasDerivAt_microEnergy_neg_genMicroWorkRate hE hz).fun_neg

/-- Microstate work-energy identity $dW_k / dt = -dE_k / dt$ along any differentiable path. -/
theorem genMicroWorkRate_eq_neg_deriv {Ek : Z → ℝ} {zParam : ℝ → Z} {zParam' : Z} {t : ℝ}
    (hE : DifferentiableAt ℝ Ek (zParam t)) (hz : HasDerivAt zParam zParam' t) :
    genMicroWorkRate Ek (zParam t) zParam' = -deriv (fun s ↦ Ek (zParam s)) t := by
  rw [(hasDerivAt_microEnergy_neg_genMicroWorkRate hE hz).deriv, neg_neg]

/-- Ensemble average of generalized microwork rates equals `macroWorkRateFromEnsemble`. -/
theorem ensembleAvg_genMicroWorkRate {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (Ek : ι → Z → ℝ) (z z' : Z) :
    ensembleAvg p (fun k ↦ genMicroWorkRate (Ek k) z z') =
      macroWorkRateFromEnsemble p (fun k ↦ fderiv ℝ (Ek k) z z') := by
  rw [ensembleAvg_def, macroWorkRateFromEnsemble_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [genMicroWorkRate_def, genMicroForce_def, neg_apply, mul_neg]

end MicroWorkIdentity

section MicroEnergySplit

/-- Exchange microenergy rate $d_{\mathrm{e}} E_k / dt = -d_{\mathrm{e}} W_k / dt$. -/
def exchMicroEnergyRate (deWk : ℝ) : ℝ := -deWk

lemma exchMicroEnergyRate_def (deWk : ℝ) : exchMicroEnergyRate deWk = -deWk := rfl

/-- Irreversible microenergy rate $d_{\mathrm{i}} E_k / dt = -d_{\mathrm{i}} W_k / dt$. -/
def irrevMicroEnergyRate (diWk : ℝ) : ℝ := -diWk

lemma irrevMicroEnergyRate_def (diWk : ℝ) : irrevMicroEnergyRate diWk = -diWk := rfl

/-- Additive decomposition of total microenergy rate into exchange and irreversible parts. -/
@[simp, grind =]
theorem exchMicroEnergyRate_add_irrevMicroEnergyRate (deWk diWk : ℝ) :
    exchMicroEnergyRate deWk + irrevMicroEnergyRate diWk = -(deWk + diWk) := by
  rw [exchMicroEnergyRate_def, irrevMicroEnergyRate_def]; ring

end MicroEnergySplit

/-! ### 4. Volume and single internal variable specialization -/

section VolInternalCase

/-- Partial micropressure $P_k = -\partial E_k / \partial V$ on $\mathbb{R} \times \mathbb{R}$. -/
def microPressureVolInternal (Ek : ℝ × ℝ → ℝ) (V ξ : ℝ) : ℝ := -deriv (fun v ↦ Ek (v, ξ)) V

lemma microPressureVolInternal_def (Ek : ℝ × ℝ → ℝ) (V ξ : ℝ) :
    microPressureVolInternal Ek V ξ = -deriv (fun v ↦ Ek (v, ξ)) V := rfl

/-- Partial microaffinity $A_k = -\partial E_k / \partial \xi$ on $\mathbb{R} \times \mathbb{R}$. -/
def microAffinityVolInternal (Ek : ℝ × ℝ → ℝ) (V ξ : ℝ) : ℝ := -deriv (fun u ↦ Ek (V, u)) ξ

lemma microAffinityVolInternal_def (Ek : ℝ × ℝ → ℝ) (V ξ : ℝ) :
    microAffinityVolInternal Ek V ξ = -deriv (fun u ↦ Ek (V, u)) ξ := rfl

/-- For differentiable $E_k(V, \xi)$ on $\mathbb{R} \times \mathbb{R}$,
$dW_k / dt = P_k V' + A_k \xi'$. -/
theorem genMicroWorkRate_volInternal {Ek : ℝ × ℝ → ℝ} {V ξ V' ξ' : ℝ}
    (hE : DifferentiableAt ℝ Ek (V, ξ)) :
    genMicroWorkRate Ek (V, ξ) (V', ξ') =
      microPressureVolInternal Ek V ξ * V' + microAffinityVolInternal Ek V ξ * ξ' := by
  have h1 : HasDerivAt (fun v ↦ Ek (v, ξ)) (fderiv ℝ Ek (V, ξ) (1, 0)) V :=
    hE.hasFDerivAt.comp_hasDerivAt V ((hasDerivAt_id V).prodMk (hasDerivAt_const V ξ))
  have h2 : HasDerivAt (fun u ↦ Ek (V, u)) (fderiv ℝ Ek (V, ξ) (0, 1)) ξ :=
    hE.hasFDerivAt.comp_hasDerivAt ξ ((hasDerivAt_const ξ V).prodMk (hasDerivAt_id ξ))
  have hdecomp : (V', ξ') = V' • ((1 : ℝ), (0 : ℝ)) + ξ' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [genMicroWorkRate_def, genMicroForce_def, neg_apply, hdecomp, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, microPressureVolInternal_def, microAffinityVolInternal_def,
    h1.deriv, h2.deriv]
  ring

/-- Exchange microwork rate $d_{\mathrm{e}} W_k / dt = P_0 V'$ against medium pressure $P_0$. -/
def exchMicroWorkRateVolInternal (P₀ V' : ℝ) : ℝ := P₀ * V'

lemma exchMicroWorkRateVolInternal_def (P₀ V' : ℝ) :
    exchMicroWorkRateVolInternal P₀ V' = P₀ * V' := rfl

/-- Irreversible microwork rate $d_{\mathrm{i}} W_k / dt = (P_k - P_0) V' + A_k \xi'$. -/
def irrevMicroWorkRateVolInternal (Pk P₀ V' Ak ξ' : ℝ) : ℝ := (Pk - P₀) * V' + Ak * ξ'

lemma irrevMicroWorkRateVolInternal_def (Pk P₀ V' Ak ξ' : ℝ) :
    irrevMicroWorkRateVolInternal Pk P₀ V' Ak ξ' = (Pk - P₀) * V' + Ak * ξ' := rfl

/-- Subtracting exchange microwork from `genMicroWorkRate` on $\mathbb{R} \times \mathbb{R}$
yields `irrevMicroWorkRateVolInternal`. -/
theorem genMicroWorkRate_volInternal_sub_exch {Ek : ℝ × ℝ → ℝ} {V ξ V' ξ' P₀ : ℝ}
    (hE : DifferentiableAt ℝ Ek (V, ξ)) :
    genMicroWorkRate Ek (V, ξ) (V', ξ') - exchMicroWorkRateVolInternal P₀ V' =
      irrevMicroWorkRateVolInternal
        (microPressureVolInternal Ek V ξ) P₀ V' (microAffinityVolInternal Ek V ξ) ξ' := by
  rw [genMicroWorkRate_volInternal hE, exchMicroWorkRateVolInternal_def,
    irrevMicroWorkRateVolInternal_def]; ring

/-- Total microwork rate $P_k V' + A_k \xi'$ splits into exchange and irreversible parts. -/
@[simp, grind =]
theorem exch_add_irrevMicroWorkRateVolInternal (Pk P₀ V' Ak ξ' : ℝ) :
    exchMicroWorkRateVolInternal P₀ V' + irrevMicroWorkRateVolInternal Pk P₀ V' Ak ξ' =
      Pk * V' + Ak * ξ' := by
  rw [exchMicroWorkRateVolInternal_def, irrevMicroWorkRateVolInternal_def]; ring

/-- In an isolated system ($V' = 0$), `irrevMicroWorkRateVolInternal` reduces to $A_k \xi'$. -/
@[simp, grind =]
theorem irrevMicroWorkRateVolInternal_isolated (Pk P₀ Ak ξ' : ℝ) :
    irrevMicroWorkRateVolInternal Pk P₀ 0 Ak ξ' = Ak * ξ' := by
  rw [irrevMicroWorkRateVolInternal_def]; ring

/-- In free expansion ($P_0 = 0$), `irrevMicroWorkRateVolInternal` equals $P_k V' + A_k \xi'$. -/
@[simp, grind =]
theorem irrevMicroWorkRateVolInternal_freeExpansion (Pk V' Ak ξ' : ℝ) :
    irrevMicroWorkRateVolInternal Pk 0 V' Ak ξ' = Pk * V' + Ak * ξ' := by
  rw [irrevMicroWorkRateVolInternal_def]; ring

/-- Exchange microwork differs from $-dE_k / dt = P_k V' + A_k \xi'$ whenever the irreversible
microwork rate $(P_k - P_0) V' + A_k \xi'$ is nonzero. -/
theorem exchMicroWorkRate_ne_neg_microEnergyRate {Pk P₀ V' Ak ξ' : ℝ}
    (hIrrev : irrevMicroWorkRateVolInternal Pk P₀ V' Ak ξ' ≠ 0) :
    exchMicroWorkRateVolInternal P₀ V' ≠ Pk * V' + Ak * ξ' := by
  intro heq; apply hIrrev
  rw [irrevMicroWorkRateVolInternal_def]; rw [exchMicroWorkRateVolInternal_def] at heq; linarith

/-- In free expansion ($P_0 = 0$), exchange microwork vanishes and differs from
$-dE_k / dt = P_k V' + A_k \xi'$ whenever $P_k V' + A_k \xi' \neq 0$. -/
theorem exchMicroWorkRate_freeExpansion_ne_neg_microEnergyRate {Pk V' Ak ξ' : ℝ}
    (hWork : Pk * V' + Ak * ξ' ≠ 0) :
    exchMicroWorkRateVolInternal 0 V' ≠ Pk * V' + Ak * ξ' :=
  exchMicroWorkRate_ne_neg_microEnergyRate <| by rwa [irrevMicroWorkRateVolInternal_freeExpansion]

end VolInternalCase

/-! ### 5. Cumulative trajectory microwork and path independence -/

section TrajectoryMicroWork

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Cumulative microwork $\Delta W_k = \int_{t_0}^{t_1} dW_k$ along a protocol $z$. -/
def netMicroWork (Ek : Z → ℝ) (zParam : ℝ → Z) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, genMicroWorkRate Ek (zParam t) (deriv zParam t)

lemma netMicroWork_def (Ek : Z → ℝ) (zParam : ℝ → Z) (t₀ t₁ : ℝ) :
    netMicroWork Ek zParam t₀ t₁ =
      ∫ t in t₀..t₁, genMicroWorkRate Ek (zParam t) (deriv zParam t) := rfl

/-- Fundamental evaluation of cumulative microwork: $\Delta W_k = E_k(z(t_0)) - E_k(z(t_1))$. -/
theorem netMicroWork_eq_sub {Ek : Z → ℝ} {zParam : ℝ → Z} {t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ Ek (zParam t))
    (hz : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ zParam t)
    (hint : IntervalIntegrable
      (fun t ↦ genMicroWorkRate Ek (zParam t) (deriv zParam t)) volume t₀ t₁) :
    netMicroWork Ek zParam t₀ t₁ = Ek (zParam t₀) - Ek (zParam t₁) := by
  have hderiv : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt (fun s ↦ -Ek (zParam s)) (genMicroWorkRate Ek (zParam t) (deriv zParam t)) t :=
    fun t ht ↦ hasDerivAt_neg_microEnergy_eq_genMicroWorkRate (hE t ht) (hz t ht).hasDerivAt
  rw [netMicroWork_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Endpoint-displacement form $\Delta W_k = E_k(z_{\mathrm{in}}) - E_k(z_{\mathrm{in}} + \Delta z)$
for cumulative microwork. -/
theorem netMicroWork_eq_sub_add {Ek : Z → ℝ} {zParam : ℝ → Z} {zIn Δz : Z} {t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ Ek (zParam t))
    (hz : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ zParam t)
    (hint : IntervalIntegrable
      (fun t ↦ genMicroWorkRate Ek (zParam t) (deriv zParam t)) volume t₀ t₁)
    (h0 : zParam t₀ = zIn) (h1 : zParam t₁ = zIn + Δz) :
    netMicroWork Ek zParam t₀ t₁ = Ek zIn - Ek (zIn + Δz) := by
  rw [netMicroWork_eq_sub hE hz hint, h0, h1]

/-- Path independence of cumulative microwork: any two protocols with the same initial state
$z_{\mathrm{in}}$ and net displacement $\Delta z$ yield identical $\Delta W_k$. -/
theorem netMicroWork_path_independent {Ek : Z → ℝ} {z₁ z₂ : ℝ → Z} {zIn Δz : Z}
    {a₁ b₁ a₂ b₂ : ℝ}
    (hE₁ : ∀ t ∈ uIcc a₁ b₁, DifferentiableAt ℝ Ek (z₁ t))
    (hz₁ : ∀ t ∈ uIcc a₁ b₁, DifferentiableAt ℝ z₁ t)
    (hint₁ : IntervalIntegrable
      (fun t ↦ genMicroWorkRate Ek (z₁ t) (deriv z₁ t)) volume a₁ b₁)
    (hE₂ : ∀ t ∈ uIcc a₂ b₂, DifferentiableAt ℝ Ek (z₂ t))
    (hz₂ : ∀ t ∈ uIcc a₂ b₂, DifferentiableAt ℝ z₂ t)
    (hint₂ : IntervalIntegrable
      (fun t ↦ genMicroWorkRate Ek (z₂ t) (deriv z₂ t)) volume a₂ b₂)
    (h10 : z₁ a₁ = zIn) (h11 : z₁ b₁ = zIn + Δz)
    (h20 : z₂ a₂ = zIn) (h21 : z₂ b₂ = zIn + Δz) :
    netMicroWork Ek z₁ a₁ b₁ = netMicroWork Ek z₂ a₂ b₂ := by
  rw [netMicroWork_eq_sub_add hE₁ hz₁ hint₁ h10 h11, netMicroWork_eq_sub_add hE₂ hz₂ hint₂ h20 h21]

end TrajectoryMicroWork

section ProcessDependentMacroWork

private def twoStatePMF (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun k : Fin 2 ↦ ENNReal.ofReal (if k = 0 then q else 1 - q)) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one])

/-- Process dependence of cumulative macrowork despite path-independent microworks: on `Fin 2`
over $[0, 1]$, two distinct `PMF`-valued probability evolutions sharing the same microenergies
and parameter endpoints yield identical `netMicroWork` for every microstate yet strictly unequal
cumulative macroworks. -/
theorem exists_processes_same_endpoints_ne_macroWork :
    ∃ (Ek : Fin 2 → ℝ → ℝ) (z : ℝ → ℝ) (P₁ P₂ : ∀ t ∈ Icc (0 : ℝ) 1, PMF (Fin 2)),
      z 0 = 0 ∧ z 1 = 1 ∧
      (∀ k : Fin 2, netMicroWork (Ek k) z 0 1 = Ek k 0 - Ek k 1) ∧
      (∫ t in (0 : ℝ)..1,
        ensembleAvg (fun k ↦ if h : t ∈ Icc (0 : ℝ) 1 then (P₁ t h k).toReal else 0)
          (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t))) ≠
      (∫ t in (0 : ℝ)..1,
        ensembleAvg (fun k ↦ if h : t ∈ Icc (0 : ℝ) 1 then (P₂ t h k).toReal else 0)
          (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t))) := by
  let Ek : Fin 2 → ℝ → ℝ := fun k x ↦ -((k : ℕ) + 1 : ℝ) * x
  let z : ℝ → ℝ := id
  let P₁ : ∀ t ∈ Icc (0 : ℝ) 1, PMF (Fin 2) := fun t ht ↦
    twoStatePMF ((1 + t) / 3) (by linarith [ht.1]) (by linarith [ht.2])
  let P₂ : ∀ t ∈ Icc (0 : ℝ) 1, PMF (Fin 2) := fun t ht ↦
    twoStatePMF ((2 + t) / 4) (by linarith [ht.1]) (by linarith [ht.2])
  have hgen : ∀ (k : Fin 2) (t : ℝ),
      genMicroWorkRate (Ek k) (z t) (deriv z t) = ((k : ℕ) + 1 : ℝ) := fun k t ↦ by
    have hE : HasDerivAt (Ek k) (-((k : ℕ) + 1 : ℝ)) t := by
      simpa [Ek] using (hasDerivAt_id t).const_mul (-((k : ℕ) + 1 : ℝ))
    have hc : HasDerivAt (fun s ↦ Ek k (z s)) (-((k : ℕ) + 1 : ℝ)) t := hE
    rw [show deriv z t = 1 from deriv_id t,
      genMicroWorkRate_eq_neg_deriv hE.differentiableAt (hasDerivAt_id t), hc.deriv, neg_neg]
  have hAvg : ∀ (q : ℝ → ℝ) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q t) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, q t ≤ 1),
      EqOn (fun t ↦ ensembleAvg
          (fun k ↦ if h : t ∈ Icc (0 : ℝ) 1 then (twoStatePMF (q t) (h0 t h) (h1 t h) k).toReal
            else 0)
          (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t)))
        (fun t ↦ 2 - q t) (uIcc (0 : ℝ) 1) := fun q h0 h1 t ht ↦ by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    dsimp only; rw [ensembleAvg_def, Fin.sum_univ_two]
    simp only [ht', ↓reduceDIte, twoStatePMF, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hgen]
    rw [ENNReal.toReal_ofReal (h0 t ht'), ENNReal.toReal_ofReal (sub_nonneg.mpr (h1 t ht'))]
    norm_num; ring
  have hAff : ∀ a b : ℝ, ∫ t in (0 : ℝ)..1, (a - t) / b = (2 * a - 1) / (2 * b) := fun a b ↦ by
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (a * s - s ^ 2 / 2) / b) ((a - t) / b) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact (h1.fun_sub h2).div_const b
    have hc : ContinuousOn (fun t : ℝ ↦ (a - t) / b) (uIcc (0 : ℝ) 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]; ring
  refine ⟨Ek, z, P₁, P₂, rfl, rfl,
    fun k ↦ by rw [netMicroWork_def]; simp_rw [hgen k]; simp [Ek], ?_⟩
  have hEq₁ : EqOn (fun t ↦ ensembleAvg
        (fun k ↦ if h : t ∈ Icc (0 : ℝ) 1 then (P₁ t h k).toReal else 0)
        (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t)))
      (fun t ↦ (5 - t) / 3) (uIcc (0 : ℝ) 1) := fun t ht ↦ by
    have := hAvg (fun s ↦ (1 + s) / 3) (fun _ hs ↦ by linarith [hs.1])
      (fun _ hs ↦ by linarith [hs.2]) ht
    dsimp only [P₁] at this ⊢; linarith
  have hEq₂ : EqOn (fun t ↦ ensembleAvg
        (fun k ↦ if h : t ∈ Icc (0 : ℝ) 1 then (P₂ t h k).toReal else 0)
        (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t)))
      (fun t ↦ (6 - t) / 4) (uIcc (0 : ℝ) 1) := fun t ht ↦ by
    have := hAvg (fun s ↦ (2 + s) / 4) (fun _ hs ↦ by linarith [hs.1])
      (fun _ hs ↦ by linarith [hs.2]) ht
    dsimp only [P₂] at this ⊢; linarith
  rw [intervalIntegral.integral_congr hEq₁, intervalIntegral.integral_congr hEq₂,
    hAff 5 3, hAff 6 4]
  norm_num

end ProcessDependentMacroWork

/-! ### 6. Spontaneous isolated work: counterexample and repaired theorems -/

section SpontaneousIsolatedWork

/-- Energy $E_{(k_L, k_R)}(\xi) = k_L^2 / \xi^2 + k_R^2 / (1 - \xi)^2$ of a two-particle
microstate in a unit box partitioned at $\xi \in (0, 1)$. -/
def twoChamberBoxMicroEnergy (kL kR ξ : ℝ) : ℝ := kL ^ 2 / ξ ^ 2 + kR ^ 2 / (1 - ξ) ^ 2

lemma twoChamberBoxMicroEnergy_def (kL kR ξ : ℝ) :
    twoChamberBoxMicroEnergy kL kR ξ = kL ^ 2 / ξ ^ 2 + kR ^ 2 / (1 - ξ) ^ 2 := rfl

/-- Configurational ideal-gas entropy $S(\xi) = \ln \xi + \ln(1 - \xi)$ for a unit box
partitioned at $\xi \in (0, 1)$. -/
def twoChamberConfigEntropy (ξ : ℝ) : ℝ := Real.log ξ + Real.log (1 - ξ)

lemma twoChamberConfigEntropy_def (ξ : ℝ) :
    twoChamberConfigEntropy ξ = Real.log ξ + Real.log (1 - ξ) := rfl

private lemma hasDerivAt_twoChamberBoxMicroEnergy {kL kR ξ : ℝ} (hL : ξ ≠ 0) (hR : 1 - ξ ≠ 0) :
    HasDerivAt (twoChamberBoxMicroEnergy kL kR)
      (-2 * kL ^ 2 / ξ ^ 3 + 2 * kR ^ 2 / (1 - ξ) ^ 3) ξ := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ kL ^ 2 / u ^ 2) (-2 * kL ^ 2 / ξ ^ 3) ξ := by
    convert (hasDerivAt_const ξ (kL ^ 2)).div (hasDerivAt_pow 2 ξ) (pow_ne_zero 2 hL) using 1
    field_simp; ring
  have hd2 : HasDerivAt (fun u : ℝ ↦ kR ^ 2 / (1 - u) ^ 2) (2 * kR ^ 2 / (1 - ξ) ^ 3) ξ := by
    have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - ξ) * (-1)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_sub 1).fun_pow 2
    convert (hasDerivAt_const ξ (kR ^ 2)).div hsq (pow_ne_zero 2 hR) using 1
    field_simp; ring
  exact hd1.fun_add hd2

/-- Counterexample to pointwise nonnegativity of spontaneous isolated microworks: as a unit box
partition relaxes spontaneously from $\xi_0 = 1/3$ to the entropy maximum $\xi_1 = 1/2$, the
macroscopic configurational entropy strictly increases with dissipated macrowork
$T_0 \ln(9/8) > 0$ for any $T_0 > 0$, while microstate $(k_L, k_R) = (1, 3)$ undergoes negative
cumulative microwork $\Delta_{\mathrm{i}} W_{(1,3)} = -43/4 < 0$. -/
theorem errata_corollary2_microWork_neg_counterexample {T₀ : ℝ} (hT₀ : 0 < T₀) :
    twoChamberConfigEntropy (1 / 3) < twoChamberConfigEntropy (1 / 2) ∧
    (∀ ξ ∈ Ioo (0 : ℝ) 1, twoChamberConfigEntropy ξ ≤ twoChamberConfigEntropy (1 / 2)) ∧
    T₀ * (twoChamberConfigEntropy (1 / 2) - twoChamberConfigEntropy (1 / 3)) =
      T₀ * Real.log (9 / 8) ∧
    0 < T₀ * (twoChamberConfigEntropy (1 / 2) - twoChamberConfigEntropy (1 / 3)) ∧
    netMicroWork (twoChamberBoxMicroEnergy 1 3) (fun t ↦ 1 / 3 + t / 6) 0 1 = -(43 / 4) ∧
    twoChamberBoxMicroEnergy 1 3 (1 / 3) - twoChamberBoxMicroEnergy 1 3 (1 / 2) = -(43 / 4) ∧
    netMicroWork (twoChamberBoxMicroEnergy 1 3) (fun t ↦ 1 / 3 + t / 6) 0 1 < 0 := by
  have hDiff : twoChamberConfigEntropy (1 / 2) - twoChamberConfigEntropy (1 / 3) =
      Real.log (9 / 8) := by
    rw [twoChamberConfigEntropy_def, twoChamberConfigEntropy_def,
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hLogPos : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
  have hMax : ∀ ξ ∈ Ioo (0 : ℝ) 1,
      twoChamberConfigEntropy ξ ≤ twoChamberConfigEntropy (1 / 2) := fun ξ hξ ↦ by
    rw [twoChamberConfigEntropy_def, twoChamberConfigEntropy_def,
      ← Real.log_mul hξ.1.ne' (sub_pos.mpr hξ.2).ne',
      ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (mul_pos hξ.1 (sub_pos.mpr hξ.2))
      (by nlinarith [sq_nonneg (ξ - 1 / 2)])
  have hSub : twoChamberBoxMicroEnergy 1 3 (1 / 3) - twoChamberBoxMicroEnergy 1 3 (1 / 2) =
      -(43 / 4) := by rw [twoChamberBoxMicroEnergy_def, twoChamberBoxMicroEnergy_def]; norm_num
  let ξPath : ℝ → ℝ := fun t ↦ 1 / 3 + t / 6
  have hξD : ∀ t : ℝ, HasDerivAt ξPath (1 / 6) t := fun t ↦ by
    simpa [ξPath] using ((hasDerivAt_id t).div_const 6).const_add (1 / 3 : ℝ)
  have hξB : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < ξPath t ∧ 0 < 1 - ξPath t := fun t ht ↦ by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    constructor <;> dsimp only [ξPath] <;> linarith [ht'.1, ht'.2]
  have hED : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (twoChamberBoxMicroEnergy 1 3)
      (-2 * 1 ^ 2 / (ξPath t) ^ 3 + 2 * 3 ^ 2 / (1 - ξPath t) ^ 3) (ξPath t) :=
    fun t ht ↦ hasDerivAt_twoChamberBoxMicroEnergy (hξB t ht).1.ne' (hξB t ht).2.ne'
  have hRateEq : EqOn
      (fun t ↦ genMicroWorkRate (twoChamberBoxMicroEnergy 1 3) (ξPath t) (deriv ξPath t))
      (fun t ↦ -((-2 * 1 ^ 2 / (ξPath t) ^ 3 + 2 * 3 ^ 2 / (1 - ξPath t) ^ 3) * (1 / 6)))
      (uIcc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    have hc : HasDerivAt (fun s ↦ twoChamberBoxMicroEnergy 1 3 (ξPath s))
        ((-2 * 1 ^ 2 / (ξPath t) ^ 3 + 2 * 3 ^ 2 / (1 - ξPath t) ^ 3) * (1 / 6)) t :=
      (hED t ht).comp t (hξD t)
    rw [(hξD t).deriv,
      genMicroWorkRate_eq_neg_deriv (hED t ht).differentiableAt (hξD t), hc.deriv]
  have hCont : ContinuousOn
      (fun t ↦ -((-2 * 1 ^ 2 / (ξPath t) ^ 3 + 2 * 3 ^ 2 / (1 - ξPath t) ^ 3) * (1 / 6)))
      (uIcc (0 : ℝ) 1) :=
    ((continuousOn_const.div (ContinuousOn.pow (by fun_prop) 3)
        fun t ht ↦ pow_ne_zero 3 (hξB t ht).1.ne').add
      (continuousOn_const.div (ContinuousOn.pow (by fun_prop) 3)
        fun t ht ↦ pow_ne_zero 3 (hξB t ht).2.ne')).mul continuousOn_const |>.neg
  have hNet : netMicroWork (twoChamberBoxMicroEnergy 1 3) ξPath 0 1 = -(43 / 4) := by
    have hInt : IntervalIntegrable
        (fun t ↦ genMicroWorkRate (twoChamberBoxMicroEnergy 1 3) (ξPath t) (deriv ξPath t))
        volume 0 1 := hCont.intervalIntegrable.congr (hRateEq.symm.mono uIoc_subset_uIcc)
    rw [netMicroWork_eq_sub (fun t ht ↦ (hED t ht).differentiableAt)
      (fun t _ ↦ (hξD t).differentiableAt) hInt]
    have h0 : ξPath 0 = 1 / 3 := by dsimp [ξPath]; norm_num
    have h1 : ξPath 1 = 1 / 2 := by dsimp [ξPath]; norm_num
    rw [h0, h1, hSub]
  refine ⟨by linarith, hMax, by rw [hDiff], by rw [hDiff]; exact mul_pos hT₀ hLogPos,
    hNet, hSub, by linarith⟩

/-- Repaired macroscopic spontaneity bound: along an isolated spontaneous protocol over
$[t_0, t_1]$ ($t_0 \le t_1$) where the ensemble macrowork rate equals
$T(t) \, d_{\mathrm{i}} S(t)$ with $T(t), d_{\mathrm{i}} S(t) \ge 0$, the cumulative ensemble
macrowork equals the sum of trajectory-integrated weighted microwork rates and is
nonnegative. -/
theorem spontaneous_isolated_macroWork_nonneg {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : ι → ℝ → ℝ} {Ek : ι → Z → ℝ} {zParam : ℝ → Z} {T diS : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hint : ∀ k, IntervalIntegrable
      (fun t ↦ p k t * genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) volume t₀ t₁)
    (hiso : ∀ t ∈ Icc t₀ t₁,
      ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) = T t * diS t)
    (hT : ∀ t ∈ Icc t₀ t₁, 0 ≤ T t) (hS : ∀ t ∈ Icc t₀ t₁, 0 ≤ diS t) :
    (∫ t in t₀..t₁, ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t))) =
      (∑ k : ι, ∫ t in t₀..t₁,
        p k t * genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) ∧
    0 ≤ ∫ t in t₀..t₁, ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) := by
  refine ⟨?_, ?_⟩
  · simp_rw [ensembleAvg_def]
    exact intervalIntegral.integral_finsetSum fun k _ ↦ hint k
  · exact intervalIntegral.integral_nonneg ht fun t hmem ↦ by
      rw [hiso t hmem]
      exact mul_nonneg (hT t hmem) (hS t hmem)

/-- Repaired microstate witness bound: if a convex ensemble average `ensembleAvg w ΔW` with
nonnegative weights summing to $1$ is nonnegative, then some microstate $k$ with $w_k > 0$
satisfies $0 \le \Delta W_k$. -/
theorem exists_microWork_nonneg_of_weighted_nonneg {ι : Type*} [Fintype ι]
    {w ΔW : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : ι, w k = 1)
    (hAvg : 0 ≤ ensembleAvg w ΔW) :
    ∃ k : ι, 0 < w k ∧ 0 ≤ ΔW k := by
  by_contra h; push Not at h
  have hPos : ∃ k₀ : ι, 0 < w k₀ := by
    by_contra h0; push Not at h0
    have hzero : ∑ k : ι, w k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (h0 k) (hw k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hPos
  have hlt : ensembleAvg w ΔW < 0 := by
    rw [ensembleAvg_def]
    calc ∑ k : ι, w k * ΔW k
      _ < ∑ _ : ι, (0 : ℝ) := Finset.sum_lt_sum (fun k _ ↦ by
          rcases eq_or_lt_of_le (hw k) with hwk0 | hwkpos
          · simp [← hwk0]
          · exact (mul_neg_of_pos_of_neg hwkpos (h k hwkpos)).le)
          ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg hk₀ (h k₀ hk₀)⟩
      _ = 0 := by simp
  linarith

/-- Sharp pointwise condition for nonnegative cumulative microworks: along a differentiable
protocol, $0 \le \Delta W_k$ holds for every $k$ if and only if
$E_k(z(t_1)) \le E_k(z(t_0))$ for every $k$. -/
theorem netMicroWork_nonneg_of_energy_le {ι Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ek : ι → Z → ℝ} {zParam : ℝ → Z} {t₀ t₁ : ℝ}
    (hE : ∀ k, ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ (Ek k) (zParam t))
    (hz : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ zParam t)
    (hint : ∀ k, IntervalIntegrable
      (fun t ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) volume t₀ t₁) :
    (∀ k, 0 ≤ netMicroWork (Ek k) zParam t₀ t₁) ↔
      ∀ k, Ek k (zParam t₁) ≤ Ek k (zParam t₀) :=
  forall_congr' fun k ↦ by rw [netMicroWork_eq_sub (hE k) hz (hint k), sub_nonneg]

end SpontaneousIsolatedWork

end

end Papers.arxiv_2102_06122
