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

public import Papers.arxiv_2102_06122.MacroThermodynamics
public import Papers.arxiv_2102_06122.MicroThermodynamics
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moment Generating Function, Trajectory Weights, and the Work Fluctuation Theorem

This module formalizes Section V and the Jarzynski work-fluctuation-theorem (WFT) relations of
Section I.B of P. D. Gujrati, *A Novel Trick to Overcome the Phase Space Volume Change and the Use
of Hamiltonian Trajectories with an emphasis on the Free Expansion* (`arXiv:2102.06122v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_06122.trajectoryWeight`,
  `Papers.arxiv_2102_06122.normMicroWorkRate`,
  `Papers.arxiv_2102_06122.sum_trajectoryWeight_mul_eq_macroWork`,
  `Papers.arxiv_2102_06122.sum_trajectoryWeight_netMicroWork_eq`: trajectory weights
  $p_{\gamma_k} = (\int p_k \, dW_k) / (\int dW_k)$, normalized microwork profiles
  $dw_k = dW_k / \Delta W_k$, and exact recovery of cumulative thermodynamic macrowork
  $\sum_k p_{\gamma_k} \Delta W_k = \Delta W$.
- `Papers.arxiv_2102_06122.errata_trajectoryWeight_sum_ne_one_counterexample`,
  `Papers.arxiv_2102_06122.sum_trajectoryWeight_eq_one_of_common_profile`,
  `Papers.arxiv_2102_06122.sum_trajectoryWeight_eq_one_of_separable`,
  `Papers.arxiv_2102_06122.sum_trajectoryWeight_eq_one_of_const_prob`: two-parameter
  counterexample to unconditional $\sum_k p_{\gamma_k} = 1$ together with repaired common-profile,
  separable-rate, and constant-probability normalization theorems.
- `Papers.arxiv_2102_06122.partitionFn`, `Papers.arxiv_2102_06122.boltzmannProb`,
  `Papers.arxiv_2102_06122.tsumBoltzmannProb`, `Papers.arxiv_2102_06122.boltzmannPMF`,
  `Papers.arxiv_2102_06122.gibbsEntropy_boltzmannProb`,
  `Papers.arxiv_2102_06122.ieqEffectiveMicroEnergy`,
  `Papers.arxiv_2102_06122.ieqPotential`, `Papers.arxiv_2102_06122.ieqBoltzmannProb`,
  `Papers.arxiv_2102_06122.gibbsEntropy_ieqBoltzmannProb_eq`,
  `Papers.arxiv_2102_06122.ieqPotential_eq_macro`: canonical Boltzmann and internal-equilibrium
  distributions, statistical entropy identities, and system-intrinsic potential $\Phi$.
- `Papers.arxiv_2102_06122.workMGF`, `Papers.arxiv_2102_06122.workMGF_pmf_eq_mgf`,
  `Papers.arxiv_2102_06122.deriv_workMGF_zero_eq_ensembleAvg`,
  `Papers.arxiv_2102_06122.iteratedDeriv_workMGF_zero_eq`,
  `Papers.arxiv_2102_06122.moments_eq_of_workMGF_eventuallyEq`,
  `Papers.arxiv_2102_06122.workMGF_at_initInvTemp_eq_freeEnergy_form`,
  `Papers.arxiv_2102_06122.workMGF_at_initInvTemp_indep_of_initSpectrum`: moment generating
  function $\mathcal{W}(\dot{\beta} \mid \Delta \mathsf{W})$ bridged to `ProbabilityTheory.mgf`,
  moments at $\dot{\beta} = 0$, and independence of $\overline{\mathcal{W}}(\beta_0 \mid \Delta
  \mathsf{W})$ from initial microstate probabilities at fixed initial partition function.
- `Papers.arxiv_2102_06122.nonThermoWorkFn`,
  `Papers.arxiv_2102_06122.nonThermoWorkFn_eq_exp_neg_deltaFreeEnergy`,
  `Papers.arxiv_2102_06122.neg_deltaFreeEnergy_sub_reducedMacroWork_eq_klDiv`,
  `Papers.arxiv_2102_06122.reducedMacroWork_lt_neg_deltaFreeEnergy`,
  `Papers.arxiv_2102_06122.jarzynskiWorkFn`, `Papers.arxiv_2102_06122.jarzynskiAvgExchWork`,
  `Papers.arxiv_2102_06122.irrevWork_zero_of_jarzynski_assumption`,
  `Papers.arxiv_2102_06122.jarzynskiAvgExchWork_lt_exchWork_of_nonconst`,
  `Papers.arxiv_2102_06122.jarzynskiWorkFn_freeExpansion_ne_nonThermoWorkFn`: exact identity
  $\widehat{\mathcal{W}}(\beta_0) = e^{-\beta_0 \Delta \overline{F}}$, Kullback-Leibler and strict
  Jensen gap, comparison with Jarzynski's WFT, vanishing irreversible work under
  $\Delta_{\mathrm{e}} W_k = -\Delta E_k$, strict refutation of
  $\Delta_{\mathrm{e}} W_{\mathrm{J}} = -R$, and failure of the WFT in free expansion.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- Subsection V.A (`\label{trajectory prob}`, lines 1719–1838):
  `trajectoryWeight`, `normMicroWorkRate`, `trajectoryWeight_eq_integral_normMicroWorkRate`,
  `integral_normMicroWorkRate_eq_one`, `sum_trajectoryWeight_mul_eq_macroWork`,
  `sum_trajectoryWeight_netMicroWork_eq`, `errata_trajectoryWeight_sum_ne_one_counterexample`,
  `sum_trajectoryWeight_eq_one_of_common_profile`, `sum_trajectoryWeight_eq_one_of_separable`,
  `trajectoryWeight_const_prob`, `sum_trajectoryWeight_eq_one_of_const_prob`,
  `condTrajectoryProb`, `trajectoryWeight_eq_init_mul_cond`, `partitionFn`, `tsumPartitionFn`,
  `eqFreeEnergyFromPartition`, `boltzmannProb`, `tsumBoltzmannProb`, `boltzmannPMF`,
  `boltzmannProb_eq_exp_freeEnergy_sub`, `gibbsEntropy_boltzmannProb`, `ieqEffectiveMicroEnergy`,
  `ieqPotential`, `ieqBoltzmannProb`, `ieqBoltzmannProb_eq_boltzmannProb`,
  `sum_ieqBoltzmannProb_eq_one`, `gibbsEntropy_ieqBoltzmannProb_eq`, `siThermoPotential`,
  `mediumThermoPotential`, `ieqPotential_eq_macro`, `ieqPotential_zero_vol_eq_siFreeEnergy`,
  `ieqPotential_zero_vol_zero_affinity_eq_helmholtzFreeEnergy`.
- Subsection V.B (`\label{Moment-GFn}`,
  lines 1839–1927): `workMGF`, `tsumWorkMGF`, `workMGF_pmf_eq_mgf`, `hasDerivAt_workMGF`,
  `deriv_workMGF_zero_eq_ensembleAvg`, `deriv_workMGF_zero_eq_macroWork`,
  `iteratedDeriv_workMGF_eq`, `iteratedDeriv_workMGF_zero_eq`,
  `iteratedDeriv_two_workMGF_zero_nonneg`, `iteratedDeriv_two_workMGF_zero_pos_iff`,
  `moments_eq_of_workMGF_eventuallyEq`, `workMGF_at_initInvTemp_eq_partition_form`,
  `workMGF_at_initInvTemp_eq_freeEnergy_form`, `workMGF_at_initInvTemp_indep_of_initSpectrum`,
  `exists_distinct_boltzmannProb_same_workMGF_at_initInvTemp`.
- Subsections V.C–V.D and Section I.B (`\label{Jarzynski-Macrowork}`,
  lines 413–451 and 1928–2084): `nonThermoWorkFn`, `reducedMacroWork`,
  `nonThermoWorkFn_eq_partition_ratio`, `nonThermoWorkFn_eq_exp_neg_deltaFreeEnergy`,
  `exists_macroWork_ne_reducedMacroWork`, `neg_deltaFreeEnergy_sub_reducedMacroWork_eq_klDiv`,
  `reducedMacroWork_le_neg_deltaFreeEnergy`, `reducedMacroWork_lt_neg_deltaFreeEnergy`,
  `jarzynskiWorkFn`, `jarzynskiAvgExchWork`, `jarzynskiWorkFn_eq_of_work_assumption`,
  `jarzynskiAvgExchWork_le_neg_deltaFreeEnergy`, `irrevWork_zero_of_jarzynski_assumption`,
  `jarzynskiAvgExchWork_lt_exchWork_of_nonconst`, `exists_reversible_process_jarzynski_lt`,
  `jarzynskiWorkFn_freeExpansion_ne_nonThermoWorkFn`,
  `freeExpansion_nonThermoWorkFn_gt_one`.

## Formalization Notes

In Subsection V.A (line 1762 of `arXiv:2102.06122v1`), following the definition
$p_{\gamma_k} \equiv (\int_{\gamma_k} p_k \, dW_k) / (\int_{\gamma_k} dW_k)$, the text states
without restriction that $\sum_k p_{\gamma_k} = 1$.
When both $p_k(t)$ and the normalized microwork profiles $dw_k(t) = dW_k(t) / \Delta W_k$ vary
across microstates (for example along a two-parameter $(V, \xi)$ path), $\sum_k p_{\gamma_k}$
need not equal $1$ even when $p_k(t) > 0$, $\sum_k p_k(t) = 1$ at every $t$, and $\Delta W_k > 0$
for every $k$; see `errata_trajectoryWeight_sum_ne_one_counterexample`. The normalization
$\sum_k p_{\gamma_k} = 1$ holds whenever all microstates share a common normalized microwork
profile $dw_k = w$ (in particular for separable microwork rates $dW_k(t) = c_k g(t)$, such as
homogeneous box levels $E_k(L) = k^2 / L^2$) or whenever $p_k$ is constant along the process; see
`sum_trajectoryWeight_eq_one_of_common_profile`, `sum_trajectoryWeight_eq_one_of_separable`, and
`sum_trajectoryWeight_eq_one_of_const_prob`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06122

noncomputable section

open scoped BigOperators
open MeasureTheory Set

/-! ### 1. Trajectory weights, thermodynamic work averages, and normalization -/

section TrajectoryWeights

/-- Trajectory weight $p_{\gamma_k} = (\int_{t_0}^{t_1} p(t) \, dW_k(t) \, dt) /
(\int_{t_0}^{t_1} dW_k(t) \, dt)$ along a process over $[t_0, t_1]$. Passing an exchange or
irreversible microwork rate $d_\alpha W_k$ as `dWk` likewise defines the generalized trajectory
weight $p_{\gamma_k, \alpha}$. -/
def trajectoryWeight (p dWk : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  (∫ t in t₀..t₁, p t * dWk t) / (∫ t in t₀..t₁, dWk t)

lemma trajectoryWeight_def (p dWk : ℝ → ℝ) (t₀ t₁ : ℝ) :
    trajectoryWeight p dWk t₀ t₁ = (∫ t in t₀..t₁, p t * dWk t) / (∫ t in t₀..t₁, dWk t) := rfl

/-- Normalized microwork profile $dw_k(t) = dW_k(t) / \Delta W_k$ over $[t_0, t_1]$, independent
of the microstate probability $p_k$. -/
def normMicroWorkRate (dWk : ℝ → ℝ) (t₀ t₁ t : ℝ) : ℝ :=
  dWk t / (∫ s in t₀..t₁, dWk s)

lemma normMicroWorkRate_def (dWk : ℝ → ℝ) (t₀ t₁ t : ℝ) :
    normMicroWorkRate dWk t₀ t₁ t = dWk t / (∫ s in t₀..t₁, dWk s) := rfl

/-- Integral representation $p_{\gamma_k} = \int_{t_0}^{t_1} p(t) \, dw_k(t) \, dt$ in terms of
`normMicroWorkRate`. -/
theorem trajectoryWeight_eq_integral_normMicroWorkRate (p dWk : ℝ → ℝ) (t₀ t₁ : ℝ) :
    trajectoryWeight p dWk t₀ t₁ = ∫ t in t₀..t₁, p t * normMicroWorkRate dWk t₀ t₁ t := by
  rw [trajectoryWeight_def, ← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [normMicroWorkRate_def, mul_div_assoc]

/-- Whenever the cumulative microwork $\Delta W_k = \int_{t_0}^{t_1} dW_k(s) \, ds$ is nonzero,
`normMicroWorkRate` integrates to $1$ over $[t_0, t_1]$. -/
theorem integral_normMicroWorkRate_eq_one {dWk : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hΔW : (∫ s in t₀..t₁, dWk s) ≠ 0) :
    (∫ t in t₀..t₁, normMicroWorkRate dWk t₀ t₁ t) = 1 := by
  change (∫ t in t₀..t₁, dWk t / (∫ s in t₀..t₁, dWk s)) = 1
  rw [intervalIntegral.integral_div, div_self hΔW]

/-- Thermodynamic work-average identity $\sum_k p_{\gamma_k} \Delta W_k =
\int_{t_0}^{t_1} \sum_k p_k(t) \, dW_k(t) \, dt$. -/
theorem sum_trajectoryWeight_mul_eq_macroWork {ι : Type*} [Fintype ι]
    {p dWk : ι → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hΔW : ∀ k, (∫ t in t₀..t₁, dWk k t) ≠ 0 ∨ (∫ t in t₀..t₁, p k t * dWk k t) = 0)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ p k t * dWk k t) volume t₀ t₁) :
    ∑ k : ι, trajectoryWeight (p k) (dWk k) t₀ t₁ * (∫ t in t₀..t₁, dWk k t) =
      ∫ t in t₀..t₁, ∑ k : ι, p k t * dWk k t := by
  have hterm : ∀ k : ι, trajectoryWeight (p k) (dWk k) t₀ t₁ * (∫ t in t₀..t₁, dWk k t) =
      ∫ t in t₀..t₁, p k t * dWk k t := fun k ↦ by
    rw [trajectoryWeight_def]
    rcases hΔW k with hne | hzero
    · exact div_mul_cancel₀ _ hne
    · rw [hzero, zero_div, zero_mul]
  simp_rw [hterm]
  exact (intervalIntegral.integral_finsetSum fun k _ ↦ hint k).symm

/-- Connection of `trajectoryWeight` to `netMicroWork` and `ensembleAvg` along a work-parameter
protocol $z(t)$: the trajectory-weighted ensemble average of `netMicroWork` equals the time
integral of the instantaneous `ensembleAvg` of `genMicroWorkRate`. -/
theorem sum_trajectoryWeight_netMicroWork_eq {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : ι → ℝ → ℝ} {Ek : ι → Z → ℝ} {zParam : ℝ → Z} {t₀ t₁ : ℝ}
    (hΔW : ∀ k, netMicroWork (Ek k) zParam t₀ t₁ ≠ 0 ∨
      (∫ t in t₀..t₁, p k t * genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) = 0)
    (hint : ∀ k, IntervalIntegrable
      (fun t ↦ p k t * genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) volume t₀ t₁) :
    ensembleAvg
      (fun k ↦ trajectoryWeight (p k)
        (fun t ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) t₀ t₁)
      (fun k ↦ netMicroWork (Ek k) zParam t₀ t₁) =
      ∫ t in t₀..t₁, ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (zParam t) (deriv zParam t)) := by
  simp_rw [ensembleAvg_def, netMicroWork_def]
  exact sum_trajectoryWeight_mul_eq_macroWork
    (fun k ↦ by simpa only [netMicroWork_def] using hΔW k) hint

/-- Two-state time-dependent probabilities $p_0(t) = (1 + t) / 3$ and $p_1(t) = (2 - t) / 3$. -/
def twoStateEvolProb (k : Fin 2) (t : ℝ) : ℝ :=
  if k = 0 then (1 + t) / 3 else (2 - t) / 3

lemma twoStateEvolProb_def (k : Fin 2) (t : ℝ) :
    twoStateEvolProb k t = if k = 0 then (1 + t) / 3 else (2 - t) / 3 := rfl

/-- Smooth two-parameter microenergies $E_0(V, \xi) = -V$ and $E_1(V, \xi) = -\xi$. -/
def twoParamMicroEnergy (k : Fin 2) (z : ℝ × ℝ) : ℝ :=
  if k = 0 then -z.1 else -z.2

lemma twoParamMicroEnergy_def (k : Fin 2) (z : ℝ × ℝ) :
    twoParamMicroEnergy k z = if k = 0 then -z.1 else -z.2 := rfl

/-- Smooth two-parameter protocol $z(t) = (t + t^2, 3 t - t^2)$. -/
def twoParamWorkPath (t : ℝ) : ℝ × ℝ :=
  (t + t ^ 2, 3 * t - t ^ 2)

lemma twoParamWorkPath_def (t : ℝ) :
    twoParamWorkPath t = (t + t ^ 2, 3 * t - t ^ 2) := rfl

private lemma hasDerivAt_twoParamFirst (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; ring
  exact (hasDerivAt_id' t).fun_add hsq

private lemma hasDerivAt_twoParamSecond (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * s - s ^ 2) (3 - 2 * t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id' t).const_mul 3
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; ring
  exact hlin.fun_sub hsq

private lemma hasDerivAt_twoParamWorkPath (t : ℝ) :
    HasDerivAt twoParamWorkPath (1 + 2 * t, 3 - 2 * t) t :=
  (hasDerivAt_twoParamFirst t).prodMk (hasDerivAt_twoParamSecond t)

private lemma genMicroWorkRate_twoParam (k : Fin 2) (t : ℝ) :
    genMicroWorkRate (twoParamMicroEnergy k) (twoParamWorkPath t) (deriv twoParamWorkPath t) =
      if k = 0 then 1 + 2 * t else 3 - 2 * t := by
  have hz := hasDerivAt_twoParamWorkPath t
  rw [hz.deriv]
  fin_cases k <;> dsimp only
  · change genMicroWorkRate (twoParamMicroEnergy 0) (twoParamWorkPath t)
        (1 + 2 * t, 3 - 2 * t) = _
    have hE : DifferentiableAt ℝ (twoParamMicroEnergy 0) (twoParamWorkPath t) := by
      change DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ -z.1) _; fun_prop
    have hc : HasDerivAt (fun s ↦ twoParamMicroEnergy 0 (twoParamWorkPath s))
        (-(1 + 2 * t)) t := (hasDerivAt_twoParamFirst t).fun_neg
    rw [genMicroWorkRate_eq_neg_deriv hE hz, hc.deriv, neg_neg]; simp
  · change genMicroWorkRate (twoParamMicroEnergy 1) (twoParamWorkPath t)
        (1 + 2 * t, 3 - 2 * t) = _
    have hE : DifferentiableAt ℝ (twoParamMicroEnergy 1) (twoParamWorkPath t) := by
      change DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ -z.2) _; fun_prop
    have hc : HasDerivAt (fun s ↦ twoParamMicroEnergy 1 (twoParamWorkPath s))
        (-(3 - 2 * t)) t := (hasDerivAt_twoParamSecond t).fun_neg
    rw [genMicroWorkRate_eq_neg_deriv hE hz, hc.deriv, neg_neg]; simp

/-- Counterexample to unconditional trajectory-weight normalization $\sum_k p_{\gamma_k} = 1$:
along `twoParamWorkPath` on $[0, 1]$, `twoStateEvolProb` satisfies $p_k(t) > 0$ and
$p_0(t) + p_1(t) = 1$ for all $t \in [0, 1]$, both microwork rates and cumulative microworks
$\Delta W_0 = \Delta W_1 = 2$ are strictly positive, yet $p_{\gamma_0} + p_{\gamma_1} = 19 / 18
\neq 1$. -/
theorem errata_trajectoryWeight_sum_ne_one_counterexample :
    (∀ t ∈ Icc (0 : ℝ) 1,
      (∀ k : Fin 2, 0 < twoStateEvolProb k t) ∧ ∑ k : Fin 2, twoStateEvolProb k t = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 2,
      0 < genMicroWorkRate (twoParamMicroEnergy k)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) ∧
    (∀ k : Fin 2, netMicroWork (twoParamMicroEnergy k) twoParamWorkPath 0 1 = 2) ∧
    (∑ k : Fin 2, trajectoryWeight (twoStateEvolProb k)
      (fun t ↦ genMicroWorkRate (twoParamMicroEnergy k)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) 0 1) = 19 / 18 ∧
    (∑ k : Fin 2, trajectoryWeight (twoStateEvolProb k)
      (fun t ↦ genMicroWorkRate (twoParamMicroEnergy k)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) 0 1) ≠ 1 := by
  have hp : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ k : Fin 2, 0 < twoStateEvolProb k t) ∧ ∑ k : Fin 2, twoStateEvolProb k t = 1 := by
    intro t ht; refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp only <;> rw [twoStateEvolProb_def] <;> simp <;> linarith [ht.1, ht.2]
    · rw [Fin.sum_univ_two, twoStateEvolProb_def, twoStateEvolProb_def]; simp; ring
  have hdW_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 2,
      0 < genMicroWorkRate (twoParamMicroEnergy k)
        (twoParamWorkPath t) (deriv twoParamWorkPath t) := by
    intro t ht k; rw [genMicroWorkRate_twoParam]
    fin_cases k <;> dsimp only <;> simp <;> linarith [ht.1, ht.2]
  have hquad : ∀ a b c : ℝ,
      (∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2)) = a + b / 2 + c / 3 := fun a b c ↦ by
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ a * s + b * (s ^ 2 / 2) + c * (s ^ 3 / 3))
        (a + b * t + c * t ^ 2) t := fun t _ ↦ by
      have d1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
        simpa using (hasDerivAt_id' t).const_mul a
      have d2 : HasDerivAt (fun s : ℝ ↦ b * (s ^ 2 / 2)) (b * t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).const_mul b using 1; ring
      have d3 : HasDerivAt (fun s : ℝ ↦ c * (s ^ 3 / 3)) (c * t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 3).const_mul c using 1; ring
      exact (d1.fun_add d2).fun_add d3
    have hint : IntervalIntegrable (fun t : ℝ ↦ a + b * t + c * t ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ a + b * t + c * t ^ 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]; ring
  have hnet0 : (∫ t in (0 : ℝ)..1, genMicroWorkRate (twoParamMicroEnergy 0)
      (twoParamWorkPath t) (deriv twoParamWorkPath t)) = 2 := by
    have heq : (fun t : ℝ ↦ genMicroWorkRate (twoParamMicroEnergy 0)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) = fun t ↦ 1 + 2 * t + 0 * t ^ 2 := by
      ext t; rw [genMicroWorkRate_twoParam]; simp
    rw [heq, hquad]; norm_num
  have hnet1 : (∫ t in (0 : ℝ)..1, genMicroWorkRate (twoParamMicroEnergy 1)
      (twoParamWorkPath t) (deriv twoParamWorkPath t)) = 2 := by
    have heq : (fun t : ℝ ↦ genMicroWorkRate (twoParamMicroEnergy 1)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) = fun t ↦ 3 + (-2) * t + 0 * t ^ 2 := by
      ext t; rw [genMicroWorkRate_twoParam]; simp; ring
    rw [heq, hquad]; norm_num
  have hnet : ∀ k : Fin 2, netMicroWork (twoParamMicroEnergy k) twoParamWorkPath 0 1 = 2 := by
    intro k; rw [netMicroWork_def]; fin_cases k <;> dsimp only
    · exact hnet0
    · exact hnet1
  have hnum0 : (∫ t in (0 : ℝ)..1, twoStateEvolProb 0 t * genMicroWorkRate (twoParamMicroEnergy 0)
      (twoParamWorkPath t) (deriv twoParamWorkPath t)) = 19 / 18 := by
    have heq : (fun t : ℝ ↦ twoStateEvolProb 0 t * genMicroWorkRate (twoParamMicroEnergy 0)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) =
        fun t ↦ (1 / 3 : ℝ) + 1 * t + (2 / 3 : ℝ) * t ^ 2 := by
      ext t; rw [twoStateEvolProb_def, genMicroWorkRate_twoParam]; simp; ring
    rw [heq, hquad]; norm_num
  have hnum1 : (∫ t in (0 : ℝ)..1, twoStateEvolProb 1 t * genMicroWorkRate (twoParamMicroEnergy 1)
      (twoParamWorkPath t) (deriv twoParamWorkPath t)) = 19 / 18 := by
    have heq : (fun t : ℝ ↦ twoStateEvolProb 1 t * genMicroWorkRate (twoParamMicroEnergy 1)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) =
        fun t ↦ 2 + (-7 / 3 : ℝ) * t + (2 / 3 : ℝ) * t ^ 2 := by
      ext t; rw [twoStateEvolProb_def, genMicroWorkRate_twoParam]; simp; ring
    rw [heq, hquad]; norm_num
  have hsum : (∑ k : Fin 2, trajectoryWeight (twoStateEvolProb k)
      (fun t ↦ genMicroWorkRate (twoParamMicroEnergy k)
        (twoParamWorkPath t) (deriv twoParamWorkPath t)) 0 1) = 19 / 18 := by
    rw [Fin.sum_univ_two, trajectoryWeight_def, trajectoryWeight_def, hnum0, hnet0, hnum1, hnet1]
    norm_num
  exact ⟨hp, hdW_pos, hnet, hsum, by rw [hsum]; norm_num⟩

/-- Repaired trajectory-weight normalization under a common normalized microwork profile: when
every microstate satisfies `normMicroWorkRate (dWk k) t₀ t₁ = w` on `uIcc t₀ t₁` with
$\int_{t_0}^{t_1} w(t) \, dt = 1$ and $\sum_k p_k(t) = 1$, $\sum_k p_{\gamma_k} = 1$. -/
theorem sum_trajectoryWeight_eq_one_of_common_profile {ι : Type*} [Fintype ι]
    {p dWk : ι → ℝ → ℝ} {w : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hw : ∀ k, EqOn (normMicroWorkRate (dWk k) t₀ t₁) w (uIcc t₀ t₁))
    (hw_norm : (∫ t in t₀..t₁, w t) = 1)
    (hp_norm : ∀ t ∈ uIcc t₀ t₁, ∑ k : ι, p k t = 1)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ p k t * w t) volume t₀ t₁) :
    ∑ k : ι, trajectoryWeight (p k) (dWk k) t₀ t₁ = 1 := by
  have hterm : ∀ k : ι, trajectoryWeight (p k) (dWk k) t₀ t₁ = ∫ t in t₀..t₁, p k t * w t :=
    fun k ↦ by
      rw [trajectoryWeight_eq_integral_normMicroWorkRate]
      exact intervalIntegral.integral_congr fun t ht ↦ by rw [hw k ht]
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
  have hcongr : (∫ t in t₀..t₁, ∑ k : ι, p k t * w t) = ∫ t in t₀..t₁, w t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [← Finset.sum_mul, hp_norm t ht, one_mul]
  rw [hcongr, hw_norm]

/-- Scale invariance of `normMicroWorkRate` under nonzero microstate prefactors $c_k \neq 0$. -/
theorem normMicroWorkRate_const_mul {g : ℝ → ℝ} {c t₀ t₁ t : ℝ} (hc : c ≠ 0) :
    normMicroWorkRate (fun s ↦ c * g s) t₀ t₁ t = normMicroWorkRate g t₀ t₁ t := by
  rw [normMicroWorkRate_def, normMicroWorkRate_def, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ hc]

/-- Separable-rate trajectory-weight normalization: when $dW_k(t) = c_k g(t)$ with $c_k \neq 0$
and $\int_{t_0}^{t_1} g(t) \, dt \neq 0$ (as for homogeneous quantum box levels
$E_k(L) = c_k / L^2$), normalized probabilities $p_k(t)$ yield $\sum_k p_{\gamma_k} = 1$. -/
theorem sum_trajectoryWeight_eq_one_of_separable {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {c : ι → ℝ} {g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hc : ∀ k, c k ≠ 0) (hg : (∫ t in t₀..t₁, g t) ≠ 0)
    (hp_norm : ∀ t ∈ uIcc t₀ t₁, ∑ k : ι, p k t = 1)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ p k t * g t) volume t₀ t₁) :
    ∑ k : ι, trajectoryWeight (p k) (fun t ↦ c k * g t) t₀ t₁ = 1 :=
  sum_trajectoryWeight_eq_one_of_common_profile (w := normMicroWorkRate g t₀ t₁)
    (fun k _ _ ↦ normMicroWorkRate_const_mul (hc k))
    (integral_normMicroWorkRate_eq_one hg) hp_norm
    (fun k ↦ by
      convert (hint k).div_const (∫ s in t₀..t₁, g s) using 1
      ext t; rw [normMicroWorkRate_def, mul_div_assoc])

/-- For a time-independent microstate probability $p_0$ and nonzero cumulative microwork,
`trajectoryWeight` reproduces $p_0$. -/
theorem trajectoryWeight_const_prob {dWk : ℝ → ℝ} {p₀ t₀ t₁ : ℝ}
    (hΔW : (∫ t in t₀..t₁, dWk t) ≠ 0) :
    trajectoryWeight (fun _ ↦ p₀) dWk t₀ t₁ = p₀ := by
  rw [trajectoryWeight_def, intervalIntegral.integral_const_mul, mul_div_cancel_right₀ p₀ hΔW]

/-- Repaired trajectory-weight normalization for constant microstate probabilities: if $p_k(t) =
p_{0, k}$ with $\sum_k p_{0, k} = 1$ and $\Delta W_k \neq 0$ for each $k$, then
$\sum_k p_{\gamma_k} = 1$. -/
theorem sum_trajectoryWeight_eq_one_of_const_prob {ι : Type*} [Fintype ι]
    {p₀ : ι → ℝ} {dWk : ι → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hp : ∑ k : ι, p₀ k = 1) (hΔW : ∀ k, (∫ t in t₀..t₁, dWk k t) ≠ 0) :
    ∑ k : ι, trajectoryWeight (fun _ ↦ p₀ k) (dWk k) t₀ t₁ = 1 := by
  simp_rw [fun k ↦ trajectoryWeight_const_prob (hΔW k), hp]

/-- Conditional trajectory factor $p(\mathfrak{m}_{k, \mathrm{fin}} \mid \mathfrak{m}_{k,
\mathrm{in}}) = p_{\gamma_k} / p_{k, \mathrm{in}}$. -/
def condTrajectoryProb {ι : Type*} (pγ pIn : ι → ℝ) (k : ι) : ℝ :=
  pγ k / pIn k

lemma condTrajectoryProb_def {ι : Type*} (pγ pIn : ι → ℝ) (k : ι) :
    condTrajectoryProb pγ pIn k = pγ k / pIn k := rfl

/-- Conditioning decomposition $p_{k, \mathrm{in}} \, p(\mathfrak{m}_{k, \mathrm{fin}} \mid
\mathfrak{m}_{k, \mathrm{in}}) = p_{\gamma_k}$ whenever $p_{k, \mathrm{in}} \neq 0$. -/
theorem trajectoryWeight_eq_init_mul_cond {ι : Type*} {pγ pIn : ι → ℝ} {k : ι}
    (hp : pIn k ≠ 0) :
    pIn k * condTrajectoryProb pγ pIn k = pγ k :=
  mul_div_cancel₀ (pγ k) hp

end TrajectoryWeights

/-! ### 2. Canonical Boltzmann and IEQ distributions and system-intrinsic potential $\Phi$ -/

section BoltzmannAndIEQ

/-- Finite canonical partition function $Z(\beta) = \sum_k e^{-\beta E_k}$. -/
def partitionFn {ι : Type*} [Fintype ι] (β : ℝ) (Ek : ι → ℝ) : ℝ :=
  ∑ k : ι, Real.exp (-β * Ek k)

lemma partitionFn_def {ι : Type*} [Fintype ι] (β : ℝ) (Ek : ι → ℝ) :
    partitionFn β Ek = ∑ k : ι, Real.exp (-β * Ek k) := rfl

/-- Countable canonical partition function $Z(\beta) = \sum'_k e^{-\beta E_k}$. -/
def tsumPartitionFn {ι : Type*} (β : ℝ) (Ek : ι → ℝ) : ℝ :=
  ∑' k : ι, Real.exp (-β * Ek k)

lemma tsumPartitionFn_def {ι : Type*} (β : ℝ) (Ek : ι → ℝ) :
    tsumPartitionFn β Ek = ∑' k : ι, Real.exp (-β * Ek k) := rfl

/-- On a finite microstate space, `tsumPartitionFn` agrees with `partitionFn`. -/
@[simp, grind =]
theorem tsumPartitionFn_eq_partitionFn {ι : Type*} [Fintype ι] (β : ℝ) (Ek : ι → ℝ) :
    tsumPartitionFn β Ek = partitionFn β Ek := by
  rw [tsumPartitionFn_def, partitionFn_def, tsum_fintype]

/-- On a nonempty finite microstate space, `partitionFn` is strictly positive. -/
theorem partitionFn_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (Ek : ι → ℝ) :
    0 < partitionFn β Ek := by
  rw [partitionFn_def]
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Statistical equilibrium free energy $\overline{F} = -(\ln Z) / \beta$ associated with
partition function $Z$ at inverse temperature $\beta$. -/
def eqFreeEnergyFromPartition (β Z : ℝ) : ℝ :=
  -Real.log Z / β

lemma eqFreeEnergyFromPartition_def (β Z : ℝ) :
    eqFreeEnergyFromPartition β Z = -Real.log Z / β := rfl

private lemma exp_mul_eqFreeEnergyFromPartition {β Z : ℝ} (hβ : β ≠ 0) (hZ : 0 < Z) :
    Real.exp (β * eqFreeEnergyFromPartition β Z) = Z⁻¹ := by
  rw [eqFreeEnergyFromPartition_def, mul_div_cancel₀ _ hβ, Real.exp_neg, Real.exp_log hZ]

private lemma exp_neg_mul_eqFreeEnergyFromPartition {β Z : ℝ} (hβ : β ≠ 0) (hZ : 0 < Z) :
    Real.exp (-β * eqFreeEnergyFromPartition β Z) = Z := by
  have hexp : -β * eqFreeEnergyFromPartition β Z = Real.log Z := by
    rw [eqFreeEnergyFromPartition_def]; field_simp
  rw [hexp, Real.exp_log hZ]

/-- Canonical Boltzmann microstate probability $p_k^{(0)} = e^{-\beta E_k} / Z(\beta)$. -/
def boltzmannProb {ι : Type*} [Fintype ι] (β : ℝ) (Ek : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (-β * Ek k) / partitionFn β Ek

lemma boltzmannProb_def {ι : Type*} [Fintype ι] (β : ℝ) (Ek : ι → ℝ) (k : ι) :
    boltzmannProb β Ek k = Real.exp (-β * Ek k) / partitionFn β Ek := rfl

/-- Countable canonical Boltzmann microstate probability
$p_k^{(0)} = e^{-\beta E_k} / Z(\beta)$ over a countable spectrum. -/
def tsumBoltzmannProb {ι : Type*} (β : ℝ) (Ek : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (-β * Ek k) / tsumPartitionFn β Ek

lemma tsumBoltzmannProb_def {ι : Type*} (β : ℝ) (Ek : ι → ℝ) (k : ι) :
    tsumBoltzmannProb β Ek k = Real.exp (-β * Ek k) / tsumPartitionFn β Ek := rfl

/-- On a finite microstate space, `tsumBoltzmannProb` agrees with `boltzmannProb`. -/
@[simp, grind =]
theorem tsumBoltzmannProb_eq_boltzmannProb {ι : Type*} [Fintype ι]
    (β : ℝ) (Ek : ι → ℝ) (k : ι) :
    tsumBoltzmannProb β Ek k = boltzmannProb β Ek k := by
  rw [tsumBoltzmannProb_def, boltzmannProb_def, tsumPartitionFn_eq_partitionFn]

/-- Every Boltzmann weight on a nonempty finite microstate space is strictly positive. -/
theorem boltzmannProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (Ek : ι → ℝ) (k : ι) :
    0 < boltzmannProb β Ek k :=
  div_pos (Real.exp_pos _) (partitionFn_pos β Ek)

/-- Normalization $\sum_k p_k^{(0)} = 1$ of `boltzmannProb` on a nonempty finite space. -/
theorem sum_boltzmannProb_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (Ek : ι → ℝ) :
    ∑ k : ι, boltzmannProb β Ek k = 1 := by
  simp_rw [boltzmannProb_def]
  rw [← Finset.sum_div, ← partitionFn_def, div_self (partitionFn_pos β Ek).ne']

/-- Canonical `PMF` associated with `boltzmannProb` on a nonempty finite microstate space. -/
def boltzmannPMF {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (Ek : ι → ℝ) : PMF ι :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (boltzmannProb β Ek k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (boltzmannProb_pos β Ek k).le,
      sum_boltzmannProb_eq_one, ENNReal.ofReal_one])

/-- Coercion of `boltzmannPMF` to `ℝ` recovers `boltzmannProb`. -/
@[simp, grind =]
theorem boltzmannPMF_apply_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (Ek : ι → ℝ) (k : ι) :
    (boltzmannPMF β Ek k).toReal = boltzmannProb β Ek k := by
  change (ENNReal.ofReal (boltzmannProb β Ek k)).toReal = boltzmannProb β Ek k
  exact ENNReal.toReal_ofReal (boltzmannProb_pos β Ek k).le

/-- Free-energy exponential form $p_k^{(0)} = e^{\beta (\overline{F} - E_k)}$ for $\beta \neq 0$.
-/
theorem boltzmannProb_eq_exp_freeEnergy_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : β ≠ 0) (Ek : ι → ℝ) (k : ι) :
    boltzmannProb β Ek k =
      Real.exp (β * (eqFreeEnergyFromPartition β (partitionFn β Ek) - Ek k)) := by
  have hsplit : β * (eqFreeEnergyFromPartition β (partitionFn β Ek) - Ek k) =
      β * eqFreeEnergyFromPartition β (partitionFn β Ek) + (-β * Ek k) := by ring
  rw [hsplit, Real.exp_add, exp_mul_eqFreeEnergyFromPartition hβ (partitionFn_pos β Ek),
    boltzmannProb_def, inv_mul_eq_div]

/-- Canonical Gibbs statistical entropy of `boltzmannProb` on a nonempty finite microstate
space: $S = \beta \langle E \rangle + \ln Z(\beta)$. -/
theorem gibbsEntropy_boltzmannProb {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (Ek : ι → ℝ) :
    gibbsEntropy (boltzmannProb β Ek) =
      β * ensembleAvg (boltzmannProb β Ek) Ek + Real.log (partitionFn β Ek) := by
  rw [← ensembleAvg_microEntropy_eq_gibbsEntropy, ensembleAvg_def, ensembleAvg_def]
  have hZ : partitionFn β Ek ≠ 0 := (partitionFn_pos β Ek).ne'
  have hlog : ∀ k : ι, microEntropy (boltzmannProb β Ek k) =
      β * Ek k + Real.log (partitionFn β Ek) := fun k ↦ by
    rw [microEntropy_def, boltzmannProb_def, Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp]
    ring
  simp_rw [hlog]
  calc ∑ k : ι, boltzmannProb β Ek k * (β * Ek k + Real.log (partitionFn β Ek))
    _ = β * (∑ k : ι, boltzmannProb β Ek k * Ek k) +
          (∑ k : ι, boltzmannProb β Ek k) * Real.log (partitionFn β Ek) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = β * (∑ k : ι, boltzmannProb β Ek k * Ek k) + Real.log (partitionFn β Ek) := by
        rw [sum_boltzmannProb_eq_one, one_mul]

/-- Effective internal-equilibrium microenergy $H_k = E_k + P_k V + \mathbf{A}_k \cdot
\boldsymbol{\xi}$ for observable volume $V$ and internal variable $\boldsymbol{\xi}$. -/
def ieqEffectiveMicroEnergy {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (Ek Pk V : ℝ) (Ak : Ξ →L[ℝ] ℝ) (ξ : Ξ) : ℝ :=
  Ek + Pk * V + Ak ξ

lemma ieqEffectiveMicroEnergy_def {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (Ek Pk V : ℝ) (Ak : Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    ieqEffectiveMicroEnergy Ek Pk V Ak ξ = Ek + Pk * V + Ak ξ := rfl

/-- System-intrinsic thermodynamic potential $\Phi$ normalizing the internal-equilibrium
distribution $p_k = \exp(\beta (\Phi - (E_k + P_k V + \mathbf{A}_k \cdot \boldsymbol{\xi})))$. -/
def ieqPotential {ι Ξ : Type*} [Fintype ι] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (β : ℝ) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) : ℝ :=
  eqFreeEnergyFromPartition β
    (partitionFn β (fun k ↦ ieqEffectiveMicroEnergy (Ek k) (Pk k) V (Ak k) ξ))

lemma ieqPotential_def {ι Ξ : Type*} [Fintype ι] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (β : ℝ) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    ieqPotential β Ek Pk V Ak ξ = eqFreeEnergyFromPartition β
      (partitionFn β (fun k ↦ ieqEffectiveMicroEnergy (Ek k) (Pk k) V (Ak k) ξ)) := rfl

/-- Internal-equilibrium microstate probability
$p_k = \exp(\beta (\Phi - (E_k + P_k V + \mathbf{A}_k \cdot \boldsymbol{\xi})))$. -/
def ieqBoltzmannProb {ι Ξ : Type*} [Fintype ι] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (β : ℝ) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) (k : ι) : ℝ :=
  Real.exp (β * (ieqPotential β Ek Pk V Ak ξ -
    ieqEffectiveMicroEnergy (Ek k) (Pk k) V (Ak k) ξ))

lemma ieqBoltzmannProb_def {ι Ξ : Type*} [Fintype ι] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (β : ℝ) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) (k : ι) :
    ieqBoltzmannProb β Ek Pk V Ak ξ k =
      Real.exp (β * (ieqPotential β Ek Pk V Ak ξ -
        ieqEffectiveMicroEnergy (Ek k) (Pk k) V (Ak k) ξ)) := rfl

/-- For $\beta \neq 0$, `ieqBoltzmannProb` coincides with `boltzmannProb` evaluated on
`ieqEffectiveMicroEnergy`. -/
theorem ieqBoltzmannProb_eq_boltzmannProb {ι Ξ : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {β : ℝ} (hβ : β ≠ 0) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) (k : ι) :
    ieqBoltzmannProb β Ek Pk V Ak ξ k =
      boltzmannProb β (fun j ↦ ieqEffectiveMicroEnergy (Ek j) (Pk j) V (Ak j) ξ) k := by
  rw [ieqBoltzmannProb_def, ieqPotential_def, ← boltzmannProb_eq_exp_freeEnergy_sub hβ]

/-- Normalization $\sum_k p_k = 1$ of `ieqBoltzmannProb` on a nonempty finite space for
$\beta \neq 0$. -/
theorem sum_ieqBoltzmannProb_eq_one {ι Ξ : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {β : ℝ} (hβ : β ≠ 0) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    ∑ k : ι, ieqBoltzmannProb β Ek Pk V Ak ξ k = 1 := by
  simp_rw [ieqBoltzmannProb_eq_boltzmannProb hβ]
  exact sum_boltzmannProb_eq_one β _

/-- Explicit statistical entropy of `ieqBoltzmannProb`:
$S = \beta (E + P V + \mathbf{A} \cdot \boldsymbol{\xi} - \Phi)$ for $\beta \neq 0$. -/
theorem gibbsEntropy_ieqBoltzmannProb_eq {ι Ξ : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {β : ℝ} (hβ : β ≠ 0) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    let p := ieqBoltzmannProb β Ek Pk V Ak ξ
    gibbsEntropy p =
      β * (ensembleAvg p Ek + ensembleAvg p Pk * V +
        ensembleAvg p (fun k ↦ Ak k ξ) - ieqPotential β Ek Pk V Ak ξ) := by
  intro p
  rw [← ensembleAvg_microEntropy_eq_gibbsEntropy, ensembleAvg_def, ensembleAvg_def,
    ensembleAvg_def, ensembleAvg_def]
  have hlog : ∀ k : ι, microEntropy (p k) =
      β * (Ek k + Pk k * V + Ak k ξ - ieqPotential β Ek Pk V Ak ξ) := fun k ↦ by
    dsimp only [p]
    rw [microEntropy_def, ieqBoltzmannProb_def, Real.log_exp, ieqEffectiveMicroEnergy_def]; ring
  simp_rw [hlog]
  have hsum : ∑ k : ι, p k = 1 := sum_ieqBoltzmannProb_eq_one hβ Ek Pk V Ak ξ
  calc ∑ k : ι, p k * (β * (Ek k + Pk k * V + Ak k ξ - ieqPotential β Ek Pk V Ak ξ))
    _ = β * ((∑ k : ι, p k * Ek k) + (∑ k : ι, p k * Pk k) * V +
          (∑ k : ι, p k * Ak k ξ) - (∑ k : ι, p k) * ieqPotential β Ek Pk V Ak ξ) := by
        symm
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = β * ((∑ k : ι, p k * Ek k) + (∑ k : ι, p k * Pk k) * V +
          (∑ k : ι, p k * Ak k ξ) - ieqPotential β Ek Pk V Ak ξ) := by rw [hsum, one_mul]

/-- Macroscopic system-intrinsic thermodynamic potential
$\Phi = E - T S + P V + \mathbf{A} \cdot \boldsymbol{\xi}$. -/
def siThermoPotential {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (E T S P V : ℝ) (A : Ξ →L[ℝ] ℝ) (ξ : Ξ) : ℝ :=
  E - T * S + P * V + A ξ

lemma siThermoPotential_def {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (E T S P V : ℝ) (A : Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    siThermoPotential E T S P V A ξ = E - T * S + P * V + A ξ := rfl

/-- Conventional medium-intrinsic thermodynamic potential
$\overline{\Phi} = E - T_0 S + P_0 V$. -/
def mediumThermoPotential (E T₀ S P₀ V : ℝ) : ℝ :=
  E - T₀ * S + P₀ * V

lemma mediumThermoPotential_def (E T₀ S P₀ V : ℝ) :
    mediumThermoPotential E T₀ S P₀ V = E - T₀ * S + P₀ * V := rfl

/-- At omitted volume contribution ($V = 0$), `siThermoPotential` reduces to `siFreeEnergy`. -/
@[simp, grind =]
theorem siThermoPotential_zero_vol {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (E T S P : ℝ) (A : Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    siThermoPotential E T S P 0 A ξ = siFreeEnergy E T S A ξ := by
  rw [siThermoPotential_def, siFreeEnergy_def]; ring

/-- At omitted volume contribution ($V = 0$), `mediumThermoPotential` reduces to
`helmholtzFreeEnergy`. -/
@[simp, grind =]
theorem mediumThermoPotential_zero_vol (E T₀ S P₀ : ℝ) :
    mediumThermoPotential E T₀ S P₀ 0 = helmholtzFreeEnergy E T₀ S := by
  rw [mediumThermoPotential_def, helmholtzFreeEnergy_def]; ring

/-- In full equilibrium ($T = T_0$, $P = P_0$, $\mathbf{A} = 0$), `siThermoPotential` agrees with
`mediumThermoPotential`. -/
theorem siThermoPotential_eq_mediumThermoPotential_of_eq {Ξ : Type*}
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {E T T₀ S P P₀ V : ℝ} {A : Ξ →L[ℝ] ℝ} (ξ : Ξ)
    (hT : T = T₀) (hP : P = P₀) (hA : A = 0) :
    siThermoPotential E T S P V A ξ = mediumThermoPotential E T₀ S P₀ V := by
  rw [siThermoPotential_def, mediumThermoPotential_def, hT, hP, hA]; simp

/-- Macroscopic evaluation of `ieqPotential`: for $\beta = T^{-1}$ ($T \neq 0$),
$\Phi = E - T S + P V + \mathbf{A} \cdot \boldsymbol{\xi}$ where $E$, $P$, and $\mathbf{A}$ are
the ensemble averages over `ieqBoltzmannProb` and $S$ is `gibbsEntropy`. -/
theorem ieqPotential_eq_macro {ι Ξ : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {T : ℝ} (hT : T ≠ 0) (Ek Pk : ι → ℝ) (V : ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    let p := ieqBoltzmannProb T⁻¹ Ek Pk V Ak ξ
    ieqPotential T⁻¹ Ek Pk V Ak ξ =
      siThermoPotential (ensembleAvg p Ek) T (gibbsEntropy p) (ensembleAvg p Pk) V
        (∑ k : ι, p k • Ak k) ξ := by
  intro p
  have hS := gibbsEntropy_ieqBoltzmannProb_eq (inv_ne_zero hT) Ek Pk V Ak ξ
  have hA : (∑ k : ι, p k • Ak k) ξ = ensembleAvg p (fun k ↦ Ak k ξ) := by
    rw [sum_apply, ensembleAvg_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [siThermoPotential_def, hA]
  have hmul : T * gibbsEntropy p =
      ensembleAvg p Ek + ensembleAvg p Pk * V +
        ensembleAvg p (fun k ↦ Ak k ξ) - ieqPotential T⁻¹ Ek Pk V Ak ξ := by
    rw [hS, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  linarith

/-- In a fixed-volume non-equilibrium canonical ensemble ($V = 0$), `ieqPotential` at
$\beta = T^{-1}$ ($T \neq 0$) reduces to `siFreeEnergy`. -/
theorem ieqPotential_zero_vol_eq_siFreeEnergy {ι Ξ : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {T : ℝ} (hT : T ≠ 0) (Ek Pk : ι → ℝ) (Ak : ι → Ξ →L[ℝ] ℝ) (ξ : Ξ) :
    let p := ieqBoltzmannProb T⁻¹ Ek Pk 0 Ak ξ
    ieqPotential T⁻¹ Ek Pk 0 Ak ξ =
      siFreeEnergy (ensembleAvg p Ek) T (gibbsEntropy p) (∑ k : ι, p k • Ak k) ξ := by
  intro p
  rw [ieqPotential_eq_macro hT Ek Pk 0 Ak ξ, siThermoPotential_zero_vol]

/-- In canonical equilibrium ($V = 0$, $\mathbf{A}_k = 0$, $T = T_0 \neq 0$), `ieqPotential`
reduces to `helmholtzFreeEnergy` and equals
`eqFreeEnergyFromPartition T₀⁻¹ (partitionFn T₀⁻¹ Ek)`. -/
theorem ieqPotential_zero_vol_zero_affinity_eq_helmholtzFreeEnergy {ι Ξ : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (Ek Pk : ι → ℝ) (ξ : Ξ) :
    let p := ieqBoltzmannProb T₀⁻¹ Ek Pk 0 (fun _ ↦ (0 : Ξ →L[ℝ] ℝ)) ξ
    ieqPotential T₀⁻¹ Ek Pk 0 (fun _ ↦ (0 : Ξ →L[ℝ] ℝ)) ξ =
      helmholtzFreeEnergy (ensembleAvg p Ek) T₀ (gibbsEntropy p) ∧
    ieqPotential T₀⁻¹ Ek Pk 0 (fun _ ↦ (0 : Ξ →L[ℝ] ℝ)) ξ =
      eqFreeEnergyFromPartition T₀⁻¹ (partitionFn T₀⁻¹ Ek) := by
  intro p
  refine ⟨?_, ?_⟩
  · dsimp only [p]
    rw [ieqPotential_zero_vol_eq_siFreeEnergy hT₀ Ek Pk (fun _ ↦ 0) ξ]
    simp
  · rw [ieqPotential_def]
    congr 2; ext k; simp [ieqEffectiveMicroEnergy_def]

end BoltzmannAndIEQ

/-! ### 3. Moment generating function, moments, and independence of initial spectrum -/

section MomentGeneratingFunction

/-- Moment generating function $\mathcal{W}(\dot{\beta} \mid \Delta \mathsf{W}) =
\sum_k p_{\gamma_k} e^{\dot{\beta} \Delta W_k}$ on a finite microstate space. -/
def workMGF {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) (βdot : ℝ) : ℝ :=
  ∑ k : ι, pγ k * Real.exp (βdot * ΔW k)

lemma workMGF_def {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) (βdot : ℝ) :
    workMGF pγ ΔW βdot = ∑ k : ι, pγ k * Real.exp (βdot * ΔW k) := rfl

/-- At $\dot{\beta} = 0$, `workMGF` equals the sum of trajectory weights $\sum_k p_{\gamma_k}$. -/
@[simp, grind =]
theorem workMGF_zero {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) :
    workMGF pγ ΔW 0 = ∑ k : ι, pγ k := by
  simp [workMGF_def]

/-- Countable moment generating function $\mathcal{W}(\dot{\beta} \mid \Delta \mathsf{W}) =
\sum'_k p_{\gamma_k} e^{\dot{\beta} \Delta W_k}$. -/
def tsumWorkMGF {ι : Type*} (pγ ΔW : ι → ℝ) (βdot : ℝ) : ℝ :=
  ∑' k : ι, pγ k * Real.exp (βdot * ΔW k)

lemma tsumWorkMGF_def {ι : Type*} (pγ ΔW : ι → ℝ) (βdot : ℝ) :
    tsumWorkMGF pγ ΔW βdot = ∑' k : ι, pγ k * Real.exp (βdot * ΔW k) := rfl

/-- On a finite microstate space, `tsumWorkMGF` agrees with `workMGF`. -/
@[simp, grind =]
theorem tsumWorkMGF_eq_workMGF {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) (βdot : ℝ) :
    tsumWorkMGF pγ ΔW βdot = workMGF pγ ΔW βdot := by
  rw [tsumWorkMGF_def, workMGF_def, tsum_fintype]

/-- For any `PMF` on a finite measurable singleton space, `workMGF` coincides with
`ProbabilityTheory.mgf` with respect to `P.toMeasure`. -/
theorem workMGF_pmf_eq_mgf {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P : PMF ι) (ΔW : ι → ℝ) (βdot : ℝ) :
    workMGF (fun k ↦ (P k).toReal) ΔW βdot = ProbabilityTheory.mgf ΔW P.toMeasure βdot := by
  change workMGF (fun k ↦ (P k).toReal) ΔW βdot = ∫ k, Real.exp (βdot * ΔW k) ∂P.toMeasure
  rw [PMF.integral_eq_sum, workMGF_def]
  simp_rw [smul_eq_mul]

/-- Derivative of `workMGF` with respect to the independent parameter $\dot{\beta}$. -/
theorem hasDerivAt_workMGF {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) (βdot : ℝ) :
    HasDerivAt (workMGF pγ ΔW)
      (∑ k : ι, pγ k * ΔW k * Real.exp (βdot * ΔW k)) βdot := by
  change HasDerivAt (fun b ↦ ∑ k : ι, pγ k * Real.exp (b * ΔW k)) _ βdot
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun b : ℝ ↦ b * ΔW k) (ΔW k) βdot := by
    simpa using (hasDerivAt_id βdot).mul_const (ΔW k)
  convert (hlin.exp).const_mul (pγ k) using 1; ring

/-- First moment of `workMGF` at $\dot{\beta} = 0$:
$\left. d\mathcal{W} / d\dot{\beta} \right|_{\dot{\beta}=0} = \sum_k p_{\gamma_k} \Delta W_k$. -/
theorem deriv_workMGF_zero_eq_ensembleAvg {ι : Type*} [Fintype ι] (pγ ΔW : ι → ℝ) :
    deriv (workMGF pγ ΔW) 0 = ensembleAvg pγ ΔW := by
  rw [(hasDerivAt_workMGF pγ ΔW 0).deriv, ensembleAvg_def]; simp

/-- When `pγ` consists of `trajectoryWeight`s along a process, the first derivative of `workMGF`
at $\dot{\beta} = 0$ equals the cumulative thermodynamic macrowork $\Delta W$. -/
theorem deriv_workMGF_zero_eq_macroWork {ι : Type*} [Fintype ι]
    {p dWk : ι → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hΔW : ∀ k, (∫ t in t₀..t₁, dWk k t) ≠ 0 ∨ (∫ t in t₀..t₁, p k t * dWk k t) = 0)
    (hint : ∀ k, IntervalIntegrable (fun t ↦ p k t * dWk k t) volume t₀ t₁) :
    deriv (workMGF (fun k ↦ trajectoryWeight (p k) (dWk k) t₀ t₁)
      (fun k ↦ ∫ t in t₀..t₁, dWk k t)) 0 =
      ∫ t in t₀..t₁, ∑ k : ι, p k t * dWk k t := by
  rw [deriv_workMGF_zero_eq_ensembleAvg, ensembleAvg_def]
  exact sum_trajectoryWeight_mul_eq_macroWork hΔW hint

/-- Closed-form $n$-th derivative of `workMGF` with respect to $\dot{\beta}$. -/
theorem iteratedDeriv_workMGF_eq {ι : Type*} [Fintype ι]
    (pγ ΔW : ι → ℝ) (n : ℕ) (βdot : ℝ) :
    iteratedDeriv n (workMGF pγ ΔW) βdot =
      ∑ k : ι, pγ k * (ΔW k) ^ n * Real.exp (βdot * ΔW k) := by
  induction n generalizing βdot with
  | zero => simp [iteratedDeriv_zero, workMGF_def]
  | succ n ih =>
    have hfun : iteratedDeriv n (workMGF pγ ΔW) =
        workMGF (fun k ↦ pγ k * (ΔW k) ^ n) ΔW := by
      ext b; rw [ih, workMGF_def]
    rw [iteratedDeriv_succ, hfun, (hasDerivAt_workMGF _ ΔW βdot).deriv]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring

/-- Evaluation of the $n$-th derivative of `workMGF` at $\dot{\beta} = 0$ yields the $n$-th
moment $\sum_k p_{\gamma_k} (\Delta W_k)^n$. -/
theorem iteratedDeriv_workMGF_zero_eq {ι : Type*} [Fintype ι]
    (pγ ΔW : ι → ℝ) (n : ℕ) :
    iteratedDeriv n (workMGF pγ ΔW) 0 = ∑ k : ι, pγ k * (ΔW k) ^ n := by
  rw [iteratedDeriv_workMGF_eq]; simp

/-- For nonnegative trajectory weights $p_{\gamma_k} \ge 0$, the second moment
$\left. d^2 \mathcal{W} / d\dot{\beta}^2 \right|_{\dot{\beta}=0}$ is nonnegative. -/
theorem iteratedDeriv_two_workMGF_zero_nonneg {ι : Type*} [Fintype ι]
    {pγ : ι → ℝ} (hp : ∀ k, 0 ≤ pγ k) (ΔW : ι → ℝ) :
    0 ≤ iteratedDeriv 2 (workMGF pγ ΔW) 0 := by
  rw [iteratedDeriv_workMGF_zero_eq]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)

/-- For nonnegative trajectory weights $p_{\gamma_k} \ge 0$, the second moment at
$\dot{\beta} = 0$ is strictly positive if and only if some microstate with $p_{\gamma_k} > 0$ has
$\Delta W_k \neq 0$. -/
theorem iteratedDeriv_two_workMGF_zero_pos_iff {ι : Type*} [Fintype ι]
    {pγ : ι → ℝ} (hp : ∀ k, 0 ≤ pγ k) (ΔW : ι → ℝ) :
    0 < iteratedDeriv 2 (workMGF pγ ΔW) 0 ↔ ∃ k : ι, 0 < pγ k ∧ ΔW k ≠ 0 := by
  rw [iteratedDeriv_workMGF_zero_eq]
  constructor
  · intro hpos
    by_contra hno; push Not at hno
    have hzero : ∑ k : ι, pγ k * (ΔW k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rcases eq_or_lt_of_le (hp k) with hk0 | hkpos
      · simp [← hk0]
      · simp [hno k hkpos]
    linarith
  · rintro ⟨k₀, hk₀, hW₀⟩
    have hterm : 0 < pγ k₀ * (ΔW k₀) ^ 2 := mul_pos hk₀ (sq_pos_of_ne_zero hW₀)
    have hle : pγ k₀ * (ΔW k₀) ^ 2 ≤ ∑ k : ι, pγ k * (ΔW k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)) (Finset.mem_univ k₀)
    linarith

/-- Moment invariance under MGF-preserving transformations: if two work MGFs agree in a
neighborhood of $0$, all their moments $\sum_k p_{\gamma_k} (\Delta W_k)^n$ coincide. -/
theorem moments_eq_of_workMGF_eventuallyEq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {pγ₁ ΔW₁ : ι₁ → ℝ} {pγ₂ ΔW₂ : ι₂ → ℝ}
    (hEq : workMGF pγ₁ ΔW₁ =ᶠ[nhds 0] workMGF pγ₂ ΔW₂) (n : ℕ) :
    ∑ k : ι₁, pγ₁ k * (ΔW₁ k) ^ n = ∑ k : ι₂, pγ₂ k * (ΔW₂ k) ^ n := by
  rw [← iteratedDeriv_workMGF_zero_eq, ← iteratedDeriv_workMGF_zero_eq]
  exact hEq.iteratedDeriv_eq n

/-- Partition-function form of $\overline{\mathcal{W}}(\beta_0 \mid \Delta \mathsf{W})$: for
$p_{\gamma_k} = p_{k, \mathrm{in}}^{(0)} \, p(\mathfrak{m}_{k, \mathrm{fin}} \mid \mathfrak{m}_{k,
\mathrm{in}})$ and $\Delta W_k = E_{k, \mathrm{in}} - E_{k, \mathrm{fin}}$, evaluating `workMGF`
at $\dot{\beta} = \beta_0$ cancels every $E_{k, \mathrm{in}}$ factor. -/
theorem workMGF_at_initInvTemp_eq_partition_form {ι : Type*} [Fintype ι] [Nonempty ι]
    (β₀ : ℝ) (EIn EFin condProb : ι → ℝ) :
    workMGF (fun k ↦ boltzmannProb β₀ EIn k * condProb k)
      (fun k ↦ EIn k - EFin k) β₀ =
      (∑ k : ι, condProb k * Real.exp (-β₀ * EFin k)) / partitionFn β₀ EIn := by
  have hZ : partitionFn β₀ EIn ≠ 0 := (partitionFn_pos β₀ EIn).ne'
  rw [eq_div_iff hZ, workMGF_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [boltzmannProb_def]
  have hexp : Real.exp (-β₀ * EIn k) * Real.exp (β₀ * (EIn k - EFin k)) =
      Real.exp (-β₀ * EFin k) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-β₀ * EIn k) / partitionFn β₀ EIn * condProb k *
        Real.exp (β₀ * (EIn k - EFin k)) * partitionFn β₀ EIn
    _ = (Real.exp (-β₀ * EIn k) / partitionFn β₀ EIn * partitionFn β₀ EIn) * condProb k *
          Real.exp (β₀ * (EIn k - EFin k)) := by ring
    _ = condProb k * (Real.exp (-β₀ * EIn k) * Real.exp (β₀ * (EIn k - EFin k))) := by
          rw [div_mul_cancel₀ _ hZ]; ring
    _ = condProb k * Real.exp (-β₀ * EFin k) := by rw [hexp]

/-- Free-energy form $\overline{\mathcal{W}}(\beta_0 \mid \Delta \mathsf{W}) =
e^{\beta_0 \overline{F}_{\mathrm{in}}} \sum_k p(\mathfrak{m}_{k, \mathrm{fin}} \mid
\mathfrak{m}_{k, \mathrm{in}}) \, e^{-\beta_0 E_{k, \mathrm{fin}}}$ for $\beta_0 \neq 0$. -/
theorem workMGF_at_initInvTemp_eq_freeEnergy_form {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (EIn EFin condProb : ι → ℝ) :
    workMGF (fun k ↦ boltzmannProb β₀ EIn k * condProb k)
      (fun k ↦ EIn k - EFin k) β₀ =
      Real.exp (β₀ * eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) *
        ∑ k : ι, condProb k * Real.exp (-β₀ * EFin k) := by
  rw [workMGF_at_initInvTemp_eq_partition_form,
    exp_mul_eqFreeEnergyFromPartition hβ₀ (partitionFn_pos β₀ EIn), inv_mul_eq_div]

/-- Independence of $\overline{\mathcal{W}}(\beta_0 \mid \Delta \mathsf{W})$ from the individual
initial microstate probabilities: any two initial spectra `EIn₁`, `EIn₂` with the same initial
partition function $Z(\beta_0)$ yield identical `workMGF` at $\dot{\beta} = \beta_0$. -/
theorem workMGF_at_initInvTemp_indep_of_initSpectrum {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} {EIn₁ EIn₂ : ι → ℝ} (EFin condProb : ι → ℝ)
    (hZ : partitionFn β₀ EIn₁ = partitionFn β₀ EIn₂) :
    workMGF (fun k ↦ boltzmannProb β₀ EIn₁ k * condProb k)
      (fun k ↦ EIn₁ k - EFin k) β₀ =
    workMGF (fun k ↦ boltzmannProb β₀ EIn₂ k * condProb k)
      (fun k ↦ EIn₂ k - EFin k) β₀ := by
  rw [workMGF_at_initInvTemp_eq_partition_form, workMGF_at_initInvTemp_eq_partition_form, hZ]

/-- Non-vacuity witness on `Fin 2`: for any $\beta_0 \neq 0$, there exist two initial spectra
`EIn₁`, `EIn₂` with distinct initial Boltzmann distributions (`boltzmannProb β₀ EIn₁ ≠
boltzmannProb β₀ EIn₂`) yet equal partition functions and equal $\overline{\mathcal{W}}(\beta_0
\mid \Delta \mathsf{W})$ for all `EFin` and `condProb`. -/
theorem exists_distinct_boltzmannProb_same_workMGF_at_initInvTemp {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) :
    ∃ EIn₁ EIn₂ : Fin 2 → ℝ,
      boltzmannProb β₀ EIn₁ ≠ boltzmannProb β₀ EIn₂ ∧
      partitionFn β₀ EIn₁ = partitionFn β₀ EIn₂ ∧
      ∀ EFin condProb : Fin 2 → ℝ,
        workMGF (fun k ↦ boltzmannProb β₀ EIn₁ k * condProb k)
          (fun k ↦ EIn₁ k - EFin k) β₀ =
        workMGF (fun k ↦ boltzmannProb β₀ EIn₂ k * condProb k)
          (fun k ↦ EIn₂ k - EFin k) β₀ := by
  let EIn₁ : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else 1
  let EIn₂ : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hZ : partitionFn β₀ EIn₁ = partitionFn β₀ EIn₂ := by
    rw [partitionFn_def, partitionFn_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [EIn₁, EIn₂, add_comm]
  have hne : boltzmannProb β₀ EIn₁ ≠ boltzmannProb β₀ EIn₂ := by
    intro heq
    have h0 := congr_fun heq 0
    rw [boltzmannProb_def, boltzmannProb_def, hZ] at h0
    have hZne : partitionFn β₀ EIn₂ ≠ 0 := (partitionFn_pos β₀ EIn₂).ne'
    have hexp := (div_left_inj₀ hZne).mp h0
    simp only [EIn₁, EIn₂, ↓reduceIte, mul_zero, Real.exp_zero, mul_one] at hexp
    have hneg : -β₀ = 0 := by
      have hlog := congr_arg Real.log hexp
      simpa using hlog.symm
    exact hβ₀ (neg_eq_zero.mp hneg)
  exact ⟨EIn₁, EIn₂, hne, hZ, fun EFin condProb ↦
    workMGF_at_initInvTemp_indep_of_initSpectrum EFin condProb hZ⟩

end MomentGeneratingFunction

/-! ### 4. Non-thermodynamic $\widehat{\mathcal{W}}$, Kullback-Leibler gap, and Jarzynski WFT -/

section NonThermoAndWFT

/-- Non-thermodynamic work function $\widehat{\mathcal{W}}(\beta_0 \mid \Delta \mathsf{W}) =
\sum_k p_{k, \mathrm{in}}^{(0)} e^{\beta_0 \Delta W_k}$ obtained by replacing trajectory weights
with initial canonical Boltzmann probabilities. -/
def nonThermoWorkFn {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔW : ι → ℝ) : ℝ :=
  workMGF (boltzmannProb β₀ EIn) ΔW β₀

lemma nonThermoWorkFn_def {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔW : ι → ℝ) :
    nonThermoWorkFn β₀ EIn ΔW = workMGF (boltzmannProb β₀ EIn) ΔW β₀ := rfl

/-- Non-thermodynamic initial-ensemble average work
$\widehat{\langle \Delta \mathsf{W} \rangle} = \sum_k p_{k, \mathrm{in}}^{(0)} \Delta W_k$. -/
def reducedMacroWork {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔW : ι → ℝ) : ℝ :=
  ensembleAvg (boltzmannProb β₀ EIn) ΔW

lemma reducedMacroWork_def {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔW : ι → ℝ) :
    reducedMacroWork β₀ EIn ΔW = ensembleAvg (boltzmannProb β₀ EIn) ΔW := rfl

/-- Setting unit conditional probabilities $p(\mathfrak{m}_{k, \mathrm{fin}} \mid \mathfrak{m}_{k,
\mathrm{in}}) = 1$ reduces $\overline{\mathcal{W}}$ to `nonThermoWorkFn`. -/
theorem workMGF_condProb_one_eq_nonThermoWorkFn {ι : Type*} [Fintype ι]
    (β₀ : ℝ) (EIn ΔW : ι → ℝ) :
    workMGF (fun k ↦ boltzmannProb β₀ EIn k * 1) ΔW β₀ = nonThermoWorkFn β₀ EIn ΔW := by
  simp [nonThermoWorkFn_def]

/-- Partition-function ratio identity $\widehat{\mathcal{W}}(\beta_0 \mid \{E_{\mathrm{in}} -
E_{\mathrm{fin}}\}) = Z(\beta_0, E_{\mathrm{fin}}) / Z(\beta_0, E_{\mathrm{in}})$. -/
theorem nonThermoWorkFn_eq_partition_ratio {ι : Type*} [Fintype ι] [Nonempty ι]
    (β₀ : ℝ) (EIn EFin : ι → ℝ) :
    nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) =
      partitionFn β₀ EFin / partitionFn β₀ EIn := by
  rw [← workMGF_condProb_one_eq_nonThermoWorkFn, workMGF_at_initInvTemp_eq_partition_form]
  simp_rw [one_mul, ← partitionFn_def]

/-- Exact mathematical identity $\widehat{\mathcal{W}}(\beta_0 \mid \{\Delta \mathsf{W}\}) =
e^{-\beta_0 \Delta \overline{F}}$ for $\Delta W_k = E_{k, \mathrm{in}} - E_{k, \mathrm{fin}}$ and
$\beta_0 \neq 0$. -/
theorem nonThermoWorkFn_eq_exp_neg_deltaFreeEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (EIn EFin : ι → ℝ) :
    nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) =
      Real.exp (-β₀ * (eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn))) := by
  have hsplit : -β₀ * (eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
      eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) =
      (-β₀ * eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin)) -
        (-β₀ * eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) := by ring
  rw [hsplit, Real.exp_sub,
    exp_neg_mul_eqFreeEnergyFromPartition hβ₀ (partitionFn_pos β₀ EFin),
    exp_neg_mul_eqFreeEnergyFromPartition hβ₀ (partitionFn_pos β₀ EIn),
    nonThermoWorkFn_eq_partition_ratio]

/-- Witness that cumulative thermodynamic macrowork $\Delta W$ along a genuine process starting in
canonical equilibrium at $\beta_0 = 1$ differs from `reducedMacroWork`: on `Fin 2` over $[0, 1]$
with $E_0(x) = 0$, $E_1(x) = -x$, $z(t) = t$, and $p_0(t) = (1 - t) / 2$, $p_1(t) = (1 + t) / 2$,
we have $p_k(0) = p_{k, \mathrm{in}}^{(0)} = 1/2$, $\Delta W = 3/4$, and
$\widehat{\langle \Delta \mathsf{W} \rangle} = 1/2 \neq 3/4$. -/
theorem exists_macroWork_ne_reducedMacroWork :
    ∃ (Ek : Fin 2 → ℝ → ℝ) (z : ℝ → ℝ) (p : Fin 2 → ℝ → ℝ),
      (∀ k : Fin 2, p k 0 = boltzmannProb 1 (fun j ↦ Ek j (z 0)) k) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∀ k : Fin 2, 0 ≤ p k t) ∧ ∑ k : Fin 2, p k t = 1) ∧
      (∫ t in (0 : ℝ)..1, ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t))) ≠
        reducedMacroWork 1 (fun j ↦ Ek j (z 0))
          (fun j ↦ netMicroWork (Ek j) z 0 1) := by
  let Ek : Fin 2 → ℝ → ℝ := fun k x ↦ if k = 0 then 0 else -x
  let z : ℝ → ℝ := id
  let p : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then (1 - t) / 2 else (1 + t) / 2
  have hp0 : ∀ k : Fin 2, p k 0 = boltzmannProb 1 (fun j ↦ Ek j (z 0)) k := by
    intro k
    rw [boltzmannProb_def, partitionFn_def, Fin.sum_univ_two]
    fin_cases k <;> simp [p, Ek, z] <;> norm_num
  have hp_prob : ∀ t ∈ Icc (0 : ℝ) 1, (∀ k : Fin 2, 0 ≤ p k t) ∧ ∑ k : Fin 2, p k t = 1 := by
    intro t ht; refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp only <;> simp [p] <;> linarith [ht.1, ht.2]
    · rw [Fin.sum_univ_two]; simp [p]; ring
  have hdW : ∀ (k : Fin 2) (t : ℝ),
      genMicroWorkRate (Ek k) (z t) (deriv z t) = if k = 0 then 0 else 1 := fun k t ↦ by
    have hz : HasDerivAt z 1 t := hasDerivAt_id t
    rw [hz.deriv]
    fin_cases k <;> dsimp only
    · change genMicroWorkRate (Ek 0) (z t) 1 = _
      have h0 : HasDerivAt (Ek 0) 0 (z t) := hasDerivAt_const (z t) 0
      have hc : HasDerivAt (fun s ↦ Ek 0 (z s)) 0 t := hasDerivAt_const t 0
      rw [genMicroWorkRate_eq_neg_deriv h0.differentiableAt hz, hc.deriv, neg_zero]; simp
    · change genMicroWorkRate (Ek 1) (z t) 1 = _
      have h1 : HasDerivAt (Ek 1) (-1) (z t) := by
        simpa [Ek] using (hasDerivAt_id' (z t)).fun_neg
      have hc : HasDerivAt (fun s ↦ Ek 1 (z s)) (-1) t := by
        simpa [Ek, z] using (hasDerivAt_id' t).fun_neg
      rw [genMicroWorkRate_eq_neg_deriv h1.differentiableAt hz, hc.deriv, neg_neg]; simp
  have hmacro : (∫ t in (0 : ℝ)..1, ensembleAvg (fun k ↦ p k t)
      (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t))) = 3 / 4 := by
    have heq : (fun t : ℝ ↦ ensembleAvg (fun k ↦ p k t)
        (fun k ↦ genMicroWorkRate (Ek k) (z t) (deriv z t))) = fun t ↦ (1 + t) / 2 := by
      ext t; rw [ensembleAvg_def, Fin.sum_univ_two, hdW 0 t, hdW 1 t]; simp [p]
    rw [heq]
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s / 2 + s ^ 2 / 4) ((1 + t) / 2) t := fun t _ ↦ by
      have d1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
      have d2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
        convert (hasDerivAt_pow 2 t).div_const 4 using 1; ring
      convert d1.fun_add d2 using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + t) / 2) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) / 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]; norm_num
  have hred : reducedMacroWork 1 (fun j ↦ Ek j (z 0)) (fun j ↦ netMicroWork (Ek j) z 0 1) =
      1 / 2 := by
    rw [reducedMacroWork_def, ensembleAvg_def, Fin.sum_univ_two, ← hp0 0, ← hp0 1,
      netMicroWork_def, netMicroWork_def]
    simp_rw [hdW 0, hdW 1]; simp [p]
  exact ⟨Ek, z, p, hp0, hp_prob, by rw [hmacro, hred]; norm_num⟩

/-- Exact Kullback-Leibler divergence identity for the gap between $-\Delta \overline{F}$ and
`reducedMacroWork`:
$\beta_0 (-\Delta \overline{F} - \widehat{\langle \Delta \mathsf{W} \rangle}) =
D_{\mathrm{KL}}(p_{\mathrm{in}}^{(0)} \,\|\, p_{\mathrm{fin}}^{(0)})$. -/
theorem neg_deltaFreeEnergy_sub_reducedMacroWork_eq_klDiv {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (EIn EFin : ι → ℝ) :
    β₀ * (-(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) -
      reducedMacroWork β₀ EIn (fun k ↦ EIn k - EFin k)) =
      InformationTheory.discreteKLDiv (boltzmannProb β₀ EIn) (boltzmannProb β₀ EFin) := by
  set FIn := eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)
  set FFin := eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin)
  rw [InformationTheory.discreteKLDiv_eq_sum, reducedMacroWork_def, ensembleAvg_def]
  have hlog : ∀ k : ι, Real.log (boltzmannProb β₀ EIn k / boltzmannProb β₀ EFin k) =
      β₀ * (-(FFin - FIn) - (EIn k - EFin k)) := fun k ↦ by
    rw [boltzmannProb_eq_exp_freeEnergy_sub hβ₀ EIn k,
      boltzmannProb_eq_exp_freeEnergy_sub hβ₀ EFin k, ← Real.exp_sub, Real.log_exp]
    ring
  simp_rw [hlog]
  have hsum : ∑ k : ι, boltzmannProb β₀ EIn k = 1 := sum_boltzmannProb_eq_one β₀ EIn
  calc β₀ * (-(FFin - FIn) - ∑ k : ι, boltzmannProb β₀ EIn k * (EIn k - EFin k))
    _ = β₀ * ((∑ k : ι, boltzmannProb β₀ EIn k) * (-(FFin - FIn)) -
          ∑ k : ι, boltzmannProb β₀ EIn k * (EIn k - EFin k)) := by rw [hsum, one_mul]
    _ = ∑ k : ι, boltzmannProb β₀ EIn k * (β₀ * (-(FFin - FIn) - (EIn k - EFin k))) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Non-strict Jensen inequality $\widehat{\langle \Delta \mathsf{W} \rangle} \le
-\Delta \overline{F}$ for $\beta_0 > 0$. -/
theorem reducedMacroWork_le_neg_deltaFreeEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn EFin : ι → ℝ) :
    reducedMacroWork β₀ EIn (fun k ↦ EIn k - EFin k) ≤
      -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) := by
  have hkl : 0 ≤ InformationTheory.discreteKLDiv
      (boltzmannProb β₀ EIn) (boltzmannProb β₀ EFin) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun k ↦ (boltzmannProb_pos β₀ EIn k).le)
      (fun k ↦ (boltzmannProb_pos β₀ EFin k).le)
      (sum_boltzmannProb_eq_one β₀ EIn)
      (sum_boltzmannProb_eq_one β₀ EFin)
      (fun k hk ↦ absurd hk (boltzmannProb_pos β₀ EFin k).ne')
  rw [← neg_deltaFreeEnergy_sub_reducedMacroWork_eq_klDiv hβ₀.ne'] at hkl
  have hsub : 0 ≤ -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
      eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) -
      reducedMacroWork β₀ EIn (fun k ↦ EIn k - EFin k) :=
    nonneg_of_mul_nonneg_right hkl hβ₀
  linarith

/-- Strict Jensen inequality $\widehat{\langle \Delta \mathsf{W} \rangle} < -\Delta \overline{F}$
whenever $\beta_0 > 0$ and the level differences $E_{k, \mathrm{in}} - E_{k, \mathrm{fin}}$ are
not identical across all microstates. -/
theorem reducedMacroWork_lt_neg_deltaFreeEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {EIn EFin : ι → ℝ}
    (hNonconst : ∃ j k : ι, EIn j - EFin j ≠ EIn k - EFin k) :
    reducedMacroWork β₀ EIn (fun k ↦ EIn k - EFin k) <
      -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) := by
  rcases hNonconst with ⟨j, k, hjk⟩
  have hjensen : Real.exp (∑ i : ι, boltzmannProb β₀ EIn i • (β₀ * (EIn i - EFin i))) <
      ∑ i : ι, boltzmannProb β₀ EIn i • Real.exp (β₀ * (EIn i - EFin i)) :=
    strictConvexOn_exp.map_sum_lt
      (fun i _ ↦ boltzmannProb_pos β₀ EIn i)
      (sum_boltzmannProb_eq_one β₀ EIn)
      (fun i _ ↦ mem_univ _)
      ⟨j, Finset.mem_univ j, k, Finset.mem_univ k, fun hmul ↦ hjk (mul_left_cancel₀ hβ₀.ne' hmul)⟩
  have hlhs : ∑ i : ι, boltzmannProb β₀ EIn i • (β₀ * (EIn i - EFin i)) =
      β₀ * reducedMacroWork β₀ EIn (fun i ↦ EIn i - EFin i) := by
    rw [reducedMacroWork_def, ensembleAvg_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
  have hrhs : ∑ i : ι, boltzmannProb β₀ EIn i • Real.exp (β₀ * (EIn i - EFin i)) =
      Real.exp (β₀ * -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn))) := by
    have h1 : (∑ i : ι, boltzmannProb β₀ EIn i • Real.exp (β₀ * (EIn i - EFin i))) =
        nonThermoWorkFn β₀ EIn (fun i ↦ EIn i - EFin i) := by
      rw [nonThermoWorkFn_def, workMGF_def]; simp [smul_eq_mul]
    rw [h1, nonThermoWorkFn_eq_exp_neg_deltaFreeEnergy hβ₀.ne']; ring_nf
  rw [hlhs, hrhs, Real.exp_lt_exp] at hjensen
  exact lt_of_mul_lt_mul_left hjensen hβ₀.le

/-- Jarzynski's exchange-work function $\mathcal{W}_{\mathrm{J}}(\beta_0 \mid \Delta_{\mathrm{e}}
\mathsf{W}) = \sum_k p_{k, \mathrm{in}}^{(0)} e^{\beta_0 \Delta_{\mathrm{e}} W_k}$. -/
def jarzynskiWorkFn {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔWe : ι → ℝ) : ℝ :=
  workMGF (boltzmannProb β₀ EIn) ΔWe β₀

lemma jarzynskiWorkFn_def {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔWe : ι → ℝ) :
    jarzynskiWorkFn β₀ EIn ΔWe = workMGF (boltzmannProb β₀ EIn) ΔWe β₀ := rfl

/-- Jarzynski's non-thermodynamic average exchange work
$\Delta_{\mathrm{e}} W_{\mathrm{J}} = \sum_k p_{k, \mathrm{in}}^{(0)} \Delta_{\mathrm{e}} W_k$. -/
def jarzynskiAvgExchWork {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔWe : ι → ℝ) : ℝ :=
  ensembleAvg (boltzmannProb β₀ EIn) ΔWe

lemma jarzynskiAvgExchWork_def {ι : Type*} [Fintype ι] (β₀ : ℝ) (EIn ΔWe : ι → ℝ) :
    jarzynskiAvgExchWork β₀ EIn ΔWe = ensembleAvg (boltzmannProb β₀ EIn) ΔWe := rfl

/-- Under the work-energy assumption $\Delta_{\mathrm{e}} W_k = E_{k, \mathrm{in}} -
E_{k, \mathrm{fin}}$ for all $k$ and $\beta_0 \neq 0$, Jarzynski's `jarzynskiWorkFn` equals
$e^{-\beta_0 \Delta \overline{F}}$. -/
theorem jarzynskiWorkFn_eq_of_work_assumption {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) {EIn EFin ΔWe : ι → ℝ}
    (hAssump : ∀ k, ΔWe k = EIn k - EFin k) :
    jarzynskiWorkFn β₀ EIn ΔWe =
      Real.exp (-β₀ * (eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn))) := by
  have heq : ΔWe = fun k ↦ EIn k - EFin k := funext hAssump
  rw [jarzynskiWorkFn_def, heq, ← nonThermoWorkFn_def,
    nonThermoWorkFn_eq_exp_neg_deltaFreeEnergy hβ₀]

/-- Under $\Delta_{\mathrm{e}} W_k = E_{k, \mathrm{in}} - E_{k, \mathrm{fin}}$ and $\beta_0 > 0$,
Jensen's inequality yields $\Delta_{\mathrm{e}} W_{\mathrm{J}} \le -\Delta \overline{F}$. -/
theorem jarzynskiAvgExchWork_le_neg_deltaFreeEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {EIn EFin ΔWe : ι → ℝ}
    (hAssump : ∀ k, ΔWe k = EIn k - EFin k) :
    jarzynskiAvgExchWork β₀ EIn ΔWe ≤
      -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) := by
  have heq : ΔWe = fun k ↦ EIn k - EFin k := funext hAssump
  rw [jarzynskiAvgExchWork_def, heq, ← reducedMacroWork_def]
  exact reducedMacroWork_le_neg_deltaFreeEnergy hβ₀ EIn EFin

/-- Within microstate nonequilibrium thermodynamics, assuming $\Delta_{\mathrm{e}} W_k =
E_{k, \mathrm{in}} - E_{k, \mathrm{fin}} = \Delta W_k$ forces every microstate's cumulative
irreversible work $\Delta_{\mathrm{i}} W_k$, the ensemble-averaged irreversible macrowork
$\Delta_{\mathrm{i}} W$, and $\Delta W - \Delta_{\mathrm{e}} W$ to vanish identically. -/
theorem irrevWork_zero_of_jarzynski_assumption {ι : Type*} [Fintype ι]
    {EIn EFin ΔW ΔWe : ι → ℝ} (pγ : ι → ℝ)
    (hΔW : ∀ k, ΔW k = EIn k - EFin k)
    (hAssump : ∀ k, ΔWe k = EIn k - EFin k) :
    (∀ k, irrevRate (ΔW k) (ΔWe k) = 0) ∧
    ensembleAvg pγ (fun k ↦ irrevRate (ΔW k) (ΔWe k)) = 0 ∧
    ensembleAvg pγ ΔW = ensembleAvg pγ ΔWe := by
  have hEq : ΔW = ΔWe := funext fun k ↦ (hΔW k).trans (hAssump k).symm
  subst hEq
  exact ⟨fun k ↦ irrevRate_self (ΔW k), by simp [ensembleAvg_def], rfl⟩

/-- Strict refutation of the identification $\Delta_{\mathrm{e}} W_{\mathrm{J}} =
\Delta_{\mathrm{e}} W = -R$: in a reversible isothermal process where
$\Delta_{\mathrm{e}} W = -\Delta \overline{F}$ and $\Delta_{\mathrm{e}} W_k = E_{k, \mathrm{in}} -
E_{k, \mathrm{fin}}$ varies across microstates, $\Delta_{\mathrm{e}} W_{\mathrm{J}} <
\Delta_{\mathrm{e}} W$ and $\Delta_{\mathrm{e}} W_{\mathrm{J}} \neq -R$. -/
theorem jarzynskiAvgExchWork_lt_exchWork_of_nonconst {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ ΔWeMacro : ℝ} (hβ₀ : 0 < β₀) {EIn EFin ΔWe : ι → ℝ}
    (hAssump : ∀ k, ΔWe k = EIn k - EFin k)
    (hRev : ΔWeMacro = -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
      eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)))
    (hNonconst : ∃ j k : ι, EIn j - EFin j ≠ EIn k - EFin k) :
    jarzynskiAvgExchWork β₀ EIn ΔWe < ΔWeMacro ∧
      jarzynskiAvgExchWork β₀ EIn ΔWe ≠ -mediumExchWork ΔWeMacro := by
  have heq : ΔWe = fun k ↦ EIn k - EFin k := funext hAssump
  have hlt : jarzynskiAvgExchWork β₀ EIn ΔWe < ΔWeMacro := by
    rw [jarzynskiAvgExchWork_def, heq, ← reducedMacroWork_def, hRev]
    exact reducedMacroWork_lt_neg_deltaFreeEnergy hβ₀ hNonconst
  refine ⟨hlt, ?_⟩
  rw [mediumExchWork_def, neg_neg]
  exact hlt.ne

/-- Concrete two-level quantum-box witness ($E_k(L) = (k + 1)^2 / L^2$ from $L_0 = 1$ to $L_1 = 2$)
demonstrating strict inequality $\Delta_{\mathrm{e}} W_{\mathrm{J}} < -\Delta \overline{F}$ for
every $\beta_0 > 0$. -/
theorem exists_reversible_process_jarzynski_lt {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    let EIn : Fin 2 → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) ^ 2 / 1 ^ 2
    let EFin : Fin 2 → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) ^ 2 / 2 ^ 2
    jarzynskiAvgExchWork β₀ EIn (fun k ↦ EIn k - EFin k) <
      -(eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin) -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn)) := by
  intro EIn EFin
  exact (jarzynskiAvgExchWork_lt_exchWork_of_nonconst hβ₀ (fun _ ↦ rfl) rfl
    ⟨0, 1, by simp [EIn, EFin]; norm_num⟩).1

/-- In free expansion of an isolated system ($\Delta_{\mathrm{e}} W_k = 0$ for all $k$),
`jarzynskiWorkFn` is identically $1$ and therefore disagrees with `nonThermoWorkFn` whenever the
initial and final canonical partition functions differ. -/
theorem jarzynskiWorkFn_freeExpansion_ne_nonThermoWorkFn {ι : Type*} [Fintype ι] [Nonempty ι]
    (β₀ : ℝ) {EIn EFin : ι → ℝ} (hZ : partitionFn β₀ EFin ≠ partitionFn β₀ EIn) :
    jarzynskiWorkFn β₀ EIn 0 = 1 ∧
      jarzynskiWorkFn β₀ EIn 0 ≠ nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) := by
  have hJ : jarzynskiWorkFn β₀ EIn 0 = 1 := by
    rw [jarzynskiWorkFn_def, workMGF_def]
    simp [sum_boltzmannProb_eq_one β₀ EIn]
  refine ⟨hJ, ?_⟩
  rw [hJ, nonThermoWorkFn_eq_partition_ratio]
  intro h1
  have hZpos : (partitionFn β₀ EIn) ≠ 0 := (partitionFn_pos β₀ EIn).ne'
  exact hZ ((div_eq_one_iff_eq hZpos).mp h1.symm)

/-- In free expansion with $\beta_0 > 0$ and strictly decreasing microstate energies
$E_{k, \mathrm{fin}} < E_{k, \mathrm{in}}$ (such as box expansion $L_0 < L_1$), `nonThermoWorkFn`
satisfies $\widehat{\mathcal{W}}(\beta_0) = e^{-\beta_0 \Delta \overline{F}} > 1$ whereas
`jarzynskiWorkFn` equals $1$. -/
theorem freeExpansion_nonThermoWorkFn_gt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {EIn EFin : ι → ℝ} (hE : ∀ k, EFin k < EIn k) :
    1 < nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) ∧
      jarzynskiWorkFn β₀ EIn 0 ≠ nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) := by
  have hZlt : partitionFn β₀ EIn < partitionFn β₀ EFin := by
    rw [partitionFn_def, partitionFn_def]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
      Real.exp_lt_exp.mpr (by nlinarith [hE k])
  have hgt : 1 < nonThermoWorkFn β₀ EIn (fun k ↦ EIn k - EFin k) := by
    rw [nonThermoWorkFn_eq_partition_ratio, one_lt_div (partitionFn_pos β₀ EIn)]
    exact hZlt
  exact ⟨hgt, (jarzynskiWorkFn_freeExpansion_ne_nonThermoWorkFn β₀ hZlt.ne').2⟩

end NonThermoAndWFT

end

end Papers.arxiv_2102_06122
