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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2102_06122.MacroThermodynamics
public import Papers.arxiv_2102_06122.MicroThermodynamics
public import Papers.arxiv_2102_06122.MomentGeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Free Expansion in Macroscopic and Quantum Nonequilibrium Thermodynamics

This module formalizes Section VI and Subsection VII.A of P. D. Gujrati, *A Novel Trick to
Overcome the Phase Space Volume Change and the Use of Hamiltonian Trajectories with an emphasis on
the Free Expansion* (`arXiv:2102.06122v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_06122.idealGasChamberEntropy`, `Papers.arxiv_2102_06122.leftLayerCount`,
  `Papers.arxiv_2102_06122.rightLayerCount`, `Papers.arxiv_2102_06122.freeExpansionWorkRate`,
  `Papers.arxiv_2102_06122.freeExpansion_twoStage_macroWork_eq`,
  `Papers.arxiv_2102_06122.freeExpansion_entropyRate_eq`,
  `Papers.arxiv_2102_06122.isothermal_freeExpansion_work_and_freeEnergy_eq`: two-layer counts,
  two-stage MNEQT free-expansion work, $dS = dW / T$, and isothermal free-energy identity.
- `Papers.arxiv_2102_06122.twoChamberIdealGasEntropy`,
  `Papers.arxiv_2102_06122.twoChamberIdealGasEntropy_eq_fin_at_zero`,
  `Papers.arxiv_2102_06122.freeExpansion_idealGas_entropy_increase`,
  `Papers.arxiv_2102_06122.twoChamberIdealGasEntropy_le_at_zero`,
  `Papers.arxiv_2102_06122.twoChamberIdealGasEntropy_eq_at_zero_iff`: inhomogeneous two-chamber
  ideal-gas entropy, $N \ln 2$ doubling increase, and unique maximization at $\xi = 0$.
- `Papers.arxiv_2102_06122.quantumBoxEnergy`, `Papers.arxiv_2102_06122.quantumBoxPartitionFn`,
  `Papers.arxiv_2102_06122.quantumBoxFreeEnergy`,
  `Papers.arxiv_2102_06122.microPressure_quantumBoxEnergy`,
  `Papers.arxiv_2102_06122.quantumBox_microWork_eq_neg_deltaEnergy`,
  `Papers.arxiv_2102_06122.quantumBox_expWorkAvg_eq_partition_ratio`: 1D quantum-box levels on
  `ℕ+`, micropressure, trajectory microwork, and exact exponential-work partition-ratio identity
  via `tsumPartitionFn`, `eqFreeEnergyFromPartition`, `tsumBoltzmannProb`, and `tsumWorkMGF`.
- `Papers.arxiv_2102_06122.continuumBoxPartitionFn`,
  `Papers.arxiv_2102_06122.continuumBoxFreeEnergy_eq`,
  `Papers.arxiv_2102_06122.continuumBoxAvgEnergy_eq`,
  `Papers.arxiv_2102_06122.twoChamberContinuumAvgEnergy_isothermal_of_eq`,
  `Papers.arxiv_2102_06122.errata_quantumBox_discrete_avgEnergy_gt_continuum`,
  `Papers.arxiv_2102_06122.multiParticleQuantumWork`,
  `Papers.arxiv_2102_06122.quantumFreeExpansion_completeProcess_eq`: Weyl continuum Gaussian
  box, two-chamber isothermal proof, discrete-versus-continuum comparison witness, and $N$-particle
  $\Delta W_N = -\Delta \overline{F}_N = T_0 N \ln 2 > 0$.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- Section VI (`\label{Sec-FreeExpansion-MNEQT}`,
  lines 2085–2218): `idealGasChamberEntropy`, `idealGasChamberEntropy_sub_eq`,
  `idealGasChamberEntropy_sub_pos`, `leftLayerCount`, `rightLayerCount`, `freeExpansionWorkRate`,
  `irrevRate_freeExpansion_macroWork_eq`, `freeExpansion_entropyRate_eq`,
  `freeExpansion_ieq_entropyRate_eq`, `freeExpansion_twoStage_macroWork_eq`,
  `freeExpansion_cumulative_heat_eq_work`, `freeExpansion_cumulative_entropy_eq`,
  `isothermal_freeExpansion_work_and_freeEnergy_eq`, `twoChamberIdealGasEntropy`,
  `twoChamberIdealGasEntropy_eq_fin_at_zero`, `freeExpansion_idealGas_entropy_increase`,
  `twoChamberIdealGasEntropy_lt_at_zero_of_ne`, `twoChamberIdealGasEntropy_le_at_zero`,
  `twoChamberIdealGasEntropy_eq_at_zero_iff`.
- Subsection VII.A (`\label{Sec-QuantumExpansion}`, lines 2221–2394): `quantumBoxEnergy`,
  `quantumBoxEnergy_sub_neg`, `microPressure_quantumBoxEnergy`,
  `microPressure_quantumBoxEnergy_pos`, `quantumBox_microWork_eq_neg_deltaEnergy`,
  `quantumBox_microWork_pos`, `quantumBox_netMicroWork_eq`,
  `quantumBox_tsumEnsembleAvg_pressure_eq`, `quantumBox_quenched_macroWork_pos`,
  `quantumBoxPartitionFn`, `quantumBoxPartitionFn_eq_tsum`, `quantumBoxFreeEnergy`,
  `quantumBoxFreeEnergy_eq`, `summable_quantumBoxBoltzmann`,
  `summable_quantumBoxEnergy_mul_boltzmann`, `quantumBoxPartitionFn_pos`,
  `quantumBox_expWorkAvg_eq_partition_ratio`, `continuumBoxPartitionFn`,
  `continuumBoxPartitionFn_eq`, `continuumBoxFreeEnergy`, `continuumBoxFreeEnergy_eq`,
  `continuumBoxAvgEnergy_eq`, `twoChamberContinuumPartitionFn`, `twoChamberContinuumAvgEnergy`,
  `twoChamberContinuumAvgEnergy_isothermal_of_eq`,
  `twoChamberContinuumAvgEnergy_isothermal_of_forall_xi`, `quantumBoxDiscreteAvgEnergy`,
  `quantumBoxDiscreteAvgEnergy_eq_div`, `errata_quantumBox_discrete_avgEnergy_gt_continuum`,
  `multiParticleQuantumWork`, `multiParticleQuantumWork_pos`, `nParticleQuantumMacroWork`,
  `nParticleContinuumFreeEnergyChange`, `nParticleContinuumFreeEnergyChange_eq`,
  `quantumFreeExpansion_completeProcess_eq`.

## Formalization Notes

In Subsection VII.A (lines 2262–2272 of `arXiv:2102.06122v1`), after writing $Z(\beta, l) =
\sum_k e^{-\beta E_k(l)}$ with $E_k(l) = k^2 / l^2$ ($k \in \mathbb{N}_+$), the text states
$\overline{F} = -(T/2) \ln(\pi T l^2 / 4)$ and $E = 1 / (2\beta)$ independent of $l$. Those closed
forms hold for the high-temperature Weyl continuum integral $\int_0^\infty e^{-\beta x^2 / l^2}\,dx
= \frac{l}{2}\sqrt{\pi / \beta}$ (`continuumBoxFreeEnergy_eq`, `continuumBoxAvgEnergy_eq`), whereas
for the discrete sum on $\mathbb{N}_+$ every mode has $E_k(L) \ge 1 / L^2$ with strict inequality
for $k \ge 2$, yielding $E_{\mathrm{disc}}(\beta, L) > 1 / L^2$, $E_{\mathrm{disc}}(1, 1) > 1/2$,
and $E_{\mathrm{disc}}(1, 1/2) \neq E_{\mathrm{disc}}(1, 2)$
(`errata_quantumBox_discrete_avgEnergy_gt_continuum`).
-/

@[expose] public section

namespace Papers.arxiv_2102_06122

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Set Filter

/-! ### 1. Macroscopic free expansion in the MNEQT -/

section MacroFreeExpansion

/-- Configurational entropy $S(N, V) = N \ln(e V / N)$ of an $N$-particle ideal gas in volume $V$
at fixed temperature. -/
def idealGasChamberEntropy (N V : ℝ) : ℝ := N * Real.log (Real.exp 1 * V / N)
lemma idealGasChamberEntropy_def (N V : ℝ) :
    idealGasChamberEntropy N V = N * Real.log (Real.exp 1 * V / N) := rfl

/-- Volume-ratio identity $S(N, V_{\mathrm{fin}}) - S(N, V_{\mathrm{in}}) =
N \ln(V_{\mathrm{fin}} / V_{\mathrm{in}})$ for $N, V_{\mathrm{in}}, V_{\mathrm{fin}} > 0$. -/
theorem idealGasChamberEntropy_sub_eq {N VIn VFin : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hVFin : 0 < VFin) :
    idealGasChamberEntropy N VFin - idealGasChamberEntropy N VIn = N * Real.log (VFin / VIn) := by
  have he : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
  have h1 : Real.exp 1 * VFin / N ≠ 0 := div_ne_zero (mul_ne_zero he hVFin.ne') hN.ne'
  have h2 : Real.exp 1 * VIn / N ≠ 0 := div_ne_zero (mul_ne_zero he hVIn.ne') hN.ne'
  rw [idealGasChamberEntropy_def, idealGasChamberEntropy_def, ← mul_sub, ← Real.log_div h1 h2]
  congr 2; have := hN.ne'; field_simp

/-- Strict increase of `idealGasChamberEntropy` under expansion $0 < V_{\mathrm{in}} <
V_{\mathrm{fin}}$ for $N > 0$. -/
theorem idealGasChamberEntropy_sub_pos {N VIn VFin : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hExp : VIn < VFin) :
    0 < idealGasChamberEntropy N VFin - idealGasChamberEntropy N VIn := by
  rw [idealGasChamberEntropy_sub_eq hN hVIn (hVIn.trans hExp)]
  exact mul_pos hN (Real.log_pos ((one_lt_div hVIn).mpr hExp))

/-- Left-layer particle count $N_{\mathrm{L}} = (N + \xi) / 2$ for $\xi = N_{\mathrm{L}} -
N_{\mathrm{R}}$. -/
def leftLayerCount (N ξ : ℝ) : ℝ := (N + ξ) / 2
lemma leftLayerCount_def (N ξ : ℝ) : leftLayerCount N ξ = (N + ξ) / 2 := rfl

/-- Right-layer particle count $N_{\mathrm{R}} = (N - \xi) / 2$ for $\xi = N_{\mathrm{L}} -
N_{\mathrm{R}}$. -/
def rightLayerCount (N ξ : ℝ) : ℝ := (N - ξ) / 2
lemma rightLayerCount_def (N ξ : ℝ) : rightLayerCount N ξ = (N - ξ) / 2 := rfl

/-- Particle conservation $N_{\mathrm{L}} + N_{\mathrm{R}} = N$. -/
@[simp, grind =] theorem leftLayerCount_add_rightLayerCount (N ξ : ℝ) :
    leftLayerCount N ξ + rightLayerCount N ξ = N := by
  rw [leftLayerCount_def, rightLayerCount_def]; ring

/-- Internal imbalance recovery $N_{\mathrm{L}} - N_{\mathrm{R}} = \xi$. -/
@[simp, grind =] theorem leftLayerCount_sub_rightLayerCount (N ξ : ℝ) :
    leftLayerCount N ξ - rightLayerCount N ξ = ξ := by
  rw [leftLayerCount_def, rightLayerCount_def]; ring

/-- Initially at $\xi = N$, all $N$ particles occupy the left layer. -/
@[simp, grind =] theorem leftLayerCount_self (N : ℝ) : leftLayerCount N N = N := by
  rw [leftLayerCount_def]; ring

/-- Initially at $\xi = N$, the right layer contains zero particles. -/
@[simp, grind =] theorem rightLayerCount_self (N : ℝ) : rightLayerCount N N = 0 := by
  rw [rightLayerCount_def]; ring

/-- At equilibrium ($\xi = 0$), the left layer contains $N / 2$ particles. -/
@[simp, grind =] theorem leftLayerCount_zero (N : ℝ) : leftLayerCount N 0 = N / 2 := by
  rw [leftLayerCount_def]; ring

/-- At equilibrium ($\xi = 0$), the right layer contains $N / 2$ particles. -/
@[simp, grind =] theorem rightLayerCount_zero (N : ℝ) : rightLayerCount N 0 = N / 2 := by
  rw [rightLayerCount_def]; ring

/-- Positivity of `leftLayerCount N ξ` when $-N < \xi$. -/
theorem leftLayerCount_pos {N ξ : ℝ} (hξ : -N < ξ) : 0 < leftLayerCount N ξ := by
  rw [leftLayerCount_def]; linarith

/-- Positivity of `rightLayerCount N ξ` when $\xi < N$. -/
theorem rightLayerCount_pos {N ξ : ℝ} (hξ : ξ < N) : 0 < rightLayerCount N ξ := by
  rw [rightLayerCount_def]; linarith

/-- Macroscopic free-expansion work rate $dW = P V' + A \xi'$. -/
def freeExpansionWorkRate (P V' A ξ' : ℝ) : ℝ := P * V' + A * ξ'
lemma freeExpansionWorkRate_def (P V' A ξ' : ℝ) :
    freeExpansionWorkRate P V' A ξ' = P * V' + A * ξ' := rfl

/-- When the front reaches the wall ($V' = 0$), `freeExpansionWorkRate` reduces to $A \xi'$. -/
@[simp, grind =] theorem freeExpansionWorkRate_zero_vol (P A ξ' : ℝ) :
    freeExpansionWorkRate P 0 A ξ' = A * ξ' := by rw [freeExpansionWorkRate_def]; ring

/-- Against vacuum pressure $P_0 = 0$, exchange macrowork vanishes and irreversible macrowork
equals `freeExpansionWorkRate`. -/
theorem irrevRate_freeExpansion_macroWork_eq (S : ℝ × ℝ × ℝ → ℝ) (E V ξ V' ξ' : ℝ) :
    miMacroWorkRate (pressureForce 0) V' = 0 ∧
      irrevRate (siMacroWorkRate S E V ξ V' ξ') (miMacroWorkRate (pressureForce 0) V') =
        freeExpansionWorkRate (ieqPressure S E V ξ) V' (ieqScalarAffinity S E V ξ) ξ' := by
  refine ⟨by simp [miMacroWorkRate_singleIV_eq], ?_⟩
  rw [irrevRate_macroWork_singleIV_eq, freeExpansionWorkRate_def]; ring

/-- Infinitesimal isoenergetic entropy-work identity $dS = dW / T$ for $E' = 0$ and $T \neq 0$. -/
theorem freeExpansion_entropyRate_eq {T dS dW : ℝ} (hT : T ≠ 0) (hIsoE : 0 = T * dS - dW) :
    dS = dW / T := by rw [eq_div_iff hT]; linarith

/-- Along an isoenergetic internal-equilibrium state trajectory $(E_0, V(t), \xi(t))$ with nonzero
inverse temperature, $S'(t) = (P(t) V'(t) + A(t) \xi'(t)) / T(t)$. -/
theorem freeExpansion_ieq_entropyRate_eq {S : ℝ × ℝ × ℝ → ℝ} {E V ξ : ℝ → ℝ}
    {S' V' ξ' t : ℝ} (hS : DifferentiableAt ℝ S (E t, V t, ξ t))
    (hE : HasDerivAt E 0 t) (hV : HasDerivAt V V' t) (hξ : HasDerivAt ξ ξ' t)
    (hS' : HasDerivAt (fun s ↦ S (E s, V s, ξ s)) S' t)
    (hβ : ieqInvTemp S (E t) (V t) (ξ t) ≠ 0) :
    S' = freeExpansionWorkRate (ieqPressure S (E t) (V t) (ξ t)) V'
      (ieqScalarAffinity S (E t) (V t) (ξ t)) ξ' / ieqTemp S (E t) (V t) (ξ t) := by
  have hFirst := ieq_siFirstLaw hS hE hV hξ hS' hβ
  rw [siMacroHeatRate_def, siMacroWorkRate_singleIV_eq, ← freeExpansionWorkRate_def] at hFirst
  have hT : ieqTemp S (E t) (V t) (ξ t) ≠ 0 := fun h0 ↦ by
    have hmul := ieqTemp_mul_ieqInvTemp hβ
    rw [h0, zero_mul] at hmul; exact one_ne_zero hmul.symm
  exact freeExpansion_entropyRate_eq hT hFirst

/-- Two-stage cumulative macrowork decomposition over $[0, \tau_{\mathrm{eq}}]$ when $V' = 0$ on
$[t', \tau_{\mathrm{eq}}]$: $\int_0^{\tau_{\mathrm{eq}}} (P V' + A \xi')\,dt =
\int_0^{t'} (P V' + A \xi')\,dt + \int_{t'}^{\tau_{\mathrm{eq}}} A \xi'\,dt$. -/
theorem freeExpansion_twoStage_macroWork_eq {P V' A ξ' : ℝ → ℝ} {t' τeq : ℝ}
    (hStage1 : IntervalIntegrable (fun t ↦ P t * V' t + A t * ξ' t) volume 0 t')
    (hStage2 : IntervalIntegrable (fun t ↦ A t * ξ' t) volume t' τeq)
    (hV' : ∀ t ∈ uIcc t' τeq, V' t = 0) :
    (∫ t in (0 : ℝ)..τeq, (P t * V' t + A t * ξ' t)) =
      (∫ t in (0 : ℝ)..t', (P t * V' t + A t * ξ' t)) + ∫ t in t'..τeq, A t * ξ' t := by
  have hEq2 : EqOn (fun t ↦ P t * V' t + A t * ξ' t) (fun t ↦ A t * ξ' t) (uIcc t' τeq) :=
    fun t ht ↦ by dsimp only; rw [hV' t ht, mul_zero, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals hStage1
    (hStage2.congr (hEq2.symm.mono uIoc_subset_uIcc)), intervalIntegral.integral_congr hEq2]

/-- Cumulative equality $\Delta Q = \Delta W = \Delta_{\mathrm{i}} W$ for an isoenergetic free
expansion ($0 = dQ - dW$, $d_{\mathrm{e}} W = 0$) with integrable heat and work rates. -/
theorem freeExpansion_cumulative_heat_eq_work {dQ dW : ℝ → ℝ} {τeq : ℝ}
    (hIsoE : ∀ t ∈ uIcc (0 : ℝ) τeq, 0 = dQ t - dW t)
    (hdQ_int : IntervalIntegrable dQ volume 0 τeq)
    (hdW_int : IntervalIntegrable dW volume 0 τeq) :
    (∫ t in (0 : ℝ)..τeq, dQ t) = (∫ t in (0 : ℝ)..τeq, dW t) ∧
      (∫ t in (0 : ℝ)..τeq, irrevRate (dW t) 0) =
        irrevRate (∫ t in (0 : ℝ)..τeq, dW t) 0 ∧
      (∫ t in (0 : ℝ)..τeq, irrevRate (dW t) 0) = ∫ t in (0 : ℝ)..τeq, dW t := by
  have hSub : (∫ t in (0 : ℝ)..τeq, (dQ t - dW t)) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ (hIsoE t ht).symm,
      intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_sub hdQ_int hdW_int] at hSub
  have hIrrev : (∫ t in (0 : ℝ)..τeq, irrevRate (dW t) 0) =
      irrevRate (∫ t in (0 : ℝ)..τeq, dW t) 0 := by
    have h := cumulative_irrevRate_eq hdW_int (intervalIntegrable_const (c := (0 : ℝ)))
    rwa [intervalIntegral.integral_zero] at h
  exact ⟨sub_eq_zero.mp hSub, hIrrev, hIrrev.trans (irrevRate_zero_right _)⟩

/-- Cumulative entropy change $\Delta S = \int_0^{\tau_{\mathrm{eq}}} (dW(t) / T(t))\,dt =
S(\tau_{\mathrm{eq}}) - S(0)$ along an isoenergetic free expansion. -/
theorem freeExpansion_cumulative_entropy_eq {S S' T dW : ℝ → ℝ} {τeq : ℝ}
    (hS : ∀ t ∈ uIcc (0 : ℝ) τeq, HasDerivAt S (S' t) t)
    (hT : ∀ t ∈ uIcc (0 : ℝ) τeq, T t ≠ 0)
    (hIsoE : ∀ t ∈ uIcc (0 : ℝ) τeq, 0 = T t * S' t - dW t)
    (hInt : IntervalIntegrable (fun t ↦ dW t / T t) volume 0 τeq) :
    (∫ t in (0 : ℝ)..τeq, dW t / T t) = S τeq - S 0 := by
  have hEq : EqOn (fun t ↦ dW t / T t) S' (uIcc (0 : ℝ) τeq) :=
    fun t ht ↦ (freeExpansion_entropyRate_eq (hT t ht) (hIsoE t ht)).symm
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hS (hInt.congr (hEq.mono uIoc_subset_uIcc))]

/-- Isothermal isoenergetic free expansion ($E(t) = E_0$, $T(t) = T_0$, $d_{\mathrm{e}} W = 0$):
$\Delta W = \Delta_{\mathrm{i}} W = T_0 (S_{\mathrm{fin}} - S_{\mathrm{in}}) =
-\Delta \overline{F}$. -/
theorem isothermal_freeExpansion_work_and_freeEnergy_eq {S S' dW : ℝ → ℝ} {E₀ T₀ τeq : ℝ}
    (hS : ∀ t ∈ uIcc (0 : ℝ) τeq, HasDerivAt S (S' t) t)
    (hIsoE : ∀ t ∈ uIcc (0 : ℝ) τeq, 0 = T₀ * S' t - dW t)
    (hdW_int : IntervalIntegrable dW volume 0 τeq) :
    (∫ t in (0 : ℝ)..τeq, dW t) = (∫ t in (0 : ℝ)..τeq, irrevRate (dW t) 0) ∧
      (∫ t in (0 : ℝ)..τeq, dW t) = T₀ * (S τeq - S 0) ∧
      -(helmholtzFreeEnergy E₀ T₀ (S τeq) - helmholtzFreeEnergy E₀ T₀ (S 0)) =
        T₀ * (S τeq - S 0) ∧
      dissipatedMacroWork (mediumExchWork 0)
          (helmholtzFreeEnergy E₀ T₀ (S τeq) - helmholtzFreeEnergy E₀ T₀ (S 0)) =
        T₀ * (S τeq - S 0) := by
  have hW_F := isothermal_cumulative_macroWork_eq (E := fun _ ↦ E₀) (E' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivAt_const t E₀) hS hIsoE hdW_int
  have hF_diff : -(helmholtzFreeEnergy E₀ T₀ (S τeq) - helmholtzFreeEnergy E₀ T₀ (S 0)) =
      T₀ * (S τeq - S 0) := by rw [helmholtzFreeEnergy_def, helmholtzFreeEnergy_def]; ring
  have hIrrev : (∫ t in (0 : ℝ)..τeq, irrevRate (dW t) 0) = ∫ t in (0 : ℝ)..τeq, dW t :=
    intervalIntegral.integral_congr fun t _ ↦ irrevRate_zero_right (dW t)
  refine ⟨hIrrev.symm, hW_F.trans hF_diff, hF_diff, ?_⟩
  rw [dissipatedMacroWork_def, mediumExchWork_def, neg_zero, zero_sub, hF_diff]

/-! ### 2. Two-chamber inhomogeneous ideal-gas entropy during expansion -/

/-- Two-chamber ideal-gas entropy $S(N, V_{\mathrm{in}}, V, \xi) = N_{\mathrm{L}} \ln(e
V_{\mathrm{in}} / N_{\mathrm{L}}) + N_{\mathrm{R}} \ln(e (V - V_{\mathrm{in}}) / N_{\mathrm{R}})$.
-/
def twoChamberIdealGasEntropy (N VIn V ξ : ℝ) : ℝ :=
  leftLayerCount N ξ * Real.log (Real.exp 1 * VIn / leftLayerCount N ξ) +
    rightLayerCount N ξ * Real.log (Real.exp 1 * (V - VIn) / rightLayerCount N ξ)

lemma twoChamberIdealGasEntropy_def (N VIn V ξ : ℝ) :
    twoChamberIdealGasEntropy N VIn V ξ =
      leftLayerCount N ξ * Real.log (Real.exp 1 * VIn / leftLayerCount N ξ) +
        rightLayerCount N ξ * Real.log (Real.exp 1 * (V - VIn) / rightLayerCount N ξ) := rfl

/-- Sum-of-chambers form of `twoChamberIdealGasEntropy`. -/
theorem twoChamberIdealGasEntropy_eq_add_chamber (N VIn V ξ : ℝ) :
    twoChamberIdealGasEntropy N VIn V ξ =
      idealGasChamberEntropy (leftLayerCount N ξ) VIn +
        idealGasChamberEntropy (rightLayerCount N ξ) (V - VIn) := rfl

/-- Initially at $\xi = N$, `twoChamberIdealGasEntropy` equals `idealGasChamberEntropy N VIn`. -/
@[simp, grind =] theorem twoChamberIdealGasEntropy_at_init (N VIn V : ℝ) :
    twoChamberIdealGasEntropy N VIn V N = idealGasChamberEntropy N VIn := by
  simp [twoChamberIdealGasEntropy_def, idealGasChamberEntropy_def]

/-- At $V = 2 V_{\mathrm{in}}$ and $\xi = 0$, `twoChamberIdealGasEntropy` equals
`idealGasChamberEntropy N (2 * VIn)`. -/
theorem twoChamberIdealGasEntropy_eq_fin_at_zero (N VIn : ℝ) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) 0 = idealGasChamberEntropy N (2 * VIn) := by
  rw [twoChamberIdealGasEntropy_def, idealGasChamberEntropy_def, leftLayerCount_zero,
    rightLayerCount_zero]
  have hsub : 2 * VIn - VIn = VIn := by ring
  have hdiv : Real.exp 1 * VIn / (N / 2) = Real.exp 1 * (2 * VIn) / N := by ring
  rw [hsub, hdiv]; ring

/-- Doubling-volume ideal-gas free-expansion entropy increase: for $N, V_{\mathrm{in}} > 0$,
$S_{\mathrm{fin}} - S_{\mathrm{in}} = N \ln 2 > 0$. -/
theorem freeExpansion_idealGas_entropy_increase {N VIn : ℝ} (hN : 0 < N) (hVIn : 0 < VIn) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) 0 - idealGasChamberEntropy N VIn =
      N * Real.log 2 ∧
      0 < twoChamberIdealGasEntropy N VIn (2 * VIn) 0 - idealGasChamberEntropy N VIn := by
  rw [twoChamberIdealGasEntropy_eq_fin_at_zero]
  have hEq : idealGasChamberEntropy N (2 * VIn) - idealGasChamberEntropy N VIn =
      N * Real.log 2 := by
    rw [idealGasChamberEntropy_sub_eq hN hVIn (by linarith), mul_div_cancel_right₀ 2 hVIn.ne']
  exact ⟨hEq, hEq ▸ mul_pos hN (Real.log_pos one_lt_two)⟩

private lemma twoChamberIdealGasEntropy_diff_at_zero {N VIn ξ : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hξ : ξ ∈ Ioo (-N) N) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) ξ - twoChamberIdealGasEntropy N VIn (2 * VIn) 0 =
      leftLayerCount N ξ * Real.log ((N / 2) / leftLayerCount N ξ) +
        rightLayerCount N ξ * Real.log ((N / 2) / rightLayerCount N ξ) := by
  have hL : 0 < leftLayerCount N ξ := leftLayerCount_pos hξ.1
  have hR : 0 < rightLayerCount N ξ := rightLayerCount_pos hξ.2
  have heV : 0 < Real.exp 1 * VIn := mul_pos (Real.exp_pos 1) hVIn
  have h2V : 2 * VIn - VIn = VIn := by ring
  rw [twoChamberIdealGasEntropy_eq_fin_at_zero, twoChamberIdealGasEntropy_def,
    idealGasChamberEntropy_def, h2V]
  have h1 : Real.log (Real.exp 1 * VIn / leftLayerCount N ξ) -
      Real.log (Real.exp 1 * (2 * VIn) / N) = Real.log ((N / 2) / leftLayerCount N ξ) := by
    rw [← Real.log_div (div_pos heV hL).ne' (by positivity)]
    congr 1; have := heV.ne'; have := hL.ne'; have := hN.ne'; field_simp
  have h2 : Real.log (Real.exp 1 * VIn / rightLayerCount N ξ) -
      Real.log (Real.exp 1 * (2 * VIn) / N) = Real.log ((N / 2) / rightLayerCount N ξ) := by
    rw [← Real.log_div (div_pos heV hR).ne' (by positivity)]
    congr 1; have := heV.ne'; have := hR.ne'; have := hN.ne'; field_simp
  rw [← h1, ← h2]
  conv_lhs => rw [show N * Real.log (Real.exp 1 * (2 * VIn) / N) =
    (leftLayerCount N ξ + rightLayerCount N ξ) * Real.log (Real.exp 1 * (2 * VIn) / N) by
      rw [leftLayerCount_add_rightLayerCount]]
  ring

/-- Strict entropy maximization at $\xi = 0$: for $V = 2 V_{\mathrm{in}} > 0$, $N > 0$, and any
nonzero $\xi \in (-N, N)$, `twoChamberIdealGasEntropy` is strictly smaller than at $\xi = 0$. -/
theorem twoChamberIdealGasEntropy_lt_at_zero_of_ne {N VIn ξ : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hξ : ξ ∈ Ioo (-N) N) (hne : ξ ≠ 0) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) ξ <
      twoChamberIdealGasEntropy N VIn (2 * VIn) 0 := by
  have hL : 0 < leftLayerCount N ξ := leftLayerCount_pos hξ.1
  have hR : 0 < rightLayerCount N ξ := rightLayerCount_pos hξ.2
  have hRatioNe : (N / 2) / leftLayerCount N ξ ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hL.ne', leftLayerCount_def]; intro h; apply hne; linarith
  have hMulL := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos (half_pos hN) hL) hRatioNe) hL
  have hMulR := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (half_pos hN) hR)) hR.le
  have hSimpL : leftLayerCount N ξ * ((N / 2) / leftLayerCount N ξ - 1) =
      N / 2 - leftLayerCount N ξ := by have := hL.ne'; field_simp
  have hSimpR : rightLayerCount N ξ * ((N / 2) / rightLayerCount N ξ - 1) =
      N / 2 - rightLayerCount N ξ := by have := hR.ne'; field_simp
  linarith [twoChamberIdealGasEntropy_diff_at_zero hN hVIn hξ,
    leftLayerCount_add_rightLayerCount N ξ]

/-- At $V = 2 V_{\mathrm{in}} > 0$ and $N > 0$, `twoChamberIdealGasEntropy` is bounded above by
its equilibrium value at $\xi = 0$ across $\xi \in (-N, N)$. -/
theorem twoChamberIdealGasEntropy_le_at_zero {N VIn ξ : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hξ : ξ ∈ Ioo (-N) N) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) ξ ≤
      twoChamberIdealGasEntropy N VIn (2 * VIn) 0 := by
  rcases eq_or_ne ξ 0 with rfl | hne
  · exact le_rfl
  · exact (twoChamberIdealGasEntropy_lt_at_zero_of_ne hN hVIn hξ hne).le

/-- Unique attainment of the equilibrium entropy maximum at $\xi = 0$ on $(-N, N)$. -/
theorem twoChamberIdealGasEntropy_eq_at_zero_iff {N VIn ξ : ℝ}
    (hN : 0 < N) (hVIn : 0 < VIn) (hξ : ξ ∈ Ioo (-N) N) :
    twoChamberIdealGasEntropy N VIn (2 * VIn) ξ =
      twoChamberIdealGasEntropy N VIn (2 * VIn) 0 ↔ ξ = 0 :=
  ⟨fun hEq ↦ by_contra fun hne ↦
    (twoChamberIdealGasEntropy_lt_at_zero_of_ne hN hVIn hξ hne).ne hEq, fun h0 ↦ by rw [h0]⟩

end MacroFreeExpansion

/-! ### 3. Single-particle 1D quantum box: microenergies, micropressures, and microworks -/

section QuantumBoxSingleParticle

/-- Eigenenergy $E_k(L) = k^2 / L^2$ of mode $k \in \mathbb{N}_+$ in a 1D box of length $L$. -/
def quantumBoxEnergy (k : ℕ+) (L : ℝ) : ℝ := (k : ℝ) ^ 2 / L ^ 2
lemma quantumBoxEnergy_def (k : ℕ+) (L : ℝ) : quantumBoxEnergy k L = (k : ℝ) ^ 2 / L ^ 2 := rfl

/-- Positivity of `quantumBoxEnergy k L` for every $k \in \mathbb{N}_+$ and $L \neq 0$. -/
theorem quantumBoxEnergy_pos (k : ℕ+) {L : ℝ} (hL : L ≠ 0) : 0 < quantumBoxEnergy k L := by
  rw [quantumBoxEnergy_def]
  exact div_pos (pow_pos (Nat.cast_pos.mpr k.pos) 2) (sq_pos_of_ne_zero hL)

/-- Strict decrease $\Delta E_k = E_k(L) - E_k(L_{\mathrm{in}}) < 0$ for $0 < L_{\mathrm{in}} < L$.
-/
theorem quantumBoxEnergy_sub_neg {LIn L : ℝ} (hLIn : 0 < LIn) (hExp : LIn < L) (k : ℕ+) :
    quantumBoxEnergy k L - quantumBoxEnergy k LIn < 0 := by
  rw [quantumBoxEnergy_def, quantumBoxEnergy_def, sub_neg]
  exact div_lt_div_of_pos_left (pow_pos (Nat.cast_pos.mpr k.pos) 2) (pow_pos hLIn 2)
    (pow_lt_pow_left₀ hExp hLIn.le two_ne_zero)

/-- Derivative $\partial E_k / \partial L = -2 E_k(L) / L$ of `quantumBoxEnergy k` at $L \neq 0$.
-/
theorem hasDerivAt_quantumBoxEnergy (k : ℕ+) {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt (quantumBoxEnergy k) (-(2 * quantumBoxEnergy k L / L)) L := by
  change HasDerivAt (fun x : ℝ ↦ (k : ℝ) ^ 2 / x ^ 2) _ L
  convert (hasDerivAt_const L ((k : ℝ) ^ 2)).div (hasDerivAt_pow 2 L) (pow_ne_zero 2 hL) using 1
  rw [quantumBoxEnergy_def]; field_simp; ring

/-- Micropressure $P_k(L) = -\partial E_k / \partial L = 2 E_k(L) / L$ for $L \neq 0$. -/
theorem microPressure_quantumBoxEnergy (k : ℕ+) {L : ℝ} (hL : L ≠ 0) :
    microPressure (quantumBoxEnergy k) L = 2 * quantumBoxEnergy k L / L := by
  rw [microPressure_def, (hasDerivAt_quantumBoxEnergy k hL).deriv, neg_neg]

/-- Strict positivity $P_k(L) > 0$ of the quantum-box micropressure for $L > 0$. -/
theorem microPressure_quantumBoxEnergy_pos (k : ℕ+) {L : ℝ} (hL : 0 < L) :
    0 < microPressure (quantumBoxEnergy k) L := by
  rw [microPressure_quantumBoxEnergy k hL.ne']
  exact div_pos (mul_pos zero_lt_two (quantumBoxEnergy_pos k hL.ne')) hL

/-- Cumulative microwork $\int_{L_{\mathrm{in}}}^{L_{\mathrm{fin}}} P_k(L)\,dL =
E_k(L_{\mathrm{in}}) - E_k(L_{\mathrm{fin}})$ for $L_{\mathrm{in}}, L_{\mathrm{fin}} > 0$. -/
theorem quantumBox_microWork_eq_neg_deltaEnergy {LIn LFin : ℝ}
    (hLIn : 0 < LIn) (hLFin : 0 < LFin) (k : ℕ+) :
    (∫ L in LIn..LFin, microPressure (quantumBoxEnergy k) L) =
      quantumBoxEnergy k LIn - quantumBoxEnergy k LFin := by
  have hPos : ∀ L ∈ uIcc LIn LFin, 0 < L :=
    fun L hmem ↦ lt_of_lt_of_le (lt_min hLIn hLFin) hmem.1
  have hDeriv : ∀ L ∈ uIcc LIn LFin,
      HasDerivAt (fun x ↦ -quantumBoxEnergy k x) (microPressure (quantumBoxEnergy k) L) L := by
    intro L hmem
    have hd := (hasDerivAt_quantumBoxEnergy k (hPos L hmem).ne').fun_neg
    rwa [neg_neg, ← microPressure_quantumBoxEnergy k (hPos L hmem).ne'] at hd
  have hEq : EqOn (microPressure (quantumBoxEnergy k))
      (fun L ↦ 2 * ((k : ℝ) ^ 2 / L ^ 2) / L) (uIcc LIn LFin) := fun L hmem ↦ by
    dsimp only; rw [microPressure_quantumBoxEnergy k (hPos L hmem).ne', quantumBoxEnergy_def]
  have hCont : ContinuousOn (fun L : ℝ ↦ 2 * ((k : ℝ) ^ 2 / L ^ 2) / L) (uIcc LIn LFin) :=
    (continuousOn_const.mul (continuousOn_const.div (ContinuousOn.pow continuousOn_id 2)
      fun L hmem ↦ pow_ne_zero 2 (hPos L hmem).ne')).div continuousOn_id
      fun L hmem ↦ (hPos L hmem).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hCont.intervalIntegrable.congr (hEq.symm.mono uIoc_subset_uIcc))]; ring

/-- Strict positivity $\Delta W_k = \int_{L_{\mathrm{in}}}^{L_{\mathrm{fin}}} P_k(L)\,dL > 0$ for
$0 < L_{\mathrm{in}} < L_{\mathrm{fin}}$. -/
theorem quantumBox_microWork_pos {LIn LFin : ℝ}
    (hLIn : 0 < LIn) (hExp : LIn < LFin) (k : ℕ+) :
    0 < ∫ L in LIn..LFin, microPressure (quantumBoxEnergy k) L := by
  rw [quantumBox_microWork_eq_neg_deltaEnergy hLIn (hLIn.trans hExp) k]
  linarith [quantumBoxEnergy_sub_neg hLIn hExp k]

/-- Along any differentiable protocol $L(t) > 0$ on $[t_0, t_1]$ with integrable $L'$,
`netMicroWork` equals $\int_{L(t_0)}^{L(t_1)} P_k(L)\,dL = E_k(L(t_0)) - E_k(L(t_1))$. -/
theorem quantumBox_netMicroWork_eq {LPath : ℝ → ℝ} {t₀ t₁ : ℝ} (k : ℕ+)
    (hDiff : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ LPath t)
    (hPos : ∀ t ∈ uIcc t₀ t₁, 0 < LPath t)
    (hVel : IntervalIntegrable (deriv LPath) volume t₀ t₁) :
    netMicroWork (quantumBoxEnergy k) LPath t₀ t₁ =
        (∫ L in LPath t₀..LPath t₁, microPressure (quantumBoxEnergy k) L) ∧
      netMicroWork (quantumBoxEnergy k) LPath t₀ t₁ =
        quantumBoxEnergy k (LPath t₀) - quantumBoxEnergy k (LPath t₁) := by
  have hEDiff : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ (quantumBoxEnergy k) (LPath t) :=
    fun t ht ↦ (hasDerivAt_quantumBoxEnergy k (hPos t ht).ne').differentiableAt
  have hRateEq : EqOn
      (fun t ↦ genMicroWorkRate (quantumBoxEnergy k) (LPath t) (deriv LPath t))
      (fun t ↦ (2 * ((k : ℝ) ^ 2 / (LPath t) ^ 2) / LPath t) * deriv LPath t) (uIcc t₀ t₁) := by
    intro t ht; dsimp only
    have hc : HasDerivAt (fun s ↦ quantumBoxEnergy k (LPath s))
        (-(2 * quantumBoxEnergy k (LPath t) / LPath t) * deriv LPath t) t :=
      (hasDerivAt_quantumBoxEnergy k (hPos t ht).ne').comp t (hDiff t ht).hasDerivAt
    rw [genMicroWorkRate_eq_neg_deriv (hEDiff t ht) (hDiff t ht).hasDerivAt, hc.deriv,
      quantumBoxEnergy_def]; ring
  have hLCont : ContinuousOn LPath (uIcc t₀ t₁) :=
    fun t ht ↦ (hDiff t ht).continuousAt.continuousWithinAt
  have hFactorCont : ContinuousOn
      (fun t ↦ 2 * ((k : ℝ) ^ 2 / (LPath t) ^ 2) / LPath t) (uIcc t₀ t₁) :=
    (continuousOn_const.mul (continuousOn_const.div (hLCont.pow 2)
      fun t ht ↦ pow_ne_zero 2 (hPos t ht).ne')).div hLCont fun t ht ↦ (hPos t ht).ne'
  have hSub := netMicroWork_eq_sub hEDiff hDiff
    ((hVel.continuousOn_mul hFactorCont).congr (hRateEq.symm.mono uIoc_subset_uIcc))
  have hIntP := quantumBox_microWork_eq_neg_deltaEnergy
    (hPos t₀ left_mem_uIcc) (hPos t₁ right_mem_uIcc) k
  exact ⟨hSub.trans hIntP.symm, hSub⟩

/-- Ensemble-average equation of state $P = \sum_k p_k P_k = 2 E / L$ for summable weighted
quantum-box microenergies at $L \neq 0$. -/
theorem quantumBox_tsumEnsembleAvg_pressure_eq {p : ℕ+ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hSum : Summable (fun k : ℕ+ ↦ p k * quantumBoxEnergy k L)) :
    Summable (fun k : ℕ+ ↦ p k * microPressure (quantumBoxEnergy k) L) ∧
      tsumEnsembleAvg p (fun k ↦ microPressure (quantumBoxEnergy k) L) =
        2 * tsumEnsembleAvg p (fun k ↦ quantumBoxEnergy k L) / L := by
  have hTerm : (fun k : ℕ+ ↦ p k * microPressure (quantumBoxEnergy k) L) =
      fun k : ℕ+ ↦ (2 / L) * (p k * quantumBoxEnergy k L) := by
    ext k; rw [microPressure_quantumBoxEnergy k hL]; ring
  refine ⟨hTerm ▸ hSum.mul_left (2 / L), ?_⟩
  rw [tsumEnsembleAvg_def, tsumEnsembleAvg_def, hTerm, tsum_mul_left]; ring

/-- Fixed-weight macrowork series $2 \sum_{k \in \mathbb{N}_+}
\int_{L_{\mathrm{in}}}^{L_{\mathrm{fin}}} p_k E_k(L) / L \, dL =
\sum_{k \in \mathbb{N}_+} p_k (E_k(L_{\mathrm{in}}) - E_k(L_{\mathrm{fin}})) > 0$ for
$0 < L_{\mathrm{in}} < L_{\mathrm{fin}}$ and a nontrivial nonnegative ensemble $p$. -/
theorem quantumBox_quenched_macroWork_pos {p : ℕ+ → ℝ} {LIn LFin : ℝ}
    (hLIn : 0 < LIn) (hExp : LIn < LFin) (hp : ∀ k, 0 ≤ p k) (hPos : ∃ k₀, 0 < p k₀)
    (hSum : Summable (fun k : ℕ+ ↦ p k * quantumBoxEnergy k LIn)) :
    2 * (∑' k : ℕ+, ∫ L in LIn..LFin, p k * quantumBoxEnergy k L / L) =
        (∑' k : ℕ+, p k * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin)) ∧
      0 < 2 * (∑' k : ℕ+, ∫ L in LIn..LFin, p k * quantumBoxEnergy k L / L) := by
  have hLFin : 0 < LFin := hLIn.trans hExp
  have hTerm : ∀ k : ℕ+, 2 * (∫ L in LIn..LFin, p k * quantumBoxEnergy k L / L) =
      p k * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin) := fun k ↦ by
    rw [← intervalIntegral.integral_const_mul,
      ← quantumBox_microWork_eq_neg_deltaEnergy hLIn hLFin k,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun L hmem ↦ ?_
    have hL : L ≠ 0 := (lt_of_lt_of_le (lt_min hLIn hLFin) hmem.1).ne'
    rw [microPressure_quantumBoxEnergy k hL]; ring
  have hEq : 2 * (∑' k : ℕ+, ∫ L in LIn..LFin, p k * quantumBoxEnergy k L / L) =
      ∑' k : ℕ+, p k * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin) := by
    rw [← tsum_mul_left]; exact tsum_congr hTerm
  have hSumDiff : Summable (fun k : ℕ+ ↦
      p k * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hp k) (by linarith [quantumBoxEnergy_sub_neg hLIn hExp k]))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (by linarith [quantumBoxEnergy_pos k hLFin.ne']) (hp k)) hSum
  obtain ⟨k₀, hk₀⟩ := hPos
  refine ⟨hEq, hEq ▸ lt_of_lt_of_le
    (mul_pos hk₀ (by linarith [quantumBoxEnergy_sub_neg hLIn hExp k₀]))
    (hSumDiff.le_tsum k₀ fun k _ ↦
      mul_nonneg (hp k) (by linarith [quantumBoxEnergy_sub_neg hLIn hExp k]))⟩

end QuantumBoxSingleParticle

/-! ### 4. Discrete quantum partition function vs. Weyl continuum Gaussian integral -/

section PartitionFunctionsAndIsothermalProof

/-- Exact discrete single-particle partition function $Z(\beta, L) = \sum_{k \in \mathbb{N}_+}
\exp(-\beta E_k(L))$ of a 1D quantum box, specialized from `tsumPartitionFn`. -/
def quantumBoxPartitionFn (β L : ℝ) : ℝ :=
  tsumPartitionFn β (fun k : ℕ+ ↦ quantumBoxEnergy k L)

lemma quantumBoxPartitionFn_def (β L : ℝ) :
    quantumBoxPartitionFn β L =
      tsumPartitionFn β (fun k : ℕ+ ↦ quantumBoxEnergy k L) := rfl

/-- Explicit series expansion $Z(\beta, L) = \sum_{k \in \mathbb{N}_+} \exp(-\beta E_k(L))$ of
`quantumBoxPartitionFn`. -/
lemma quantumBoxPartitionFn_eq_tsum (β L : ℝ) :
    quantumBoxPartitionFn β L = ∑' k : ℕ+, Real.exp (-β * quantumBoxEnergy k L) := by
  rw [quantumBoxPartitionFn_def, tsumPartitionFn_def]

/-- Single-particle discrete quantum free energy $\overline{F}_{\mathrm{q}}(T, L) =
-T \ln Z(T^{-1}, L)$, specialized from `eqFreeEnergyFromPartition`. -/
def quantumBoxFreeEnergy (T L : ℝ) : ℝ :=
  eqFreeEnergyFromPartition T⁻¹ (quantumBoxPartitionFn T⁻¹ L)

lemma quantumBoxFreeEnergy_def (T L : ℝ) :
    quantumBoxFreeEnergy T L =
      eqFreeEnergyFromPartition T⁻¹ (quantumBoxPartitionFn T⁻¹ L) := rfl

/-- Explicit logarithmic form $\overline{F}_{\mathrm{q}}(T, L) = -T \ln Z(T^{-1}, L)$ of
`quantumBoxFreeEnergy`. -/
lemma quantumBoxFreeEnergy_eq (T L : ℝ) :
    quantumBoxFreeEnergy T L = -T * Real.log (quantumBoxPartitionFn T⁻¹ L) := by
  rw [quantumBoxFreeEnergy_def, eqFreeEnergyFromPartition_def, div_inv_eq_mul]; ring

/-- Summability of $\exp(-\beta E_k(L))$ on $\mathbb{N}_+$ for $\beta > 0$ and $L > 0$. -/
theorem summable_quantumBoxBoltzmann {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Summable (fun k : ℕ+ ↦ Real.exp (-β * quantumBoxEnergy k L)) := by
  let c : ℝ := β / L ^ 2
  have hc : 0 < c := div_pos hβ (pow_pos hL 2)
  have hDom : Summable (fun k : ℕ+ ↦ (Real.exp (-c)) ^ (k : ℕ)) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective PNat.coe_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hDom
  rw [← Real.exp_nat_mul, quantumBoxEnergy_def]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos; nlinarith
  have heq : -β * ((k : ℝ) ^ 2 / L ^ 2) = -c * (k : ℝ) ^ 2 := by dsimp [c]; ring
  rw [heq]; nlinarith

/-- Summability of $E_k(L) \exp(-\beta E_k(L))$ on $\mathbb{N}_+$ for $\beta > 0$ and $L > 0$. -/
theorem summable_quantumBoxEnergy_mul_boltzmann {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Summable (fun k : ℕ+ ↦ quantumBoxEnergy k L * Real.exp (-β * quantumBoxEnergy k L)) := by
  have hHalf := (summable_quantumBoxBoltzmann (half_pos hβ) hL).mul_left (2 / β)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (quantumBoxEnergy_pos k hL.ne').le (Real.exp_pos _).le) (fun k ↦ ?_) hHalf
  have hExpBound : (β / 2) * quantumBoxEnergy k L ≤ Real.exp ((β / 2) * quantumBoxEnergy k L) :=
    by linarith [Real.add_one_le_exp ((β / 2) * quantumBoxEnergy k L)]
  calc quantumBoxEnergy k L * Real.exp (-β * quantumBoxEnergy k L)
    _ = (2 / β) * ((β / 2) * quantumBoxEnergy k L) * Real.exp (-β * quantumBoxEnergy k L) := by
        have := hβ.ne'; field_simp
    _ ≤ (2 / β) * Real.exp ((β / 2) * quantumBoxEnergy k L) *
          Real.exp (-β * quantumBoxEnergy k L) := by gcongr
    _ = (2 / β) * Real.exp (-(β / 2) * quantumBoxEnergy k L) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict positivity $Z(\beta, L) > 0$ for $\beta > 0$ and $L > 0$. -/
theorem quantumBoxPartitionFn_pos {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    0 < quantumBoxPartitionFn β L := by
  rw [quantumBoxPartitionFn_eq_tsum]
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((summable_quantumBoxBoltzmann hβ hL).le_tsum (1 : ℕ+) fun _ _ ↦ (Real.exp_pos _).le)

/-- Exact countable exponential-work identity on $\mathbb{N}_+$: for $\beta_0, L_{\mathrm{in}},
L_{\mathrm{fin}} > 0$, the `tsumBoltzmannProb`-weighted series of $\exp(\beta_0 \Delta W_k)$ is
summable and `tsumWorkMGF` equals $Z(\beta_0, L_{\mathrm{fin}}) / Z(\beta_0, L_{\mathrm{in}}) =
\exp(-\beta_0 \Delta \overline{F}_{\mathrm{q}})$. -/
theorem quantumBox_expWorkAvg_eq_partition_ratio {β₀ LIn LFin : ℝ}
    (hβ₀ : 0 < β₀) (hLIn : 0 < LIn) (hLFin : 0 < LFin) :
    Summable (fun k : ℕ+ ↦
      tsumBoltzmannProb β₀ (fun j : ℕ+ ↦ quantumBoxEnergy j LIn) k *
        Real.exp (β₀ * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin))) ∧
      tsumWorkMGF (tsumBoltzmannProb β₀ (fun k : ℕ+ ↦ quantumBoxEnergy k LIn))
          (fun k : ℕ+ ↦ quantumBoxEnergy k LIn - quantumBoxEnergy k LFin) β₀ =
        quantumBoxPartitionFn β₀ LFin / quantumBoxPartitionFn β₀ LIn ∧
      quantumBoxPartitionFn β₀ LFin / quantumBoxPartitionFn β₀ LIn =
        Real.exp (-β₀ * (quantumBoxFreeEnergy β₀⁻¹ LFin - quantumBoxFreeEnergy β₀⁻¹ LIn)) := by
  have hZIn := quantumBoxPartitionFn_pos hβ₀ hLIn
  have hZFin := quantumBoxPartitionFn_pos hβ₀ hLFin
  have hTerm : (fun k : ℕ+ ↦
      tsumBoltzmannProb β₀ (fun j : ℕ+ ↦ quantumBoxEnergy j LIn) k *
        Real.exp (β₀ * (quantumBoxEnergy k LIn - quantumBoxEnergy k LFin))) =
      fun k : ℕ+ ↦ Real.exp (-β₀ * quantumBoxEnergy k LFin) / quantumBoxPartitionFn β₀ LIn := by
    ext k
    rw [tsumBoltzmannProb_def, ← quantumBoxPartitionFn_def, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  have hSum := (summable_quantumBoxBoltzmann hβ₀ hLFin).div_const (quantumBoxPartitionFn β₀ LIn)
  refine ⟨hTerm ▸ hSum,
    by rw [tsumWorkMGF_def, hTerm, tsum_div_const, ← quantumBoxPartitionFn_eq_tsum], ?_⟩
  rw [quantumBoxFreeEnergy_eq, quantumBoxFreeEnergy_eq, inv_inv]
  have hExpArg : -β₀ * (-β₀⁻¹ * Real.log (quantumBoxPartitionFn β₀ LFin) -
      -β₀⁻¹ * Real.log (quantumBoxPartitionFn β₀ LIn)) =
      Real.log (quantumBoxPartitionFn β₀ LFin / quantumBoxPartitionFn β₀ LIn) := by
    rw [Real.log_div hZFin.ne' hZIn.ne']; have := hβ₀.ne'; field_simp; ring
  rw [hExpArg, Real.exp_log (div_pos hZFin hZIn)]

/-- High-temperature Weyl continuum partition function $Z_{\mathrm{cont}}(\beta, L) =
\int_0^\infty \exp(-\beta x^2 / L^2)\,dx$ of a 1D box. -/
def continuumBoxPartitionFn (β L : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-β * (x ^ 2 / L ^ 2))
lemma continuumBoxPartitionFn_def (β L : ℝ) :
    continuumBoxPartitionFn β L = ∫ x in Ioi (0 : ℝ), Real.exp (-β * (x ^ 2 / L ^ 2)) := rfl

/-- Closed-form evaluation $Z_{\mathrm{cont}}(\beta, L) = L \sqrt{\pi / \beta} / 2 =
\sqrt{\pi \beta^{-1} L^2 / 4}$ for $\beta > 0$ and $L > 0$. -/
theorem continuumBoxPartitionFn_eq {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    continuumBoxPartitionFn β L = L * √(Real.pi / β) / 2 ∧
      L * √(Real.pi / β) / 2 = √(Real.pi * β⁻¹ * L ^ 2 / 4) := by
  have hRewrite : (fun x : ℝ ↦ Real.exp (-β * (x ^ 2 / L ^ 2))) =
      fun x : ℝ ↦ Real.exp (-(β / L ^ 2) * x ^ 2) := by ext x; congr 1; ring
  rw [continuumBoxPartitionFn_def, hRewrite, integral_gaussian_Ioi]
  have hInside : Real.pi / (β / L ^ 2) = (Real.pi / β) * L ^ 2 := by
    have := hβ.ne'; have := hL.ne'; field_simp
  refine ⟨by rw [hInside, Real.sqrt_mul (div_nonneg Real.pi_pos.le hβ.le) (L ^ 2),
    Real.sqrt_sq hL.le, mul_comm], ?_⟩
  have hHalf : L * √(Real.pi / β) / 2 = (L / 2) * √(Real.pi / β) := by ring
  rw [hHalf, ← Real.sqrt_sq (half_pos hL).le, ← Real.sqrt_mul (sq_nonneg (L / 2))]
  congr 1; rw [div_eq_mul_inv]; ring

/-- Strict positivity $Z_{\mathrm{cont}}(\beta, L) > 0$ for $\beta > 0$ and $L > 0$. -/
theorem continuumBoxPartitionFn_pos {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    0 < continuumBoxPartitionFn β L := by
  rw [(continuumBoxPartitionFn_eq hβ hL).1]
  exact div_pos (mul_pos hL (Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ))) zero_lt_two

/-- Single-particle continuum box free energy $\overline{F}_{\mathrm{cont}}(T, L) =
-T \ln Z_{\mathrm{cont}}(T^{-1}, L)$. -/
def continuumBoxFreeEnergy (T L : ℝ) : ℝ := -T * Real.log (continuumBoxPartitionFn T⁻¹ L)
lemma continuumBoxFreeEnergy_def (T L : ℝ) :
    continuumBoxFreeEnergy T L = -T * Real.log (continuumBoxPartitionFn T⁻¹ L) := rfl

/-- Closed-form continuum free energy $\overline{F}_{\mathrm{cont}}(T, L) =
-(T / 2) \ln(\pi T L^2 / 4)$ for $T > 0$ and $L > 0$. -/
theorem continuumBoxFreeEnergy_eq {T L : ℝ} (hT : 0 < T) (hL : 0 < L) :
    -T * Real.log (continuumBoxPartitionFn T⁻¹ L) =
      -(T / 2) * Real.log (Real.pi * T * L ^ 2 / 4) := by
  rcases continuumBoxPartitionFn_eq (inv_pos.mpr hT) hL with ⟨h1, h2⟩
  rw [h1, h2, inv_inv, Real.log_sqrt (by positivity)]; ring

/-- Continuum average single-particle energy $E = -\partial \ln Z_{\mathrm{cont}}(\beta, L) /
\partial \beta = 1 / (2\beta)$ for $\beta > 0$ and $L > 0$, independent of $L$. -/
theorem continuumBoxAvgEnergy_eq {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    -deriv (fun b ↦ Real.log (continuumBoxPartitionFn b L)) β = 1 / (2 * β) := by
  have hEv : (fun b ↦ Real.log (continuumBoxPartitionFn b L)) =ᶠ[𝓝 β]
      fun b ↦ Real.log (L * √Real.pi / 2) - Real.log b / 2 := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    rw [(continuumBoxPartitionFn_eq hb hL).1, Real.sqrt_div Real.pi_pos.le b]
    have hEq : L * (√Real.pi / √b) / 2 = (L * √Real.pi / 2) / √b := by ring
    have hcPos : 0 < L * √Real.pi / 2 :=
      div_pos (mul_pos hL (Real.sqrt_pos.mpr Real.pi_pos)) zero_lt_two
    rw [hEq, Real.log_div hcPos.ne' (Real.sqrt_pos.mpr hb).ne', Real.log_sqrt hb.le]
  have hDeriv : HasDerivAt (fun b ↦ Real.log (L * √Real.pi / 2) - Real.log b / 2)
      (-(1 / (2 * β))) β := by
    convert (hasDerivAt_const β (Real.log (L * √Real.pi / 2))).sub
      ((Real.hasDerivAt_log hβ.ne').div_const 2) using 1; ring
  rw [(hEv.hasDerivAt_iff.mpr hDeriv).deriv, neg_neg]

/-- Two-chamber $N$-particle factorized continuum partition function
$Z_N(\beta_{\mathrm{L}}, \beta) = Z_{\mathrm{cont}}(\beta_{\mathrm{L}}, L_{\mathrm{in}})^\xi \,
Z_{\mathrm{cont}}(\beta, L)^{N - \xi}$. -/
def twoChamberContinuumPartitionFn (N LIn L ξ βL β : ℝ) : ℝ :=
  continuumBoxPartitionFn βL LIn ^ ξ * continuumBoxPartitionFn β L ^ (N - ξ)
lemma twoChamberContinuumPartitionFn_def (N LIn L ξ βL β : ℝ) :
    twoChamberContinuumPartitionFn N LIn L ξ βL β =
      continuumBoxPartitionFn βL LIn ^ ξ * continuumBoxPartitionFn β L ^ (N - ξ) := rfl

/-- Two-chamber $N$-particle continuum average energy $E_N = \xi / (2\beta_{\mathrm{L}}) +
(N - \xi) / (2\beta)$. -/
def twoChamberContinuumAvgEnergy (N ξ βL β : ℝ) : ℝ := ξ / (2 * βL) + (N - ξ) / (2 * β)
lemma twoChamberContinuumAvgEnergy_def (N ξ βL β : ℝ) :
    twoChamberContinuumAvgEnergy N ξ βL β = ξ / (2 * βL) + (N - ξ) / (2 * β) := rfl

/-- Negative logarithmic partial derivatives of `twoChamberContinuumPartitionFn` yield
`twoChamberContinuumAvgEnergy`. -/
theorem twoChamberContinuumAvgEnergy_eq_neg_logDeriv {N LIn L ξ βL β : ℝ}
    (hβL : 0 < βL) (hβ : 0 < β) (hLIn : 0 < LIn) (hL : 0 < L) :
    -deriv (fun bL ↦ Real.log (twoChamberContinuumPartitionFn N LIn L ξ bL β)) βL -
        deriv (fun b ↦ Real.log (twoChamberContinuumPartitionFn N LIn L ξ βL b)) β =
      twoChamberContinuumAvgEnergy N ξ βL β := by
  have hZL := continuumBoxPartitionFn_pos hβL hLIn
  have hZR := continuumBoxPartitionFn_pos hβ hL
  have hEvL : (fun bL ↦ Real.log (twoChamberContinuumPartitionFn N LIn L ξ bL β)) =ᶠ[𝓝 βL]
      fun bL ↦ ξ * Real.log (continuumBoxPartitionFn bL LIn) +
        (N - ξ) * Real.log (continuumBoxPartitionFn β L) := by
    filter_upwards [Ioi_mem_nhds hβL] with bL hbL
    have hZLb := continuumBoxPartitionFn_pos hbL hLIn
    rw [twoChamberContinuumPartitionFn_def,
      Real.log_mul (Real.rpow_pos_of_pos hZLb ξ).ne' (Real.rpow_pos_of_pos hZR (N - ξ)).ne',
      Real.log_rpow hZLb, Real.log_rpow hZR]
  have hEvR : (fun b ↦ Real.log (twoChamberContinuumPartitionFn N LIn L ξ βL b)) =ᶠ[𝓝 β]
      fun b ↦ ξ * Real.log (continuumBoxPartitionFn βL LIn) +
        (N - ξ) * Real.log (continuumBoxPartitionFn b L) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have hZRb := continuumBoxPartitionFn_pos hb hL
    rw [twoChamberContinuumPartitionFn_def,
      Real.log_mul (Real.rpow_pos_of_pos hZL ξ).ne' (Real.rpow_pos_of_pos hZRb (N - ξ)).ne',
      Real.log_rpow hZL, Real.log_rpow hZRb]
  rw [hEvL.deriv_eq, hEvR.deriv_eq, deriv_add_const, deriv_const_add,
    deriv_const_mul_field, deriv_const_mul_field, twoChamberContinuumAvgEnergy_def]
  linear_combination ξ * continuumBoxAvgEnergy_eq hβL hLIn +
    (N - ξ) * continuumBoxAvgEnergy_eq hβ hL

/-- Isothermal consequence: when $\beta_{\mathrm{L}} = \beta > 0$, $\beta_0 > 0$, $N > 0$, and
$E_N = N / (2\beta_0)$, necessarily $\beta = \beta_0$. -/
theorem twoChamberContinuumAvgEnergy_isothermal_of_eq {N ξ βL β β₀ : ℝ}
    (hEq : βL = β) (hβ : 0 < β) (hβ₀ : 0 < β₀) (hN : 0 < N)
    (hEnergy : twoChamberContinuumAvgEnergy N ξ βL β = N / (2 * β₀)) : β = β₀ := by
  rw [twoChamberContinuumAvgEnergy_def, hEq] at hEnergy
  have hSum : ξ / (2 * β) + (N - ξ) / (2 * β) = N / (2 * β) := by ring
  rw [hSum] at hEnergy
  have := hβ.ne'; have := hβ₀.ne'; have := hN.ne'; field_simp at hEnergy; linarith

/-- Full two-chamber isothermal deduction across $\xi \in [0, N]$: $\beta_{\mathrm{L}} = \beta_0$
and $\beta = \beta_0$. -/
theorem twoChamberContinuumAvgEnergy_isothermal_of_forall_xi {N βL β β₀ : ℝ}
    (hβL : 0 < βL) (hβ : 0 < β) (hβ₀ : 0 < β₀) (hN : 0 < N)
    (hEnergy : ∀ ξ ∈ Icc (0 : ℝ) N, twoChamberContinuumAvgEnergy N ξ βL β = N / (2 * β₀)) :
    βL = β₀ ∧ β = β₀ := by
  have hAtN := hEnergy N ⟨hN.le, le_rfl⟩
  have hAt0 := hEnergy 0 ⟨le_rfl, hN.le⟩
  rw [twoChamberContinuumAvgEnergy_def, sub_self, zero_div, add_zero] at hAtN
  rw [twoChamberContinuumAvgEnergy_def, zero_div, zero_add, sub_zero] at hAt0
  have := hβL.ne'; have := hβ.ne'; have := hβ₀.ne'; have := hN.ne'
  exact ⟨by field_simp at hAtN; linarith, by field_simp at hAt0; linarith⟩

end PartitionFunctionsAndIsothermalProof

/-! ### 5. Discrete vs. continuum average-energy comparison witness -/

section DiscreteVsContinuumErrata

/-- Exact canonical average energy $E_{\mathrm{disc}}(\beta, L) = \sum_{k \in \mathbb{N}_+}
p_k^{(0)}(\beta, L) E_k(L)$ of the discrete 1D quantum box on $\mathbb{N}_+$, specialized from
`tsumEnsembleAvg` and `tsumBoltzmannProb`. -/
def quantumBoxDiscreteAvgEnergy (β L : ℝ) : ℝ :=
  tsumEnsembleAvg (tsumBoltzmannProb β (fun k : ℕ+ ↦ quantumBoxEnergy k L))
    (fun k : ℕ+ ↦ quantumBoxEnergy k L)

lemma quantumBoxDiscreteAvgEnergy_def (β L : ℝ) :
    quantumBoxDiscreteAvgEnergy β L =
      tsumEnsembleAvg (tsumBoltzmannProb β (fun k : ℕ+ ↦ quantumBoxEnergy k L))
        (fun k : ℕ+ ↦ quantumBoxEnergy k L) := rfl

/-- Quotient representation $E_{\mathrm{disc}}(\beta, L) = (\sum_{k \in \mathbb{N}_+} E_k(L)
\exp(-\beta E_k(L))) / Z(\beta, L)$ of `quantumBoxDiscreteAvgEnergy`. -/
lemma quantumBoxDiscreteAvgEnergy_eq_div (β L : ℝ) :
    quantumBoxDiscreteAvgEnergy β L =
      (∑' k : ℕ+, quantumBoxEnergy k L * Real.exp (-β * quantumBoxEnergy k L)) /
        quantumBoxPartitionFn β L := by
  rw [quantumBoxDiscreteAvgEnergy_def, tsumEnsembleAvg_def]
  have hTerm : (fun k : ℕ+ ↦
      tsumBoltzmannProb β (fun j : ℕ+ ↦ quantumBoxEnergy j L) k * quantumBoxEnergy k L) =
      fun k : ℕ+ ↦
        (quantumBoxEnergy k L * Real.exp (-β * quantumBoxEnergy k L)) /
          quantumBoxPartitionFn β L := by
    ext k; rw [tsumBoltzmannProb_def, ← quantumBoxPartitionFn_def]; ring
  rw [hTerm, tsum_div_const]

/-- Ground-state strict lower bound $1 / L^2 < E_{\mathrm{disc}}(\beta, L)$ for $\beta, L > 0$. -/
theorem one_div_sq_lt_quantumBoxDiscreteAvgEnergy {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    1 / L ^ 2 < quantumBoxDiscreteAvgEnergy β L := by
  rw [quantumBoxDiscreteAvgEnergy_eq_div, lt_div_iff₀ (quantumBoxPartitionFn_pos hβ hL)]
  have hSumB := summable_quantumBoxBoltzmann hβ hL
  have hSumE := summable_quantumBoxEnergy_mul_boltzmann hβ hL
  have hNonneg : ∀ k : ℕ+, 0 ≤ quantumBoxEnergy k L * Real.exp (-β * quantumBoxEnergy k L) -
      (1 / L ^ 2) * Real.exp (-β * quantumBoxEnergy k L) := fun k ↦ by
    rw [← sub_mul, quantumBoxEnergy_def]
    exact mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.one_le_pow 2 (k : ℕ) k.pos) (sq_nonneg L))) (Real.exp_pos _).le
  have hPosAt2 : 0 < quantumBoxEnergy (2 : ℕ+) L * Real.exp (-β * quantumBoxEnergy (2 : ℕ+) L) -
      (1 / L ^ 2) * Real.exp (-β * quantumBoxEnergy (2 : ℕ+) L) := by
    rw [← sub_mul, quantumBoxEnergy_def]
    have hFour : ((2 : ℕ+) : ℝ) ^ 2 / L ^ 2 - 1 / L ^ 2 = 3 / L ^ 2 := by norm_num; ring
    rw [hFour]; exact mul_pos (div_pos (by norm_num) (pow_pos hL 2)) (Real.exp_pos _)
  have hLeTsum := (hSumE.sub (hSumB.mul_left (1 / L ^ 2))).le_tsum (2 : ℕ+) fun k _ ↦ hNonneg k
  rw [hSumE.tsum_sub (hSumB.mul_left (1 / L ^ 2)), tsum_mul_left,
    ← quantumBoxPartitionFn_eq_tsum] at hLeTsum
  linarith

private lemma quantumBoxDiscreteAvgEnergy_one_two_lt_four :
    quantumBoxDiscreteAvgEnergy 1 2 < 4 := by
  rw [quantumBoxDiscreteAvgEnergy_eq_div,
    div_lt_iff₀ (quantumBoxPartitionFn_pos zero_lt_one zero_lt_two)]
  have hSumE := summable_quantumBoxEnergy_mul_boltzmann (β := 1) (L := 2) zero_lt_one zero_lt_two
  have hSumB := summable_quantumBoxBoltzmann (β := 1) (L := 2) zero_lt_one zero_lt_two
  let g : ℕ → ℝ := fun m ↦ (((m + 1 : ℝ) ^ 2 / 4) - 4) * Real.exp (-((m + 1 : ℝ) ^ 2 / 4))
  have hg_eq : ∀ k : ℕ+, g (Equiv.pnatEquivNat k) =
      quantumBoxEnergy k 2 * Real.exp (-1 * quantumBoxEnergy k 2) -
        4 * Real.exp (-1 * quantumBoxEnergy k 2) := fun k ↦ by
    have hk : ((Equiv.pnatEquivNat k : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel k.pos
    dsimp [g]; rw [hk, quantumBoxEnergy_def]; norm_num; ring
  have hSumG : Summable g := (Equiv.pnatEquivNat.summable_iff (f := g)).mp
    ((hSumE.sub (hSumB.mul_left 4)).congr fun k ↦ (hg_eq k).symm)
  have hTsumEq : (∑' m : ℕ, g m) =
      (∑' k : ℕ+, quantumBoxEnergy k 2 * Real.exp (-1 * quantumBoxEnergy k 2)) -
        4 * quantumBoxPartitionFn 1 2 := by
    rw [← Equiv.pnatEquivNat.tsum_eq g]; simp_rw [hg_eq]
    rw [hSumE.tsum_sub (hSumB.mul_left 4), tsum_mul_left, ← quantumBoxPartitionFn_eq_tsum]
  have hg0 : g 0 ≤ -45 / 16 := by
    dsimp [g]
    have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    norm_num at hexp ⊢; nlinarith
  have hg1 : g 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  have hg2 : g 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
  have hTailDom : Summable (fun i : ℕ ↦ (32 / 81 : ℝ) * (2 / 3 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hTailLe : ∀ i : ℕ, g (i + 3) ≤ (32 / 81 : ℝ) * (2 / 3 : ℝ) ^ i := fun i ↦ by
    dsimp [g]; set u : ℝ := ((i + 3 : ℕ) + 1 : ℝ) ^ 2 / 4
    have hBound2 : (u - 4) * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
      have hB1 : u - 4 ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      calc (u - 4) * Real.exp (-u)
        _ ≤ 2 * Real.exp (u / 2) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hB1 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(u / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hHalfExp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have huGe : ((i + 4 : ℕ) : ℝ) / 2 ≤ u / 2 := by
      dsimp [u]; push_cast; nlinarith [sq_nonneg (i : ℝ), Nat.cast_nonneg (α := ℝ) i]
    have hExpPow : Real.exp (-(u / 2)) ≤ (2 / 3 : ℝ) ^ (i + 4) := by
      calc Real.exp (-(u / 2))
        _ ≤ Real.exp (-(((i + 4 : ℕ) : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(1 / 2 : ℝ))) ^ (i + 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (2 / 3 : ℝ) ^ (i + 4) := pow_le_pow_left₀ (Real.exp_pos _).le hHalfExp (i + 4)
    have hPowEq : 2 * ((2 / 3 : ℝ) ^ (i + 4)) = (32 / 81 : ℝ) * (2 / 3 : ℝ) ^ i := by
      rw [pow_add]; norm_num; ring
    linarith
  have hTailSum : (∑' i : ℕ, g (i + 3)) ≤ 32 / 27 := by
    calc (∑' i : ℕ, g (i + 3))
      _ ≤ ∑' i : ℕ, (32 / 81 : ℝ) * (2 / 3 : ℝ) ^ i :=
          (hSumG.comp_injective (add_left_injective 3)).tsum_le_tsum hTailLe hTailDom
      _ = (32 / 81 : ℝ) * (1 - (2 / 3 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 32 / 27 := by norm_num
  have hRangeSum : (∑ m ∈ Finset.range 3, g m) ≤ -45 / 16 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; linarith
  linarith [hSumG.sum_add_tsum_nat_add 3]

/-- Comparison between the discrete quantum-box sum on $\mathbb{N}_+$ and the Weyl continuum
Gaussian formula: $1 / L^2 \le E_{\mathrm{disc}}(\beta, L)$ for $\beta, L > 0$,
$E_{\mathrm{disc}}(1, 1) > 1 / (2 \cdot 1)$, and $E_{\mathrm{disc}}(1, 1/2) \neq
E_{\mathrm{disc}}(1, 2)$. -/
theorem errata_quantumBox_discrete_avgEnergy_gt_continuum :
    (∀ {β L : ℝ}, 0 < β → 0 < L → 1 / L ^ 2 ≤ quantumBoxDiscreteAvgEnergy β L) ∧
      1 / (2 * (1 : ℝ)) < quantumBoxDiscreteAvgEnergy 1 1 ∧
      quantumBoxDiscreteAvgEnergy 1 (1 / 2) ≠ quantumBoxDiscreteAvgEnergy 1 2 := by
  refine ⟨fun hβ hL ↦ (one_div_sq_lt_quantumBoxDiscreteAvgEnergy hβ hL).le,
    (by norm_num : (1 : ℝ) / (2 * 1) < 1 / 1 ^ 2).trans
      (one_div_sq_lt_quantumBoxDiscreteAvgEnergy zero_lt_one zero_lt_one), ?_⟩
  have hHalf := one_div_sq_lt_quantumBoxDiscreteAvgEnergy (β := 1) (L := 1 / 2)
    zero_lt_one (by norm_num)
  have hFour : (4 : ℝ) < quantumBoxDiscreteAvgEnergy 1 (1 / 2) := by norm_num at hHalf; exact hHalf
  linarith [quantumBoxDiscreteAvgEnergy_one_two_lt_four]

end DiscreteVsContinuumErrata

/-! ### 6. Multi-particle quantum free expansion and complete-process identities -/

section MultiParticleQuantumExpansion

/-- Cumulative microwork $\Delta W_{\mathbf{k}}(L_{\mathrm{in}}, L) = \sum_{i=1}^m
(E_{k_i}(L_{\mathrm{in}}) - E_{k_i}(L))$ performed by $m$ expanding quantum-box particles. -/
def multiParticleQuantumWork {m : ℕ} (kVec : Fin m → ℕ+) (LIn L : ℝ) : ℝ :=
  ∑ i : Fin m, (quantumBoxEnergy (kVec i) LIn - quantumBoxEnergy (kVec i) L)
lemma multiParticleQuantumWork_def {m : ℕ} (kVec : Fin m → ℕ+) (LIn L : ℝ) :
    multiParticleQuantumWork kVec LIn L =
      ∑ i : Fin m, (quantumBoxEnergy (kVec i) LIn - quantumBoxEnergy (kVec i) L) := rfl

/-- Sum-of-integrals form of `multiParticleQuantumWork` in terms of `microPressure`. -/
theorem multiParticleQuantumWork_eq_sum_microWork {m : ℕ} (kVec : Fin m → ℕ+) {LIn L : ℝ}
    (hLIn : 0 < LIn) (hL : 0 < L) :
    multiParticleQuantumWork kVec LIn L =
      ∑ i : Fin m, ∫ ell in LIn..L, microPressure (quantumBoxEnergy (kVec i)) ell := by
  rw [multiParticleQuantumWork_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (quantumBox_microWork_eq_neg_deltaEnergy hLIn hL (kVec i)).symm

/-- Strict positivity $\Delta W_{\mathbf{k}} > 0$ for $m > 0$ and $0 < L_{\mathrm{in}} < L$. -/
theorem multiParticleQuantumWork_pos {m : ℕ} (hm : 0 < m) (kVec : Fin m → ℕ+) {LIn L : ℝ}
    (hLIn : 0 < LIn) (hExp : LIn < L) :
    0 < multiParticleQuantumWork kVec LIn L := by
  rw [multiParticleQuantumWork_def]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact Finset.sum_pos (fun i _ ↦ by linarith [quantumBoxEnergy_sub_neg hLIn hExp (kVec i)])
    Finset.univ_nonempty

/-- $N$-particle macroscopic quantum work $\Delta W_N(\xi) = (N - \xi) \Delta W$. -/
def nParticleQuantumMacroWork (N ξ ΔW : ℝ) : ℝ := (N - ξ) * ΔW
lemma nParticleQuantumMacroWork_def (N ξ ΔW : ℝ) :
    nParticleQuantumMacroWork N ξ ΔW = (N - ξ) * ΔW := rfl

/-- $N$-particle continuum free-energy change $\Delta \overline{F}_N(L, \xi) = (N - \xi)
(\overline{F}_{\mathrm{cont}}(T_0, L) - \overline{F}_{\mathrm{cont}}(T_0, L_{\mathrm{in}}))$. -/
def nParticleContinuumFreeEnergyChange (N T₀ LIn L ξ : ℝ) : ℝ :=
  (N - ξ) * (continuumBoxFreeEnergy T₀ L - continuumBoxFreeEnergy T₀ LIn)
lemma nParticleContinuumFreeEnergyChange_def (N T₀ LIn L ξ : ℝ) :
    nParticleContinuumFreeEnergyChange N T₀ LIn L ξ =
      (N - ξ) * (continuumBoxFreeEnergy T₀ L - continuumBoxFreeEnergy T₀ LIn) := rfl

/-- Single-particle continuum isothermal macrowork $\int_{L_{\mathrm{in}}}^L (2 (T_0 / 2) / \ell)
\,d\ell = T_0 \ln(L / L_{\mathrm{in}}) = -(\overline{F}_{\mathrm{cont}}(T_0, L) -
\overline{F}_{\mathrm{cont}}(T_0, L_{\mathrm{in}}))$. -/
theorem continuumBox_isothermal_macroWork_eq {T₀ LIn L : ℝ}
    (hT₀ : 0 < T₀) (hLIn : 0 < LIn) (hL : 0 < L) :
    (∫ ell in LIn..L, 2 * (T₀ / 2) / ell) = T₀ * Real.log (L / LIn) ∧
      -(continuumBoxFreeEnergy T₀ L - continuumBoxFreeEnergy T₀ LIn) =
        T₀ * Real.log (L / LIn) := by
  have hPos : ∀ ell ∈ uIcc LIn L, 0 < ell :=
    fun ell hmem ↦ lt_of_lt_of_le (lt_min hLIn hL) hmem.1
  have hDeriv : ∀ ell ∈ uIcc LIn L,
      HasDerivAt (fun x ↦ T₀ * Real.log x) (2 * (T₀ / 2) / ell) ell := fun ell hmem ↦ by
    convert (Real.hasDerivAt_log (hPos ell hmem).ne').const_mul T₀ using 1; ring
  have hCont : ContinuousOn (fun ell : ℝ ↦ 2 * (T₀ / 2) / ell) (uIcc LIn L) :=
    continuousOn_const.div continuousOn_id fun ell hmem ↦ (hPos ell hmem).ne'
  refine ⟨by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable,
    ← mul_sub, Real.log_div hL.ne' hLIn.ne'], ?_⟩
  rw [continuumBoxFreeEnergy_def, continuumBoxFreeEnergy_def,
    continuumBoxFreeEnergy_eq hT₀ hL, continuumBoxFreeEnergy_eq hT₀ hLIn]
  have hSubLog : Real.log (Real.pi * T₀ * L ^ 2 / 4) -
      Real.log (Real.pi * T₀ * LIn ^ 2 / 4) = 2 * Real.log (L / LIn) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hRatio : (Real.pi * T₀ * L ^ 2 / 4) / (Real.pi * T₀ * LIn ^ 2 / 4) = (L / LIn) ^ 2 := by
      have : Real.pi * T₀ ≠ 0 := mul_ne_zero Real.pi_ne_zero hT₀.ne'
      have := hLIn.ne'; field_simp
    rw [hRatio, Real.log_pow, Nat.cast_ofNat]
  linear_combination (T₀ / 2) * hSubLog

/-- Intermediate-state $N$-particle identity $\Delta \overline{F}_N(L, \xi) =
-(N - \xi) T_0 \ln(L / L_{\mathrm{in}}) = -\Delta W_N(\xi)$. -/
theorem nParticleContinuumFreeEnergyChange_eq {N T₀ LIn L ξ : ℝ}
    (hT₀ : 0 < T₀) (hLIn : 0 < LIn) (hL : 0 < L) :
    nParticleContinuumFreeEnergyChange N T₀ LIn L ξ = -(N - ξ) * T₀ * Real.log (L / LIn) ∧
      nParticleQuantumMacroWork N ξ (T₀ * Real.log (L / LIn)) =
        -nParticleContinuumFreeEnergyChange N T₀ LIn L ξ := by
  have hF := (continuumBox_isothermal_macroWork_eq hT₀ hLIn hL).2
  have h1 : nParticleContinuumFreeEnergyChange N T₀ LIn L ξ =
      -(N - ξ) * T₀ * Real.log (L / LIn) := by
    rw [nParticleContinuumFreeEnergyChange_def]; linear_combination -(N - ξ) * hF
  exact ⟨h1, by rw [nParticleQuantumMacroWork_def, h1]; ring⟩

/-- Complete isothermal quantum free expansion ($\xi = 0$, $L_{\mathrm{fin}} = 2 L_{\mathrm{in}}$,
$T_0, N, L_{\mathrm{in}} > 0$):
$\Delta W_N(0) = -\Delta \overline{F}_N(0) = T_0 \Delta_{\mathrm{i}} S_N = T_0 (N \ln 2) > 0$. -/
theorem quantumFreeExpansion_completeProcess_eq {N T₀ LIn : ℝ}
    (hT₀ : 0 < T₀) (hN : 0 < N) (hLIn : 0 < LIn) :
    nParticleQuantumMacroWork N 0 (T₀ * Real.log (2 * LIn / LIn)) =
        -nParticleContinuumFreeEnergyChange N T₀ LIn (2 * LIn) 0 ∧
      -nParticleContinuumFreeEnergyChange N T₀ LIn (2 * LIn) 0 = T₀ * (N * Real.log 2) ∧
      T₀ * (twoChamberIdealGasEntropy N LIn (2 * LIn) 0 - idealGasChamberEntropy N LIn) =
        T₀ * (N * Real.log 2) ∧
      0 < T₀ * (N * Real.log 2) := by
  rcases nParticleContinuumFreeEnergyChange_eq (N := N) (L := 2 * LIn) (ξ := 0)
      hT₀ hLIn (by linarith) with ⟨hF, hW⟩
  have hRatio : 2 * LIn / LIn = 2 := mul_div_cancel_right₀ 2 hLIn.ne'
  have hEntropy := (freeExpansion_idealGas_entropy_increase hN hLIn).1
  refine ⟨hW, ?_, by rw [hEntropy], mul_pos hT₀ (mul_pos hN (Real.log_pos one_lt_two))⟩
  rw [hF, hRatio]; ring

end MultiParticleQuantumExpansion

end

end Papers.arxiv_2102_06122
