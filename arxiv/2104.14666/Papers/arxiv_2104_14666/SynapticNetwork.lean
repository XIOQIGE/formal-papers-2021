module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo R. Laing, "The effects of degree
   distributions in random networks of Type-I neurons", arXiv:2104.14666,
   https://arxiv.org/abs/2104.14666, DOI: https://doi.org/10.1103/PhysRevE.103.052305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2104_14666.MorrisLecar
public import Papers.arxiv_2104_14666.ThetaNeuron

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Synaptically Coupled Theta Neuron Networks, Ott/Antonsen Reduction, and Out-Degree Independence

This module formalizes under standard Lean axioms Section II.A and the dynamical invariance
foundations of Section II.B of Carlo R. Laing, *"The effects of degree distributions in random
networks of Type-I neurons"*, Phys. Rev. E 103, 052305 (`arXiv:2104.14666`).

## Main declarations

* `discreteSynapticThetaVelocity`, `synapticSpikeTrainResponse`,
  `hasDerivAt_synapticSpikeTrainResponse_of_not_mem`, `synapticSpikeTrainResponse_jump`:
  discrete synaptically coupled theta-neuron network velocity and exact piecewise-exponential
  impulse-decay synaptic solution (`τ * du/dt = -u` between spike times and jump `1 / τ` across
  each spike time).
* `synapticMeanFieldCurrent`, `synapticDegreeSynapseRHS`, `synapticOrderParamRHS`,
  `synaptic_ottAntonsen_reduction`: degree-based mean-field continuity PDE and Ott/Antonsen
  reduction theorem connecting the joint phase-excitability density, complex order parameter, and
  threshold firing-rate flux.
* `neutralDirectedAssortativity`, `productDegreeDist`, `synapticPopulationMean`,
  `IsFullAssortativeSynapticSystem`, `IsReducedSynapticSystem`,
  `reducedSynapticSystem_of_inDegree`, `fullAssortativeSynapticSystem_lift`,
  `synaptic_outDegree_independence_gronwall`: reduction under neutral assortativity and independent
  in/out-degrees, forward lifting, and dynamical out-degree independence via Grönwall uniqueness.
* `synapticOrderParamRHS_inner_circle`, `synapticOrderParamRHS_inner_circle_nonpos`,
  `synapticOrderParamRHS_inner_circle_neg`, `unitDisk_forward_invariance_synapticOrderParam`,
  `reducedSynapticSystem_unitDisk_invariance`: radial dissipation on the unit circle and closed
  unit-disk forward invariance.

## Source correspondence

* `revised.tex` lines 134–152 (`eq:dthetadt`–`eq:dudt`): `discreteSynapticThetaVelocity`,
  `synapticSpikeTrainResponse`, `hasDerivAt_synapticSpikeTrainResponse_of_not_mem`,
  `synapticSpikeTrainResponse_jump`.
* `revised.tex` lines 186–217: `synapticMeanFieldCurrent`, `synapticDegreeSynapseRHS`,
  `synapticOrderParamRHS`, `synaptic_ottAntonsen_reduction`.
* `revised.tex` lines 220–263 (`eq:sum`, `eq:dsdt`, `eq:dbdt`): `neutralDirectedAssortativity`,
  `productDegreeDist`, `synapticMeanFieldCurrent_neutral_factor`,
  `synapticMeanFieldCurrent_independent_outDegree`, `synapticPopulationMean`,
  `IsReducedSynapticSystem`, `IsFullAssortativeSynapticSystem`,
  `reducedSynapticSystem_of_inDegree`, `fullAssortativeSynapticSystem_lift`,
  `synaptic_outDegree_independence_gronwall`, `reducedSynapticSystem_unitDisk_invariance`.

## Formalization Notes

None (see `Papers.arxiv_2104_14666.ThetaNeuron` for the threshold flux factor `v(π) = 2` on
`revised.tex` line 215).
-/

public section

namespace Papers.arxiv_2104_14666

open Complex Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### Section 1: Discrete Synaptic Network and Exact Impulse-Decay Response -/

/-- Exact discrete-network phase velocity `dθ_i/dt` for neuron `i` in a synaptically coupled
network of `N` theta neurons (`thetaVelocity (η i + discreteSynapticCurrent K mk A u i) (θ i)`). -/
noncomputable def discreteSynapticThetaVelocity {N : ℕ} (K mk : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η u θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  thetaVelocity (η i + discreteSynapticCurrent K mk A u i) (θ i)

theorem discreteSynapticThetaVelocity_def {N : ℕ} (K mk : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η u θ : Fin N → ℝ) (i : Fin N) :
    discreteSynapticThetaVelocity K mk A η u θ i =
      thetaVelocity (η i + discreteSynapticCurrent K mk A u i) (θ i) := by rfl

@[simp]
theorem discreteSynapticThetaVelocity_apply {N : ℕ} (K mk : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η u θ : Fin N → ℝ) (i : Fin N) :
    discreteSynapticThetaVelocity K mk A η u θ i =
      thetaVelocity (η i + discreteSynapticCurrent K mk A u i) (θ i) := by rfl

/-- When the mean network degree `mk = meanNetworkDegree A`, expanding `discreteSynapticCurrent`
recovers the explicit finite-network sum `(K / meanNetworkDegree A) * ∑ j, A i j * u j`. -/
theorem discreteSynapticThetaVelocity_meanNetworkDegree {N : ℕ} (K : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η u θ : Fin N → ℝ) (i : Fin N) :
    discreteSynapticThetaVelocity K (meanNetworkDegree A) A η u θ i =
      thetaVelocity (η i + (K / meanNetworkDegree A) * ∑ j : Fin N, A i j * u j) (θ i) := by
  rw [discreteSynapticThetaVelocity_def, discreteSynapticCurrent_def]

/-- Exact piecewise-exponential synaptic response on `[t₀, ∞)` for initial value `u₀` at `t₀`,
decay time constant `τ`, and finite set of spike times `spikes`. -/
noncomputable def synapticSpikeTrainResponse (u₀ t₀ τ : ℝ) (spikes : Finset ℝ) (t : ℝ) : ℝ :=
  u₀ * Real.exp (-(t - t₀) / τ) +
    ∑ T ∈ spikes, if T ≤ t then (1 / τ) * Real.exp (-(t - T) / τ) else 0

theorem synapticSpikeTrainResponse_def (u₀ t₀ τ : ℝ) (spikes : Finset ℝ) (t : ℝ) :
    synapticSpikeTrainResponse u₀ t₀ τ spikes t =
      u₀ * Real.exp (-(t - t₀) / τ) +
        ∑ T ∈ spikes, if T ≤ t then (1 / τ) * Real.exp (-(t - T) / τ) else 0 := by rfl

@[simp]
theorem synapticSpikeTrainResponse_empty (u₀ t₀ τ t : ℝ) :
    synapticSpikeTrainResponse u₀ t₀ τ ∅ t = u₀ * Real.exp (-(t - t₀) / τ) := by
  simp [synapticSpikeTrainResponse_def]

private lemma hasDerivAt_singleSpikeTerm (T τ t : ℝ) (hτ : τ ≠ 0) (ht : t ≠ T) :
    HasDerivAt (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
      (-(if T ≤ t then (1 / τ) * Real.exp (-(t - T) / τ) else 0) / τ) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with s hs
      simp [not_le.mpr hs]
    have hd := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    simpa [not_le.mpr hlt] using hd
  · have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0) =ᶠ[𝓝 t]
        fun s ↦ (1 / τ) * Real.exp (-(s - T) / τ) := by
      filter_upwards [eventually_gt_nhds hgt] with s hs
      simp [hs.le]
    have hd := (hasDerivAt_synapticInterspikeDecay (1 / τ) T hτ t).congr_of_eventuallyEq hev
    simpa [hgt.le] using hd

/-- Between firing times (`t ∉ spikes`), `synapticSpikeTrainResponse` satisfies `τ * du/dt = -u`. -/
theorem hasDerivAt_synapticSpikeTrainResponse_of_not_mem (u₀ t₀ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {spikes : Finset ℝ} {t : ℝ} (ht : t ∉ spikes) :
    HasDerivAt (synapticSpikeTrainResponse u₀ t₀ τ spikes)
      (-synapticSpikeTrainResponse u₀ t₀ τ spikes t / τ) t := by
  have hbase := hasDerivAt_synapticInterspikeDecay u₀ t₀ hτ t
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ T ∈ spikes, if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
      (∑ T ∈ spikes, -(if T ≤ t then (1 / τ) * Real.exp (-(t - T) / τ) else 0) / τ) t := by
    convert HasDerivAt.fun_sum fun T hT ↦
      hasDerivAt_singleSpikeTerm T τ t hτ (fun heq ↦ ht (heq ▸ hT)) using 1
  convert hbase.add hsum using 1
  · ext s; exact synapticSpikeTrainResponse_def u₀ t₀ τ spikes s
  · rw [synapticSpikeTrainResponse_def]
    simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    ring

private lemma tendsto_finset_sum_local {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {l : Filter ℝ} {a : α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Across every spike time `T₀ ∈ spikes`, the left limit exists, the value at `T₀` and right
limit equal `leftLimit + 1 / τ`, so the instantaneous jump is exactly `1 / τ`. -/
theorem synapticSpikeTrainResponse_jump (u₀ t₀ τ : ℝ) {spikes : Finset ℝ} {T₀ : ℝ}
    (hT₀ : T₀ ∈ spikes) :
    ∃ L : ℝ,
      Tendsto (synapticSpikeTrainResponse u₀ t₀ τ spikes) (𝓝[<] T₀) (𝓝 L) ∧
      Tendsto (synapticSpikeTrainResponse u₀ t₀ τ spikes) (𝓝[≥] T₀) (𝓝 (L + 1 / τ)) ∧
      synapticSpikeTrainResponse u₀ t₀ τ spikes T₀ = L + 1 / τ := by
  classical
  let base : ℝ → ℝ := fun s ↦ u₀ * Real.exp (-(s - t₀) / τ)
  let rest : ℝ → ℝ := fun s ↦
    ∑ T ∈ spikes.erase T₀, if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0
  let L : ℝ := base T₀ + rest T₀
  have hbase_cont : Continuous base := by dsimp [base]; fun_prop
  have hrest_left : Tendsto rest (𝓝[<] T₀) (𝓝 (rest T₀)) := by
    dsimp [rest]
    refine tendsto_finset_sum_local _ fun T hT ↦ ?_
    have hne : T ≠ T₀ := Finset.ne_of_mem_erase hT
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc : ContinuousAt (fun s : ℝ ↦ (1 / τ) * Real.exp (-(s - T) / τ)) T₀ := by fun_prop
      have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
          =ᶠ[𝓝[<] T₀] fun s ↦ (1 / τ) * Real.exp (-(s - T) / τ) := by
        filter_upwards [(eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds] with s hs
        simp [hs.le]
      simpa [hlt.le] using hc.continuousWithinAt.tendsto.congr' hev.symm
    · have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
          =ᶠ[𝓝[<] T₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [not_le.mpr (lt_trans hs hgt)]
      simpa [not_le.mpr hgt] using (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
  have hrest_right : Tendsto rest (𝓝[≥] T₀) (𝓝 (rest T₀)) := by
    dsimp [rest]
    refine tendsto_finset_sum_local _ fun T hT ↦ ?_
    have hne : T ≠ T₀ := Finset.ne_of_mem_erase hT
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc : ContinuousAt (fun s : ℝ ↦ (1 / τ) * Real.exp (-(s - T) / τ)) T₀ := by fun_prop
      have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
          =ᶠ[𝓝[≥] T₀] fun s ↦ (1 / τ) * Real.exp (-(s - T) / τ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hlt.le.trans hs]
      simpa [hlt.le] using hc.continuousWithinAt.tendsto.congr' hev.symm
    · have hev : (fun s : ℝ ↦ if T ≤ s then (1 / τ) * Real.exp (-(s - T) / τ) else 0)
          =ᶠ[𝓝[≥] T₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(eventually_lt_nhds hgt).filter_mono nhdsWithin_le_nhds] with s hs
        simp [not_le.mpr hs]
      simpa [not_le.mpr hgt] using (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
  have hsplit : synapticSpikeTrainResponse u₀ t₀ τ spikes = fun s ↦
      base s + rest s + (if T₀ ≤ s then (1 / τ) * Real.exp (-(s - T₀) / τ) else 0) := by
    ext s
    rw [synapticSpikeTrainResponse_def, ← Finset.add_sum_erase _ _ hT₀]
    dsimp [base, rest]; ring
  refine ⟨L, ?_, ?_, ?_⟩
  · have hterm_left : Tendsto
        (fun s : ℝ ↦ if T₀ ≤ s then (1 / τ) * Real.exp (-(s - T₀) / τ) else 0)
        (𝓝[<] T₀) (𝓝 0) := by
      have hev : (fun s : ℝ ↦ if T₀ ≤ s then (1 / τ) * Real.exp (-(s - T₀) / τ) else 0)
          =ᶠ[𝓝[<] T₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [not_le.mpr hs]
      exact tendsto_const_nhds.congr' hev.symm
    have hsum := ((hbase_cont.continuousAt.continuousWithinAt.tendsto.add hrest_left).add
      hterm_left)
    rw [hsplit]; simpa [L] using hsum
  · have hterm_right : Tendsto
        (fun s : ℝ ↦ if T₀ ≤ s then (1 / τ) * Real.exp (-(s - T₀) / τ) else 0)
        (𝓝[≥] T₀) (𝓝 (1 / τ)) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (1 / τ) * Real.exp (-(s - T₀) / τ)) T₀ := by fun_prop
      have hev : (fun s : ℝ ↦ if T₀ ≤ s then (1 / τ) * Real.exp (-(s - T₀) / τ) else 0)
          =ᶠ[𝓝[≥] T₀] fun s ↦ (1 / τ) * Real.exp (-(s - T₀) / τ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_Ici] at hs
        simp [hs]
      have hc' :
          Tendsto (fun s : ℝ ↦ (1 / τ) * Real.exp (-(s - T₀) / τ)) (𝓝[≥] T₀) (𝓝 (1 / τ)) := by
        simpa using hc.continuousWithinAt.tendsto
      exact hc'.congr' hev.symm
    have hsum := ((hbase_cont.continuousAt.continuousWithinAt.tendsto.add hrest_right).add
      hterm_right)
    rw [hsplit]; simpa [L] using hsum
  · rw [hsplit]; simp [L]

/-! ### Section 2: Degree-Based Mean-Field Continuity PDE and Ott/Antonsen Reduction -/

/-- Mean-field synaptic input current `I(k, t) = (K N / ⟨k⟩) ∑_{k'} P(k') a(k' → k) u(k', t)`
to neurons in degree class `k`. -/
noncomputable def synapticMeanFieldCurrent {κ : Type*} [Fintype κ] (K N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (u : κ → ℝ) (k : κ) : ℝ :=
  (K * N / mk) * ∑ k' : κ, P k' * a k' k * u k'

theorem synapticMeanFieldCurrent_def {κ : Type*} [Fintype κ] (K N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (u : κ → ℝ) (k : κ) :
    synapticMeanFieldCurrent K N mk P a u k =
      (K * N / mk) * ∑ k' : κ, P k' * a k' k * u k' := by rfl

@[simp]
theorem synapticMeanFieldCurrent_apply {κ : Type*} [Fintype κ] (K N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (u : κ → ℝ) (k : κ) :
    synapticMeanFieldCurrent K N mk P a u k =
      (K * N / mk) * ∑ k' : κ, P k' * a k' k * u k' := by rfl

/-- Synaptic variable time-derivative RHS `(F̂ - u) / τ` (`τ du/dt = F̂ - u`). -/
noncomputable def synapticDegreeSynapseRHS (τ F_hat u : ℝ) : ℝ := (F_hat - u) / τ

theorem synapticDegreeSynapseRHS_def (τ F_hat u : ℝ) :
    synapticDegreeSynapseRHS τ F_hat u = (F_hat - u) / τ := by rfl

@[simp]
theorem synapticDegreeSynapseRHS_apply (τ F_hat u : ℝ) :
    synapticDegreeSynapseRHS τ F_hat u = (F_hat - u) / τ := by rfl

/-- Ott/Antonsen order-parameter vector field
`-i (b - 1)^2 / 2 + ((b + 1)^2 / 2) (-Δ + i η₀ + i I_val)`. -/
noncomputable def synapticOrderParamRHS (η₀ Δ I_val : ℝ) (b : ℂ) : ℂ :=
  -Complex.I * (b - 1) ^ 2 / 2 +
    (b + 1) ^ 2 / 2 * (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val)

theorem synapticOrderParamRHS_def (η₀ Δ I_val : ℝ) (b : ℂ) :
    synapticOrderParamRHS η₀ Δ I_val b =
      -Complex.I * (b - 1) ^ 2 / 2 +
        (b + 1) ^ 2 / 2 * (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val) := by rfl

@[simp]
theorem synapticOrderParamRHS_apply (η₀ Δ I_val : ℝ) (b : ℂ) :
    synapticOrderParamRHS η₀ Δ I_val b =
      -Complex.I * (b - 1) ^ 2 / 2 +
        (b + 1) ^ 2 / 2 * (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val) := by rfl

/-- **Synaptic Ott/Antonsen Reduction Theorem**: given a degree-indexed family `α k z t` that is
continuous and uniformly strictly contractive on the closed upper half-plane, holomorphic on the
open upper half-plane, solves the single-mode theta Riccati ODE on `ℝ`, and solves the
complexified Riccati ODE at the Lorentzian pole `η₀ + i Δ`:
1. `b(k, t) = α k (η₀ + i Δ) t` satisfies `‖b(k, t)‖ < 1` and equals the expected phase order
   parameter `∫ η, ∫ θ in 0..(2π), f(θ, η | k, t) e^{i θ} dθ dη`,
2. at every `(θ, η, k)`, the joint density `f(θ, η | k, t)` satisfies the continuity PDE
   `∂f/∂t + ∂(v f)/∂θ = 0`,
3. `b(k, ·)` solves the reduced ODE `db/dt = synapticOrderParamRHS η₀ Δ (I(k, t)) (b(k, t))`,
4. the expected threshold probability flux through `θ = π` equals
   `firingRateFromOrderParam (b(k, t))`.
-/
theorem synaptic_ottAntonsen_reduction {κ : Type*} [Fintype κ]
    (K N mk η₀ Δ : ℝ) (hΔ : 0 < Δ) (P : κ → ℝ) (a : κ → κ → ℝ)
    (u : κ → ℝ → ℝ) (α : κ → ℂ → ℝ → ℂ) (k : κ) (t : ℝ)
    (hcont : ContinuousOn (fun z : ℂ ↦ α k z t) {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ α k z t) {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α k z t‖ ≤ r)
    (hriccati_real : ∀ η : ℝ,
      HasDerivAt (fun s : ℝ ↦ α k ↑η s)
        (-Complex.I * (α k ↑η t - 1) ^ 2 / 2 +
          Complex.I * (α k ↑η t + 1) ^ 2 / 2 *
            ↑(η + synapticMeanFieldCurrent K N mk P a (fun k' ↦ u k' t) k)) t)
    (hriccati_pole :
      HasDerivAt (fun s : ℝ ↦ α k (↑η₀ + ↑Δ * Complex.I) s)
        (-Complex.I * (α k (↑η₀ + ↑Δ * Complex.I) t - 1) ^ 2 / 2 +
          Complex.I * (α k (↑η₀ + ↑Δ * Complex.I) t + 1) ^ 2 / 2 *
            ((↑η₀ + ↑Δ * Complex.I) +
              ↑(synapticMeanFieldCurrent K N mk P a (fun k' ↦ u k' t) k))) t) :
    let b : ℂ := α k (↑η₀ + ↑Δ * Complex.I) t
    let I_k : ℝ := synapticMeanFieldCurrent K N mk P a (fun k' ↦ u k' t) k
    ‖b‖ < 1 ∧
    b = (∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x t) θ η : ℂ) *
        Complex.exp (Complex.I * ↑θ)) ∧
    (∀ θ η : ℝ, ∃ df_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x s) θ η)
        df_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ thetaVelocity (η + I_k) φ *
        ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x t) φ η) dFlux_dθ θ ∧
      df_dt + dFlux_dθ = 0) ∧
    HasDerivAt (fun s : ℝ ↦ α k (↑η₀ + ↑Δ * Complex.I) s)
      (synapticOrderParamRHS η₀ Δ I_k b) t ∧
    (∫ η : ℝ, thetaVelocity (η + I_k) Real.pi *
      ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x t) Real.pi η) =
      firingRateFromOrderParam b := by
  dsimp only
  set I_k : ℝ := synapticMeanFieldCurrent K N mk P a (fun k' ↦ u k' t) k
  set b : ℂ := α k (↑η₀ + ↑Δ * Complex.I) t
  refine ⟨norm_uhp_orderParam_lt_one η₀ hΔ hbdd,
    (integral_ottAntonsenJointDensity_orderParam η₀ hΔ hcont hdiff hbdd).symm,
    fun θ η ↦ ?_, ?_, integral_thetaFlux_pi η₀ hΔ I_k hcont hdiff hbdd⟩
  · obtain ⟨r, hr1, hr⟩ := hbdd
    have hnorm : ‖α k ↑η t‖ < 1 := (hr ↑η (by simp)).trans_lt hr1
    exact ottAntonsen_joint_theta_continuity_pde η₀ Δ
      (α := fun x s ↦ α k ↑x s)
      (I_cur := fun s ↦ synapticMeanFieldCurrent K N mk P a (fun k' ↦ u k' s) k)
      hnorm (hriccati_real η) θ
  · rw [synapticOrderParamRHS_def, ← synapticRiccati_at_uhp_pole η₀ Δ I_k b]
    exact hriccati_pole

/-! ### Section 3: Neutral Assortativity, Reduced System, and Out-Degree Independence -/

/-- Neutral directed assortativity function `a(k' → k) = (k_out' * k_in) / (N * ⟨k⟩)`. -/
noncomputable def neutralDirectedAssortativity (N mk k_out' k_in : ℝ) : ℝ :=
  (k_out' * k_in) / (N * mk)

theorem neutralDirectedAssortativity_def (N mk k_out' k_in : ℝ) :
    neutralDirectedAssortativity N mk k_out' k_in = (k_out' * k_in) / (N * mk) := by rfl

@[simp]
theorem neutralDirectedAssortativity_apply (N mk k_out' k_in : ℝ) :
    neutralDirectedAssortativity N mk k_out' k_in = (k_out' * k_in) / (N * mk) := by rfl

/-- Product degree distribution `P(k_in, k_out) = p_in(k_in) * p_out(k_out)`. -/
def productDegreeDist {ι_in ι_out : Type*} (p_in : ι_in → ℝ) (p_out : ι_out → ℝ)
    (k : ι_in × ι_out) : ℝ :=
  p_in k.1 * p_out k.2

theorem productDegreeDist_def {ι_in ι_out : Type*} (p_in : ι_in → ℝ) (p_out : ι_out → ℝ)
    (k : ι_in × ι_out) :
    productDegreeDist p_in p_out k = p_in k.1 * p_out k.2 := by rfl

@[simp]
theorem productDegreeDist_apply {ι_in ι_out : Type*} (p_in : ι_in → ℝ) (p_out : ι_out → ℝ)
    (k : ι_in × ι_out) :
    productDegreeDist p_in p_out k = p_in k.1 * p_out k.2 := by rfl

/-- Factorized synaptic mean-field current under neutral assortativity and independent in- and
out-degrees: the result depends only on the in-degree `i` and not on `j : ι_out`. -/
theorem synapticMeanFieldCurrent_neutral_factor {ι_in ι_out : Type*}
    [Fintype ι_in] [Fintype ι_out]
    (K N mk : ℝ) (hN : N ≠ 0) (hmk : mk ≠ 0)
    (k_in : ι_in → ℝ) (k_out : ι_out → ℝ)
    (p_in : ι_in → ℝ) (p_out : ι_out → ℝ) (u : ι_in × ι_out → ℝ)
    (i : ι_in) (j : ι_out) :
    synapticMeanFieldCurrent K N mk (productDegreeDist p_in p_out)
        (fun k' k ↦ neutralDirectedAssortativity N mk (k_out k'.2) (k_in k.1)) u (i, j) =
      (K * k_in i / mk ^ 2) *
        ∑ i' : ι_in, ∑ j' : ι_out, p_in i' * p_out j' * k_out j' * u (i', j') := by
  rw [synapticMeanFieldCurrent_def, Fintype.sum_prod_type]
  have hterm : ∀ i' : ι_in, ∀ j' : ι_out,
      productDegreeDist p_in p_out (i', j') *
          neutralDirectedAssortativity N mk (k_out j') (k_in i) * u (i', j') =
        (k_in i / (N * mk)) * (p_in i' * p_out j' * k_out j' * u (i', j')) := fun i' j' ↦ by
    rw [productDegreeDist_def, neutralDirectedAssortativity_def]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp

/-- Simplification of the neutral-assortativity synaptic current when `u(i', j') = u_in i'` is
independent of out-degree and the out-degree distribution has mean `∑ j', p_out j' * k_out j' = mk`.
-/
theorem synapticMeanFieldCurrent_independent_outDegree {ι_in ι_out : Type*}
    [Fintype ι_in] [Fintype ι_out]
    (K N mk : ℝ) (hN : N ≠ 0) (hmk : mk ≠ 0)
    (k_in : ι_in → ℝ) (k_out : ι_out → ℝ)
    (p_in : ι_in → ℝ) (p_out : ι_out → ℝ)
    (hmean : (∑ j' : ι_out, p_out j' * k_out j') = mk)
    (u_in : ι_in → ℝ) (i : ι_in) (j : ι_out) :
    synapticMeanFieldCurrent K N mk (productDegreeDist p_in p_out)
        (fun k' k ↦ neutralDirectedAssortativity N mk (k_out k'.2) (k_in k.1))
        (fun k' ↦ u_in k'.1) (i, j) =
      (K * k_in i / mk) * ∑ i' : ι_in, p_in i' * u_in i' := by
  rw [synapticMeanFieldCurrent_neutral_factor K N mk hN hmk k_in k_out p_in p_out _ i j]
  have hsum : (∑ i' : ι_in, ∑ j' : ι_out, p_in i' * p_out j' * k_out j' * u_in i') =
      mk * ∑ i' : ι_in, p_in i' * u_in i' := by
    calc (∑ i' : ι_in, ∑ j' : ι_out, p_in i' * p_out j' * k_out j' * u_in i')
        = ∑ i' : ι_in, (p_in i' * u_in i') * ∑ j' : ι_out, p_out j' * k_out j' := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ ↦ by ring
      _ = ∑ i' : ι_in, (p_in i' * u_in i') * mk := by simp_rw [hmean]
      _ = (∑ i' : ι_in, p_in i' * u_in i') * mk := by rw [← Finset.sum_mul]
      _ = mk * ∑ i' : ι_in, p_in i' * u_in i' := mul_comm _ _
  rw [hsum]; field_simp

/-- Population mean synaptic activity `s = ∑ i, p_in i * u_in i`. -/
def synapticPopulationMean {ι_in : Type*} [Fintype ι_in]
    (p_in : ι_in → ℝ) (u_in : ι_in → ℝ) : ℝ :=
  ∑ i : ι_in, p_in i * u_in i

theorem synapticPopulationMean_def {ι_in : Type*} [Fintype ι_in]
    (p_in : ι_in → ℝ) (u_in : ι_in → ℝ) :
    synapticPopulationMean p_in u_in = ∑ i : ι_in, p_in i * u_in i := by rfl

@[simp]
theorem synapticPopulationMean_apply {ι_in : Type*} [Fintype ι_in]
    (p_in : ι_in → ℝ) (u_in : ι_in → ℝ) :
    synapticPopulationMean p_in u_in = ∑ i : ι_in, p_in i * u_in i := by rfl

/-- Trajectory solution predicate for the full degree-pair `(k_in, k_out)` Ott/Antonsen synaptic
ODE system on `[t₀, t₁]` under neutral assortativity and independent degree marginals. -/
def IsFullAssortativeSynapticSystem {ι_in ι_out : Type*} [Fintype ι_in] [Fintype ι_out]
    (η₀ Δ K N mk τ : ℝ) (k_in : ι_in → ℝ) (k_out : ι_out → ℝ)
    (p_in : ι_in → ℝ) (p_out : ι_out → ℝ) (t₀ t₁ : ℝ)
    (b : ι_in × ι_out → ℝ → ℂ) (u : ι_in × ι_out → ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
  (∀ k t, t ∈ Icc t₀ t₁ →
    HasDerivWithinAt (b k)
      (synapticOrderParamRHS η₀ Δ
        (synapticMeanFieldCurrent K N mk (productDegreeDist p_in p_out)
          (fun k' k'' ↦ neutralDirectedAssortativity N mk (k_out k'.2) (k_in k''.1))
          (fun k' ↦ u k' t) k)
        (b k t))
      (Icc t₀ t₁) t) ∧
  (∀ k t, t ∈ Icc t₀ t₁ →
    ∃ u', HasDerivWithinAt (u k) u' (Icc t₀ t₁) t ∧
      τ * u' = firingRateFromOrderParam (b k t) - u k t)

theorem isFullAssortativeSynapticSystem_def {ι_in ι_out : Type*} [Fintype ι_in] [Fintype ι_out]
    (η₀ Δ K N mk τ : ℝ) (k_in : ι_in → ℝ) (k_out : ι_out → ℝ)
    (p_in : ι_in → ℝ) (p_out : ι_out → ℝ) (t₀ t₁ : ℝ)
    (b : ι_in × ι_out → ℝ → ℂ) (u : ι_in × ι_out → ℝ → ℝ) :
    IsFullAssortativeSynapticSystem η₀ Δ K N mk τ k_in k_out p_in p_out t₀ t₁ b u ↔
      t₀ ≤ t₁ ∧
      (∀ k t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (b k)
          (synapticOrderParamRHS η₀ Δ
            (synapticMeanFieldCurrent K N mk (productDegreeDist p_in p_out)
              (fun k' k'' ↦ neutralDirectedAssortativity N mk (k_out k'.2) (k_in k''.1))
              (fun k' ↦ u k' t) k)
            (b k t))
          (Icc t₀ t₁) t) ∧
      (∀ k t, t ∈ Icc t₀ t₁ →
        ∃ u', HasDerivWithinAt (u k) u' (Icc t₀ t₁) t ∧
          τ * u' = firingRateFromOrderParam (b k t) - u k t) := by rfl

/-- Trajectory solution predicate for the reduced `(N_{k_in} + 1)`-dimensional synaptic ODE system
(`τ ds/dt = ∑ p_in F(b_i) - s` and `db_i/dt = synapticOrderParamRHS η₀ Δ (K k_in(i) s / mk) b_i`)
on `[t₀, t₁]`. -/
def IsReducedSynapticSystem {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk τ : ℝ) (k_in : ι_in → ℝ) (p_in : ι_in → ℝ) (t₀ t₁ : ℝ)
    (b : ι_in → ℝ → ℂ) (s : ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
  (∀ t ∈ Icc t₀ t₁,
    ∃ s', HasDerivWithinAt s s' (Icc t₀ t₁) t ∧
      τ * s' = (∑ i : ι_in, p_in i * firingRateFromOrderParam (b i t)) - s t) ∧
  (∀ i t, t ∈ Icc t₀ t₁ →
    HasDerivWithinAt (b i) (synapticOrderParamRHS η₀ Δ (K * k_in i * s t / mk) (b i t))
      (Icc t₀ t₁) t)

theorem isReducedSynapticSystem_def {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk τ : ℝ) (k_in : ι_in → ℝ) (p_in : ι_in → ℝ) (t₀ t₁ : ℝ)
    (b : ι_in → ℝ → ℂ) (s : ℝ → ℝ) :
    IsReducedSynapticSystem η₀ Δ K mk τ k_in p_in t₀ t₁ b s ↔
      t₀ ≤ t₁ ∧
      (∀ t ∈ Icc t₀ t₁,
        ∃ s', HasDerivWithinAt s s' (Icc t₀ t₁) t ∧
          τ * s' = (∑ i : ι_in, p_in i * firingRateFromOrderParam (b i t)) - s t) ∧
      (∀ i t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (b i) (synapticOrderParamRHS η₀ Δ (K * k_in i * s t / mk) (b i t))
          (Icc t₀ t₁) t) := by rfl

/-- **Reduction from `u(k_in, t)` to `s(t)`**: any solution `(b_in, u_in)` of the in-degree
synaptic ODEs yields a solution `(b_in, s)` of `IsReducedSynapticSystem` with
`s(t) = synapticPopulationMean p_in (fun i ↦ u_in i t)`. -/
theorem reducedSynapticSystem_of_inDegree {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk τ : ℝ) (k_in p_in : ι_in → ℝ) (t₀ t₁ : ℝ)
    (b_in : ι_in → ℝ → ℂ) (u_in : ι_in → ℝ → ℝ)
    (ht : t₀ ≤ t₁)
    (hu : ∀ i t, t ∈ Icc t₀ t₁ →
      ∃ u', HasDerivWithinAt (u_in i) u' (Icc t₀ t₁) t ∧
        τ * u' = firingRateFromOrderParam (b_in i t) - u_in i t)
    (hb : ∀ i t, t ∈ Icc t₀ t₁ →
      HasDerivWithinAt (b_in i)
        (synapticOrderParamRHS η₀ Δ
          ((K * k_in i / mk) * synapticPopulationMean p_in (fun j ↦ u_in j t))
          (b_in i t))
        (Icc t₀ t₁) t) :
    IsReducedSynapticSystem η₀ Δ K mk τ k_in p_in t₀ t₁ b_in
      (fun t ↦ synapticPopulationMean p_in (fun i ↦ u_in i t)) := by
  refine ⟨ht, fun t hm ↦ ?_, fun i t hm ↦ ?_⟩
  · choose u' hu'_d hu'_eq using fun i ↦ hu i t hm
    refine ⟨∑ i : ι_in, p_in i * u' i, ?_, ?_⟩
    · simpa [synapticPopulationMean_def] using
        HasDerivWithinAt.fun_sum fun i _ ↦ (hu'_d i).const_mul (p_in i)
    · dsimp only; rw [synapticPopulationMean_def, Finset.mul_sum]
      calc ∑ i : ι_in, τ * (p_in i * u' i)
          = ∑ i : ι_in, p_in i * (τ * u' i) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : ι_in, p_in i * (firingRateFromOrderParam (b_in i t) - u_in i t) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hu'_eq i]
        _ = (∑ i : ι_in, p_in i * firingRateFromOrderParam (b_in i t)) -
              ∑ i : ι_in, p_in i * u_in i t := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
  · convert hb i t hm using 2
    ring

/-- **Forward Lift**: any solution `(b_in, u_in)` depending only on in-degree lifts to a solution
`(fun k t ↦ b_in k.1 t, fun k t ↦ u_in k.1 t)` of `IsFullAssortativeSynapticSystem` for every
out-degree distribution `(p_out, k_out)` with mean `mk` (`N ≠ 0`, `mk ≠ 0`). -/
theorem fullAssortativeSynapticSystem_lift {ι_in ι_out : Type*} [Fintype ι_in] [Fintype ι_out]
    (η₀ Δ K N mk τ : ℝ) (hN : N ≠ 0) (hmk : mk ≠ 0)
    (k_in : ι_in → ℝ) (k_out : ι_out → ℝ)
    (p_in : ι_in → ℝ) (p_out : ι_out → ℝ)
    (hmean : (∑ j' : ι_out, p_out j' * k_out j') = mk)
    (t₀ t₁ : ℝ) (b_in : ι_in → ℝ → ℂ) (u_in : ι_in → ℝ → ℝ) (ht : t₀ ≤ t₁)
    (hb : ∀ i t, t ∈ Icc t₀ t₁ →
      HasDerivWithinAt (b_in i)
        (synapticOrderParamRHS η₀ Δ
          ((K * k_in i / mk) * synapticPopulationMean p_in (fun i' ↦ u_in i' t))
          (b_in i t))
        (Icc t₀ t₁) t)
    (hu : ∀ i t, t ∈ Icc t₀ t₁ →
      ∃ u', HasDerivWithinAt (u_in i) u' (Icc t₀ t₁) t ∧
        τ * u' = firingRateFromOrderParam (b_in i t) - u_in i t) :
    IsFullAssortativeSynapticSystem η₀ Δ K N mk τ k_in k_out p_in p_out t₀ t₁
      (fun k t ↦ b_in k.1 t) (fun k t ↦ u_in k.1 t) := by
  refine ⟨ht, fun k t hm ↦ ?_, fun k t hm ↦ hu k.1 t hm⟩
  convert hb k.1 t hm using 2
  rw [synapticPopulationMean_def]
  exact synapticMeanFieldCurrent_independent_outDegree K N mk hN hmk k_in k_out p_in p_out
    hmean (fun i' ↦ u_in i' t) k.1 k.2

private lemma firingRateFromOrderParam_lipschitz {b₁ b₂ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd₁ : δ ≤ ‖1 + b₁‖) (hd₂ : δ ≤ ‖1 + b₂‖) :
    |firingRateFromOrderParam b₁ - firingRateFromOrderParam b₂| ≤
      (2 / (Real.pi * δ ^ 2)) * ‖b₁ - b₂‖ := by
  have h1b₁ : 1 + b₁ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hd₁)
  have h1b₂ : 1 + b₂ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hd₂)
  rw [firingRateFromOrderParam_def, firingRateFromOrderParam_def, ← mul_sub]
  have hdiff : ((1 - star b₁) / (1 + star b₁)).re - ((1 - star b₂) / (1 + star b₂)).re =
      (2 * (star b₂ - star b₁) / ((1 + star b₁) * (1 + star b₂))).re := by
    rw [← Complex.sub_re]; congr 1
    have hne1 : 1 + star b₁ ≠ 0 := by
      rw [show (1 : ℂ) + star b₁ = star (1 + b₁) by simp]; exact star_ne_zero.mpr h1b₁
    have hne2 : 1 + star b₂ ≠ 0 := by
      rw [show (1 : ℂ) + star b₂ = star (1 + b₂) by simp]; exact star_ne_zero.mpr h1b₂
    field_simp; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  have hre_le : |(2 * (star b₂ - star b₁) / ((1 + star b₁) * (1 + star b₂))).re| ≤
      ‖2 * (star b₂ - star b₁) / ((1 + star b₁) * (1 + star b₂))‖ :=
    Complex.abs_re_le_norm _
  have hnorm_eq : ‖2 * (star b₂ - star b₁) / ((1 + star b₁) * (1 + star b₂))‖ =
      2 * ‖b₁ - b₂‖ / (‖1 + b₁‖ * ‖1 + b₂‖) := by
    rw [norm_div, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    rw [show star b₂ - star b₁ = -(star (b₁ - b₂)) by simp, norm_neg, norm_star]
    rw [show (1 : ℂ) + star b₁ = star (1 + b₁) by simp,
      show (1 : ℂ) + star b₂ = star (1 + b₂) by simp, norm_star, norm_star]
  have hden_ge : δ ^ 2 ≤ ‖1 + b₁‖ * ‖1 + b₂‖ := by nlinarith
  calc (1 / Real.pi) * |(2 * (star b₂ - star b₁) / ((1 + star b₁) * (1 + star b₂))).re|
      ≤ (1 / Real.pi) * (2 * ‖b₁ - b₂‖ / (‖1 + b₁‖ * ‖1 + b₂‖)) := by
        gcongr; exact hre_le.trans_eq hnorm_eq
    _ ≤ (1 / Real.pi) * (2 * ‖b₁ - b₂‖ / δ ^ 2) := by
        gcongr
    _ = (2 / (Real.pi * δ ^ 2)) * ‖b₁ - b₂‖ := by ring

private lemma synapticOrderParamRHS_lipschitz (η₀ Δ : ℝ) {I₁ I₂ : ℝ} {b₁ b₂ : ℂ}
    (hb₁ : ‖b₁‖ ≤ 1) (hb₂ : ‖b₂‖ ≤ 1) :
    ‖synapticOrderParamRHS η₀ Δ I₁ b₁ - synapticOrderParamRHS η₀ Δ I₂ b₂‖ ≤
      (4 + 2 * (|Δ| + |η₀| + |I₁|)) * ‖b₁ - b₂‖ + 2 * |I₁ - I₂| := by
  rw [synapticOrderParamRHS_def, synapticOrderParamRHS_def]
  set c₁ : ℂ := -↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I₁
  set c₂ : ℂ := -↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I₂
  have hsplit :
      (-Complex.I * (b₁ - 1) ^ 2 / 2 + (b₁ + 1) ^ 2 / 2 * c₁) -
        (-Complex.I * (b₂ - 1) ^ 2 / 2 + (b₂ + 1) ^ 2 / 2 * c₂) =
      ((-Complex.I / 2) * (b₁ + b₂ - 2) + (c₁ / 2) * (b₁ + b₂ + 2)) * (b₁ - b₂) +
        ((b₂ + 1) ^ 2 / 2) * (c₁ - c₂) := by ring
  rw [hsplit]
  have hsub1 : ‖b₁ + b₂ - 2‖ ≤ 4 := by
    calc ‖b₁ + b₂ - 2‖ ≤ ‖b₁ + b₂‖ + ‖(2 : ℂ)‖ := norm_sub_le (b₁ + b₂) 2
      _ ≤ (‖b₁‖ + ‖b₂‖) + ‖(2 : ℂ)‖ := add_le_add_left (norm_add_le b₁ b₂) ‖(2 : ℂ)‖
      _ ≤ 1 + 1 + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
      _ = 4 := by norm_num
  have hadd1 : ‖b₁ + b₂ + 2‖ ≤ 4 := by
    calc ‖b₁ + b₂ + 2‖ ≤ ‖b₁ + b₂‖ + ‖(2 : ℂ)‖ := norm_add_le (b₁ + b₂) 2
      _ ≤ (‖b₁‖ + ‖b₂‖) + ‖(2 : ℂ)‖ := add_le_add_left (norm_add_le b₁ b₂) ‖(2 : ℂ)‖
      _ ≤ 1 + 1 + 2 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
      _ = 4 := by norm_num
  have hb2p1 : ‖b₂ + 1‖ ≤ 2 :=
    (norm_add_le b₂ 1).trans (by rw [norm_one]; linarith)
  have hc1 : ‖c₁‖ ≤ |Δ| + |η₀| + |I₁| := by
    dsimp [c₁]
    calc ‖(-↑Δ : ℂ) + Complex.I * ↑η₀ + Complex.I * ↑I₁‖
        ≤ ‖(-↑Δ : ℂ) + Complex.I * ↑η₀‖ + ‖Complex.I * ↑I₁‖ := norm_add_le _ _
      _ ≤ (‖(-↑Δ : ℂ)‖ + ‖Complex.I * ↑η₀‖) + ‖Complex.I * ↑I₁‖ :=
          add_le_add_left (norm_add_le (-↑Δ : ℂ) (Complex.I * ↑η₀)) _
      _ = |Δ| + |η₀| + |I₁| := by
          simp [Complex.norm_I, Complex.norm_real]
  have hcdiff : ‖c₁ - c₂‖ = |I₁ - I₂| := by
    dsimp [c₁, c₂]
    have heq : (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I₁) -
        (-↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I₂) = Complex.I * ↑(I₁ - I₂) := by
      push_cast; ring
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(-Complex.I / 2) * (b₁ + b₂ - 2)‖ ≤ 2 := by
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    linarith
  have h2 : ‖(c₁ / 2) * (b₁ + b₂ + 2)‖ ≤ 2 * (|Δ| + |η₀| + |I₁|) := by
    rw [norm_mul, norm_div, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    nlinarith [norm_nonneg c₁]
  have h3 : ‖(b₂ + 1) ^ 2 / 2‖ ≤ 2 := by
    rw [norm_div, norm_pow, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    nlinarith [norm_nonneg (b₂ + 1)]
  calc ‖((-Complex.I / 2) * (b₁ + b₂ - 2) + (c₁ / 2) * (b₁ + b₂ + 2)) * (b₁ - b₂) +
          ((b₂ + 1) ^ 2 / 2) * (c₁ - c₂)‖
      ≤ ‖((-Complex.I / 2) * (b₁ + b₂ - 2) + (c₁ / 2) * (b₁ + b₂ + 2)) * (b₁ - b₂)‖ +
          ‖((b₂ + 1) ^ 2 / 2) * (c₁ - c₂)‖ := norm_add_le _ _
    _ = ‖(-Complex.I / 2) * (b₁ + b₂ - 2) + (c₁ / 2) * (b₁ + b₂ + 2)‖ * ‖b₁ - b₂‖ +
          ‖(b₂ + 1) ^ 2 / 2‖ * ‖c₁ - c₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ (‖(-Complex.I / 2) * (b₁ + b₂ - 2)‖ + ‖(c₁ / 2) * (b₁ + b₂ + 2)‖) * ‖b₁ - b₂‖ +
          2 * |I₁ - I₂| := by
        gcongr
        · exact norm_add_le _ _
        · rw [hcdiff]
    _ ≤ (2 + 2 * (|Δ| + |η₀| + |I₁|)) * ‖b₁ - b₂‖ + 2 * |I₁ - I₂| := by gcongr
    _ ≤ (4 + 2 * (|Δ| + |η₀| + |I₁|)) * ‖b₁ - b₂‖ + 2 * |I₁ - I₂| := by
        gcongr; norm_num

private lemma exists_pos_lower_bound_on_Icc_prod {α : Type*} [Finite α] [Nonempty α]
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : α → ℝ → ℂ}
    (hcont : ∀ k, ContinuousOn (f k) (Icc t₀ t₁)) (hne : ∀ k, ∀ t ∈ Icc t₀ t₁, f k t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ t ∈ Icc t₀ t₁, δ ≤ ‖f k t‖ := by
  cases nonempty_fintype α
  have hmin : ∀ k : α, ∃ δk : ℝ, 0 < δk ∧ ∀ t ∈ Icc t₀ t₁, δk ≤ ‖f k t‖ := fun k ↦ by
    rcases isCompact_Icc.exists_isMinOn ⟨t₀, ⟨le_rfl, ht⟩⟩
        (continuous_norm.comp_continuousOn (hcont k)) with ⟨tk, htk_mem, htk_min⟩
    exact ⟨‖f k tk‖, norm_pos_iff.mpr (hne k tk htk_mem), fun t ht_mem ↦ htk_min ht_mem⟩
  choose δk hδk_pos hδk_le using hmin
  rcases Finset.exists_min_image Finset.univ δk Finset.univ_nonempty with ⟨k0, _, hk0_min⟩
  exact ⟨δk k0, hδk_pos k0, fun k t hm ↦ (hk0_min k (Finset.mem_univ k)).trans (hδk_le k t hm)⟩

private lemma exists_upper_bound_on_Icc_prod {α : Type*} [Finite α] [Nonempty α]
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : α → ℝ → ℝ} (hcont : ∀ k, ContinuousOn (f k) (Icc t₀ t₁)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∀ t ∈ Icc t₀ t₁, |f k t| ≤ M := by
  cases nonempty_fintype α
  have hmax : ∀ k : α, ∃ Mk : ℝ, ∀ t ∈ Icc t₀ t₁, |f k t| ≤ Mk := fun k ↦ by
    rcases isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, ht⟩⟩
        (continuous_abs.comp_continuousOn (hcont k)) with ⟨tk, _, htk_max⟩
    exact ⟨|f k tk|, fun t ht_mem ↦ htk_max ht_mem⟩
  choose Mk hMk using hmax
  rcases Finset.exists_max_image Finset.univ Mk Finset.univ_nonempty with ⟨k0, _, hk0_max⟩
  exact ⟨max (Mk k0) 0, le_max_right _ _,
    fun k t hm ↦ (hMk k t hm).trans ((hk0_max k (Finset.mem_univ k)).trans (le_max_left _ _))⟩

private lemma continuousOn_sum_univ {α E : Type*} [Fintype α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Set ℝ} (f : α → ℝ → E)
    (hf : ∀ a, ContinuousOn (f a) s) : ContinuousOn (fun x ↦ ∑ a : α, f a x) s := by
  classical
  have : ∀ t : Finset α, ContinuousOn (fun x ↦ ∑ a ∈ t, f a x) s := fun t ↦ by
    induction t using Finset.induction with
    | empty => simp [continuousOn_const]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact this Finset.univ

/-- **Dynamical Out-Degree Independence Theorem**:
For any two out-degree distributions `(p_out₁, k_out₁)` and `(p_out₂, k_out₂)` on nonempty finite
index sets with the same mean degree `mk > 0`, any two solutions `(b₁, u₁)` and `(b₂, u₂)` of
`IsFullAssortativeSynapticSystem` on `[t₀, t₁]` (`0 < τ`, `‖b_r‖ ≤ 1`, `1 + b_r ≠ 0`) that start
from `k_out`-independent initial data `b₀(i), u₀(i)` at `t₀` remain identical and `k_out`-
independent for all `t ∈ [t₀, t₁]`. -/
theorem synaptic_outDegree_independence_gronwall
    {ι_in ι_out₁ ι_out₂ : Type*}
    [Fintype ι_in] [Fintype ι_out₁] [Fintype ι_out₂]
    [Nonempty ι_in] [Nonempty ι_out₁] [Nonempty ι_out₂]
    {η₀ Δ K N₁ N₂ mk τ t₀ t₁ : ℝ}
    (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) (hmk : 0 < mk) (hτ : 0 < τ)
    {k_in : ι_in → ℝ} {k_out₁ : ι_out₁ → ℝ} {k_out₂ : ι_out₂ → ℝ}
    {p_in : ι_in → ℝ} {p_out₁ : ι_out₁ → ℝ} {p_out₂ : ι_out₂ → ℝ}
    (hmean₁ : (∑ j : ι_out₁, p_out₁ j * k_out₁ j) = mk)
    (hmean₂ : (∑ j : ι_out₂, p_out₂ j * k_out₂ j) = mk)
    {b₁ : ι_in × ι_out₁ → ℝ → ℂ} {u₁ : ι_in × ι_out₁ → ℝ → ℝ}
    {b₂ : ι_in × ι_out₂ → ℝ → ℂ} {u₂ : ι_in × ι_out₂ → ℝ → ℝ}
    (hsol₁ : IsFullAssortativeSynapticSystem η₀ Δ K N₁ mk τ k_in k_out₁ p_in p_out₁ t₀ t₁ b₁ u₁)
    (hsol₂ : IsFullAssortativeSynapticSystem η₀ Δ K N₂ mk τ k_in k_out₂ p_in p_out₂ t₀ t₁ b₂ u₂)
    (hb₁_norm : ∀ k, ∀ t ∈ Icc t₀ t₁, ‖b₁ k t‖ ≤ 1)
    (hb₂_norm : ∀ k, ∀ t ∈ Icc t₀ t₁, ‖b₂ k t‖ ≤ 1)
    (hb₁_den : ∀ k, ∀ t ∈ Icc t₀ t₁, 1 + b₁ k t ≠ 0)
    (hb₂_den : ∀ k, ∀ t ∈ Icc t₀ t₁, 1 + b₂ k t ≠ 0)
    (b₀ : ι_in → ℂ) (u₀ : ι_in → ℝ)
    (hb₁_init : ∀ i j₁, b₁ (i, j₁) t₀ = b₀ i)
    (hb₂_init : ∀ i j₂, b₂ (i, j₂) t₀ = b₀ i)
    (hu₁_init : ∀ i j₁, u₁ (i, j₁) t₀ = u₀ i)
    (hu₂_init : ∀ i j₂, u₂ (i, j₂) t₀ = u₀ i) :
    ∀ t ∈ Icc t₀ t₁, ∀ i : ι_in, ∀ j₁ : ι_out₁, ∀ j₂ : ι_out₂,
      b₁ (i, j₁) t = b₂ (i, j₂) t ∧ u₁ (i, j₁) t = u₂ (i, j₂) t := by
  rcases hsol₁ with ⟨ht, hb₁_d, hu₁_d⟩
  rcases hsol₂ with ⟨_, hb₂_d, hu₂_d⟩
  have hb₁_cont : ∀ k, ContinuousOn (b₁ k) (Icc t₀ t₁) := fun k t hm ↦
    (hb₁_d k t hm).continuousWithinAt
  have hb₂_cont : ∀ k, ContinuousOn (b₂ k) (Icc t₀ t₁) := fun k t hm ↦
    (hb₂_d k t hm).continuousWithinAt
  have hu₁_cont : ∀ k, ContinuousOn (u₁ k) (Icc t₀ t₁) := fun k t hm ↦ by
    rcases hu₁_d k t hm with ⟨u', hd, _⟩; exact hd.continuousWithinAt
  have hu₂_cont : ∀ k, ContinuousOn (u₂ k) (Icc t₀ t₁) := fun k t hm ↦ by
    rcases hu₂_d k t hm with ⟨u', hd, _⟩; exact hd.continuousWithinAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := exists_pos_lower_bound_on_Icc_prod ht
    (fun k ↦ continuousOn_const.add (hb₁_cont k)) hb₁_den
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := exists_pos_lower_bound_on_Icc_prod ht
    (fun k ↦ continuousOn_const.add (hb₂_cont k)) hb₂_den
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let I₁ : ι_in × ι_out₁ → ℝ → ℝ := fun k t ↦
    synapticMeanFieldCurrent K N₁ mk (productDegreeDist p_in p_out₁)
      (fun k' k'' ↦ neutralDirectedAssortativity N₁ mk (k_out₁ k'.2) (k_in k''.1))
      (fun k' ↦ u₁ k' t) k
  let I₂ : ι_in × ι_out₂ → ℝ → ℝ := fun k t ↦
    synapticMeanFieldCurrent K N₂ mk (productDegreeDist p_in p_out₂)
      (fun k' k'' ↦ neutralDirectedAssortativity N₂ mk (k_out₂ k'.2) (k_in k''.1))
      (fun k' ↦ u₂ k' t) k
  have hI₁_cont : ∀ k, ContinuousOn (I₁ k) (Icc t₀ t₁) := fun k ↦ by
    dsimp [I₁]
    simp_rw [synapticMeanFieldCurrent_def]
    refine continuousOn_const.mul (continuousOn_sum_univ _ fun k' ↦ ?_)
    exact continuousOn_const.mul (hu₁_cont k')
  obtain ⟨M_I, _, hM_I⟩ := exists_upper_bound_on_Icc_prod ht hI₁_cont
  let M_pout₁ : ℝ := ∑ j' : ι_out₁, |p_out₁ j' * k_out₁ j'|
  let M_pout₂ : ℝ := ∑ j' : ι_out₂, |p_out₂ j' * k_out₂ j'|
  let M_k : ℝ := ∑ i : ι_in, |k_in i|
  let M_p : ℝ := ∑ i' : ι_in, |p_in i'|
  let state : ℝ → PiLp 1 (fun _ : ι_in × ι_out₁ × ι_out₂ ↦ ℂ × ℝ) := fun t ↦
    WithLp.toLp 1 fun idx ↦
      (b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t,
       u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t)
  let derivState : ℝ → PiLp 1 (fun _ : ι_in × ι_out₁ × ι_out₂ ↦ ℂ × ℝ) := fun t ↦
    WithLp.toLp 1 fun idx ↦
      (synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
         synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t),
       (firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
         (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ)
  have hstate_cont : ContinuousOn state (Icc t₀ t₁) := by
    refine (PiLp.continuousLinearEquiv 1 ℝ
      (fun _ : ι_in × ι_out₁ × ι_out₂ ↦ ℂ × ℝ)).symm.continuous.comp_continuousOn ?_
    exact continuousOn_pi.2 fun idx ↦
      ((hb₁_cont (idx.1, idx.2.1)).sub (hb₂_cont (idx.1, idx.2.2))).prodMk
        ((hu₁_cont (idx.1, idx.2.1)).sub (hu₂_cont (idx.1, idx.2.2)))
  have hstate_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt state (derivState t) (Ici t) t := by
    intro t ht_Ico
    have hm : t ∈ Icc t₀ t₁ := Ico_subset_Icc_self ht_Ico
    have hIcc_nhds : Icc t₀ t₁ ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio t₁, Iio_mem_nhds ht_Ico.2, fun s hs ↦ ⟨ht_Ico.1.trans hs.2, hs.1.le⟩⟩
    have hcomp : ∀ idx : ι_in × ι_out₁ × ι_out₂,
        HasDerivWithinAt (fun s ↦ state s idx) (derivState t idx) (Ici t) t := fun idx ↦ by
      have hb1 := ((hb₁_d (idx.1, idx.2.1) t hm).mono_of_mem_nhdsWithin hIcc_nhds)
      have hb2 := ((hb₂_d (idx.1, idx.2.2) t hm).mono_of_mem_nhdsWithin hIcc_nhds)
      rcases hu₁_d (idx.1, idx.2.1) t hm with ⟨u1', hu1'_d, hu1'_eq⟩
      rcases hu₂_d (idx.1, idx.2.2) t hm with ⟨u2', hu2'_d, hu2'_eq⟩
      have hu1'_val : u1' =
          (firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ := by
        rw [eq_div_iff hτ.ne']; linarith
      have hu2'_val : u2' =
          (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ := by
        rw [eq_div_iff hτ.ne']; linarith
      have hu1 := (hu1'_val ▸ hu1'_d).mono_of_mem_nhdsWithin hIcc_nhds
      have hu2 := (hu2'_val ▸ hu2'_d).mono_of_mem_nhdsWithin hIcc_nhds
      exact (hb1.sub hb2).prodMk (hu1.sub hu2)
    have hpi : HasDerivWithinAt (fun s ↦ (state s : ∀ idx, ℂ × ℝ))
        (fun idx ↦ derivState t idx) (Ici t) t :=
      hasDerivWithinAt_pi.mpr hcomp
    exact ((PiLp.continuousLinearEquiv 1 ℝ
      (fun _ : ι_in × ι_out₁ × ι_out₂ ↦ ℂ × ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi)
  have hstate_init : state t₀ = 0 := by
    ext idx
    · simp [state, hb₁_init, hb₂_init]
    · simp [state, hu₁_init, hu₂_init]
  let C_b : ℝ := 4 + 2 * (|Δ| + |η₀| + M_I)
  let C_F : ℝ := 2 / (Real.pi * δ ^ 2)
  let N_card : ℝ := (Fintype.card (ι_in × ι_out₁ × ι_out₂) : ℝ)
  let C_I : ℝ := 2 * (|K| * M_k / mk ^ 3) * M_p * M_pout₁ * M_pout₂
  let K_gron : ℝ := N_card * (C_b + (C_F + 1) / τ) + C_I * (Fintype.card (ι_out₁ × ι_out₂) : ℝ)
  have hbound : ∀ t ∈ Ico t₀ t₁, ‖derivState t‖ ≤ K_gron * ‖state t‖ := by
    intro t ht_Ico
    have hm : t ∈ Icc t₀ t₁ := Ico_subset_Icc_self ht_Ico
    have hE_eq : ‖state t‖ =
        ∑ idx : ι_in × ι_out₁ × ι_out₂,
          max ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖
              |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t| := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [state, Prod.norm_def, Real.norm_eq_abs]
    have hD_eq : ‖derivState t‖ =
        ∑ idx : ι_in × ι_out₁ × ι_out₂,
          max ‖synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
                  synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t)‖
              |(firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
                (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) -
                  u₂ (idx.1, idx.2.2) t) / τ| := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [derivState, Prod.norm_def, Real.norm_eq_abs]
    have hE_ge_b : ∀ i j₁ j₂, ‖b₁ (i, j₁) t - b₂ (i, j₂) t‖ ≤ ‖state t‖ := fun i j₁ j₂ ↦ by
      rw [hE_eq]
      have hle : max ‖b₁ (i, j₁) t - b₂ (i, j₂) t‖ |u₁ (i, j₁) t - u₂ (i, j₂) t| ≤
          ∑ idx : ι_in × ι_out₁ × ι_out₂,
            max ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖
                |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t| :=
        Finset.single_le_sum (f := fun idx : ι_in × ι_out₁ × ι_out₂ ↦
            max ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖
                |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ (i, j₁, j₂))
      exact (le_max_left _ _).trans hle
    have hE_ge_u : ∀ i j₁ j₂, |u₁ (i, j₁) t - u₂ (i, j₂) t| ≤ ‖state t‖ := fun i j₁ j₂ ↦ by
      rw [hE_eq]
      have hle : max ‖b₁ (i, j₁) t - b₂ (i, j₂) t‖ |u₁ (i, j₁) t - u₂ (i, j₂) t| ≤
          ∑ idx : ι_in × ι_out₁ × ι_out₂,
            max ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖
                |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t| :=
        Finset.single_le_sum (f := fun idx : ι_in × ι_out₁ × ι_out₂ ↦
            max ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖
                |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ (i, j₁, j₂))
      exact (le_max_right _ _).trans hle
    have hIdiff : ∀ i j₁ j₂,
        |I₁ (i, j₁) t - I₂ (i, j₂) t| ≤
          (|K| * |k_in i| / mk ^ 3) * M_p * M_pout₁ * M_pout₂ * ‖state t‖ := by
      intro i j₁ j₂
      dsimp only [I₁, I₂]
      rw [synapticMeanFieldCurrent_neutral_factor K N₁ mk hN₁ hmk.ne' k_in k_out₁ p_in p_out₁ _ i
          j₁,
        synapticMeanFieldCurrent_neutral_factor K N₂ mk hN₂ hmk.ne' k_in k_out₂ p_in p_out₂ _ i j₂]
      let S₁ : ℝ := ∑ i' : ι_in, ∑ j' : ι_out₁, p_in i' * p_out₁ j' * k_out₁ j' * u₁ (i', j') t
      let S₂ : ℝ := ∑ i' : ι_in, ∑ j' : ι_out₂, p_in i' * p_out₂ j' * k_out₂ j' * u₂ (i', j') t
      have hS1_exp : S₁ * mk =
          ∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
            p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') * u₁ (i', j₁') t := by
        dsimp [S₁]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁' _ ↦ ?_
        calc p_in i' * p_out₁ j₁' * k_out₁ j₁' * u₁ (i', j₁') t * mk
            = (p_in i' * p_out₁ j₁' * k_out₁ j₁' * u₁ (i', j₁') t) *
                ∑ j₂' : ι_out₂, p_out₂ j₂' * k_out₂ j₂' := by rw [hmean₂]
          _ = ∑ j₂' : ι_out₂, p_in i' * (p_out₁ j₁' * k_out₁ j₁') *
                (p_out₂ j₂' * k_out₂ j₂') * u₁ (i', j₁') t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂' _ ↦ by ring
      have hS2_exp : S₂ * mk =
          ∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
            p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') * u₂ (i', j₂') t := by
        dsimp [S₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        calc (∑ j₂' : ι_out₂, p_in i' * p_out₂ j₂' * k_out₂ j₂' * u₂ (i', j₂') t) * mk
            = (∑ j₁' : ι_out₁, p_out₁ j₁' * k_out₁ j₁') *
                ∑ j₂' : ι_out₂, p_in i' * p_out₂ j₂' * k_out₂ j₂' * u₂ (i', j₂') t := by
              rw [hmean₁, mul_comm]
          _ = ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
                p_in i' * (p_out₁ j₁' * k_out₁ j₁') *
                  (p_out₂ j₂' * k_out₂ j₂') * u₂ (i', j₂') t := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁' _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂' _ ↦ by ring
      have hdiff_sum : S₁ - S₂ =
          (∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
            p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
              (u₁ (i', j₁') t - u₂ (i', j₂') t)) / mk := by
        rw [eq_div_iff hmk.ne', sub_mul, hS1_exp, hS2_exp]
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      have hS_abs : |S₁ - S₂| ≤ (M_p * M_pout₁ * M_pout₂ / mk) * ‖state t‖ := by
        rw [hdiff_sum, abs_div, abs_of_pos hmk]
        have hsum_le : |∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
            p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
              (u₁ (i', j₁') t - u₂ (i', j₂') t)| ≤
            M_p * M_pout₁ * M_pout₂ * ‖state t‖ := by
          calc |∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
                p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
                  (u₁ (i', j₁') t - u₂ (i', j₂') t)|
              ≤ ∑ i' : ι_in, |∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
                  p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
                    (u₁ (i', j₁') t - u₂ (i', j₂') t)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i' : ι_in, ∑ j₁' : ι_out₁, |∑ j₂' : ι_out₂,
                  p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
                    (u₁ (i', j₁') t - u₂ (i', j₂') t)| :=
                  Finset.sum_le_sum fun i' _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
                  |p_in i' * (p_out₁ j₁' * k_out₁ j₁') * (p_out₂ j₂' * k_out₂ j₂') *
                    (u₁ (i', j₁') t - u₂ (i', j₂') t)| :=
                  Finset.sum_le_sum fun i' _ ↦
                    Finset.sum_le_sum fun j₁' _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i' : ι_in, ∑ j₁' : ι_out₁, ∑ j₂' : ι_out₂,
                  |p_in i'| * |p_out₁ j₁' * k_out₁ j₁'| *
                    |p_out₂ j₂' * k_out₂ j₂'| * ‖state t‖ := by
                  refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j₁' _ ↦
                    Finset.sum_le_sum fun j₂' _ ↦ ?_
                  simp only [abs_mul]
                  gcongr
                  exact hE_ge_u i' j₁' j₂'
            _ = M_p * M_pout₁ * M_pout₂ * ‖state t‖ := by
                  simp only [← Finset.sum_mul, ← Finset.mul_sum, M_p, M_pout₁, M_pout₂]
        have hdiv := div_le_div_of_nonneg_right hsum_le hmk.le
        simpa [div_mul_eq_mul_div] using hdiv
      rw [← mul_sub, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg mk)]
      have hfac := mul_le_mul_of_nonneg_left hS_abs
        (div_nonneg (mul_nonneg (abs_nonneg K) (abs_nonneg (k_in i))) (sq_nonneg mk))
      refine hfac.trans_eq ?_; ring
    have hidx_bound : ∀ idx : ι_in × ι_out₁ × ι_out₂,
        max ‖synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
                synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t)‖
            |(firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
                (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ| ≤
          (C_b + (C_F + 1) / τ +
            2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) * ‖state t‖ := by
      intro idx
      have hB1 : ‖synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
          synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t)‖ ≤
          (C_b + 2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) * ‖state t‖ := by
        have hl := synapticOrderParamRHS_lipschitz η₀ Δ
          (hb₁_norm (idx.1, idx.2.1) t hm) (hb₂_norm (idx.1, idx.2.2) t hm)
          (I₁ := I₁ (idx.1, idx.2.1) t) (I₂ := I₂ (idx.1, idx.2.2) t)
        have hI1_le : |I₁ (idx.1, idx.2.1) t| ≤ M_I := hM_I (idx.1, idx.2.1) t hm
        have hI_diff := hIdiff idx.1 idx.2.1 idx.2.2
        have hb_diff := hE_ge_b idx.1 idx.2.1 idx.2.2
        have hnorm_nn : 0 ≤ ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖ := norm_nonneg _
        dsimp only [C_b]
        calc ‖synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
                synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t)‖
            ≤ (4 + 2 * (|Δ| + |η₀| + |I₁ (idx.1, idx.2.1) t|)) *
                  ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖ +
                2 * |I₁ (idx.1, idx.2.1) t - I₂ (idx.1, idx.2.2) t| := hl
          _ ≤ (4 + 2 * (|Δ| + |η₀| + M_I)) * ‖state t‖ +
                2 * ((|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂ * ‖state t‖) := by
              gcongr
          _ = (4 + 2 * (|Δ| + |η₀| + M_I) +
                2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) * ‖state t‖ := by ring
      have hU1 : |(firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
          (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ| ≤
          ((C_F + 1) / τ) * ‖state t‖ := by
        have hF := firingRateFromOrderParam_lipschitz hδ_pos
          (le_trans (min_le_left _ _) (hδ₁_le (idx.1, idx.2.1) t hm))
          (le_trans (min_le_right _ _) (hδ₂_le (idx.1, idx.2.2) t hm))
        have hrew : (firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
            (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ =
            ((firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) -
                firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t)) -
              (u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t)) / τ := by ring
        rw [hrew, abs_div, abs_of_pos hτ]
        have htri : |(firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) -
              firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t)) -
            (u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t)| ≤
            C_F * ‖state t‖ + ‖state t‖ := by
          refine (abs_sub _ _).trans ?_
          have hb_diff := hE_ge_b idx.1 idx.2.1 idx.2.2
          have hu_diff := hE_ge_u idx.1 idx.2.1 idx.2.2
          have hCF_nn : 0 ≤ C_F := by dsimp [C_F]; positivity
          calc |firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) -
                  firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t)| +
                |u₁ (idx.1, idx.2.1) t - u₂ (idx.1, idx.2.2) t|
              ≤ C_F * ‖b₁ (idx.1, idx.2.1) t - b₂ (idx.1, idx.2.2) t‖ + ‖state t‖ := by
                  gcongr
            _ ≤ C_F * ‖state t‖ + ‖state t‖ := by gcongr
        have hdiv := div_le_div_of_nonneg_right htri hτ.le
        refine hdiv.trans_eq ?_; ring
      have hM_nn : 0 ≤ 2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂ := by
        dsimp [M_p, M_pout₁, M_pout₂]
        have hp_nn : 0 ≤ ∑ i' : ι_in, |p_in i'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hp1_nn : 0 ≤ ∑ j' : ι_out₁, |p_out₁ j' * k_out₁ j'| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hp2_nn : 0 ≤ ∑ j' : ι_out₂, |p_out₂ j' * k_out₂ j'| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        positivity
      have hCb_nn : 0 ≤ C_b := by
        dsimp [C_b]
        have := abs_nonneg Δ; have := abs_nonneg η₀
        have := (abs_nonneg (I₁ (idx.1, idx.2.1) t)).trans (hM_I (idx.1, idx.2.1) t hm)
        positivity
      have hCF_nn : 0 ≤ (C_F + 1) / τ := by dsimp [C_F]; positivity
      exact max_le (hB1.trans (by nlinarith [norm_nonneg (state t)]))
        (hU1.trans (by nlinarith [norm_nonneg (state t)]))
    rw [hD_eq]
    calc ∑ idx : ι_in × ι_out₁ × ι_out₂,
          max ‖synapticOrderParamRHS η₀ Δ (I₁ (idx.1, idx.2.1) t) (b₁ (idx.1, idx.2.1) t) -
                  synapticOrderParamRHS η₀ Δ (I₂ (idx.1, idx.2.2) t) (b₂ (idx.1, idx.2.2) t)‖
              |(firingRateFromOrderParam (b₁ (idx.1, idx.2.1) t) - u₁ (idx.1, idx.2.1) t) / τ -
                  (firingRateFromOrderParam (b₂ (idx.1, idx.2.2) t) - u₂ (idx.1, idx.2.2) t) / τ|
        ≤ ∑ idx : ι_in × ι_out₁ × ι_out₂,
            (C_b + (C_F + 1) / τ +
              2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) * ‖state t‖ :=
          Finset.sum_le_sum fun idx _ ↦ hidx_bound idx
      _ = (N_card * (C_b + (C_F + 1) / τ) +
            ∑ idx : ι_in × ι_out₁ × ι_out₂,
              2 * (|K| * |k_in idx.1| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) * ‖state t‖ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ = K_gron * ‖state t‖ := by
          congr 1; congr 1
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hterm : ∀ i : ι_in,
              (Fintype.card (ι_out₁ × ι_out₂) : ℝ) *
                  (2 * (|K| * |k_in i| / mk ^ 3) * M_p * M_pout₁ * M_pout₂) =
                |k_in i| * (2 * (|K| / mk ^ 3) * M_p * M_pout₁ * M_pout₂ *
                  (Fintype.card (ι_out₁ × ι_out₂) : ℝ)) := fun i ↦ by ring
          simp_rw [hterm, ← Finset.sum_mul]
          dsimp [C_I, M_k]
          ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hstate_cont hstate_deriv hstate_init hbound
  intro t hm i j₁ j₂
  have hst := hzero t hm
  have hcomp := congrFun (congrArg (fun x : PiLp 1 (fun _ : ι_in × ι_out₁ × ι_out₂ ↦ ℂ × ℝ) ↦
    (x : ∀ idx, ℂ × ℝ)) hst) (i, j₁, j₂)
  dsimp [state] at hcomp
  rw [Prod.ext_iff] at hcomp
  exact ⟨sub_eq_zero.mp hcomp.1, sub_eq_zero.mp hcomp.2⟩

/-! ### Section 4: Radial Boundary Dissipation and Unit-Disk Forward Invariance -/

private lemma synapticOrderParamRHS_inner_eq (η₀ Δ I_val : ℝ) (b : ℂ) :
    ⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ =
      (1 - (η₀ + I_val)) * b.im * (‖b‖ ^ 2 - 1) / 2 -
        Δ * ‖b + 1‖ ^ 2 / 2 - Δ * (‖b‖ ^ 2 - 1) * (b.re + 1) / 2 := by
  have hb_normSq : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hbp1_normSq : ‖b + 1‖ ^ 2 = (b.re + 1) ^ 2 + b.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
  rw [← hb_normSq, hbp1_normSq, Complex.inner, synapticOrderParamRHS_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, pow_two]
  ring

/-- Radial boundary inner product identity on the unit circle `‖b‖ = 1`:
`⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ = -Δ * ‖b + 1‖ ^ 2 / 2`. -/
theorem synapticOrderParamRHS_inner_circle (η₀ Δ I_val : ℝ) {b : ℂ} (hb : ‖b‖ = 1) :
    ⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ = -Δ * ‖b + 1‖ ^ 2 / 2 := by
  rw [synapticOrderParamRHS_inner_eq, hb]; ring

/-- Radial boundary dissipation (`⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ ≤ 0`) on `‖b‖ = 1`
whenever `0 ≤ Δ`. -/
theorem synapticOrderParamRHS_inner_circle_nonpos (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (I_val : ℝ) {b : ℂ} (hb : ‖b‖ = 1) :
    ⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ ≤ 0 := by
  rw [synapticOrderParamRHS_inner_circle η₀ Δ I_val hb]
  have := sq_nonneg ‖b + 1‖
  nlinarith

/-- Strict radial inward pointing on `‖b‖ = 1` whenever `0 < Δ` and `b ≠ -1`. -/
theorem synapticOrderParamRHS_inner_circle_neg (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (I_val : ℝ) {b : ℂ} (hb : ‖b‖ = 1) (hb1 : b ≠ -1) :
    ⟪b, synapticOrderParamRHS η₀ Δ I_val b⟫_ℝ < 0 := by
  rw [synapticOrderParamRHS_inner_circle η₀ Δ I_val hb]
  have hbp1 : b + 1 ≠ 0 := fun h ↦ hb1 (eq_neg_of_add_eq_zero_left h)
  have hsq : 0 < ‖b + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hbp1)
  nlinarith

private lemma nonneg_of_isMaxOn_Icc_of_gt' {f : ℝ → ℝ} {t₀ T t_star f' : ℝ}
    (ht_mem : t_star ∈ Icc t₀ T) (hgt : t₀ < t_star) (hmax : IsMaxOn f (Icc t₀ T) t_star)
    (hd : HasDerivWithinAt f f' (Icc t₀ T) t_star) : 0 ≤ f' := by
  by_contra hlt; push Not at hlt
  have hd_left : HasDerivWithinAt f f' (Iio t_star) t_star :=
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨hgt, ht_mem.2⟩)
  have hfreq := (hd_left.limsup_slope_le' (lt_irrefl t_star) hlt).frequently
  rcases (hfreq.and_eventually (Ioo_mem_nhdsLT hgt)).exists with ⟨z, hslope, hz⟩
  rw [slope_def_field] at hslope
  have hz_neg : z - t_star < 0 := sub_neg.mpr hz.2
  have hfz_gt : f t_star < f z := by
    have hmul := mul_pos_of_neg_of_neg hslope hz_neg
    rw [div_mul_cancel₀ _ hz_neg.ne] at hmul; linarith
  have hle : f z ≤ f t_star := hmax ⟨hz.1.le, hz.2.le.trans ht_mem.2⟩
  linarith

/-- **Unit-Disk Forward Invariance for `synapticOrderParamRHS`**: if `0 ≤ Δ`, `I_cur` is continuous
on `[t₀, t₁]`, `b` solves `HasDerivWithinAt b (synapticOrderParamRHS η₀ Δ (I_cur t) (b t))
(Icc t₀ t₁) t`, and `‖b t₀‖ ≤ 1`, then `‖b t‖ ≤ 1` for all `t ∈ Icc t₀ t₁`. -/
theorem unitDisk_forward_invariance_synapticOrderParam (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {t₀ t₁ : ℝ} {I_cur : ℝ → ℝ} (hI_cont : ContinuousOn I_cur (Icc t₀ t₁))
    {b : ℝ → ℂ}
    (hb_d : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt b (synapticOrderParamRHS η₀ Δ (I_cur t) (b t)) (Icc t₀ t₁) t)
    (hb0 : ‖b t₀‖ ≤ 1) : ∀ t ∈ Icc t₀ t₁, ‖b t‖ ≤ 1 := by
  intro T hT
  have hb_cont : ContinuousOn b (Icc t₀ t₁) := fun t hm ↦ (hb_d t hm).continuousWithinAt
  have hb_normSq_cont : ContinuousOn (fun t ↦ ‖b t‖ ^ 2) (Icc t₀ t₁) :=
    (continuous_norm.pow 2).comp_continuousOn hb_cont
  by_contra hgt; push Not at hgt
  have hT_gt : t₀ < T := lt_of_le_of_ne hT.1 fun heq ↦ by rw [← heq] at hgt; linarith
  have h1_lt_T : 1 < ‖b T‖ ^ 2 := by nlinarith [norm_nonneg (b T)]
  have hsub_T : Icc t₀ T ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hT.2
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, hT.1⟩⟩
      (continuous_abs.comp_continuousOn (hI_cont.mono hsub_T)) with ⟨tI, _, htI_max⟩
  set M_I : ℝ := |I_cur tI|
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, hT.1⟩⟩
      (continuous_norm.comp_continuousOn (hb_cont.mono hsub_T)) with ⟨tb, _, htb_max⟩
  set M_b : ℝ := ‖b tb‖
  let L : ℝ := 1 + (1 + |η₀| + M_I) * M_b + Δ * (M_b + 1)
  have hL_pos : 0 < L := by
    dsimp [L, M_b, M_I]
    have := abs_nonneg η₀; have := abs_nonneg (I_cur tI); have := norm_nonneg (b tb)
    positivity
  let g : ℝ → ℝ := fun t ↦ (‖b t‖ ^ 2 - 1) * Real.exp (-L * (t - t₀))
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    ((hb_normSq_cont.mono hsub_T).sub continuousOn_const).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, hT.1⟩⟩ hg_cont with ⟨ts, hts_mem, hts_max⟩
  have hgT_pos : 0 < g T := by
    dsimp [g]; exact mul_pos (sub_pos.mpr h1_lt_T) (Real.exp_pos _)
  have hg_ts_pos : 0 < g ts := hgT_pos.trans_le (hts_max ⟨hT.1, le_rfl⟩)
  have hts_Icc1 : ts ∈ Icc t₀ t₁ := hsub_T hts_mem
  have hb_ts_gt1 : 1 < ‖b ts‖ ^ 2 := by
    dsimp [g] at hg_ts_pos
    exact sub_pos.mp (pos_of_mul_pos_left hg_ts_pos (Real.exp_pos _).le)
  have hts_gt : t₀ < ts := lt_of_le_of_ne hts_mem.1 fun heq ↦ by
    rw [← heq] at hb_ts_gt1; nlinarith [norm_nonneg (b t₀)]
  have hd_b_ts : HasDerivWithinAt b (synapticOrderParamRHS η₀ Δ (I_cur ts) (b ts)) (Icc t₀ T) ts :=
    (hb_d ts hts_Icc1).mono hsub_T
  have hd_normSq : HasDerivWithinAt (fun t ↦ ‖b t‖ ^ 2 - 1)
      (2 * ⟪b ts, synapticOrderParamRHS η₀ Δ (I_cur ts) (b ts)⟫_ℝ) (Icc t₀ T) ts := by
    convert (hd_b_ts.norm_sq).fun_sub (hasDerivWithinAt_const ts (Icc t₀ T) (1 : ℝ)) using 1
    ring
  have hd_exp : HasDerivWithinAt (fun t ↦ Real.exp (-L * (t - t₀)))
      (-L * Real.exp (-L * (ts - t₀))) (Icc t₀ T) ts := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ -L * (t - t₀)) (-L * (1 - 0)) (Icc t₀ T) ts :=
      ((hasDerivWithinAt_id ts (Icc t₀ T)).sub (hasDerivWithinAt_const ts (Icc t₀ T) t₀)).const_mul
        (-L)
    simpa [mul_comm] using hlin.exp
  have hd_g := hd_normSq.mul hd_exp
  have hderiv_nonneg := nonneg_of_isMaxOn_Icc_of_gt' hts_mem hts_gt hts_max hd_g
  have hI_le : |I_cur ts| ≤ M_I := htI_max hts_mem
  have hb_le : ‖b ts‖ ≤ M_b := htb_max hts_mem
  have him_le : |((b ts).im)| ≤ M_b := (Complex.abs_im_le_norm (b ts)).trans hb_le
  have hre_le : |((b ts).re)| ≤ M_b := (Complex.abs_re_le_norm (b ts)).trans hb_le
  have hinner_ub : 2 * ⟪b ts, synapticOrderParamRHS η₀ Δ (I_cur ts) (b ts)⟫_ℝ <
      L * (‖b ts‖ ^ 2 - 1) := by
    rw [synapticOrderParamRHS_inner_eq]
    have hD_sq : 0 ≤ Δ * ‖b ts + 1‖ ^ 2 := mul_nonneg hΔ (sq_nonneg _)
    have h1_le : (1 - (η₀ + I_cur ts)) * (b ts).im ≤ (1 + |η₀| + M_I) * M_b := by
      have habs : |(1 - (η₀ + I_cur ts)) * (b ts).im| ≤ (1 + |η₀| + M_I) * M_b := by
        rw [abs_mul]
        refine mul_le_mul ?_ him_le (abs_nonneg _) (by positivity)
        calc |1 - (η₀ + I_cur ts)| ≤ |(1 : ℝ)| + |η₀ + I_cur ts| := abs_sub _ _
          _ ≤ 1 + (|η₀| + |I_cur ts|) := by norm_num; exact abs_add_le _ _
          _ ≤ 1 + |η₀| + M_I := by linarith
      exact (le_abs_self _).trans habs
    have h2_le : -Δ * ((b ts).re + 1) ≤ Δ * (M_b + 1) := by
      have hre_ge : -M_b ≤ (b ts).re := by linarith [(neg_abs_le (b ts).re), hre_le]
      nlinarith
    have hcoef_lt : (1 - (η₀ + I_cur ts)) * (b ts).im - Δ * ((b ts).re + 1) < L := by
      dsimp [L]; linarith
    have hdiff_pos : 0 < ‖b ts‖ ^ 2 - 1 := sub_pos.mpr hb_ts_gt1
    nlinarith
  have hexp_pos : 0 < Real.exp (-L * (ts - t₀)) := Real.exp_pos _
  have hderiv_neg : (2 * ⟪b ts, synapticOrderParamRHS η₀ Δ (I_cur ts) (b ts)⟫_ℝ *
      Real.exp (-L * (ts - t₀)) + (‖b ts‖ ^ 2 - 1) * (-L * Real.exp (-L * (ts - t₀)))) < 0 := by
    have hmul :
        (2 * ⟪b ts, synapticOrderParamRHS η₀ Δ (I_cur ts) (b ts)⟫_ℝ - L * (‖b ts‖ ^ 2 - 1)) *
          Real.exp (-L * (ts - t₀)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hinner_ub) hexp_pos
    linarith
  linarith

/-- Forward invariance of the closed unit disk `‖b i t‖ ≤ 1` for every degree class `i` along
any solution `(b, s)` of `IsReducedSynapticSystem` with `0 ≤ Δ` and `‖b i t₀‖ ≤ 1`. -/
theorem reducedSynapticSystem_unitDisk_invariance {ι_in : Type*} [Fintype ι_in]
    {η₀ Δ K mk τ : ℝ} (hΔ : 0 ≤ Δ) {k_in p_in : ι_in → ℝ} {t₀ t₁ : ℝ}
    {b : ι_in → ℝ → ℂ} {s : ℝ → ℝ}
    (hsol : IsReducedSynapticSystem η₀ Δ K mk τ k_in p_in t₀ t₁ b s)
    (hb0 : ∀ i, ‖b i t₀‖ ≤ 1) :
    ∀ i, ∀ t ∈ Icc t₀ t₁, ‖b i t‖ ≤ 1 := by
  rcases hsol with ⟨_, hs_d, hb_d⟩
  have hs_cont : ContinuousOn s (Icc t₀ t₁) := fun t hm ↦ by
    rcases hs_d t hm with ⟨s', hd, _⟩; exact hd.continuousWithinAt
  intro i
  have hI_cont : ContinuousOn (fun t ↦ K * k_in i * s t / mk) (Icc t₀ t₁) :=
    (continuousOn_const.mul hs_cont).div_const mk
  exact unitDisk_forward_invariance_synapticOrderParam η₀ hΔ hI_cont (hb_d i) (hb0 i)

end Papers.arxiv_2104_14666
