module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Tieyong Zeng, Zecheng Zhang, "A
   deep neural network approach on solving the linear transport model under diffusive scaling",
   arXiv:2102.12408, https://arxiv.org/abs/2102.12408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2102_12408.LossConvergence
public import Papers.arxiv_2102_12408.SolutionConvergence
public import Papers.arxiv_2102_12408.TransportModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic-Preserving Parity System, Numerical Benchmarks, and Coupled Convergence

Complementary mathematical components for `arXiv:2102.12408` (*A deep neural network approach on
solving the linear transport model under diffusive scaling*, by Liu Liu, Tieyong Zeng, and
Zecheng Zhang):

1. **Coupled Theorem 4.1 + 4.2 end-to-end convergence**: constructs a sequence of
   single-hidden-layer `Real.tanh` neural networks whose total PINN loss converges to `0` (`O(j⁻²)`)
   and whose `L^∞([0, T]; L^2([a, b] × [-1, 1]))` solution error converges to `0` (`O(j⁻¹)`), along
   with the explicit `O(η)` solution error bound.
2. **Discrete quadrature PINN losses and benchmark setups (Section 5)**: uniform spacetime-velocity
   grids, quadrature collision operator, discrete `lossGE`, `lossIC`, `lossBC`, and `lossTotal`
   (connected to `NeuralNetwork.physicsLoss`), relative density error, Test I smooth double-peak
   Maxwellian initial data (`testIRho0`, `testITemp0`, `testIInit`) with positivity, evenness,
   periodicity, and `C^∞` regularity, and Test II inflow boundary layer data.
3. **Even–odd parity diffusive relaxation system and diffusion limit (Appendix A)**: parity
   decomposition `(r, j)`, exact velocity reconstruction, macroscopic density integral identity,
   bidirectional equivalence `isTransportPDE_iff_isDiffusiveRelaxationSystem`, macroscopic mass
   conservation law, and the `ε → 0^+` asymptotic diffusion limit yielding Fick's law
   `j₀ = -(v / σ) ∂_x ρ₀` and the diffusion PDE `∂_t ρ₀ = ∂_x ((1 / (3 σ)) ∂_x ρ₀)`.
4. **Adaptive weight balance algorithm (Appendix B)**: gradient-norm ratio weight update and
   exponential moving average positivity/convex-hull invariants.
5. **Non-degenerate classical transport solution witness**: explicit `C^∞` polynomial transport
   solution depending nontrivially on `(t, x, v)` for arbitrary `ε > 0` and `σ₀ > 0`, verifying
   joint non-vacuity of the main theorems.

## Main declarations

- `Papers.«arxiv-2102.12408».exists_ann_tanh_seq_lossTotal_and_linfL2Error_zero`,
  `Papers.«arxiv-2102.12408».linfL2Error_le_of_c1_bound`.
- `Papers.«arxiv-2102.12408».uniformNode`, `Papers.«arxiv-2102.12408».discreteCollisionOp`,
  `Papers.«arxiv-2102.12408».discreteLossGE`, `Papers.«arxiv-2102.12408».discreteLossIC`,
  `Papers.«arxiv-2102.12408».discreteLossBC`, `Papers.«arxiv-2102.12408».discreteLossTotal`,
  `Papers.«arxiv-2102.12408».macroscopicDensity`, `Papers.«arxiv-2102.12408».relativeDensityError`.
- `Papers.«arxiv-2102.12408».testIRho0`, `Papers.«arxiv-2102.12408».testITemp0`,
  `Papers.«arxiv-2102.12408».testIInit`, `Papers.«arxiv-2102.12408».testIIInflow`.
- `Papers.«arxiv-2102.12408».evenParity`, `Papers.«arxiv-2102.12408».oddParity`,
  `Papers.«arxiv-2102.12408».parityDensity`,
  `Papers.«arxiv-2102.12408».IsDiffusiveRelaxationSystem`,
  `Papers.«arxiv-2102.12408».isTransportPDE_iff_isDiffusiveRelaxationSystem`,
  `Papers.«arxiv-2102.12408».diffusiveLimit_ficksLaw_and_diffusionPDE`.
- `Papers.«arxiv-2102.12408».emaWeightStep`, `Papers.«arxiv-2102.12408».adaptiveWeightSeq`.
- `Papers.«arxiv-2102.12408».polyTransportSol`,
  `Papers.«arxiv-2102.12408».isInflowTransportSol_polyTransportSol`,
  `Papers.«arxiv-2102.12408».exists_nondegenerate_inflowTransportSol_and_ann_seq`.

## Source correspondence

- `main_final.tex`, Section 3.1 (`\label{Loss1}`–`\label{Loss3}`),
  Section 4.2 (`\label{R1}`), Section 5 (`\label{sec:Num}`, `\label{IC}`, `\label{relative_loss}`),
  Appendix A (`\label{split_LTE}`, `\label{RJ}`, `\label{r_integral}`, `\label{Diff_LTE}`), and
  Appendix B (`\label{cite_algo}`).

## Formalization notes

- Section 3.1, Eq. `\eqref{Loss1}` (`main_final.tex:159, 164`): the discrete governing equation
  loss omits the factor `ε` before `∂_t f^{nn}(t_i, x_j, v_k)` and writes `1 / (2 N_k)`
  instead of `1 / N_k` for uniform velocity quadrature on `[-1, 1]`. `discreteLossGE` restores
  `ε * dt f` and `discreteCollisionOp` parameterizes quadrature weights `w_v` (`∑ w_v = 2`).
- Section 3.1, Eq. `\eqref{Loss3}` (`main_final.tex:187`): integrates `|f^{nn} - g|^2` over all
  `V = [-1, 1]` rather than the incoming phase boundary `γ_-`.
- Appendix B, Algorithm 1 (`main_final.tex:547`): prints `λ_i = (1 - α) λ_i + α λ_i` instead of
  `(1 - α) λ_i + α λ̂_i`. `emaWeightStep` implements the true moving average using `λ̂_n`.
- Compiling counterexamples on genuine carriers appear in `SourceErrataCounterexamples`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12408

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval BigOperators

/-! ### 1. Coupled Theorem 4.1 + Theorem 4.2 End-to-End Convergence -/

section CoupledConvergence

/-- Quantitative `O(η)` upper bound on `linfL2Error T a b f f_nn` under `C^1` approximation
within `η` on `[0, T] × [a, b] × [-1, 1]`. -/
theorem linfL2Error_le_of_c1_bound {ε M_σ T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    (hσ_bdd : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f₀ : ℝ → ℝ → ℝ} {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    (hf_nn : C1OnBox T a b f_nn) {η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      |f_nn t x v - f t x v| ≤ η ∧
      |dt f_nn t x v - dt f t x v| ≤ η ∧
      |dx f_nn t x v - dx f t x v| ≤ η) :
    linfL2Error T a b f f_nn ≤
      Real.sqrt ((2 * (b - a) +
        (2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) / ε) *
        Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T)) * η := by
  have hic := lossIC_le_of_c1_bound hT hab hf.1.1 hf_nn hf.2.1
    fun x hx v hv ↦ (hbound 0 ⟨le_rfl, hT⟩ x hx v hv).1
  have hbc := lossBC_le_of_c1_bound hT hab hf.1.1 hf_nn hf.2.2
    fun t ht x hx v hv ↦ (hbound t ht x hx v hv).1
  have hge := lossGE_le_of_c1_bound hT hab hε.ne' hσ hσ_bdd hf.1 hf_nn hbound
  set K : ℝ := (2 * (b - a) +
      (2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) / ε) *
    Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T)
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ 2 * (b - a) := by linarith
    have h2 : 0 ≤ 2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2) := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    exact mul_nonneg (add_nonneg h1 (div_nonneg h2 hε.le)) (Real.exp_pos _).le
  have hsq : linfL2Error T a b f f_nn ≤ Real.sqrt (K * η ^ 2) := by
    refine linfL2Error_le_of_forall hT fun t ht ↦ ?_
    have hgron := l2ErrorSq_le_gronwall hab hε hσ hσ_bdd hf hf_nn t ht
    have hlam : 0 ≤ (M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε := by positivity
    have hexp : Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * t) ≤
        Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)
    have hpre :
        lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε ≤
          (2 * (b - a) +
            (2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) / ε) * η ^ 2 := by
      have hdiv : (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε ≤
          ((2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) * η ^ 2) / ε :=
        div_le_div_of_nonneg_right (by linarith [hbc, hge]) hε.le
      calc lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε
          ≤ 2 * (b - a) * η ^ 2 +
              ((2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) * η ^ 2) / ε :=
            add_le_add hic hdiv
        _ = (2 * (b - a) +
              (2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) / ε) * η ^ 2 := by
            ring
    have hpre_nonneg :
        0 ≤ lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε := by
      have := lossIC_nonneg hab f₀ f_nn
      have := lossBC_nonneg hT a b g f_nn
      have := lossGE_nonneg ε σ hT hab f_nn
      positivity
    calc l2ErrorSq a b f f_nn t
        ≤ (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
            Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * t) := hgron
      _ ≤ (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
            Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T) :=
          mul_le_mul_of_nonneg_left hexp hpre_nonneg
      _ ≤ ((2 * (b - a) +
            (2 * T + T * (b - a) * (6 * ε ^ 2 + 6 + 6 * M_σ ^ 2 / ε ^ 2)) / ε) * η ^ 2) *
            Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = K * η ^ 2 := by simp only [K]; ring
  rw [Real.sqrt_mul hK, Real.sqrt_sq hη] at hsq
  exact hsq

/-- For any classical `C^1` solution `f` to the linear transport IBVP with inflow boundary data
and any positive loss weights `w_g, w_i, w_b`, there exists a sequence of single-hidden-layer
`Real.tanh` neural networks `Φ j` (`[3, N j, 1]`) such that:
1. `Φ j` approximates `f` within `(j + 1)⁻¹` in `C^1([0, T] × [a, b] × [-1, 1])`,
2. `lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j) → 0` as `j → ∞`, and
3. `linfL2Error T a b f (f_nn j) → 0` (as well as pointwise-in-`t` `L^2` error) as `j → ∞`. -/
theorem exists_ann_tanh_seq_lossTotal_and_linfL2Error_zero
    {w_g w_i w_b ε T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε)
    (hwg : 0 < w_g) (hwi : 0 < w_i) (hwb : 0 < w_b)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f) :
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      (∀ j, C1OnBox T a b (annRealize3 (Φ j) Real.tanh (hin j) (hout j))) ∧
      (∀ j, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
        |annRealize3 (Φ j) Real.tanh (hin j) (hout j) t x v - f t x v| < 1 / ((j : ℝ) + 1) ∧
        |dt (annRealize3 (Φ j) Real.tanh (hin j) (hout j)) t x v - dt f t x v| <
          1 / ((j : ℝ) + 1) ∧
        |dx (annRealize3 (Φ j) Real.tanh (hin j) (hout j)) t x v - dx f t x v| <
          1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j : ℕ ↦
        lossTotal w_g w_i w_b ε σ T a b f₀ g (annRealize3 (Φ j) Real.tanh (hin j) (hout j)))
        atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ ↦
        linfL2Error T a b f (annRealize3 (Φ j) Real.tanh (hin j) (hout j)))
        atTop (𝓝 0) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun j : ℕ ↦
        Real.sqrt (l2ErrorSq a b f (annRealize3 (Φ j) Real.tanh (hin j) (hout j)) t))
        atTop (𝓝 0)) := by
  obtain ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox, hloss⟩ :=
    exists_ann_tanh_seq_tendsto_lossTotal (w_g := w_g) (w_i := w_i) (w_b := w_b)
      hT hab hε.ne' hσ hf
  have hlinf := tendsto_linfL2Error_zero_of_tendsto_lossTotal
    hT hab hε hwg hwi hwb hσ hf hf_nn hloss
  have hl2 := tendsto_l2Error_zero_of_tendsto_lossTotal
    hT hab hε hwg hwi hwb hσ hf hf_nn hloss
  exact ⟨N, Φ, hin, hout, hlen, hdims, hf_nn, happrox, hloss, hlinf, hl2⟩

end CoupledConvergence

/-! ### 2. Discrete Quadrature Losses and Numerical Benchmark Setups (Section 5) -/

section DiscreteAndBenchmarks

/-- Uniform grid node `a + (b - a) * i / (N - 1)` on `[a, b]` (`a` when `N ≤ 1`). -/
noncomputable def uniformNode (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  a + (b - a) * (i : ℝ) / ((N - 1 : ℕ) : ℝ)

/-- First node of a nonempty uniform grid equals the left endpoint `a`. -/
theorem uniformNode_zero {a b : ℝ} {N : ℕ} (hN : 0 < N) :
    uniformNode a b N ⟨0, hN⟩ = a := by
  simp [uniformNode]

/-- All nodes of a uniform grid with `N ≥ 2` points on `[a, b]` (`a ≤ b`) lie in `[a, b]`. -/
theorem uniformNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    uniformNode a b N i ∈ Icc a b := by
  have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_le : (i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt i.2
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ (b - a) * (i : ℝ) / ((N - 1 : ℕ) : ℝ) := by positivity
    linarith [uniformNode.eq_1 a b N i]
  · have hle : (b - a) * (i : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN1]
      exact mul_le_mul_of_nonneg_left hi_le hba
    linarith [uniformNode.eq_1 a b N i]

/-- Discrete quadrature collision operator on velocity nodes `v : Fin N_v → ℝ` with quadrature
weights `w_v : Fin N_v → ℝ` (summing to `2` for exactness on constants). -/
noncomputable def discreteCollisionOp {N_v : ℕ} (σ : ℝ → ℝ) (w_v : Fin N_v → ℝ)
    (g : Fin N_v → ℝ) (x : ℝ) (k : Fin N_v) : ℝ :=
  σ x * ((1 / 2 : ℝ) * (∑ k' : Fin N_v, w_v k' * g k') - g k)

/-- If the velocity quadrature weights sum to `2`, then `discreteCollisionOp` annihilates
constant velocity profiles. -/
theorem discreteCollisionOp_const {N_v : ℕ} (σ : ℝ → ℝ) {w_v : Fin N_v → ℝ}
    (hw : ∑ k' : Fin N_v, w_v k' = 2) (c x : ℝ) (k : Fin N_v) :
    discreteCollisionOp σ w_v (fun _ ↦ c) x k = 0 := by
  simp only [discreteCollisionOp, ← Finset.sum_mul]
  rw [hw]
  ring

/-- Discrete governing transport equation loss `Loss_GE` on spacetime-velocity collocation
grids `(t_i, x_j, v_k)`. -/
noncomputable def discreteLossGE {N_t N_x N_v : ℕ} (ε : ℝ) (σ : ℝ → ℝ)
    (tGrid : Fin N_t → ℝ) (xGrid : Fin N_x → ℝ) (vGrid w_v : Fin N_v → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∑ i : Fin N_t, ∑ j : Fin N_x, ∑ k : Fin N_v,
    (ε * dt f (tGrid i) (xGrid j) (vGrid k) +
      vGrid k * dx f (tGrid i) (xGrid j) (vGrid k) -
      (1 / ε) * discreteCollisionOp σ w_v
        (fun k' ↦ f (tGrid i) (xGrid j) (vGrid k')) (xGrid j) k) ^ 2) /
    ((N_t * N_x * N_v : ℕ) : ℝ)

/-- Discrete initial condition loss `Loss_IC` on spatial-velocity grid `(x_j, v_k)`. -/
noncomputable def discreteLossIC {N_x N_v : ℕ}
    (xGrid : Fin N_x → ℝ) (vGrid : Fin N_v → ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∑ j : Fin N_x, ∑ k : Fin N_v,
    (f 0 (xGrid j) (vGrid k) - f₀ (xGrid j) (vGrid k)) ^ 2) /
    ((N_x * N_v : ℕ) : ℝ)

/-- Discrete inflow boundary loss `Loss_BC` on boundary points `pts_b : Fin N_b → ℝ × ℝ × ℝ`. -/
noncomputable def discreteLossBC {N_b : ℕ} (pts_b : Fin N_b → ℝ × ℝ × ℝ)
    (g f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∑ m : Fin N_b,
    (f (pts_b m).1 (pts_b m).2.1 (pts_b m).2.2 -
      g (pts_b m).1 (pts_b m).2.1 (pts_b m).2.2) ^ 2) /
    (N_b : ℝ)

/-- Weighted discrete total PINN loss `w_g Loss_GE + w_i Loss_IC + w_b Loss_BC`. -/
noncomputable def discreteLossTotal {N_t N_x N_v N_b : ℕ}
    (w_g w_i w_b ε : ℝ) (σ : ℝ → ℝ)
    (tGrid : Fin N_t → ℝ) (xGrid : Fin N_x → ℝ) (vGrid w_v : Fin N_v → ℝ)
    (pts_b : Fin N_b → ℝ × ℝ × ℝ)
    (f₀ : ℝ → ℝ → ℝ) (g f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  w_g * discreteLossGE ε σ tGrid xGrid vGrid w_v f +
    w_i * discreteLossIC xGrid vGrid f₀ f +
    w_b * discreteLossBC pts_b g f

/-- Compatibility between `discreteLossIC` and `NeuralNetwork.physicsLoss`. -/
theorem discreteLossIC_eq_physicsLoss {N_x N_v : ℕ}
    (xGrid : Fin N_x → ℝ) (vGrid : Fin N_v → ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    discreteLossIC xGrid vGrid f₀ f =
      NeuralNetwork.physicsLoss (X := ℝ × ℝ) (Y := ℝ) (W := ℝ)
        (fun u p ↦ u p) (Function.uncurry f₀)
        (fun jk : Fin N_x × Fin N_v ↦ (xGrid jk.1, vGrid jk.2))
        (fun p ↦ f 0 p.1 p.2) := by
  rw [discreteLossIC, NeuralNetwork.physicsLoss_def]
  simp only [NeuralNetwork.physicsResidual_apply, Function.uncurry_apply_pair,
    Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]

/-- Macroscopic particle density `ρ(t, x) = ∫_{-1}^1 f(t, x, v) dv`. -/
noncomputable def macroscopicDensity (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, f t x v

/-- Discrete `ℓ^2` relative density error `‖u_true - u_pred‖_2 / ‖u_true‖_2` on a finite grid. -/
noncomputable def relativeDensityError {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (uTrue i - uPred i) ^ 2) / Real.sqrt (∑ i : ι, (uTrue i) ^ 2)

/-- Periodic initial macroscopic density profile `ρ₀(x) = 1 + (1 / 2) sin(2 π x)`. -/
noncomputable def testIRho0 (x : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x)

/-- Periodic initial temperature profile `T₀(x) = (5 + 2 cos(2 π x)) / 20`. -/
noncomputable def testITemp0 (x : ℝ) : ℝ :=
  (5 + 2 * Real.cos (2 * Real.pi * x)) / 20

/-- Double-peak Maxwellian initial distribution
`f₀(x, v) = ρ₀(x) * (exp(-((v - 3/4) / T₀(x))^2) + exp(-((v + 3/4) / T₀(x))^2))`. -/
noncomputable def testIInit (x v : ℝ) : ℝ :=
  testIRho0 x *
    (Real.exp (-((v - 3 / 4 : ℝ) / testITemp0 x) ^ 2) +
     Real.exp (-((v + 3 / 4 : ℝ) / testITemp0 x) ^ 2))

/-- Uniform upper and lower bounds `1 / 2 ≤ testIRho0 x ≤ 3 / 2` for all `x : ℝ`. -/
theorem testIRho0_bounds (x : ℝ) : (1 / 2 : ℝ) ≤ testIRho0 x ∧ testIRho0 x ≤ 3 / 2 := by
  have hs := Real.sin_mem_Icc (2 * Real.pi * x)
  dsimp only [testIRho0]
  constructor <;> linarith [hs.1, hs.2]

/-- Uniform upper and lower bounds `3 / 20 ≤ testITemp0 x ≤ 7 / 20` for all `x : ℝ`. -/
theorem testITemp0_bounds (x : ℝ) : (3 / 20 : ℝ) ≤ testITemp0 x ∧ testITemp0 x ≤ 7 / 20 := by
  have hc := Real.cos_mem_Icc (2 * Real.pi * x)
  dsimp only [testITemp0]
  constructor <;> linarith [hc.1, hc.2]

/-- Strict positivity of the double-peak Maxwellian initial distribution `testIInit x v`. -/
theorem testIInit_pos (x v : ℝ) : 0 < testIInit x v := by
  have hrho : 0 < testIRho0 x := by linarith [(testIRho0_bounds x).1]
  exact mul_pos hrho (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Even symmetry in velocity `testIInit x (-v) = testIInit x v`. -/
theorem testIInit_even_v (x v : ℝ) : testIInit x (-v) = testIInit x v := by
  simp only [testIInit]
  have h1 : ((-v - 3 / 4 : ℝ) / testITemp0 x) ^ 2 = ((v + 3 / 4 : ℝ) / testITemp0 x) ^ 2 := by
    ring
  have h2 : ((-v + 3 / 4 : ℝ) / testITemp0 x) ^ 2 = ((v - 3 / 4 : ℝ) / testITemp0 x) ^ 2 := by
    ring
  rw [h1, h2, add_comm]

/-- Spatial `1`-periodicity `testIInit (x + 1) v = testIInit x v`. -/
theorem testIInit_periodic_x (x v : ℝ) : testIInit (x + 1) v = testIInit x v := by
  have hsin : Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi (2 * Real.pi * x)
  have hcos : Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi (2 * Real.pi * x)
  simp only [testIInit, testIRho0, testITemp0, hsin, hcos]

/-- Smoothness (`C^∞`) of the double-peak Maxwellian initial distribution `testIInit`. -/
theorem contDiff_testIInit :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ testIInit (p.ofLp 0) (p.ofLp 1)) := by
  have hx : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hv : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hrho : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ testIRho0 (p.ofLp 0)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx)))
  have hT : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ testITemp0 (p.ofLp 0)) :=
    (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul hx)))).div_const 20
  have hT_ne : ∀ p : EuclideanSpace ℝ (Fin 2), testITemp0 (p.ofLp 0) ≠ 0 := fun p ↦ by
    linarith [(testITemp0_bounds (p.ofLp 0)).1]
  have hexp1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-((p.ofLp 1 - 3 / 4 : ℝ) / testITemp0 (p.ofLp 0)) ^ 2)) :=
    (((hv.sub contDiff_const).div hT hT_ne).pow 2).neg.exp
  have hexp2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-((p.ofLp 1 + 3 / 4 : ℝ) / testITemp0 (p.ofLp 0)) ^ 2)) :=
    (((hv.add contDiff_const).div hT hT_ne).pow 2).neg.exp
  exact hrho.mul (hexp1.add hexp2)

/-- Piece-wise incoming boundary data on `[0, 1]` with `g(t, 0, v) = 1` (`v ≥ 0`) and
`g(t, 1, v) = 0` (`v ≤ 0`). -/
noncomputable def testIIInflow (_ x v : ℝ) : ℝ :=
  if x = 0 ∧ 0 ≤ v then 1 else 0

/-- Evaluation of `testIIInflow` on the left incoming boundary `x = 0, v ≥ 0`. -/
@[simp, grind =]
theorem testIIInflow_left {t v : ℝ} (hv : 0 ≤ v) : testIIInflow t 0 v = 1 := by
  simp [testIIInflow, hv]

/-- Evaluation of `testIIInflow` on the right boundary `x = 1`. -/
@[simp, grind =]
theorem testIIInflow_right (t v : ℝ) : testIIInflow t 1 v = 0 := by
  simp [testIIInflow]

end DiscreteAndBenchmarks

/-! ### 3. Even–Odd Parity Diffusive Relaxation System and Diffusion Limit (Appendix A) -/

section AsymptoticParity

/-- Even parity `r(t, x, v) = (1 / 2) * (f(t, x, v) + f(t, x, -v))`. -/
noncomputable def evenParity (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f t x v + f t x (-v))

/-- Odd parity `j(t, x, v) = (1 / (2 ε)) * (f(t, x, v) - f(t, x, -v))`. -/
noncomputable def oddParity (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  (1 / (2 * ε)) * (f t x v - f t x (-v))

theorem evenParity_def (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    evenParity f t x v = (1 / 2 : ℝ) * (f t x v + f t x (-v)) := rfl

theorem oddParity_def (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    oddParity ε f t x v = (1 / (2 * ε)) * (f t x v - f t x (-v)) := rfl

/-- Evenness in velocity of `evenParity f`. -/
@[simp, grind =]
theorem evenParity_neg_v (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    evenParity f t x (-v) = evenParity f t x v := by
  simp only [evenParity_def, neg_neg, add_comm]

/-- Oddness in velocity of `oddParity ε f`. -/
@[simp, grind =]
theorem oddParity_neg_v (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    oddParity ε f t x (-v) = -oddParity ε f t x v := by
  simp only [oddParity_def, neg_neg]
  ring

/-- Velocity reconstruction for positive velocities: `f(t, x, v) = r(t, x, v) + ε j(t, x, v)`. -/
theorem evenParity_add_mul_oddParity {ε : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    evenParity f t x v + ε * oddParity ε f t x v = f t x v := by
  simp only [evenParity_def, oddParity_def]
  field_simp
  ring

/-- Velocity reconstruction for negative velocities:
`f(t, x, -v) = r(t, x, v) - ε j(t, x, v)`. -/
theorem evenParity_sub_mul_oddParity {ε : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    evenParity f t x v - ε * oddParity ε f t x v = f t x (-v) := by
  simp only [evenParity_def, oddParity_def]
  field_simp
  ring

/-- Macroscopic density defined via the even parity integral `ρ(t, x) = ∫_0^1 r(t, x, v) dv`. -/
noncomputable def parityDensity (r : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, r t x v

theorem parityDensity_def (r : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    parityDensity r t x = ∫ v in (0 : ℝ)..1, r t x v := rfl

/-- Exact velocity-moment identity connecting the full transport density `(1/2) ∫_{-1}^1 f dv`
with the even-parity integral `∫_0^1 r dv`. -/
theorem half_integral_eq_parityDensity (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ)
    (hf_int : IntervalIntegrable (f t x) volume (-1) 1) :
    (1 / 2 : ℝ) * (∫ v in (-1 : ℝ)..1, f t x v) = parityDensity (evenParity f) t x := by
  have hi1 : IntervalIntegrable (f t x) volume (-1) 0 :=
    hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num))
  have hi2 : IntervalIntegrable (f t x) volume 0 1 :=
    hf_int.mono_set (uIcc_subset_uIcc (by norm_num) right_mem_uIcc)
  have hi2_neg : IntervalIntegrable (fun v ↦ f t x (-v)) volume 0 1 := by
    simpa only [sub_zero, zero_sub, neg_neg] using (hi1.comp_sub_left 0).symm
  have hneg : (∫ v in (-1 : ℝ)..0, f t x v) = ∫ v in (0 : ℝ)..1, f t x (-v) := by
    have h := intervalIntegral.integral_comp_neg (f := f t x) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hneg]
  rw [parityDensity_def]
  have heq : (fun v ↦ evenParity f t x v) = fun v ↦ (1 / 2 : ℝ) * (f t x v + f t x (-v)) :=
    funext fun v ↦ evenParity_def f t x v
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi2_neg]
  ring

private noncomputable def negVelLinearEquiv :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := toEuclid3 (p.ofLp 0) (p.ofLp 1) (-p.ofLp 2)
  invFun p := toEuclid3 (p.ofLp 0) (p.ofLp 1) (-p.ofLp 2)
  left_inv p := by ext i; fin_cases i <;> simp [toEuclid3_def]
  right_inv p := by ext i; fin_cases i <;> simp [toEuclid3_def]
  map_add' p q := by
    ext i
    fin_cases i
    · simp [toEuclid3_def]
    · simp [toEuclid3_def]
    · simp [toEuclid3_def]
      ring
  map_smul' c p := by ext i; fin_cases i <;> simp [toEuclid3_def]
  continuous_toFun := continuous_toEuclid3.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).neg))
  continuous_invFun := continuous_toEuclid3.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).neg))

private lemma c1OnBox_neg_v {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    C1OnBox T a b (fun t x v ↦ f t x (-v)) := by
  obtain ⟨U, hU, hsub, hfU⟩ := id hf
  let L := negVelLinearEquiv
  have hU' : IsOpen (L ⁻¹' U) := L.continuous.isOpen_preimage U hU
  refine ⟨L ⁻¹' U, hU', fun p hp ↦ ?_, ?_⟩
  · rw [mem_spacetimeBox_iff] at hp
    have hp' : L p ∈ spacetimeBox T a b :=
      (toEuclid3_mem_spacetimeBox_iff T a b (p.ofLp 0) (p.ofLp 1) (-p.ofLp 2)).mpr
        ⟨hp.1, hp.2.1, ⟨by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩⟩
    exact hsub hp'
  · have heq : uncurry3 (fun t x v ↦ f t x (-v)) = (uncurry3 f) ∘ L := by
      ext p
      simp [uncurry3_def, L, negVelLinearEquiv, toEuclid3_def]
    rw [heq]
    exact hfU.comp_continuousLinearMap (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

private lemma c1OnBox_const_mul {T a b : ℝ} (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    C1OnBox T a b (fun t x v ↦ c * f t x v) := by
  obtain ⟨U, hU, hsub, hfU⟩ := id hf
  refine ⟨U, hU, hsub, ?_⟩
  have heq : uncurry3 (fun t x v ↦ c * f t x v) = fun p ↦ c * uncurry3 f p := rfl
  rw [heq]
  exact contDiffOn_const.mul hfU

/-- Diffusive relaxation system in even–odd parity variables `(r, j)`:
- `∂_t r + v ∂_x j = (σ(x) / ε^2) (ρ - r)`,
- `∂_t j + (v / ε^2) ∂_x r = -(σ(x) / ε^2) j`,
where `ρ(t, x) = ∫_0^1 r(t, x, v) dv`. -/
def IsDiffusiveRelaxationSystem (ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (r j : ℝ → ℝ → ℝ → ℝ) : Prop :=
  C1OnBox T a b r ∧ C1OnBox T a b j ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      dt r t x v + v * dx j t x v = (σ x / ε ^ 2) * (parityDensity r t x - r t x v) ∧
      dt j t x v + (v / ε ^ 2) * dx r t x v = -(σ x / ε ^ 2) * j t x v

/-- Exact equivalence between the linear transport PDE and the even–odd diffusive relaxation
system: for `ε ≠ 0` and a `C^1` distribution `f` on `[0, T] × [a, b] × [-1, 1]`, `f` solves
`IsTransportPDE ε σ T a b f` if and only if `(evenParity f, oddParity ε f)` solves
`IsDiffusiveRelaxationSystem ε σ T a b (evenParity f) (oddParity ε f)`. -/
theorem isTransportPDE_iff_isDiffusiveRelaxationSystem {ε : ℝ} (hε : ε ≠ 0)
    (σ : ℝ → ℝ) (T a b : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    IsTransportPDE ε σ T a b f ↔
      IsDiffusiveRelaxationSystem ε σ T a b (evenParity f) (oddParity ε f) := by
  have hfneg : C1OnBox T a b (fun t x v ↦ f t x (-v)) := c1OnBox_neg_v hf
  have hneg1 : C1OnBox T a b (fun t x v ↦ -f t x (-v)) := by
    have heq : (fun t x v ↦ -f t x (-v)) = fun t x v ↦ (-1 : ℝ) * f t x (-v) := by
      ext t x v; ring
    rw [heq]
    exact c1OnBox_const_mul (-1) hfneg
  have hr_c1 : C1OnBox T a b (evenParity f) := by
    have heq : evenParity f = fun t x v ↦ (1 / 2 : ℝ) * (f t x v - (-f t x (-v))) := by
      ext t x v; simp [evenParity_def]
    rw [heq]
    exact c1OnBox_const_mul (1 / 2 : ℝ) (hf.sub hneg1)
  have hj_c1 : C1OnBox T a b (oddParity ε f) :=
    c1OnBox_const_mul (1 / (2 * ε)) (hf.sub hfneg)
  have hdt_r : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      dt (evenParity f) t x v = (1 / 2 : ℝ) * (dt f t x v + dt f t x (-v)) := by
    intro t ht x hx v hv
    have hv' : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hd := ((hf.hasDerivAt_t ht hx hv).add (hf.hasDerivAt_t ht hx hv')).const_mul (1 / 2 : ℝ)
    rw [dt_def, hf.dt_eq_fderiv ht hx hv, hf.dt_eq_fderiv ht hx hv']
    simpa [evenParity_def] using hd.deriv
  have hdx_r : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      dx (evenParity f) t x v = (1 / 2 : ℝ) * (dx f t x v + dx f t x (-v)) := by
    intro t ht x hx v hv
    have hv' : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hd := ((hf.hasDerivAt_x ht hx hv).add (hf.hasDerivAt_x ht hx hv')).const_mul (1 / 2 : ℝ)
    rw [dx_def, hf.dx_eq_fderiv ht hx hv, hf.dx_eq_fderiv ht hx hv']
    simpa [evenParity_def] using hd.deriv
  have hdt_j : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      dt (oddParity ε f) t x v = (1 / (2 * ε)) * (dt f t x v - dt f t x (-v)) := by
    intro t ht x hx v hv
    have hv' : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hd := ((hf.hasDerivAt_t ht hx hv).sub (hf.hasDerivAt_t ht hx hv')).const_mul
      (1 / (2 * ε))
    rw [dt_def, hf.dt_eq_fderiv ht hx hv, hf.dt_eq_fderiv ht hx hv']
    simpa [oddParity_def] using hd.deriv
  have hdx_j : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      dx (oddParity ε f) t x v = (1 / (2 * ε)) * (dx f t x v - dx f t x (-v)) := by
    intro t ht x hx v hv
    have hv' : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hd := ((hf.hasDerivAt_x ht hx hv).sub (hf.hasDerivAt_x ht hx hv')).const_mul
      (1 / (2 * ε))
    rw [dx_def, hf.dx_eq_fderiv ht hx hv, hf.dx_eq_fderiv ht hx hv']
    simpa [oddParity_def] using hd.deriv
  constructor
  · rintro ⟨_, hpde⟩
    refine ⟨hr_c1, hj_c1, fun t ht x hx v hv ↦ ?_⟩
    have hv' : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hpos := hpde t ht x hx v hv
    have hneg := hpde t ht x hx (-v) hv'
    have hrho := half_integral_eq_parityDensity f t x (hf.intervalIntegrable_v ht hx)
    rw [transportCollision_def] at hpos hneg
    rw [hdt_r t ht x hx v hv, hdx_j t ht x hx v hv, hdt_j t ht x hx v hv, hdx_r t ht x hx v hv,
      evenParity_def, oddParity_def, ← hrho]
    set m : ℝ := ∫ w in (-1 : ℝ)..1, f t x w
    have hpos' : ε ^ 2 * dt f t x v + ε * v * dx f t x v =
        σ x * ((1 / 2 : ℝ) * m - f t x v) := by
      have := congr_arg (ε * ·) hpos
      field_simp at this ⊢
      linarith
    have hneg' : ε ^ 2 * dt f t x (-v) - ε * v * dx f t x (-v) =
        σ x * ((1 / 2 : ℝ) * m - f t x (-v)) := by
      have := congr_arg (ε * ·) hneg
      field_simp at this ⊢
      linarith
    constructor
    · field_simp
      linear_combination hpos' + hneg'
    · field_simp
      linear_combination hpos' - hneg'
  · rintro ⟨_, _, hrj⟩
    refine ⟨hf, fun t ht x hx v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hrj t ht x hx v hv
    have hrho := half_integral_eq_parityDensity f t x (hf.intervalIntegrable_v ht hx)
    rw [hdt_r t ht x hx v hv, hdx_j t ht x hx v hv, evenParity_def, ← hrho] at h1
    rw [hdt_j t ht x hx v hv, hdx_r t ht x hx v hv, oddParity_def] at h2
    rw [transportCollision_def]
    set m : ℝ := ∫ w in (-1 : ℝ)..1, f t x w
    have h1' : ε ^ 2 * ((1 / 2 : ℝ) * (dt f t x v + dt f t x (-v)) +
        v * ((1 / (2 * ε)) * (dx f t x v - dx f t x (-v)))) =
        ε ^ 2 * ((σ x / ε ^ 2) * ((1 / 2 : ℝ) * m - (1 / 2 : ℝ) * (f t x v + f t x (-v)))) := by
      rw [h1]
    have h2' : ε ^ 2 * ((1 / (2 * ε)) * (dt f t x v - dt f t x (-v)) +
        (v / ε ^ 2) * ((1 / 2 : ℝ) * (dx f t x v + dx f t x (-v)))) =
        ε ^ 2 * (-(σ x / ε ^ 2) * ((1 / (2 * ε)) * (f t x v - f t x (-v)))) := by
      rw [h2]
    field_simp at h1' h2' ⊢
    linear_combination h1' + h2'

/-- Macroscopic mass conservation law: for any solution `(r, j)` of the diffusive relaxation
system, integrating the relaxation source over `v ∈ [0, 1]` yields
`∫_0^1 (∂_t r + v ∂_x j) dv = 0`. -/
theorem integral_parityRelaxation_eq_zero {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    {r j : ℝ → ℝ → ℝ → ℝ} (hrj : IsDiffusiveRelaxationSystem ε σ T a b r j)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) :
    (∫ v in (0 : ℝ)..1, dt r t x v + v * dx j t x v) = 0 := by
  have hint : IntervalIntegrable (r t x) volume 0 1 :=
    (hrj.1.intervalIntegrable_v ht hx).mono_set
      (uIcc_subset_uIcc (by norm_num) right_mem_uIcc)
  have heq : (∫ v in (0 : ℝ)..1, dt r t x v + v * dx j t x v) =
      ∫ v in (0 : ℝ)..1, (σ x / ε ^ 2) * (parityDensity r t x - r t x v) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
    exact (hrj.2.2 t ht x hx v hv').1
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, ← parityDensity_def]
  ring

/-- Asymptotic diffusion limit as `ε → 0^+`: passing to the limit `ε → 0^+` in the `ε^2`-scaled
diffusive relaxation system with `C^1` limits `(r₀, j₀)` yields:
1. Local equilibrium `r₀(t, y, v) = ρ₀(t, y)` for all `y ∈ [a, b]` and `v ∈ [0, 1]`,
2. Fick's law `j₀(t, y, v) = -(v / σ(y)) ∂_x ρ₀(t, y)` on `(a, b)`,
3. Macroscopic diffusion flux `∫_0^1 v j₀(t, y, v) dv = -(1 / (3 σ(y))) ∂_x ρ₀(t, y)`, and
4. The limiting diffusion equation `∂_t ρ₀(t, x) = ∂_x ((1 / (3 σ(x))) ∂_x ρ₀(t, x))` at any
   interior point `x ∈ (a, b)`. -/
theorem diffusiveLimit_ficksLaw_and_diffusionPDE
    {σ : ℝ → ℝ} {T a b t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo a b)
    (hσ : ∀ y ∈ Icc a b, σ y ≠ 0)
    {r_eps j_eps : ℝ → ℝ → ℝ → ℝ → ℝ} {r₀ j₀ : ℝ → ℝ → ℝ → ℝ}
    (hrj_eps : ∀ ε > 0, IsDiffusiveRelaxationSystem ε σ T a b (r_eps ε) (j_eps ε))
    (hr₀ : C1OnBox T a b r₀) (hj₀ : C1OnBox T a b j₀)
    (hr_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ r_eps ε t y v) (𝓝[>] 0) (𝓝 (r₀ t y v)))
    (hj_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ j_eps ε t y v) (𝓝[>] 0) (𝓝 (j₀ t y v)))
    (hdt_r_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ dt (r_eps ε) t y v) (𝓝[>] 0) (𝓝 (dt r₀ t y v)))
    (hdx_r_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ dx (r_eps ε) t y v) (𝓝[>] 0) (𝓝 (dx r₀ t y v)))
    (hdt_j_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ dt (j_eps ε) t y v) (𝓝[>] 0) (𝓝 (dt j₀ t y v)))
    (hdx_j_lim : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun ε ↦ dx (j_eps ε) t y v) (𝓝[>] 0) (𝓝 (dx j₀ t y v)))
    (hrho_lim : ∀ y ∈ Icc a b,
      Tendsto (fun ε ↦ parityDensity (r_eps ε) t y) (𝓝[>] 0) (𝓝 (parityDensity r₀ t y)))
    (hcons_lim : Tendsto
      (fun ε ↦ ∫ v in (0 : ℝ)..1, dt (r_eps ε) t x v + v * dx (j_eps ε) t x v)
      (𝓝[>] 0) (𝓝 (∫ v in (0 : ℝ)..1, dt r₀ t x v + v * dx j₀ t x v))) :
    (∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1, r₀ t y v = parityDensity r₀ t y) ∧
    (∀ y ∈ Ioo a b, ∀ v ∈ Icc (0 : ℝ) 1,
      j₀ t y v = -(v / σ y) * deriv (fun z ↦ parityDensity r₀ t z) y) ∧
    (∀ y ∈ Ioo a b,
      (∫ v in (0 : ℝ)..1, v * j₀ t y v) =
        -(1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y) ∧
    dt (fun s y _ ↦ parityDensity r₀ s y) t x 0 =
      deriv (fun y ↦ (1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y) x := by
  have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hdt_rho : dt (fun s y _ ↦ parityDensity r₀ s y) t x 0 =
      ∫ v in (0 : ℝ)..1, dt r₀ t x v := by
    obtain ⟨U, hU, hsub, hr₀U⟩ := id hr₀
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_spacetimeBox_subset hT hab hU hsub
    let e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ toEuclid3 (p.ofLp 0 - δ / 2) (p.ofLp 1) (p.ofLp 2)
    have he_cd : ContDiff ℝ 1 e := by
      have he_eq : e = fun p ↦ p - toEuclid3 (δ / 2) 0 0 := by
        ext p i
        fin_cases i <;> simp [e, toEuclid3_def]
      rw [he_eq]
      exact contDiff_id.sub contDiff_const
    let r₀_shift : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ r₀ (s - δ / 2) y w
    have hr₀_shift : C1OnBox (T + δ) a b r₀_shift := by
      refine ⟨e ⁻¹' U, he_cd.continuous.isOpen_preimage U hU, fun p hp ↦ ?_, ?_⟩
      · rw [mem_spacetimeBox_iff] at hp
        simpa [e] using hδ (p.ofLp 0 - δ / 2) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
          (p.ofLp 1) hp.2.1 (p.ofLp 2) hp.2.2
      · rw [(show uncurry3 r₀_shift = (uncurry3 r₀) ∘ e by
          ext p; simp [uncurry3_def, r₀_shift, e])]
        exact hr₀U.comp he_cd.contDiffOn (fun _ hp ↦ hp)
    have hmap : Continuous (fun q : ℝ × ℝ ↦ toEuclid3 q.1 x q.2) :=
      continuous_toEuclid3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hsub_box : MapsTo (fun q : ℝ × ℝ ↦ toEuclid3 q.1 x q.2)
        (Ioo (0 : ℝ) (T + δ) ×ˢ Icc (0 : ℝ) 1) (spacetimeBox (T + δ) a b) := fun ⟨s, v⟩ ⟨hs, hv⟩ ↦
      (toEuclid3_mem_spacetimeBox_iff (T + δ) a b s x v).mpr
        ⟨Ioo_subset_Icc_self hs, hx_icc, ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩⟩
    have hdrv := hasDerivAt_intervalIntegral_of_continuousOn (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa [Function.comp_def, uncurry3_toEuclid3] using
        hr₀_shift.continuousOn.comp hmap.continuousOn hsub_box)
      (by simpa [Function.comp_def, uncurry3_toEuclid3] using
        hr₀_shift.continuousOn_dt.comp hmap.continuousOn hsub_box)
      (fun s hs v hv ↦ by
        have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
        have hd := hr₀_shift.hasDerivAt_t (Ioo_subset_Icc_self hs) hx_icc hv'
        rwa [← hr₀_shift.dt_eq_fderiv (Ioo_subset_Icc_self hs) hx_icc hv'] at hd)
      (t₀ := t + δ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdrv_t := hdrv.comp t ((hasDerivAt_id t).add_const (δ / 2))
    have hdt_eq : ∀ v, dt r₀_shift (t + δ / 2) x v = dt r₀ t x v := fun v ↦ by
      rw [dt_def, dt_def]
      change deriv (fun s ↦ r₀ (s - δ / 2) x v) (t + δ / 2) = _
      rw [deriv_comp_sub_const (fun s ↦ r₀ s x v)]
      ring_nf
    simpa [Function.comp_def, r₀_shift, hdt_eq, dt_def, parityDensity_def] using hdrv_t.deriv
  have hflux_deriv : HasDerivAt (fun y ↦ ∫ v in (0 : ℝ)..1, v * j₀ t y v)
      (∫ v in (0 : ℝ)..1, v * dx j₀ t x v) x := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ toEuclid3 t q.1 q.2) :=
      continuous_toEuclid3.comp (continuous_const.prodMk continuous_id)
    have hsub_box : MapsTo (fun q : ℝ × ℝ ↦ toEuclid3 t q.1 q.2)
        (Ioo a b ×ˢ Icc (0 : ℝ) 1) (spacetimeBox T a b) := fun ⟨y, v⟩ ⟨hy, hv⟩ ↦
      (toEuclid3_mem_spacetimeBox_iff T a b t y v).mpr
        ⟨ht, Ioo_subset_Icc_self hy, ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩⟩
    have hj_cont : ContinuousOn (fun q : ℝ × ℝ ↦ j₀ t q.1 q.2) (Ioo a b ×ˢ Icc (0 : ℝ) 1) := by
      simpa [Function.comp_def, uncurry3_toEuclid3] using
        hj₀.continuousOn.comp hmap.continuousOn hsub_box
    have hjx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dx j₀ t q.1 q.2)
        (Ioo a b ×ˢ Icc (0 : ℝ) 1) := by
      simpa [Function.comp_def, uncurry3_toEuclid3] using
        hj₀.continuousOn_dx.comp hmap.continuousOn hsub_box
    exact hasDerivAt_intervalIntegral_of_continuousOn (by norm_num : (0 : ℝ) ≤ 1)
      (continuousOn_snd.mul hj_cont) (continuousOn_snd.mul hjx_cont)
      (fun y hy v hv ↦ by
        have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
        have hd := hj₀.hasDerivAt_x ht (Ioo_subset_Icc_self hy) hv'
        rw [← hj₀.dx_eq_fderiv ht (Ioo_subset_Icc_self hy) hv'] at hd
        exact hd.const_mul v)
      hx
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have heps2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hid.pow 2
  have hloc_eq : ∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1, r₀ t y v = parityDensity r₀ t y := by
    intro y hy v hv
    have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
    have hlhs : Tendsto (fun ε ↦ ε ^ 2 * (dt (r_eps ε) t y v + v * dx (j_eps ε) t y v))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε ↦ dt (r_eps ε) t y v + v * dx (j_eps ε) t y v)
          (𝓝[>] 0) (𝓝 (dt r₀ t y v + v * dx j₀ t y v)) :=
        (hdt_r_lim y hy v hv).add (tendsto_const_nhds.mul (hdx_j_lim y hy v hv))
      simpa using heps2.mul h1
    have hrhs : Tendsto (fun ε ↦ σ y * (parityDensity (r_eps ε) t y - r_eps ε t y v))
        (𝓝[>] 0) (𝓝 (σ y * (parityDensity r₀ t y - r₀ t y v))) :=
      tendsto_const_nhds.mul ((hrho_lim y hy).sub (hr_lim y hy v hv))
    have hev : (fun ε ↦ ε ^ 2 * (dt (r_eps ε) t y v + v * dx (j_eps ε) t y v)) =ᶠ[𝓝[>] 0]
        fun ε ↦ σ y * (parityDensity (r_eps ε) t y - r_eps ε t y v) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hrel := ((hrj_eps ε hε).2.2 t ht y hy v hv').1
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      calc ε ^ 2 * (dt (r_eps ε) t y v + v * dx (j_eps ε) t y v)
          = ε ^ 2 * ((σ y / ε ^ 2) * (parityDensity (r_eps ε) t y - r_eps ε t y v)) := by rw [hrel]
        _ = σ y * (parityDensity (r_eps ε) t y - r_eps ε t y v) := by field_simp
    have hzero : (0 : ℝ) = σ y * (parityDensity r₀ t y - r₀ t y v) :=
      tendsto_nhds_unique (hlhs.congr' hev) hrhs
    have hdiff0 : parityDensity r₀ t y - r₀ t y v = 0 :=
      (mul_eq_zero.mp hzero.symm).resolve_left (hσ y hy)
    linarith
  have hdx_r_eq : ∀ y ∈ Ioo a b, ∀ v ∈ Icc (0 : ℝ) 1,
      dx r₀ t y v = deriv (fun z ↦ parityDensity r₀ t z) y := by
    intro y hy v hv
    have hev : (fun z ↦ r₀ t z v) =ᶠ[𝓝 y] fun z ↦ parityDensity r₀ t z :=
      eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
        hloc_eq z (Ioo_subset_Icc_self hz) v hv
    exact hev.deriv_eq
  have hfick : ∀ y ∈ Ioo a b, ∀ v ∈ Icc (0 : ℝ) 1,
      j₀ t y v = -(v / σ y) * deriv (fun z ↦ parityDensity r₀ t z) y := by
    intro y hy v hv
    have hy' : y ∈ Icc a b := Ioo_subset_Icc_self hy
    have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hv.1, hv.2⟩
    have hlhs : Tendsto (fun ε ↦ ε ^ 2 * dt (j_eps ε) t y v + v * dx (r_eps ε) t y v)
        (𝓝[>] 0) (𝓝 (v * dx r₀ t y v)) := by
      have h1 : Tendsto (fun ε ↦ ε ^ 2 * dt (j_eps ε) t y v) (𝓝[>] 0) (𝓝 0) := by
        simpa using heps2.mul (hdt_j_lim y hy' v hv)
      simpa using h1.add (tendsto_const_nhds.mul (hdx_r_lim y hy' v hv))
    have hrhs : Tendsto (fun ε ↦ -(σ y) * j_eps ε t y v)
        (𝓝[>] 0) (𝓝 (-(σ y) * j₀ t y v)) :=
      tendsto_const_nhds.mul (hj_lim y hy' v hv)
    have hev : (fun ε ↦ ε ^ 2 * dt (j_eps ε) t y v + v * dx (r_eps ε) t y v) =ᶠ[𝓝[>] 0]
        fun ε ↦ -(σ y) * j_eps ε t y v := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hrel := ((hrj_eps ε hε).2.2 t ht y hy' v hv').2
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
      calc ε ^ 2 * dt (j_eps ε) t y v + v * dx (r_eps ε) t y v
          = ε ^ 2 * (dt (j_eps ε) t y v + (v / ε ^ 2) * dx (r_eps ε) t y v) := by
            field_simp
        _ = ε ^ 2 * (-(σ y / ε ^ 2) * j_eps ε t y v) := by rw [hrel]
        _ = -(σ y) * j_eps ε t y v := by field_simp
    have hrel0 : v * dx r₀ t y v = -(σ y) * j₀ t y v :=
      tendsto_nhds_unique (hlhs.congr' hev) hrhs
    rw [hdx_r_eq y hy v hv] at hrel0
    have hσy : σ y ≠ 0 := hσ y hy'
    field_simp [hσy]
    linarith
  have hflux : ∀ y ∈ Ioo a b,
      (∫ v in (0 : ℝ)..1, v * j₀ t y v) =
        -(1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y := by
    intro y hy
    have heq : (∫ v in (0 : ℝ)..1, v * j₀ t y v) =
        ∫ v in (0 : ℝ)..1, (-(deriv (fun z ↦ parityDensity r₀ t z) y / σ y)) * v ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      rw [hfick y hy v hv]
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hflux_deriv_eq : (∫ v in (0 : ℝ)..1, v * dx j₀ t x v) =
      -deriv (fun y ↦ (1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y) x := by
    have hev : (fun y ↦ ∫ v in (0 : ℝ)..1, v * j₀ t y v) =ᶠ[𝓝 x]
        fun y ↦ -((1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hflux y hy]
      ring
    calc (∫ v in (0 : ℝ)..1, v * dx j₀ t x v)
        = deriv (fun y ↦ ∫ v in (0 : ℝ)..1, v * j₀ t y v) x := hflux_deriv.deriv.symm
      _ = deriv (fun y ↦ -((1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y)) x :=
          hev.deriv_eq
      _ = -deriv (fun y ↦ (1 / (3 * σ y)) * deriv (fun z ↦ parityDensity r₀ t z) y) x :=
          deriv.neg
  have hcons0 : (∫ v in (0 : ℝ)..1, dt r₀ t x v + v * dx j₀ t x v) = 0 := by
    refine tendsto_nhds_unique hcons_lim ?_
    exact tendsto_const_nhds.congr'
      (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        (integral_parityRelaxation_eq_zero (hrj_eps ε hε) ht hx_icc).symm)
  have hmap_v : Continuous (fun w : ℝ ↦ toEuclid3 t x w) :=
    continuous_toEuclid3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hint_dt : IntervalIntegrable (fun v ↦ dt r₀ t x v) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact hr₀.continuousOn_dt.comp hmap_v.continuousOn fun w hw ↦
      (toEuclid3_mem_spacetimeBox_iff T a b t x w).mpr
        ⟨ht, hx_icc, (by norm_num : (-1 : ℝ) ≤ 0).trans hw.1, hw.2⟩
  have hint_vj : IntervalIntegrable (fun v ↦ v * dx j₀ t x v) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_id.mul (hj₀.continuousOn_dx.comp hmap_v.continuousOn fun w hw ↦
      (toEuclid3_mem_spacetimeBox_iff T a b t x w).mpr
        ⟨ht, hx_icc, (by norm_num : (-1 : ℝ) ≤ 0).trans hw.1, hw.2⟩)
  rw [intervalIntegral.integral_add hint_dt hint_vj, ← hdt_rho, hflux_deriv_eq] at hcons0
  exact ⟨hloc_eq, hfick, hflux, by linarith⟩

end AsymptoticParity

/-! ### 4. Discrete Loss Nonnegativity and Relative Density Error Properties -/

section DiscreteLossProperties

/-- Nonnegativity of the discrete governing equation loss `discreteLossGE`. -/
theorem discreteLossGE_nonneg {N_t N_x N_v : ℕ} (ε : ℝ) (σ : ℝ → ℝ)
    (tGrid : Fin N_t → ℝ) (xGrid : Fin N_x → ℝ) (vGrid w_v : Fin N_v → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ discreteLossGE ε σ tGrid xGrid vGrid w_v f := by
  unfold discreteLossGE
  positivity

/-- Nonnegativity of the discrete initial condition loss `discreteLossIC`. -/
theorem discreteLossIC_nonneg {N_x N_v : ℕ}
    (xGrid : Fin N_x → ℝ) (vGrid : Fin N_v → ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ discreteLossIC xGrid vGrid f₀ f := by
  unfold discreteLossIC
  positivity

/-- Nonnegativity of the discrete inflow boundary loss `discreteLossBC`. -/
theorem discreteLossBC_nonneg {N_b : ℕ} (pts_b : Fin N_b → ℝ × ℝ × ℝ)
    (g f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ discreteLossBC pts_b g f := by
  unfold discreteLossBC
  positivity

/-- Nonnegativity of the weighted discrete total PINN loss `discreteLossTotal` under nonnegative
weights. -/
theorem discreteLossTotal_nonneg {N_t N_x N_v N_b : ℕ}
    {w_g w_i w_b : ℝ} (hwg : 0 ≤ w_g) (hwi : 0 ≤ w_i) (hwb : 0 ≤ w_b)
    (ε : ℝ) (σ : ℝ → ℝ)
    (tGrid : Fin N_t → ℝ) (xGrid : Fin N_x → ℝ) (vGrid w_v : Fin N_v → ℝ)
    (pts_b : Fin N_b → ℝ × ℝ × ℝ)
    (f₀ : ℝ → ℝ → ℝ) (g f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ discreteLossTotal w_g w_i w_b ε σ tGrid xGrid vGrid w_v pts_b f₀ g f := by
  unfold discreteLossTotal
  have := discreteLossGE_nonneg ε σ tGrid xGrid vGrid w_v f
  have := discreteLossIC_nonneg xGrid vGrid f₀ f
  have := discreteLossBC_nonneg pts_b g f
  positivity

/-- Vanishing of `discreteLossIC` when `f 0` matches `f₀` on all spatial-velocity grid nodes. -/
theorem discreteLossIC_eq_zero_of_exact {N_x N_v : ℕ}
    (xGrid : Fin N_x → ℝ) (vGrid : Fin N_v → ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ j k, f 0 (xGrid j) (vGrid k) = f₀ (xGrid j) (vGrid k)) :
    discreteLossIC xGrid vGrid f₀ f = 0 := by
  simp [discreteLossIC, h]

/-- Vanishing of `discreteLossBC` when `f` matches `g` on all boundary collocation nodes. -/
theorem discreteLossBC_eq_zero_of_exact {N_b : ℕ} (pts_b : Fin N_b → ℝ × ℝ × ℝ)
    (g f : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ m, f (pts_b m).1 (pts_b m).2.1 (pts_b m).2.2 =
      g (pts_b m).1 (pts_b m).2.1 (pts_b m).2.2) :
    discreteLossBC pts_b g f = 0 := by
  simp [discreteLossBC, h]

/-- Nonnegativity of the discrete `ℓ^2` relative density error `relativeDensityError`. -/
theorem relativeDensityError_nonneg {ι : Type*} [Fintype ι] (uTrue uPred : ι → ℝ) :
    0 ≤ relativeDensityError uTrue uPred := by
  unfold relativeDensityError
  positivity

/-- Vanishing of `relativeDensityError uTrue uTrue` when the predicted density matches `uTrue`. -/
@[simp, grind =]
theorem relativeDensityError_self {ι : Type*} [Fintype ι] (uTrue : ι → ℝ) :
    relativeDensityError uTrue uTrue = 0 := by
  simp [relativeDensityError]

end DiscreteLossProperties

/-! ### 5. Adaptive Weights Balance Algorithm (Appendix B) -/

section AdaptiveWeights

/-- Maximum parameter-gradient magnitude `max_θ |∇_θ L_G(θ_n)|` over a nonempty finite
parameter index set `Fin P`. -/
noncomputable def maxAbsGrad {P : ℕ} [NeZero P] (g : Fin P → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ |g p|

/-- Mean parameter-gradient magnitude `mean |∇_θ L_i(θ_n)|` over `Fin P`. -/
noncomputable def meanAbsGrad {P : ℕ} (g : Fin P → ℝ) : ℝ :=
  (∑ p : Fin P, |g p|) / (P : ℝ)

/-- Instantaneous weight ratio `λ̂_i = max_θ |∇_θ L_G(θ_n)| / mean |∇_θ L_i(θ_n)|`. -/
noncomputable def instantaneousBalancingWeight {P : ℕ} [NeZero P] (gGE gLi : Fin P → ℝ) : ℝ :=
  maxAbsGrad gGE / meanAbsGrad gLi

/-- Exponential moving average weight update `λ_{n+1} = (1 - α) λ_n + α λ̂_n`. -/
def emaWeightStep (α lam lamHat : ℝ) : ℝ :=
  (1 - α) * lam + α * lamHat

/-- Recursive adaptive weight sequence generated by exponential moving average updates
`λ_{n+1} = (1 - α) λ_n + α λ̂_n` starting from `λ_0`. -/
def adaptiveWeightSeq (α lam0 : ℝ) (lamHat : ℕ → ℝ) : ℕ → ℝ
  | 0 => lam0
  | n + 1 => emaWeightStep α (adaptiveWeightSeq α lam0 lamHat n) (lamHat n)

/-- Nonnegativity of `maxAbsGrad g` over any nonempty parameter index set `Fin P`. -/
theorem maxAbsGrad_nonneg {P : ℕ} [NeZero P] (g : Fin P → ℝ) :
    0 ≤ maxAbsGrad g := by
  obtain ⟨p⟩ := Finset.univ_nonempty (α := Fin P)
  exact le_trans (abs_nonneg (g p)) (Finset.le_sup' (fun q ↦ |g q|) (Finset.mem_univ p))

/-- Nonnegativity of `meanAbsGrad g`. -/
theorem meanAbsGrad_nonneg {P : ℕ} (g : Fin P → ℝ) :
    0 ≤ meanAbsGrad g := by
  unfold meanAbsGrad
  positivity

/-- Strict positivity of `meanAbsGrad g` whenever `g` is not identically zero on `Fin P`. -/
theorem meanAbsGrad_pos_of_ne_zero {P : ℕ} [NeZero P] {g : Fin P → ℝ} (hg : g ≠ 0) :
    0 < meanAbsGrad g := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hg
  have hp_pos : 0 < |g p| := abs_pos.mpr (by simpa using hp)
  have hsum_pos : 0 < ∑ q : Fin P, |g q| :=
    Finset.sum_pos' (fun q _ ↦ abs_nonneg (g q)) ⟨p, Finset.mem_univ p, hp_pos⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  exact div_pos hsum_pos hP_pos

/-- Nonnegativity of `instantaneousBalancingWeight gGE gLi`. -/
theorem instantaneousBalancingWeight_nonneg {P : ℕ} [NeZero P] (gGE gLi : Fin P → ℝ) :
    0 ≤ instantaneousBalancingWeight gGE gLi :=
  div_nonneg (maxAbsGrad_nonneg gGE) (meanAbsGrad_nonneg gLi)

/-- Strict positivity preservation under `emaWeightStep α lam lamHat` for `α ∈ [0, 1]`. -/
theorem emaWeightStep_pos {α lam lamHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (hhat : 0 < lamHat) :
    0 < emaWeightStep α lam lamHat := by
  unfold emaWeightStep
  rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
  · simpa using hhat
  · have h1 : 0 < (1 - α) * lam := mul_pos (sub_pos.mpr hα1_lt) hlam
    have h2 : 0 ≤ α * lamHat := mul_nonneg hα0 hhat.le
    linarith

/-- Convex-combination interval membership `emaWeightStep α lam lamHat ∈ [lam, lamHat]` for
`α ∈ [0, 1]` and `lam ≤ lamHat`. -/
theorem emaWeightStep_mem_Icc {α lam lamHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hle : lam ≤ lamHat) :
    emaWeightStep α lam lamHat ∈ Icc lam lamHat := by
  unfold emaWeightStep
  constructor <;> nlinarith

/-- Strict positivity of every iterate `adaptiveWeightSeq α lam0 lamHat n` for `α ∈ [0, 1]`,
`0 < lam0`, and `∀ n, 0 < lamHat n`. -/
theorem adaptiveWeightSeq_pos {α lam0 : ℝ} {lamHat : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 < lam0) (hhat : ∀ n, 0 < lamHat n) (n : ℕ) :
    0 < adaptiveWeightSeq α lam0 lamHat n := by
  induction n with
  | zero => exact hlam0
  | succ n ih => exact emaWeightStep_pos hα0 hα1 ih (hhat n)

end AdaptiveWeights

/-! ### 6. Non-Degenerate Classical Solution Witness and Joint Non-Vacuity -/

section NonDegenerateWitness

/-- Explicit `C^∞` polynomial transport distribution:
`f(t, x, v) = t + (3 σ₀ / 2) x^2 - 3 ε x v + (3 ε^2 / σ₀) v^2`.
This is an exact classical solution of the linear transport PDE with constant scattering
`σ(x) = σ₀ > 0` for arbitrary Knudsen number `ε > 0`, having strictly nonzero partial
derivatives `∂_t f`, `∂_x f`, and `∂_v f` as well as exact diffusion limit
`ρ₀(t, x) = t + (3/2) σ₀ x^2` as `ε → 0^+`. -/
noncomputable def polyTransportSol (ε σ₀ t x v : ℝ) : ℝ :=
  t + (3 * σ₀ / 2) * x ^ 2 - 3 * ε * x * v + (3 * ε ^ 2 / σ₀) * v ^ 2

/-- Regularity `C1OnBox T a b` of the explicit classical transport distribution
`polyTransportSol ε σ₀`. -/
theorem c1OnBox_polyTransportSol (ε σ₀ T a b : ℝ) :
    C1OnBox T a b (polyTransportSol ε σ₀) := by
  have ht : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hx : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hv : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hsmooth : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦
      p.ofLp 0 + (3 * σ₀ / 2) * p.ofLp 1 ^ 2 - 3 * ε * p.ofLp 1 * p.ofLp 2 +
        (3 * ε ^ 2 / σ₀) * p.ofLp 2 ^ 2) :=
    ((ht.add (contDiff_const.mul (hx.pow 2))).sub
      ((contDiff_const.mul hx).mul hv)).add (contDiff_const.mul (hv.pow 2))
  have hbox := c1OnBox_of_contDiff (T := T) (a := a) (b := b) hsmooth
  have heq : (fun t x v ↦ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      p.ofLp 0 + (3 * σ₀ / 2) * p.ofLp 1 ^ 2 - 3 * ε * p.ofLp 1 * p.ofLp 2 +
        (3 * ε ^ 2 / σ₀) * p.ofLp 2 ^ 2) (toEuclid3 t x v)) =
      polyTransportSol ε σ₀ := by
    ext t x v
    simp [polyTransportSol]
  rwa [heq] at hbox

/-- Exact time derivative `dt (polyTransportSol ε σ₀) t x v = 1`. -/
theorem dt_polyTransportSol (ε σ₀ t x v : ℝ) :
    dt (polyTransportSol ε σ₀) t x v = 1 := by
  simp [dt_def, polyTransportSol]

/-- Exact spatial derivative `dx (polyTransportSol ε σ₀) t x v = 3 σ₀ x - 3 ε v`. -/
theorem dx_polyTransportSol (ε σ₀ t x v : ℝ) :
    dx (polyTransportSol ε σ₀) t x v = 3 * σ₀ * x - 3 * ε * v := by
  have hd1 : HasDerivAt (fun _ : ℝ ↦ t) 0 x := hasDerivAt_const x _
  have hd2 : HasDerivAt (fun y : ℝ ↦ (3 * σ₀ / 2) * y ^ 2) ((3 * σ₀ / 2) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (3 * σ₀ / 2)
  have hd3 : HasDerivAt (fun y : ℝ ↦ 3 * ε * y * v) (3 * ε * 1 * v) x :=
    ((hasDerivAt_id x).const_mul (3 * ε)).mul_const v
  have hd4 : HasDerivAt (fun _ : ℝ ↦ (3 * ε ^ 2 / σ₀) * v ^ 2) 0 x := hasDerivAt_const x _
  have hd := ((hd1.add hd2).sub hd3).add hd4
  have heq : (fun y ↦ polyTransportSol ε σ₀ t y v) =
      (((fun _ : ℝ ↦ t) + fun y : ℝ ↦ (3 * σ₀ / 2) * y ^ 2) - fun y : ℝ ↦ 3 * ε * y * v) +
        fun _ : ℝ ↦ (3 * ε ^ 2 / σ₀) * v ^ 2 := rfl
  rw [dx_def, heq, hd.deriv]
  ring

/-- Exact PDE verification for `polyTransportSol ε σ₀` with arbitrary nonzero `ε` and `σ₀`. -/
theorem isTransportPDE_polyTransportSol {ε σ₀ T a b : ℝ}
    (hε : ε ≠ 0) (hσ₀ : σ₀ ≠ 0) :
    IsTransportPDE ε (fun _ ↦ σ₀) T a b (polyTransportSol ε σ₀) := by
  refine ⟨c1OnBox_polyTransportSol ε σ₀ T a b, fun t _ x _ v _ ↦ ?_⟩
  rw [dt_polyTransportSol, dx_polyTransportSol]
  have hint_eq : (∫ w in (-1 : ℝ)..1, polyTransportSol ε σ₀ t x w) =
      ∫ w in (-1 : ℝ)..1, (t + (3 * σ₀ / 2) * x ^ 2) + (-(3 * ε * x) * w +
        (3 * ε ^ 2 / σ₀) * w ^ 2) := by
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    simp only [polyTransportSol]
    ring
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ t + (3 * σ₀ / 2) * x ^ 2) volume (-1) 1 :=
    intervalIntegrable_const
  have hi_w1 : IntervalIntegrable (fun w : ℝ ↦ -(3 * ε * x) * w) volume (-1) 1 :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable
  have hi_w2 : IntervalIntegrable (fun w : ℝ ↦ (3 * ε ^ 2 / σ₀) * w ^ 2) volume (-1) 1 :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).intervalIntegrable
  have hint_val : (∫ w in (-1 : ℝ)..1, polyTransportSol ε σ₀ t x w) =
      2 * (t + (3 * σ₀ / 2) * x ^ 2) + 2 * (ε ^ 2 / σ₀) := by
    rw [hint_eq, intervalIntegral.integral_add hi_c (hi_w1.add hi_w2),
      intervalIntegral.integral_add hi_w1 hi_w2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show (∫ w in (-1 : ℝ)..1, w) = ∫ w in (-1 : ℝ)..1, w ^ 1 by simp,
      integral_pow, integral_pow]
    norm_num
    ring
  rw [transportCollision_def, hint_val]
  simp only [polyTransportSol]
  field_simp [hε, hσ₀]
  ring

/-- Exact verification that `polyTransportSol ε σ₀` solves the linear transport IBVP with
constant scattering `σ₀ > 0` for any `ε > 0`, `T ≥ 0`, and `a ≤ b`. -/
theorem isInflowTransportSol_polyTransportSol {ε σ₀ T a b : ℝ}
    (hε : 0 < ε) (hσ₀ : 0 < σ₀) :
    IsInflowTransportSol ε (fun _ ↦ σ₀) T a b
      (fun x v ↦ polyTransportSol ε σ₀ 0 x v)
      (polyTransportSol ε σ₀)
      (polyTransportSol ε σ₀) :=
  ⟨isTransportPDE_polyTransportSol hε.ne' hσ₀.ne',
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Joint non-vacuity witness for `exists_ann_tanh_seq_lossTotal_and_linfL2Error_zero`:
for any `T ≥ 0`, `a ≤ b`, `ε > 0`, `σ₀ > 0`, and positive loss weights, the non-degenerate
classical solution `polyTransportSol ε σ₀` is approximated by a sequence of `[3, N j, 1]`
`Real.tanh` networks whose total PINN loss and `L^∞([0, T]; L^2([a, b] × [-1, 1]))` error both
converge to `0` as `j → ∞`. -/
theorem exists_nondegenerate_inflowTransportSol_and_ann_seq
    {w_g w_i w_b ε σ₀ T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε) (hσ₀ : 0 < σ₀)
    (hwg : 0 < w_g) (hwi : 0 < w_i) (hwb : 0 < w_b) :
    let f := polyTransportSol ε σ₀
    ∃ (N : ℕ → ℕ) (Φ : ℕ → NeuralNetwork.ANN)
      (hin : ∀ j, (Φ j).inDim = 3) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).length = 2) ∧ (∀ j, (Φ j).dims = [3, N j, 1]) ∧
      Tendsto (fun j : ℕ ↦
        lossTotal w_g w_i w_b ε (fun _ ↦ σ₀) T a b (fun x v ↦ f 0 x v) f
          (annRealize3 (Φ j) Real.tanh (hin j) (hout j)))
        atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ ↦
        linfL2Error T a b f (annRealize3 (Φ j) Real.tanh (hin j) (hout j)))
        atTop (𝓝 0) := by
  dsimp only
  obtain ⟨N, Φ, hin, hout, hlen, hdims, _, _, hloss, hlinf, _⟩ :=
    exists_ann_tanh_seq_lossTotal_and_linfL2Error_zero
      hT hab hε hwg hwi hwb continuousOn_const
      (isInflowTransportSol_polyTransportSol hε hσ₀)
  exact ⟨N, Φ, hin, hout, hlen, hdims, hloss, hlinf⟩

/-- Joint non-vacuity witness for `diffusiveLimit_ficksLaw_and_diffusionPDE` on the explicit
non-degenerate parity family
`(evenParity (polyTransportSol ε σ₀), oddParity ε (polyTransportSol ε σ₀))`. -/
theorem polyTransportSol_diffusiveLimit {σ₀ T a b t x : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo a b) (hσ₀ : σ₀ ≠ 0) :
    let r₀ : ℝ → ℝ → ℝ → ℝ := fun s y _ ↦ s + (3 * σ₀ / 2) * y ^ 2
    let j₀ : ℝ → ℝ → ℝ → ℝ := fun _ y v ↦ -(3 * y * v)
    (∀ y ∈ Icc a b, ∀ v ∈ Icc (0 : ℝ) 1, r₀ t y v = parityDensity r₀ t y) ∧
    (∀ y ∈ Ioo a b, ∀ v ∈ Icc (0 : ℝ) 1,
      j₀ t y v = -(v / σ₀) * deriv (fun z ↦ parityDensity r₀ t z) y) ∧
    (∀ y ∈ Ioo a b,
      (∫ v in (0 : ℝ)..1, v * j₀ t y v) =
        -(1 / (3 * σ₀)) * deriv (fun z ↦ parityDensity r₀ t z) y) ∧
    dt (fun s y _ ↦ parityDensity r₀ s y) t x 0 =
      deriv (fun y ↦ (1 / (3 * σ₀)) * deriv (fun z ↦ parityDensity r₀ t z) y) x := by
  dsimp only
  set r₀ : ℝ → ℝ → ℝ → ℝ := fun s y _ ↦ s + (3 * σ₀ / 2) * y ^ 2
  set j₀ : ℝ → ℝ → ℝ → ℝ := fun _ y v ↦ -(3 * y * v)
  have ht1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hx1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hv1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hr₀ : C1OnBox T a b r₀ := by
    have hsmooth : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦
        p.ofLp 0 + (3 * σ₀ / 2) * p.ofLp 1 ^ 2) :=
      ht1.add (contDiff_const.mul (hx1.pow 2))
    have hbox := c1OnBox_of_contDiff (T := T) (a := a) (b := b) hsmooth
    have heq : (fun s y v ↦ (fun p : EuclideanSpace ℝ (Fin 3) ↦
        p.ofLp 0 + (3 * σ₀ / 2) * p.ofLp 1 ^ 2) (toEuclid3 s y v)) = r₀ := by
      ext s y v; simp [r₀]
    rwa [heq] at hbox
  have hj₀ : C1OnBox T a b j₀ := by
    have hsmooth : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦
        -(3 * p.ofLp 1 * p.ofLp 2)) :=
      ((contDiff_const.mul hx1).mul hv1).neg
    have hbox := c1OnBox_of_contDiff (T := T) (a := a) (b := b) hsmooth
    have heq : (fun s y v ↦ (fun p : EuclideanSpace ℝ (Fin 3) ↦
        -(3 * p.ofLp 1 * p.ofLp 2)) (toEuclid3 s y v)) = j₀ := by
      ext s y v; simp [j₀]
    rwa [heq] at hbox
  have hr_eq : ∀ ε s y v,
      evenParity (polyTransportSol ε σ₀) s y v = r₀ s y v + (3 * ε ^ 2 / σ₀) * v ^ 2 := by
    intro ε s y v
    simp only [evenParity_def, polyTransportSol, r₀]
    ring
  have hj_eq : ∀ {ε}, ε ≠ 0 → ∀ s y v,
      oddParity ε (polyTransportSol ε σ₀) s y v = j₀ s y v := by
    intro ε hε s y v
    simp only [oddParity_def, polyTransportSol, j₀]
    field_simp [hε]
    ring
  have hdt_eps : ∀ ε y v, dt (evenParity (polyTransportSol ε σ₀)) t y v = dt r₀ t y v := by
    intro ε y v
    have heq : (fun s ↦ evenParity (polyTransportSol ε σ₀) s y v) =
        fun s ↦ s + ((3 * σ₀ / 2) * y ^ 2 + (3 * ε ^ 2 / σ₀) * v ^ 2) := by
      ext s; simp only [hr_eq, r₀]; ring
    simp [dt_def, heq, r₀]
  have hdx_eps : ∀ ε y v, dx (evenParity (polyTransportSol ε σ₀)) t y v = dx r₀ t y v := by
    intro ε y v
    simp only [dx_def, hr_eq, r₀, deriv_add_const']
  have hdt_j_eps : ∀ {ε}, ε ≠ 0 → ∀ y v,
      dt (oddParity ε (polyTransportSol ε σ₀)) t y v = dt j₀ t y v := by
    intro ε hε y v
    have heq : (fun s ↦ oddParity ε (polyTransportSol ε σ₀) s y v) = fun s ↦ j₀ s y v :=
      funext fun s ↦ hj_eq hε s y v
    simp [dt_def, heq]
  have hdx_j_eps : ∀ {ε}, ε ≠ 0 → ∀ y v,
      dx (oddParity ε (polyTransportSol ε σ₀)) t y v = dx j₀ t y v := by
    intro ε hε y v
    have heq : (fun z ↦ oddParity ε (polyTransportSol ε σ₀) t z v) = fun z ↦ j₀ t z v :=
      funext fun z ↦ hj_eq hε t z v
    simp [dx_def, heq]
  refine diffusiveLimit_ficksLaw_and_diffusionPDE ht hx (fun _ _ ↦ hσ₀)
    (fun ε hε ↦ (isTransportPDE_iff_isDiffusiveRelaxationSystem hε.ne' (fun _ ↦ σ₀) T a b
      (c1OnBox_polyTransportSol ε σ₀ T a b)).mp (isTransportPDE_polyTransportSol hε.ne' hσ₀))
    hr₀ hj₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y _ v _
    have hcont : Continuous (fun ε : ℝ ↦ r₀ t y v + (3 * ε ^ 2 / σ₀) * v ^ 2) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ r₀ t y v + (3 * ε ^ 2 / σ₀) * v ^ 2)
        (𝓝[>] 0) (𝓝 (r₀ t y v)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr fun ε ↦ (hr_eq ε t y v).symm
  · intro y _ v _
    exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (hj_eq (ne_of_gt hε) t y v).symm)
  · intro y _ v _
    exact tendsto_const_nhds.congr fun ε ↦ (hdt_eps ε y v).symm
  · intro y _ v _
    exact tendsto_const_nhds.congr fun ε ↦ (hdx_eps ε y v).symm
  · intro y _ v _
    exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (hdt_j_eps (ne_of_gt hε) y v).symm)
  · intro y _ v _
    exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (hdx_j_eps (ne_of_gt hε) y v).symm)
  · intro y _
    have hrho_eps : ∀ ε, parityDensity (evenParity (polyTransportSol ε σ₀)) t y =
        parityDensity r₀ t y + ε ^ 2 / σ₀ := fun ε ↦ by
      rw [parityDensity_def, parityDensity_def]
      have heq : (fun v ↦ evenParity (polyTransportSol ε σ₀) t y v) =
          fun v ↦ (t + (3 * σ₀ / 2) * y ^ 2) + (3 * ε ^ 2 / σ₀) * v ^ 2 := by
        ext v; simp [hr_eq, r₀]
      have heq0 : (fun v ↦ r₀ t y v) = fun _ : ℝ ↦ t + (3 * σ₀ / 2) * y ^ 2 := rfl
      rw [heq, heq0, intervalIntegral.integral_add
        (f := fun _ : ℝ ↦ t + (3 * σ₀ / 2) * y ^ 2)
        (g := fun v : ℝ ↦ (3 * ε ^ 2 / σ₀) * v ^ 2)
        intervalIntegrable_const
        ((continuousOn_const.mul (continuousOn_id.pow 2)).intervalIntegrable),
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    have hcont : Continuous (fun ε : ℝ ↦ parityDensity r₀ t y + ε ^ 2 / σ₀) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ parityDensity r₀ t y + ε ^ 2 / σ₀)
        (𝓝[>] 0) (𝓝 (parityDensity r₀ t y)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr fun ε ↦ (hrho_eps ε).symm
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [hdt_eps ε x v, hdx_j_eps (ne_of_gt hε) x v]

end NonDegenerateWitness

/-! ### 7. Counterexamples Witnessing Source Discrepancies on Genuine Carriers -/

section SourceErrataCounterexamples

/-- Counterexample witnessing that extending the inflow boundary loss integral over the entire
velocity interval `[-1, 1]` (including the outgoing boundary `γ_+`) fails to vanish on an exact
inflow transport solution `f = polyTransportSol (1/10) 2` when the incoming datum `g` is
prescribed on `γ_-` and vanishes on `γ_+`, whereas the repaired incoming-boundary loss `lossBC`
and `lossTotal` vanish identically. -/
theorem inflowBoundaryLoss_fullVelocity_ne_zero :
    let f : ℝ → ℝ → ℝ → ℝ := polyTransportSol (1 / 10) 2
    let f₀ : ℝ → ℝ → ℝ := fun x v ↦ f 0 x v
    let g : ℝ → ℝ → ℝ → ℝ := fun t x v ↦
      if (x = 1 ∧ v ≤ 0) ∨ (x = 0 ∧ 0 ≤ v) then f t x v else 0
    IsInflowTransportSol (1 / 10) (fun _ ↦ 2) 1 0 1 f₀ g f ∧
    lossBC 1 0 1 g f = 0 ∧
    (∫ t in (0 : ℝ)..1,
      ((∫ v in (-1 : ℝ)..1, (f t 1 v - g t 1 v) ^ 2) +
       (∫ v in (-1 : ℝ)..1, (f t 0 v - g t 0 v) ^ 2))) ≠ 0 := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := polyTransportSol (1 / 10) 2
  set f₀ : ℝ → ℝ → ℝ := fun x v ↦ f 0 x v
  set g : ℝ → ℝ → ℝ → ℝ := fun t x v ↦
    if (x = 1 ∧ v ≤ 0) ∨ (x = 0 ∧ 0 ≤ v) then f t x v else 0
  have hsol : IsInflowTransportSol (1 / 10) (fun _ ↦ 2) 1 0 1 f₀ g f := by
    refine ⟨isTransportPDE_polyTransportSol (by norm_num) (by norm_num),
      fun _ _ _ _ ↦ rfl, fun t _ ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩⟩
    · simp [g, hv.2]
    · simp [g, hv.1]
  have hloss0 : lossBC 1 0 1 g f = 0 := by
    have htot := lossTotal_eq_zero_of_isInflowTransportSol
      (w_g := 0) (w_i := 0) (w_b := 1) (by norm_num) (by norm_num) hsol
    rw [lossTotal_def] at htot
    simpa using htot
  have hf_cont : ∀ t x, Continuous fun v ↦ f t x v := fun t x ↦ by
    simp only [f, polyTransportSol]; fun_prop
  have hv0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := ae_iff.mpr (by simp)
  have h0_eq : ∀ t : ℝ, (∫ v in (-1 : ℝ)..1, (f t 0 v - g t 0 v) ^ 2) =
      ∫ v in (-1 : ℝ)..0, (f t 0 v) ^ 2 := fun t ↦ by
    have hae1 : (fun v ↦ (f t 0 v - g t 0 v) ^ 2) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 0)]
        fun v ↦ (f t 0 v) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hv0] with v hv hne
      simp [not_le.mpr (lt_of_le_of_ne hv.2 hne), g]
    have hae2 : (fun v ↦ (f t 0 v - g t 0 v) ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      simp [g, hv.1.le]
    have hi1 : IntervalIntegrable (fun v ↦ (f t 0 v - g t 0 v) ^ 2) volume (-1) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact ((((hf_cont t 0).pow 2).continuousOn (s := Icc (-1 : ℝ) 0)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr hae1.symm
    have hi2 : IntervalIntegrable (fun v ↦ (f t 0 v - g t 0 v) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1)).congr hae2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_congr_ae hae1, MeasureTheory.integral_eq_zero_of_ae hae2,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), add_zero]
  have h1_eq : ∀ t : ℝ, (∫ v in (-1 : ℝ)..1, (f t 1 v - g t 1 v) ^ 2) =
      ∫ v in (0 : ℝ)..1, (f t 1 v) ^ 2 := fun t ↦ by
    have hae1 : (fun v ↦ (f t 1 v - g t 1 v) ^ 2) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 0)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      simp [g, hv.2]
    have hae2 : (fun v ↦ (f t 1 v - g t 1 v) ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun v ↦ (f t 1 v) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hnot : ¬(((1 : ℝ) = 1 ∧ v ≤ 0) ∨ ((1 : ℝ) = 0 ∧ 0 ≤ v)) := by
        rintro (⟨_, h1⟩ | ⟨h01, _⟩) <;> linarith [hv.1]
      dsimp only [g]
      rw [ite_eq_right fun h ↦ (hnot h).elim, sub_zero]
    have hi1 : IntervalIntegrable (fun v ↦ (f t 1 v - g t 1 v) ^ 2) volume (-1) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (integrableOn_zero (μ := volume) (s := Ioc (-1 : ℝ) 0)).congr hae1.symm
    have hi2 : IntervalIntegrable (fun v ↦ (f t 1 v - g t 1 v) ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact ((((hf_cont t 1).pow 2).continuousOn (s := Icc (0 : ℝ) 1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr hae2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_eq_zero_of_ae hae1, MeasureTheory.integral_congr_ae hae2,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), zero_add]
  have hcont_t : ContinuousOn (fun t : ℝ ↦
      (∫ v in (-1 : ℝ)..1, (f t 1 v - g t 1 v) ^ 2) +
      (∫ v in (-1 : ℝ)..1, (f t 0 v - g t 0 v) ^ 2)) (Icc (0 : ℝ) 1) := by
    simp_rw [h1_eq, h0_eq]
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ (f p.1 1 p.2) ^ 2) := by
      simp only [f, polyTransportSol]; fun_prop
    have hc0 : Continuous (fun p : ℝ × ℝ ↦ (f p.1 0 p.2) ^ 2) := by
      simp only [f, polyTransportSol]; fun_prop
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 0 1).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc0 (-1) 0)).continuousOn
  have hnonneg : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤
      (∫ v in (-1 : ℝ)..1, (f t 1 v - g t 1 v) ^ 2) +
      (∫ v in (-1 : ℝ)..1, (f t 0 v - g t 0 v) ^ 2) := fun t _ ↦
    add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
  have hpos_1 : 0 <
      (∫ v in (-1 : ℝ)..1, (f 1 1 v - g 1 1 v) ^ 2) +
      (∫ v in (-1 : ℝ)..1, (f 1 0 v - g 1 0 v) ^ 2) := by
    have h1_nn : 0 ≤ ∫ v in (-1 : ℝ)..1, (f 1 1 v - g 1 1 v) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h0_pos : 0 < ∫ v in (-1 : ℝ)..1, (f 1 0 v - g 1 0 v) ^ 2 := by
      rw [h0_eq]
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = ∫ _ in (-1 : ℝ)..0, (1 : ℝ) := by simp
        _ ≤ ∫ v in (-1 : ℝ)..0, (f 1 0 v) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              intervalIntegrable_const ((hf_cont 1 0).pow 2 |>.intervalIntegrable _ _)
              fun v _ ↦ ?_
            have hval : f 1 0 v = 1 + (3 : ℝ) / 200 * v ^ 2 := by
              dsimp [f, polyTransportSol]; ring
            rw [hval]
            nlinarith [sq_nonneg v]
    linarith
  exact ⟨hsol, hloss0, (intervalIntegral.integral_pos (by norm_num) hcont_t hnonneg
    ⟨1, ⟨zero_le_one, le_rfl⟩, hpos_1⟩).ne'⟩

/-- Counterexamples witnessing the two discrepancies in the discrete governing equation loss:
1. Omitting the Knudsen factor `ε` before `∂_t f(t_i, x_j, v_k)` yields a strictly nonzero
   discrete residual `(9/10)^2 ≠ 0` on the exact classical solution
   `f = polyTransportSol (1/10) 2` under Simpson velocity quadrature `w_v = ![1/3, 4/3, 1/3]`,
   whereas `discreteLossGE` vanishes identically.
2. Dividing the discrete collision sum by `2 N_k` instead of `N_k` yields `-(1/2) σ(x) c ≠ 0`
   on any nonzero constant equilibrium distribution `c ≠ 0` with `σ(x) ≠ 0`, whereas
   `discreteCollisionOp` with uniform weights `2 / N_k` annihilates all constant profiles. -/
theorem discreteLossGE_and_collisionOp_counterexamples :
    (let f : ℝ → ℝ → ℝ → ℝ := polyTransportSol (1 / 10) 2
     let vGrid : Fin 3 → ℝ := ![-1, 0, 1]
     let w_v : Fin 3 → ℝ := ![1 / 3, 4 / 3, 1 / 3]
     discreteLossGE (1 / 10) (fun _ ↦ 2) ![0] ![0] vGrid w_v f = 0 ∧
     (dt f 0 0 (vGrid 0) + vGrid 0 * dx f 0 0 (vGrid 0) -
       (1 / (1 / 10 : ℝ)) * discreteCollisionOp (fun _ ↦ 2) w_v
         (fun k' ↦ f 0 0 (vGrid k')) 0 0) ^ 2 = (9 / 10 : ℝ) ^ 2) ∧
    (∀ (σ : ℝ → ℝ) (x c : ℝ),
      let w_u : Fin 2 → ℝ := fun _ ↦ (2 : ℝ) / 2
      discreteCollisionOp σ w_u (fun _ ↦ c) x 0 = 0 ∧
      σ x * ((1 / (2 * (2 : ℝ))) * (∑ _k' : Fin 2, c) - c) = -(1 / 2 : ℝ) * σ x * c ∧
      (σ x ≠ 0 → c ≠ 0 →
        σ x * ((1 / (2 * (2 : ℝ))) * (∑ _k' : Fin 2, c) - c) ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set f : ℝ → ℝ → ℝ → ℝ := polyTransportSol (1 / 10) 2
    set vGrid : Fin 3 → ℝ := ![-1, 0, 1]
    set w_v : Fin 3 → ℝ := ![1 / 3, 4 / 3, 1 / 3]
    have hmean : (1 / 2 : ℝ) * ∑ k' : Fin 3, w_v k' * f 0 0 (vGrid k') = 1 / 200 := by
      simp [Fin.sum_univ_three, w_v, vGrid, f, polyTransportSol]; norm_num
    refine ⟨?_, ?_⟩
    · rw [discreteLossGE]
      simp only [Fin.sum_univ_one, Fin.sum_univ_three, Matrix.cons_val_zero,
        discreteCollisionOp]
      rw [dt_polyTransportSol, dx_polyTransportSol, dt_polyTransportSol, dx_polyTransportSol,
        dt_polyTransportSol, dx_polyTransportSol]
      simp [w_v, vGrid, f, polyTransportSol]; norm_num
    · rw [dt_polyTransportSol, dx_polyTransportSol]
      simp only [discreteCollisionOp, hmean]
      simp [vGrid, f, polyTransportSol]; norm_num
  · intro σ x c
    dsimp only
    set w_u : Fin 2 → ℝ := fun _ ↦ (2 : ℝ) / 2
    have h2 : σ x * ((1 / (2 * (2 : ℝ))) * (∑ _k' : Fin 2, c) - c) = -(1 / 2 : ℝ) * σ x * c := by
      simp; ring
    exact ⟨discreteCollisionOp_const σ (by simp [w_u]) c x 0, h2,
      fun hσ hc ↦ by rw [h2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hσ) hc⟩

/-- Counterexample witnessing that updating an adaptive weight by `(1 - α) * λ + α * λ` evaluates
identically to `λ` (1 for `α = 9/10`, `λ = 1`) and ignores the instantaneous balancing ratio
`λ̂ = 2` computed from parameter gradients `g_GE = ![2]` and `g_i = ![1]`, whereas `emaWeightStep`
updates to `19 / 10`. -/
theorem emaWeightStep_self_update_ne :
    let α : ℝ := 9 / 10
    let lam : ℝ := 1
    let gGE : Fin 1 → ℝ := ![2]
    let gLi : Fin 1 → ℝ := ![1]
    let lamHat : ℝ := instantaneousBalancingWeight gGE gLi
    lamHat = 2 ∧
    (1 - α) * lam + α * lam = 1 ∧
    emaWeightStep α lam lamHat = 19 / 10 ∧
    (1 - α) * lam + α * lam ≠ emaWeightStep α lam lamHat := by
  dsimp only
  have hhat : instantaneousBalancingWeight (![2] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = 2 := by
    simp [instantaneousBalancingWeight, maxAbsGrad, meanAbsGrad]
  rw [hhat]
  have h1 : (1 - (9 / 10 : ℝ)) * 1 + (9 / 10 : ℝ) * 1 = 1 := by norm_num
  have h2 : emaWeightStep (9 / 10) 1 2 = 19 / 10 := by simp [emaWeightStep]; norm_num
  exact ⟨rfl, h1, h2, by rw [h1, h2]; norm_num⟩

end SourceErrataCounterexamples

end Papers.arxiv_2102_12408
