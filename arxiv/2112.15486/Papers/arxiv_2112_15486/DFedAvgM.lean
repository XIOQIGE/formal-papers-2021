module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Decentralized FedAvg with Momentum (DFedAvgM)

Formalization of the decentralized federated learning objective, local and global empirical
objectives, the Decentralized Federated Averaging with Momentum (DFedAvgM) local update and
gossip-averaging dynamics, repaired momentum unrolling identities, mean-client and Frobenius-norm
spectral contraction bounds, smoothness and stochastic gradient assumptions, and the uniform
product sample space over rounds, clients, and local iterations.

## Main declarations

* `Papers.«arxiv-2112.15486».localEmpObj`, `Papers.«arxiv-2112.15486».localEmpGrad`,
  `Papers.«arxiv-2112.15486».globalObj`,
  `Papers.«arxiv-2112.15486».globalGrad`: local empirical and global federated objectives and
  gradients,
  with Fréchet differentiability (`Papers.«arxiv-2112.15486».hasFDerivAt_globalObj`,
  `Papers.«arxiv-2112.15486».hasFDerivAt_localEmpObj`) and `L`-smoothness preservation
  (`Papers.«arxiv-2112.15486».hasLipschitzGrad_globalObj`,
  `Papers.«arxiv-2112.15486».hasLipschitzGrad_localEmpObj`).
* `Papers.«arxiv-2112.15486».dfedAvgMLocalStep`, `Papers.«arxiv-2112.15486».dfedAvgMLocalIter`,
  `Papers.«arxiv-2112.15486».momentumWeight`, `Papers.«arxiv-2112.15486».dfedAvgMLocalRun`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocal`, `Papers.«arxiv-2112.15486».dfedAvgMRoundInit`,
  `Papers.«arxiv-2112.15486».dfedAvgMClientState`: DFedAvgM local updates with heavy-ball momentum
  (`w_{-1} = w_0`), exact momentum unrolling
  (`Papers.«arxiv-2112.15486».dfedAvgMLocalIter_succ_sub`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocalIter_sub_init`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocal_succ_sub`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocal_sub_init`), `β = 0` specialization, geometric-sum
  formulas and
  bounds for `momentumWeight`, and multi-round gossip trajectories.
* `Papers.«arxiv-2112.15486».meanClientState`, `Papers.«arxiv-2112.15486».frobeniusNormSq`,
  `Papers.«arxiv-2112.15486».frobeniusNorm`: client-averaged iterates, squared and unsquared
  Frobenius
  norms across clients, consensus preservation
  (`Papers.«arxiv-2112.15486».meanClientState_comm_step`),
  and dimension-free spectral Frobenius contraction
  (`Papers.«arxiv-2112.15486».frobeniusNorm_rightMulMat_le_of_eigenvalues_le`).
* `Papers.«arxiv-2112.15486».IsClientSmooth`, `Papers.«arxiv-2112.15486».HasBoundedLocalGradVar`,
  `Papers.«arxiv-2112.15486».HasBoundedGlobalGradVar`,
  `Papers.«arxiv-2112.15486».HasBoundedLocalGradNorm`,
  `Papers.«arxiv-2112.15486».IsPerSampleSmooth`, `Papers.«arxiv-2112.15486».IsPerSampleLipschitz`,
  `Papers.«arxiv-2112.15486».IsPerSampleNonnegBounded`: client-level and per-sample regularity,
  variance,
  heterogeneity, and boundedness predicates.
* `Papers.«arxiv-2112.15486».SampleSpace`, `Papers.«arxiv-2112.15486».uniformSamplePMF`,
  `Papers.«arxiv-2112.15486».uniformSampleMeasure`,
  `Papers.«arxiv-2112.15486».instIsProbabilityMeasureUniformSampleMeasure`,
  `Papers.«arxiv-2112.15486».integral_uniformSampleMeasure`,
  `Papers.«arxiv-2112.15486».sampleToSeq`,
  `Papers.«arxiv-2112.15486».dfedAvgMOutput`: finite product sample space, uniform probability
  measure,
  finite-sum expectation formulas, conditional single-coordinate expectation, and
  collision-avoidance probabilities.

## Source correspondence

From `main.tex` (`arXiv:2112.15486v1`):

* Section 1 (`\eqref{eq:FL:Opt}`, lines 68–75): `Papers.«arxiv-2112.15486».localEmpObj`,
  `Papers.«arxiv-2112.15486».globalObj`, `Papers.«arxiv-2112.15486».globalGrad`.
* Section 2 (`\eqref{eq:DFedAvgM-local-update}`, lines 228–240):
  `Papers.«arxiv-2112.15486».dfedAvgMLocalStep`, `Papers.«arxiv-2112.15486».dfedAvgMLocalIter`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocal`, `Papers.«arxiv-2112.15486».dfedAvgMRoundInit`,
  `Papers.«arxiv-2112.15486».dfedAvgMClientState`.
* Section 2 (Assumptions `\ref{assumption:Lsmooth}`–`\ref{assumption:bdd-grad}`, lines 244–256):
  `Papers.«arxiv-2112.15486».IsClientSmooth`, `Papers.«arxiv-2112.15486».HasBoundedLocalGradVar`,
  `Papers.«arxiv-2112.15486».HasBoundedGlobalGradVar`,
  `Papers.«arxiv-2112.15486».HasBoundedLocalGradNorm`.
* Section 2.1 & Appendix A (lines 263, 738–836, 956–976):
  `Papers.«arxiv-2112.15486».meanClientState`,
  `Papers.«arxiv-2112.15486».frobeniusNormSq`, `Papers.«arxiv-2112.15486».frobeniusNorm`,
  `Papers.«arxiv-2112.15486».meanClientState_comm_step`,
  `Papers.«arxiv-2112.15486».frobeniusNorm_rightMulMat_le_of_eigenvalues_le`,
  `Papers.«arxiv-2112.15486».momentumWeight`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocalIter_succ_sub`,
  `Papers.«arxiv-2112.15486».dfedAvgMLocalIter_sub_init`,
  `Papers.«arxiv-2112.15486».IsPerSampleSmooth`,
  `Papers.«arxiv-2112.15486».IsPerSampleLipschitz`,
  `Papers.«arxiv-2112.15486».IsPerSampleNonnegBounded`,
  `Papers.«arxiv-2112.15486».SampleSpace`, `Papers.«arxiv-2112.15486».uniformSampleMeasure`,
  `Papers.«arxiv-2112.15486».integral_uniformSampleMeasure`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2112_15486

/-! ### 1. Global and Local Objectives and Smoothness -/

section Objectives

private lemma norm_inv_card_smul_sum_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ} (hB : 0 ≤ B)
    (v : ι → E) (hv : ∀ i : ι, ‖v i‖ ≤ B) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, v i‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hv i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)) * B := by simp [mul_assoc]
    _ ≤ 1 * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
        · simp [hcard]
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne')]
    _ = B := one_mul B

section LocalObjectives

variable {E Ξ : Type*} {n : ℕ}

/-- Local empirical objective `(n : ℝ)⁻¹ * ∑ l : Fin n, loss w (Di l)` on a dataset `Di`. -/
def localEmpObj (loss : E → Ξ → ℝ) (Di : Fin n → Ξ) (w : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ l : Fin n, loss w (Di l)

/-- Definitional equality for `localEmpObj`. -/
theorem localEmpObj_def (loss : E → Ξ → ℝ) (Di : Fin n → Ξ) :
    localEmpObj loss Di = fun w ↦ (n : ℝ)⁻¹ * ∑ l : Fin n, loss w (Di l) := rfl

/-- Evaluation of `localEmpObj` at `w`. -/
@[simp, grind =]
theorem localEmpObj_apply (loss : E → Ξ → ℝ) (Di : Fin n → Ξ) (w : E) :
    localEmpObj loss Di w = (n : ℝ)⁻¹ * ∑ l : Fin n, loss w (Di l) := rfl

/-- Local empirical gradient `(n : ℝ)⁻¹ • ∑ l : Fin n, gradSample w (Di l)` on a dataset `Di`. -/
def localEmpGrad [AddCommMonoid E] [Module ℝ E]
    (gradSample : E → Ξ → E) (Di : Fin n → Ξ) (w : E) : E :=
  (n : ℝ)⁻¹ • ∑ l : Fin n, gradSample w (Di l)

/-- Definitional equality for `localEmpGrad`. -/
theorem localEmpGrad_def [AddCommMonoid E] [Module ℝ E]
    (gradSample : E → Ξ → E) (Di : Fin n → Ξ) :
    localEmpGrad gradSample Di = fun w ↦ (n : ℝ)⁻¹ • ∑ l : Fin n, gradSample w (Di l) := rfl

/-- Evaluation of `localEmpGrad` at `w`. -/
@[simp, grind =]
theorem localEmpGrad_apply [AddCommMonoid E] [Module ℝ E]
    (gradSample : E → Ξ → E) (Di : Fin n → Ξ) (w : E) :
    localEmpGrad gradSample Di w = (n : ℝ)⁻¹ • ∑ l : Fin n, gradSample w (Di l) := rfl

/-- Linearity of Fréchet differentiation for `localEmpObj`. -/
theorem hasFDerivAt_localEmpObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E} {Di : Fin n → Ξ} {w : E}
    (hloss : ∀ l : Fin n,
      HasFDerivAt (fun x ↦ loss x (Di l)) (innerSL ℝ (gradSample w (Di l))) w) :
    HasFDerivAt (localEmpObj loss Di) (innerSL ℝ (localEmpGrad gradSample Di w)) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ l : Fin n, loss x (Di l))
      (∑ l : Fin n, innerSL ℝ (gradSample w (Di l))) w :=
    HasFDerivAt.fun_sum fun l _ ↦ hloss l
  have hsmul : HasFDerivAt (localEmpObj loss Di)
      ((n : ℝ)⁻¹ • ∑ l : Fin n, innerSL ℝ (gradSample w (Di l))) w :=
    hsum.const_mul (n : ℝ)⁻¹
  have hlin : (n : ℝ)⁻¹ • ∑ l : Fin n, innerSL ℝ (gradSample w (Di l)) =
      innerSL ℝ (localEmpGrad gradSample Di w) := by
    rw [localEmpGrad_apply, map_smul, map_sum]
  rwa [← hlin]

/-- `L`-smoothness of `localEmpObj` inherited from per-sample `L`-smoothness on `Di`. -/
theorem hasLipschitzGrad_localEmpObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E} {Di : Fin n → Ξ}
    (hL : 0 ≤ L)
    (hloss : ∀ l : Fin n,
      TauCeti.HasLipschitzGrad L (fun x ↦ loss x (Di l)) (fun x ↦ gradSample x (Di l))) :
    TauCeti.HasLipschitzGrad L (localEmpObj loss Di) (localEmpGrad gradSample Di) := by
  refine ⟨hL, fun w ↦ hasFDerivAt_localEmpObj fun l ↦ (hloss l).hasFDerivAt w, fun x y ↦ ?_⟩
  rw [localEmpGrad_apply, localEmpGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  simpa only [Fintype.card_fin] using
    norm_inv_card_smul_sum_le (mul_nonneg hL (norm_nonneg _))
      (fun l : Fin n ↦ gradSample x (Di l) - gradSample y (Di l))
      (fun l ↦ (hloss l).lipschitz x y)

end LocalObjectives

section GlobalObjectives

variable {V E : Type*} [Fintype V]

/-- Global federated objective `(Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i w` over clients `V`. -/
def globalObj (f : V → E → ℝ) (w : E) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i w

/-- Definitional equality for `globalObj`. -/
theorem globalObj_def (f : V → E → ℝ) :
    globalObj f = fun w ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i w := rfl

/-- Evaluation of `globalObj` at `w`. -/
@[simp, grind =]
theorem globalObj_apply (f : V → E → ℝ) (w : E) :
    globalObj f w = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i w := rfl

/-- Global federated gradient `(Fintype.card V : ℝ)⁻¹ • ∑ i : V, gradF i w` over clients `V`. -/
def globalGrad [AddCommMonoid E] [Module ℝ E] (gradF : V → E → E) (w : E) : E :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, gradF i w

/-- Definitional equality for `globalGrad`. -/
theorem globalGrad_def [AddCommMonoid E] [Module ℝ E] (gradF : V → E → E) :
    globalGrad gradF = fun w ↦ (Fintype.card V : ℝ)⁻¹ • ∑ i : V, gradF i w := rfl

/-- Evaluation of `globalGrad` at `w`. -/
@[simp, grind =]
theorem globalGrad_apply [AddCommMonoid E] [Module ℝ E] (gradF : V → E → E) (w : E) :
    globalGrad gradF w = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, gradF i w := rfl

/-- Linearity of Fréchet differentiation for `globalObj`. -/
theorem hasFDerivAt_globalObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : V → E → ℝ} {gradF : V → E → E} {w : E}
    (hf : ∀ i : V, HasFDerivAt (f i) (innerSL ℝ (gradF i w)) w) :
    HasFDerivAt (globalObj f) (innerSL ℝ (globalGrad gradF w)) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i : V, f i x)
      (∑ i : V, innerSL ℝ (gradF i w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ hf i
  have hsmul : HasFDerivAt (globalObj f)
      ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, innerSL ℝ (gradF i w)) w :=
    hsum.const_mul (Fintype.card V : ℝ)⁻¹
  have hlin : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, innerSL ℝ (gradF i w) =
      innerSL ℝ (globalGrad gradF w) := by
    rw [globalGrad_apply, map_smul, map_sum]
  rwa [← hlin]

/-- `L`-smoothness of `globalObj` from client-wise `TauCeti.HasLipschitzGrad` (`0 ≤ L`). -/
theorem hasLipschitzGrad_globalObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : V → E → ℝ} {gradF : V → E → E}
    (hL : 0 ≤ L) (hf : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) := by
  refine ⟨hL, fun w ↦ hasFDerivAt_globalObj fun i ↦ (hf i).hasFDerivAt w, fun x y ↦ ?_⟩
  rw [globalGrad_apply, globalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_inv_card_smul_sum_le (mul_nonneg hL (norm_nonneg _))
    (fun i : V ↦ gradF i x - gradF i y) (fun i ↦ (hf i).lipschitz x y)

/-- `L`-smoothness of `globalObj` on a nonempty finite client set `V`. -/
theorem hasLipschitzGrad_globalObj_of_nonempty [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : V → E → ℝ} {gradF : V → E → E}
    (hf : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) :=
  hasLipschitzGrad_globalObj (hf (Classical.arbitrary V)).nonneg hf

end GlobalObjectives

end Objectives

/-! ### 2. DFedAvgM Local Updates, Momentum Unrolling, and Multi-Round Dynamics -/

section MomentumWeights

/-- Exact cumulative momentum weight `∑ m ∈ Finset.range (K - s), β ^ m` at local step `s`. -/
def momentumWeight (K : ℕ) (β : ℝ) (s : ℕ) : ℝ := ∑ m ∈ Finset.range (K - s), β ^ m

/-- Definitional equality for `momentumWeight`. -/
theorem momentumWeight_def (K : ℕ) (β : ℝ) (s : ℕ) :
    momentumWeight K β s = ∑ m ∈ Finset.range (K - s), β ^ m := rfl

/-- Evaluation of `momentumWeight` at `K`, `β`, `s`. -/
@[simp, grind =]
theorem momentumWeight_apply (K : ℕ) (β : ℝ) (s : ℕ) :
    momentumWeight K β s = ∑ m ∈ Finset.range (K - s), β ^ m := rfl

/-- Closed-form geometric-series formula `(1 - β ^ (K - s)) / (1 - β)` when `β ≠ 1`. -/
theorem momentumWeight_eq_div {β : ℝ} (hβ : β ≠ 1) (K s : ℕ) :
    momentumWeight K β s = (1 - β ^ (K - s)) / (1 - β) := by
  rw [momentumWeight_apply, geom_sum_eq hβ, ← neg_div_neg_eq]; ring_nf

/-- Nonnegativity of `momentumWeight` for `0 ≤ β`. -/
theorem momentumWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (K s : ℕ) : 0 ≤ momentumWeight K β s :=
  Finset.sum_nonneg fun m _ ↦ pow_nonneg hβ m

/-- Uniform upper bound `(1 - β)⁻¹` on `momentumWeight` for `0 ≤ β < 1`. -/
theorem momentumWeight_le_inv_one_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (K s : ℕ) :
    momentumWeight K β s ≤ (1 - β)⁻¹ := by
  rw [momentumWeight_eq_div hβ₁.ne, div_eq_mul_inv]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hβ₀ (K - s)))
      (inv_nonneg.mpr (sub_nonneg.mpr hβ₁.le))

/-- Linear-in-horizon upper bound `K - s` on `momentumWeight` for `0 ≤ β ≤ 1` and `s ≤ K`. -/
theorem momentumWeight_le_sub {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {K s : ℕ} (hs : s ≤ K) :
    momentumWeight K β s ≤ (K - s : ℝ) := by
  calc momentumWeight K β s
      ≤ ∑ _m ∈ Finset.range (K - s), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ pow_le_one₀ hβ₀ hβ₁
    _ = ((K - s : ℕ) : ℝ) := by simp
    _ = (K : ℝ) - (s : ℝ) := Nat.cast_sub hs

/-- Evaluation of `momentumWeight` at `β = 0` for `s < K`. -/
theorem momentumWeight_zero_beta_of_lt {K s : ℕ} (hs : s < K) : momentumWeight K 0 s = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hs).ne'
  rw [momentumWeight_apply, hd, Finset.sum_range_succ']; simp

private lemma momentumWeight_succ_self (K : ℕ) (β : ℝ) : momentumWeight (K + 1) β K = 1 := by
  simp [momentumWeight_apply]

end MomentumWeights

section LocalUpdates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single local heavy-ball SGD step `wCurr - η • g + β • (wCurr - wPrev)`. -/
def dfedAvgMLocalStep (η β : ℝ) (wPrev wCurr g : E) : E :=
  wCurr - η • g + β • (wCurr - wPrev)

/-- Definitional equality for `dfedAvgMLocalStep`. -/
theorem dfedAvgMLocalStep_def (η β : ℝ) (wPrev wCurr g : E) :
    dfedAvgMLocalStep η β wPrev wCurr g = wCurr - η • g + β • (wCurr - wPrev) := rfl

/-- Evaluation of `dfedAvgMLocalStep`. -/
@[simp, grind =]
theorem dfedAvgMLocalStep_apply (η β : ℝ) (wPrev wCurr g : E) :
    dfedAvgMLocalStep η β wPrev wCurr g = wCurr - η • g + β • (wCurr - wPrev) := rfl

/-- Specialization of `dfedAvgMLocalStep` to zero momentum `β = 0`. -/
theorem dfedAvgMLocalStep_zero_beta (η : ℝ) (wPrev wCurr g : E) :
    dfedAvgMLocalStep η 0 wPrev wCurr g = wCurr - η • g := by
  simp [dfedAvgMLocalStep_apply]

/-- Sequence of local DFedAvgM iterates driven by `g : ℕ → E` with initialization `w_{-1} = w₀`. -/
def dfedAvgMLocalIter (η β : ℝ) (w₀ : E) (g : ℕ → E) : ℕ → E
  | 0 => w₀
  | 1 => dfedAvgMLocalStep η β w₀ w₀ (g 0)
  | k + 2 =>
    dfedAvgMLocalStep η β
      (dfedAvgMLocalIter η β w₀ g k) (dfedAvgMLocalIter η β w₀ g (k + 1)) (g (k + 1))

/-- Zeroth iterate of `dfedAvgMLocalIter`. -/
@[simp]
theorem dfedAvgMLocalIter_zero (η β : ℝ) (w₀ : E) (g : ℕ → E) :
    dfedAvgMLocalIter η β w₀ g 0 = w₀ := rfl

/-- First iterate of `dfedAvgMLocalIter` (using `w_{-1} = w₀`). -/
@[simp]
theorem dfedAvgMLocalIter_one (η β : ℝ) (w₀ : E) (g : ℕ → E) :
    dfedAvgMLocalIter η β w₀ g 1 = dfedAvgMLocalStep η β w₀ w₀ (g 0) := rfl

/-- Recursive step of `dfedAvgMLocalIter` at `k + 2`. -/
@[simp]
theorem dfedAvgMLocalIter_succ_succ (η β : ℝ) (w₀ : E) (g : ℕ → E) (k : ℕ) :
    dfedAvgMLocalIter η β w₀ g (k + 2) =
      dfedAvgMLocalStep η β
        (dfedAvgMLocalIter η β w₀ g k) (dfedAvgMLocalIter η β w₀ g (k + 1)) (g (k + 1)) := rfl

/-- One-step recurrence of `dfedAvgMLocalIter` when `β = 0`. -/
theorem dfedAvgMLocalIter_zero_beta_succ (η : ℝ) (w₀ : E) (g : ℕ → E) (k : ℕ) :
    dfedAvgMLocalIter η 0 w₀ g (k + 1) = dfedAvgMLocalIter η 0 w₀ g k - η • g k := by
  cases k <;> simp

/-- Exact cumulative sum formula for `dfedAvgMLocalIter` when `β = 0`. -/
theorem dfedAvgMLocalIter_zero_beta (η : ℝ) (w₀ : E) (g : ℕ → E) (K : ℕ) :
    dfedAvgMLocalIter η 0 w₀ g K = w₀ - η • ∑ s ∈ Finset.range K, g s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [dfedAvgMLocalIter_zero_beta_succ, ih, Finset.sum_range_succ, smul_add, sub_sub]

/-- Exact one-step momentum unrolling for `dfedAvgMLocalIter`. -/
theorem dfedAvgMLocalIter_succ_sub (η β : ℝ) (w₀ : E) (g : ℕ → E) (k : ℕ) :
    dfedAvgMLocalIter η β w₀ g (k + 1) - dfedAvgMLocalIter η β w₀ g k =
      -η • ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • g s := by
  induction k with
  | zero => simp [dfedAvgMLocalStep_apply, neg_smul]
  | succ k ih =>
    have hstep :
        dfedAvgMLocalIter η β w₀ g (k + 2) - dfedAvgMLocalIter η β w₀ g (k + 1) =
          -η • g (k + 1) +
            β • (dfedAvgMLocalIter η β w₀ g (k + 1) - dfedAvgMLocalIter η β w₀ g k) := by
      rw [dfedAvgMLocalIter_succ_succ, dfedAvgMLocalStep_apply]
      simp only [neg_smul, sub_eq_add_neg]; abel
    rw [hstep, ih, Finset.sum_range_succ (fun s ↦ β ^ (k + 1 - s) • g s), smul_add,
      smul_comm β (-η), Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s hs ↦ ?_) ?_
    · have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : k + 1 - s = (k - s) + 1 := by omega
      rw [hsub, pow_succ', smul_smul, smul_smul, mul_assoc, ← smul_smul]
    · rw [Nat.sub_self, pow_zero, one_smul]

/-- Exact `K`-step cumulative momentum unrolling for `dfedAvgMLocalIter`. -/
theorem dfedAvgMLocalIter_sub_init (η β : ℝ) (w₀ : E) (g : ℕ → E) (K : ℕ) :
    dfedAvgMLocalIter η β w₀ g K - w₀ =
      -η • ∑ s ∈ Finset.range K, momentumWeight K β s • g s := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hdecomp :
        dfedAvgMLocalIter η β w₀ g (K + 1) - w₀ =
          (dfedAvgMLocalIter η β w₀ g (K + 1) - dfedAvgMLocalIter η β w₀ g K) +
            (dfedAvgMLocalIter η β w₀ g K - w₀) := by abel
    rw [hdecomp, dfedAvgMLocalIter_succ_sub, ih, ← smul_add]
    congr 1
    rw [Finset.sum_range_succ (fun s ↦ β ^ (K - s) • g s),
      Finset.sum_range_succ (fun s ↦ momentumWeight (K + 1) β s • g s),
      Nat.sub_self, pow_zero, one_smul, momentumWeight_succ_self K β,
      one_smul, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < K := Finset.mem_range.mp hs
    have hsub : K + 1 - s = (K - s) + 1 := by omega
    rw [momentumWeight_apply (K + 1), hsub, Finset.sum_range_succ, ← momentumWeight_apply K,
      add_smul, add_comm]

/-- Pair state `(w_{k-1}, w_k)` generated by local DFedAvgM updates with state-dependent gradient
oracle `grad : ℕ → E → E` and initialization `w_{-1} = w₀`. -/
def dfedAvgMLocalRun (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) : ℕ → E × E
  | 0 => (w₀, w₀)
  | k + 1 =>
    let prev := dfedAvgMLocalRun η β grad w₀ k
    (prev.2, dfedAvgMLocalStep η β prev.1 prev.2 (grad k prev.2))

/-- Local DFedAvgM iterate `w_k` after `k` steps with state-dependent gradient oracle `grad`. -/
def dfedAvgMLocal (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) : E :=
  (dfedAvgMLocalRun η β grad w₀ k).2

/-- Definitional equality for `dfedAvgMLocal`. -/
theorem dfedAvgMLocal_def (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) :
    dfedAvgMLocal η β grad w₀ k = (dfedAvgMLocalRun η β grad w₀ k).2 := rfl

/-- Zeroth iterate of `dfedAvgMLocal`. -/
@[simp]
theorem dfedAvgMLocal_zero (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) :
    dfedAvgMLocal η β grad w₀ 0 = w₀ := rfl

/-- First iterate of `dfedAvgMLocal` (using `w_{-1} = w₀`). -/
@[simp]
theorem dfedAvgMLocal_one (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) :
    dfedAvgMLocal η β grad w₀ 1 = dfedAvgMLocalStep η β w₀ w₀ (grad 0 w₀) := rfl

/-- Recursive step of `dfedAvgMLocal` at `k + 2`. -/
@[simp]
theorem dfedAvgMLocal_succ_succ (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) :
    dfedAvgMLocal η β grad w₀ (k + 2) =
      dfedAvgMLocalStep η β
        (dfedAvgMLocal η β grad w₀ k) (dfedAvgMLocal η β grad w₀ (k + 1))
        (grad (k + 1) (dfedAvgMLocal η β grad w₀ (k + 1))) := rfl

/-- Identification of `dfedAvgMLocal` with `dfedAvgMLocalIter` along realized gradients. -/
theorem dfedAvgMLocal_eq_dfedAvgMLocalIter (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) :
    dfedAvgMLocal η β grad w₀ k =
      dfedAvgMLocalIter η β w₀ (fun s ↦ grad s (dfedAvgMLocal η β grad w₀ s)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      rw [dfedAvgMLocal_succ_succ, dfedAvgMLocalIter_succ_succ,
        ih m (by omega), ih (m + 1) (by omega)]

/-- Exact one-step momentum unrolling for `dfedAvgMLocal`. -/
theorem dfedAvgMLocal_succ_sub (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) :
    dfedAvgMLocal η β grad w₀ (k + 1) - dfedAvgMLocal η β grad w₀ k =
      -η • ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • grad s (dfedAvgMLocal η β grad w₀ s) := by
  rw [dfedAvgMLocal_eq_dfedAvgMLocalIter η β grad w₀ (k + 1),
    dfedAvgMLocal_eq_dfedAvgMLocalIter η β grad w₀ k, dfedAvgMLocalIter_succ_sub]

/-- Exact `K`-step cumulative momentum unrolling for `dfedAvgMLocal`. -/
theorem dfedAvgMLocal_sub_init (η β : ℝ) (grad : ℕ → E → E) (w₀ : E) (K : ℕ) :
    dfedAvgMLocal η β grad w₀ K - w₀ =
      -η • ∑ s ∈ Finset.range K,
        momentumWeight K β s • grad s (dfedAvgMLocal η β grad w₀ s) := by
  rw [dfedAvgMLocal_eq_dfedAvgMLocalIter η β grad w₀ K, dfedAvgMLocalIter_sub_init]

/-- One-step recurrence of `dfedAvgMLocal` when `β = 0`. -/
theorem dfedAvgMLocal_zero_beta_succ (η : ℝ) (grad : ℕ → E → E) (w₀ : E) (k : ℕ) :
    dfedAvgMLocal η 0 grad w₀ (k + 1) =
      dfedAvgMLocal η 0 grad w₀ k - η • grad k (dfedAvgMLocal η 0 grad w₀ k) := by
  cases k <;> simp

/-- Exact cumulative sum formula for `dfedAvgMLocal` when `β = 0`. -/
theorem dfedAvgMLocal_zero_beta (η : ℝ) (grad : ℕ → E → E) (w₀ : E) (K : ℕ) :
    dfedAvgMLocal η 0 grad w₀ K =
      w₀ - η • ∑ s ∈ Finset.range K, grad s (dfedAvgMLocal η 0 grad w₀ s) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [dfedAvgMLocal_zero_beta_succ, Finset.sum_range_succ, smul_add, ← sub_sub, ← ih]

/-- Congruence of `dfedAvgMLocal`: step `k` depends only on `w₀` and `grad s` for `s < k`. -/
theorem dfedAvgMLocal_congr {η β : ℝ} {grad grad' : ℕ → E → E} {w₀ w₀' : E} {k : ℕ}
    (hw : w₀ = w₀') (hgrad : ∀ s < k, ∀ w, grad s w = grad' s w) :
    dfedAvgMLocal η β grad w₀ k = dfedAvgMLocal η β grad' w₀' k := by
  subst hw
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [hgrad 0 Nat.zero_lt_one]
    | m + 2 =>
      rw [dfedAvgMLocal_succ_succ, dfedAvgMLocal_succ_succ,
        ih m (by omega) (fun s hs w ↦ hgrad s (by omega) w),
        ih (m + 1) (by omega) (fun s hs w ↦ hgrad s (by omega) w),
        hgrad (m + 1) (by omega)]

end LocalUpdates

section RoundDynamics

variable {V E Ξ : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Round-start client states `w^{t, 0}` across communication rounds `t : ℕ` for DFedAvgM. -/
def dfedAvgMRoundInit (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) : ℕ → V → E
  | 0 => wInit
  | t + 1 => fun i ↦
    ∑ l : V, M i l •
      dfedAvgMLocal (η t) β
        (fun k w ↦ gradSample w (D l (ω t l k)))
        (dfedAvgMRoundInit K M η β gradSample D wInit ω t l) K

/-- Client state `w^{t, k}` at communication round `t` and local iteration `k` in DFedAvgM. -/
def dfedAvgMClientState (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t k : ℕ) (i : V) : E :=
  dfedAvgMLocal (η t) β
    (fun s w ↦ gradSample w (D i (ω t i s)))
    (dfedAvgMRoundInit K M η β gradSample D wInit ω t i) k

/-- Initial round state `t = 0` of `dfedAvgMRoundInit`. -/
@[simp]
theorem dfedAvgMRoundInit_zero (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) :
    dfedAvgMRoundInit K M η β gradSample D wInit ω 0 = wInit := rfl

/-- Gossip communication step `w^{t+1, 0}_i = ∑ l, M i l • w^{t, K}_l` of `dfedAvgMRoundInit`. -/
@[simp]
theorem dfedAvgMRoundInit_succ (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) (i : V) :
    dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1) i =
      ∑ l : V, M i l • dfedAvgMClientState K M η β gradSample D wInit ω t K l := rfl

/-- Definitional equality for `dfedAvgMClientState`. -/
theorem dfedAvgMClientState_def (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t k : ℕ) (i : V) :
    dfedAvgMClientState K M η β gradSample D wInit ω t k i =
      dfedAvgMLocal (η t) β
        (fun s w ↦ gradSample w (D i (ω t i s)))
        (dfedAvgMRoundInit K M η β gradSample D wInit ω t i) k := rfl

/-- Evaluation of `dfedAvgMClientState` at round `t`, local step `k`, and client `i`. -/
@[simp, grind =]
theorem dfedAvgMClientState_apply (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t k : ℕ) (i : V) :
    dfedAvgMClientState K M η β gradSample D wInit ω t k i =
      dfedAvgMLocal (η t) β
        (fun s w ↦ gradSample w (D i (ω t i s)))
        (dfedAvgMRoundInit K M η β gradSample D wInit ω t i) k := rfl

/-- Local step `k = 0` of `dfedAvgMClientState` coincides with `dfedAvgMRoundInit`. -/
@[simp]
theorem dfedAvgMClientState_zero (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) :
    dfedAvgMClientState K M η β gradSample D wInit ω t 0 =
      dfedAvgMRoundInit K M η β gradSample D wInit ω t := rfl

/-- Exact one-step momentum unrolling for `dfedAvgMClientState`. -/
theorem dfedAvgMClientState_succ_sub (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t k : ℕ) (i : V) :
    dfedAvgMClientState K M η β gradSample D wInit ω t (k + 1) i -
        dfedAvgMClientState K M η β gradSample D wInit ω t k i =
      -(η t) • ∑ s ∈ Finset.range (k + 1),
        β ^ (k - s) •
          gradSample (dfedAvgMClientState K M η β gradSample D wInit ω t s i) (D i (ω t i s)) :=
  dfedAvgMLocal_succ_sub _ _ _ _ _

/-- Exact `K`-step cumulative momentum unrolling for `dfedAvgMClientState`. -/
theorem dfedAvgMClientState_sub_roundInit (K : ℕ) (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) (i : V) :
    dfedAvgMClientState K M η β gradSample D wInit ω t K i -
        dfedAvgMRoundInit K M η β gradSample D wInit ω t i =
      -(η t) • ∑ s ∈ Finset.range K,
        momentumWeight K β s •
          gradSample (dfedAvgMClientState K M η β gradSample D wInit ω t s i) (D i (ω t i s)) :=
  dfedAvgMLocal_sub_init _ _ _ _ _

/-- Congruence of `dfedAvgMRoundInit` up to round `t` and local horizon `K`. -/
theorem dfedAvgMRoundInit_congr {K : ℕ} {M : Matrix V V ℝ} {η : ℕ → ℝ} {β : ℝ}
    {gradSample : E → Ξ → E} {D D' : V → Fin n → Ξ} {wInit : V → E}
    {ω ω' : ℕ → V → ℕ → Fin n} {t : ℕ}
    (h : ∀ t' < t, ∀ i : V, ∀ s < K, D i (ω t' i s) = D' i (ω' t' i s)) :
    dfedAvgMRoundInit K M η β gradSample D wInit ω t =
      dfedAvgMRoundInit K M η β gradSample D' wInit ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have iht := ih fun t' ht' i s hs ↦ h t' (Nat.lt_succ_of_lt ht') i s hs
    ext i
    simp only [dfedAvgMRoundInit_succ, dfedAvgMClientState_apply]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (M i l • ·) ?_
    refine dfedAvgMLocal_congr (congrFun iht l) fun s hs w ↦ ?_
    rw [h t (Nat.lt_succ_self t) l s hs]

/-- Congruence of `dfedAvgMClientState` at round `t` and local step `k` (`k ≤ K`). -/
theorem dfedAvgMClientState_congr {K : ℕ} {M : Matrix V V ℝ} {η : ℕ → ℝ} {β : ℝ}
    {gradSample : E → Ξ → E} {D D' : V → Fin n → Ξ} {wInit : V → E}
    {ω ω' : ℕ → V → ℕ → Fin n} {t k : ℕ}
    (hprev : ∀ t' < t, ∀ i : V, ∀ s < K, D i (ω t' i s) = D' i (ω' t' i s))
    (hcurr : ∀ i : V, ∀ s < k, D i (ω t i s) = D' i (ω' t i s)) :
    dfedAvgMClientState K M η β gradSample D wInit ω t k =
      dfedAvgMClientState K M η β gradSample D' wInit ω' t k := by
  ext i
  rw [dfedAvgMClientState_apply, dfedAvgMClientState_apply]
  refine dfedAvgMLocal_congr (congrFun (dfedAvgMRoundInit_congr hprev) i) fun s hs w ↦ ?_
  rw [hcurr i s hs]

end RoundDynamics

/-! ### 3. Mean Client State, Frobenius Norm, and Spectral Contraction -/

section MeanClient

variable {V E : Type*} [Fintype V]

/-- Client-averaged parameter vector `(Fintype.card V : ℝ)⁻¹ • ∑ i : V, X i`. -/
def meanClientState [AddCommMonoid E] [Module ℝ E] (X : V → E) : E :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, X i

/-- Definitional equality for `meanClientState`. -/
theorem meanClientState_def [AddCommMonoid E] [Module ℝ E] :
    (meanClientState : (V → E) → E) = fun X ↦ (Fintype.card V : ℝ)⁻¹ • ∑ i : V, X i := rfl

/-- Evaluation of `meanClientState`. -/
@[simp, grind =]
theorem meanClientState_apply [AddCommMonoid E] [Module ℝ E] (X : V → E) :
    meanClientState X = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, X i := rfl

/-- Linearity of `meanClientState` under addition. -/
theorem meanClientState_add [AddCommMonoid E] [Module ℝ E] (X Y : V → E) :
    meanClientState (X + Y) = meanClientState X + meanClientState Y := by
  simp only [meanClientState_apply, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- Linearity of `meanClientState` under subtraction. -/
theorem meanClientState_sub [AddCommGroup E] [Module ℝ E] (X Y : V → E) :
    meanClientState (X - Y) = meanClientState X - meanClientState Y := by
  simp only [meanClientState_apply, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Linearity of `meanClientState` under scalar multiplication. -/
theorem meanClientState_smul [AddCommMonoid E] [Module ℝ E] (c : ℝ) (X : V → E) :
    meanClientState (c • X) = c • meanClientState X := by
  simp only [meanClientState_apply, Pi.smul_apply, ← Finset.smul_sum]
  exact smul_comm (Fintype.card V : ℝ)⁻¹ c _

/-- Conservation of the client average under a symmetric matrix `M` satisfying `M *ᵥ 1 = 1`. -/
theorem meanClientState_comm_step [AddCommMonoid E] [Module ℝ E]
    {M : Matrix V V ℝ} (hM_symm : M.IsSymm) (hM_one : M *ᵥ 1 = 1) (X : V → E) :
    meanClientState (fun i ↦ ∑ l : V, M i l • X l) = meanClientState X := by
  simp only [meanClientState_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcol : ∑ i : V, M i l = 1 := by
    have hrow : (M *ᵥ 1) l = 1 := congrFun hM_one l
    simpa [Matrix.mulVec, dotProduct, hM_symm.apply] using hrow
  rw [← Finset.sum_smul, hcol, one_smul]

/-- Conservation of the client average across a DFedAvgM communication step. -/
theorem meanClientState_dfedAvgMRoundInit_succ {Ξ : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {M : Matrix V V ℝ} (hM_symm : M.IsSymm) (hM_one : M *ᵥ 1 = 1)
    (K : ℕ) (η : ℕ → ℝ) (β : ℝ) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) :
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1)) =
      meanClientState (dfedAvgMClientState K M η β gradSample D wInit ω t K) := by
  have heq :
      dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1) =
        fun i ↦ ∑ l : V, M i l • dfedAvgMClientState K M η β gradSample D wInit ω t K l := by
    ext i; exact dfedAvgMRoundInit_succ K M η β gradSample D wInit ω t i
  rw [heq]
  exact meanClientState_comm_step hM_symm hM_one
    (dfedAvgMClientState K M η β gradSample D wInit ω t K)

/-- Exact round-to-round increment of the client-averaged iterate in DFedAvgM. -/
theorem meanClientState_dfedAvgMRoundInit_succ_sub {Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {M : Matrix V V ℝ} (hM_symm : M.IsSymm) (hM_one : M *ᵥ 1 = 1)
    (K : ℕ) (η : ℕ → ℝ) (β : ℝ) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ω : ℕ → V → ℕ → Fin n) (t : ℕ) :
    meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω (t + 1)) -
        meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit ω t) =
      -(η t * (Fintype.card V : ℝ)⁻¹) •
        ∑ i : V, ∑ s ∈ Finset.range K,
          momentumWeight K β s •
            gradSample
              (dfedAvgMClientState K M η β gradSample D wInit ω t s i) (D i (ω t i s)) := by
  rw [meanClientState_dfedAvgMRoundInit_succ hM_symm hM_one, ← meanClientState_sub,
    meanClientState_apply]
  have hsum :
      ∑ i : V,
        (dfedAvgMClientState K M η β gradSample D wInit ω t K -
          dfedAvgMRoundInit K M η β gradSample D wInit ω t) i =
      -(η t) • ∑ i : V, ∑ s ∈ Finset.range K,
        momentumWeight K β s •
          gradSample (dfedAvgMClientState K M η β gradSample D wInit ω t s i) (D i (ω t i s)) := by
    simp only [Pi.sub_apply, dfedAvgMClientState_sub_roundInit, Finset.smul_sum]
  rw [hsum, smul_smul]; congr 1; ring

end MeanClient

section Frobenius

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E]

/-- Squared Frobenius norm `∑ i : V, ‖X i‖ ^ 2` of a client-indexed family `X : V → E`. -/
def frobeniusNormSq (X : V → E) : ℝ := ∑ i : V, ‖X i‖ ^ 2

/-- Definitional equality for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def :
    (frobeniusNormSq : (V → E) → ℝ) = fun X ↦ ∑ i : V, ‖X i‖ ^ 2 := rfl

/-- Evaluation of `frobeniusNormSq`. -/
@[simp, grind =]
theorem frobeniusNormSq_apply (X : V → E) : frobeniusNormSq X = ∑ i : V, ‖X i‖ ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg (X : V → E) : 0 ≤ frobeniusNormSq X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius norm `Real.sqrt (frobeniusNormSq X)` of a client-indexed family `X : V → E`. -/
def frobeniusNorm (X : V → E) : ℝ := Real.sqrt (frobeniusNormSq X)

/-- Definitional equality for `frobeniusNorm`. -/
theorem frobeniusNorm_def :
    (frobeniusNorm : (V → E) → ℝ) = fun X ↦ Real.sqrt (frobeniusNormSq X) := rfl

/-- Evaluation of `frobeniusNorm`. -/
@[simp, grind =]
theorem frobeniusNorm_apply (X : V → E) : frobeniusNorm X = Real.sqrt (frobeniusNormSq X) := rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg (X : V → E) : 0 ≤ frobeniusNorm X := Real.sqrt_nonneg _

/-- Square of `frobeniusNorm` equals `frobeniusNormSq`. -/
theorem frobeniusNorm_sq (X : V → E) : frobeniusNorm X ^ 2 = frobeniusNormSq X :=
  Real.sq_sqrt (frobeniusNormSq_nonneg X)

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le (X Y : V → E) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  rw [frobeniusNorm_apply]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (frobeniusNorm_nonneg X) (frobeniusNorm_nonneg Y), ?_⟩
  have hcs : ∑ i : V, ‖X i‖ * ‖Y i‖ ≤ frobeniusNorm X * frobeniusNorm Y :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖X i‖) (fun i ↦ ‖Y i‖)
  have hsq : frobeniusNormSq (X + Y) ≤
      frobeniusNormSq X + 2 * (∑ i : V, ‖X i‖ * ‖Y i‖) + frobeniusNormSq Y := by
    simp only [frobeniusNormSq_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri := norm_add_le (X i) (Y i)
    nlinarith [norm_nonneg (X i + Y i), norm_nonneg (X i), norm_nonneg (Y i)]
  have hsqX := frobeniusNorm_sq X
  have hsqY := frobeniusNorm_sq Y
  nlinarith

/-- Cauchy-Schwarz inequality bounding `∑ i : V, ‖X i‖` by `√(Fintype.card V) * frobeniusNorm X`. -/
theorem sum_norm_le_sqrt_card_mul_frobeniusNorm (X : V → E) :
    ∑ i : V, ‖X i‖ ≤ Real.sqrt (Fintype.card V) * frobeniusNorm X := by
  simpa [frobeniusNorm_apply, frobeniusNormSq_apply] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : V ↦ (1 : ℝ)) (fun i ↦ ‖X i‖)

private lemma sum_norm_sq_orthogonal_action [DecidableEq V] [InnerProductSpace ℝ E]
    {Q : Matrix V V ℝ} (hQ : ∀ i j : V, ∑ k : V, Q i k * Q j k = if i = j then 1 else 0)
    (W : V → E) :
    ∑ k : V, ‖∑ i : V, Q i k • W i‖ ^ 2 = ∑ i : V, ‖W i‖ ^ 2 := by
  have hterm : ∀ k : V,
      ‖∑ i : V, Q i k • W i‖ ^ 2 = ∑ i : V, ∑ j : V, (Q i k * Q j k) * ⟪W i, W j⟫ := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∀ j : V,
      (∑ k : V, (Q i k * Q j k) * ⟪W i, W j⟫) = (if i = j then 1 else 0) * ⟪W i, W j⟫ :=
    fun j ↦ by rw [← Finset.sum_mul, hQ i j]
  simp_rw [hrow]; simp

/-- Dimension-free spectral Frobenius contraction: if `A : Matrix V V ℝ` is Hermitian (symmetric)
and every eigenvalue `μ` of `A` satisfies `|μ| ≤ ρ` (`0 ≤ ρ`), then right-multiplying a client
vector family `X : V → E` by `A` contracts its Frobenius norm by at most `ρ` in any real inner
product space `E`. -/
theorem frobeniusNorm_rightMulMat_le_of_eigenvalues_le [DecidableEq V] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (heig : ∀ k : V, |hA.eigenvalues k| ≤ ρ) (X : V → E) :
    frobeniusNorm (fun j ↦ ∑ i : V, A i j • X i) ≤ ρ * frobeniusNorm X := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hstar_eq : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : ∀ i j : V, ∑ k : V, U i k * U j k = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrFun (congrFun hU_mul_star i) j; rw [hstar_eq] at h
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hUtUt : ∀ k m : V, ∑ i : V, Uᵀ k i * Uᵀ m i = if k = m then 1 else 0 := fun k m ↦ by
    have h := congrFun (congrFun hstar_mul_U k) m; rw [hstar_eq] at h
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hspec : ∀ i j : V, A i j = ∑ k : V, U i k * hA.eigenvalues k * U j k := fun i j ↦ by
    have hA_eq := hA.spectral_theorem
    have hconj :
        Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
        U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
      rw [Unitary.conjStarAlgAut_apply, hstar_eq]; rfl
    rw [hconj] at hA_eq
    simpa [Matrix.mul_apply, Matrix.diagonal] using congrFun (congrFun hA_eq i) j
  let Y : V → E := fun k ↦ ∑ i : V, U i k • X i
  have hZ : ∀ j : V, (∑ i : V, A i j • X i) = ∑ k : V, Uᵀ k j • (hA.eigenvalues k • Y k) := by
    intro j
    simp_rw [hspec _ j]
    have h1 : ∀ i : V, (∑ k : V, U i k * hA.eigenvalues k * U j k) • X i =
        ∑ k : V, (U i k * hA.eigenvalues k * U j k) • X i := fun _ ↦ Finset.sum_smul
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Y, Matrix.transpose_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  have hparsevalZ : frobeniusNormSq (fun j ↦ ∑ i : V, A i j • X i) =
      ∑ k : V, ‖hA.eigenvalues k • Y k‖ ^ 2 := by
    rw [frobeniusNormSq_apply]; simp_rw [hZ]
    exact sum_norm_sq_orthogonal_action hUtUt (fun k ↦ hA.eigenvalues k • Y k)
  have hsq_le : frobeniusNormSq (fun j ↦ ∑ i : V, A i j • X i) ≤ ρ ^ 2 * frobeniusNormSq X := by
    rw [hparsevalZ, frobeniusNormSq_apply, ← sum_norm_sq_orthogonal_action hUU X, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (heig k) 2) (sq_nonneg _)
  rw [frobeniusNorm_apply, frobeniusNorm_apply, ← Real.sqrt_sq hρ,
    ← Real.sqrt_mul (sq_nonneg ρ)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Symmetric-matrix corollary of `frobeniusNorm_rightMulMat_le_of_eigenvalues_le` using
eigenvector-eigenvalue bounds without requiring `[DecidableEq V]`. -/
theorem frobeniusNorm_rightMulMat_le_of_eigenvector_bound [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (heig : ∀ (u : V → ℝ) (μ : ℝ), u ≠ 0 → A *ᵥ u = μ • u → |μ| ≤ ρ) (X : V → E) :
    frobeniusNorm (fun j ↦ ∑ i : V, A i j • X i) ≤ ρ * frobeniusNorm X := by
  classical
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine frobeniusNorm_rightMulMat_le_of_eigenvalues_le hH hρ (fun k ↦ ?_) X
  have hne : (⇑(hH.eigenvectorBasis k) : V → ℝ) ≠ 0 := by
    intro hzero
    have hnorm := hH.eigenvectorBasis.orthonormal.1 k
    have hvzero : hH.eigenvectorBasis k = 0 := by ext i; exact congrFun hzero i
    rw [hvzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact heig _ _ hne (hH.mulVec_eigenvectorBasis k)

end Frobenius

/-! ### 4. Smoothness, Variance, Heterogeneity, and Boundedness Assumptions -/

section Assumptions

/-- Client-wise `L`-smoothness: every local objective `f i` has `L`-Lipschitz gradient `gradF i`. -/
def IsClientSmooth {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : V → E → ℝ) (gradF : V → E → E) : Prop :=
  ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (gradF i)

/-- Definitional equality for `IsClientSmooth`. -/
theorem isClientSmooth_def {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : V → E → ℝ) (gradF : V → E → E) :
    IsClientSmooth L f gradF = ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (gradF i) := rfl

/-- Characterization of `IsClientSmooth`. -/
@[simp, grind =]
theorem isClientSmooth_iff {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : V → E → ℝ} {gradF : V → E → E} :
    IsClientSmooth L f gradF ↔ ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (gradF i) := Iff.rfl

/-- Bounded Local Gradient Variance (BLGV): uniform sampling from each local dataset `D i` of
size `n` has stochastic gradient variance at most `σ ^ 2` (`0 ≤ σ`). -/
def HasBoundedLocalGradVar {V E Ξ : Type*} [NormedAddCommGroup E] {n : ℕ}
    (σ : ℝ) (gradF : V → E → E) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) : Prop :=
  0 ≤ σ ∧ ∀ (i : V) (w : E),
    (n : ℝ)⁻¹ * ∑ l : Fin n, ‖gradSample w (D i l) - gradF i w‖ ^ 2 ≤ σ ^ 2

/-- Definitional equality for `HasBoundedLocalGradVar`. -/
theorem hasBoundedLocalGradVar_def {V E Ξ : Type*} [NormedAddCommGroup E] {n : ℕ}
    (σ : ℝ) (gradF : V → E → E) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) :
    HasBoundedLocalGradVar σ gradF gradSample D =
      (0 ≤ σ ∧ ∀ (i : V) (w : E),
        (n : ℝ)⁻¹ * ∑ l : Fin n, ‖gradSample w (D i l) - gradF i w‖ ^ 2 ≤ σ ^ 2) := rfl

/-- Characterization of `HasBoundedLocalGradVar`. -/
@[simp, grind =]
theorem hasBoundedLocalGradVar_iff {V E Ξ : Type*} [NormedAddCommGroup E] {n : ℕ}
    {σ : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ} :
    HasBoundedLocalGradVar σ gradF gradSample D ↔
      0 ≤ σ ∧ ∀ (i : V) (w : E),
        (n : ℝ)⁻¹ * ∑ l : Fin n, ‖gradSample w (D i l) - gradF i w‖ ^ 2 ≤ σ ^ 2 := Iff.rfl

/-- Bounded Global Gradient Variance (BGGV): client gradient heterogeneity relative to
`globalGrad gradF` is bounded by `ζ ^ 2` (`0 ≤ ζ`). -/
def HasBoundedGlobalGradVar {V E : Type*} [Fintype V] [NormedAddCommGroup E] [Module ℝ E]
    (ζ : ℝ) (gradF : V → E → E) : Prop :=
  0 ≤ ζ ∧ ∀ (i : V) (w : E), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ ζ ^ 2

/-- Definitional equality for `HasBoundedGlobalGradVar`. -/
theorem hasBoundedGlobalGradVar_def {V E : Type*} [Fintype V] [NormedAddCommGroup E] [Module ℝ E]
    (ζ : ℝ) (gradF : V → E → E) :
    HasBoundedGlobalGradVar ζ gradF =
      (0 ≤ ζ ∧ ∀ (i : V) (w : E), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ ζ ^ 2) := rfl

/-- Characterization of `HasBoundedGlobalGradVar`. -/
@[simp, grind =]
theorem hasBoundedGlobalGradVar_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E] [Module ℝ E]
    {ζ : ℝ} {gradF : V → E → E} :
    HasBoundedGlobalGradVar ζ gradF ↔
      0 ≤ ζ ∧ ∀ (i : V) (w : E), ‖gradF i w - globalGrad gradF w‖ ^ 2 ≤ ζ ^ 2 := Iff.rfl

/-- Bounded Local Gradient Norm (BLGN): every local gradient has norm at most `B` (`0 ≤ B`). -/
def HasBoundedLocalGradNorm {V E : Type*} [NormedAddCommGroup E]
    (B : ℝ) (gradF : V → E → E) : Prop :=
  0 ≤ B ∧ ∀ (i : V) (w : E), ‖gradF i w‖ ≤ B

/-- Definitional equality for `HasBoundedLocalGradNorm`. -/
theorem hasBoundedLocalGradNorm_def {V E : Type*} [NormedAddCommGroup E]
    (B : ℝ) (gradF : V → E → E) :
    HasBoundedLocalGradNorm B gradF = (0 ≤ B ∧ ∀ (i : V) (w : E), ‖gradF i w‖ ≤ B) := rfl

/-- Characterization of `HasBoundedLocalGradNorm`. -/
@[simp, grind =]
theorem hasBoundedLocalGradNorm_iff {V E : Type*} [NormedAddCommGroup E]
    {B : ℝ} {gradF : V → E → E} :
    HasBoundedLocalGradNorm B gradF ↔ 0 ≤ B ∧ ∀ (i : V) (w : E), ‖gradF i w‖ ≤ B := Iff.rfl

/-- Boundedness of the global gradient norm under `HasBoundedLocalGradNorm`. -/
theorem HasBoundedLocalGradNorm.norm_globalGrad_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ} {gradF : V → E → E}
    (hB : HasBoundedLocalGradNorm B gradF) (w : E) :
    ‖globalGrad gradF w‖ ≤ B := by
  rw [globalGrad_apply]
  exact norm_inv_card_smul_sum_le hB.1 (fun i ↦ gradF i w) (fun i ↦ hB.2 i w)

/-- Per-sample `L`-smoothness: for every sample `ξ : Ξ`, `w ↦ loss w ξ` is `L`-smooth with
gradient `w ↦ gradSample w ξ`. -/
def IsPerSampleSmooth {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (loss : E → Ξ → ℝ) (gradSample : E → Ξ → E) : Prop :=
  ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun w ↦ loss w ξ) (fun w ↦ gradSample w ξ)

/-- Definitional equality for `IsPerSampleSmooth`. -/
theorem isPerSampleSmooth_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (loss : E → Ξ → ℝ) (gradSample : E → Ξ → E) :
    IsPerSampleSmooth L loss gradSample =
      ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun w ↦ loss w ξ) (fun w ↦ gradSample w ξ) := rfl

/-- Characterization of `IsPerSampleSmooth`. -/
@[simp, grind =]
theorem isPerSampleSmooth_iff {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E} :
    IsPerSampleSmooth L loss gradSample ↔
      ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun w ↦ loss w ξ) (fun w ↦ gradSample w ξ) := Iff.rfl

/-- Per-sample `L`-smoothness implies `IsClientSmooth` for all local empirical objectives
when `0 ≤ L`. -/
theorem IsPerSampleSmooth.isClientSmooth_localEmpObj {V E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L : ℝ} {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E}
    (hL : 0 ≤ L) (hsmooth : IsPerSampleSmooth L loss gradSample) (D : V → Fin n → Ξ) :
    IsClientSmooth L (fun i ↦ localEmpObj loss (D i)) (fun i ↦ localEmpGrad gradSample (D i)) :=
  fun i ↦ hasLipschitzGrad_localEmpObj hL fun l ↦ hsmooth (D i l)

/-- Per-sample `B`-Lipschitz continuity of the loss `loss (·, ξ)` (`0 ≤ B`). -/
def IsPerSampleLipschitz {E Ξ : Type*} [NormedAddCommGroup E]
    (B : ℝ) (loss : E → Ξ → ℝ) : Prop :=
  0 ≤ B ∧ ∀ (ξ : Ξ) (w v : E), |loss w ξ - loss v ξ| ≤ B * ‖w - v‖

/-- Definitional equality for `IsPerSampleLipschitz`. -/
theorem isPerSampleLipschitz_def {E Ξ : Type*} [NormedAddCommGroup E]
    (B : ℝ) (loss : E → Ξ → ℝ) :
    IsPerSampleLipschitz B loss =
      (0 ≤ B ∧ ∀ (ξ : Ξ) (w v : E), |loss w ξ - loss v ξ| ≤ B * ‖w - v‖) := rfl

/-- Characterization of `IsPerSampleLipschitz`. -/
@[simp, grind =]
theorem isPerSampleLipschitz_iff {E Ξ : Type*} [NormedAddCommGroup E]
    {B : ℝ} {loss : E → Ξ → ℝ} :
    IsPerSampleLipschitz B loss ↔
      0 ≤ B ∧ ∀ (ξ : Ξ) (w v : E), |loss w ξ - loss v ξ| ≤ B * ‖w - v‖ := Iff.rfl

/-- Differentiability and uniform gradient bound `‖gradSample w ξ‖ ≤ B` imply
`IsPerSampleLipschitz B loss`. -/
theorem isPerSampleLipschitz_of_hasFDerivAt_norm_le {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : ℝ} {loss : E → Ξ → ℝ} {gradSample : E → Ξ → E}
    (hB : 0 ≤ B)
    (hderiv : ∀ (ξ : Ξ) (w : E),
      HasFDerivAt (fun x ↦ loss x ξ) (innerSL ℝ (gradSample w ξ)) w)
    (hbound : ∀ (ξ : Ξ) (w : E), ‖gradSample w ξ‖ ≤ B) :
    IsPerSampleLipschitz B loss := by
  refine ⟨hB, fun ξ w v ↦ ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x ↦ loss x ξ) (f' := fun x ↦ innerSL ℝ (gradSample x ξ))
    (fun x _ ↦ (hderiv ξ x).hasFDerivWithinAt)
    (fun x _ ↦ by rw [innerSL_apply_norm]; exact hbound ξ x)
    (Set.mem_univ v) (Set.mem_univ w)
  simpa only [Real.norm_eq_abs] using hmv

/-- Per-sample nonnegativity and uniform upper bound `0 ≤ loss w ξ ≤ M` (`0 ≤ M`). -/
def IsPerSampleNonnegBounded {E Ξ : Type*} (M : ℝ) (loss : E → Ξ → ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ξ : Ξ) (w : E), 0 ≤ loss w ξ ∧ loss w ξ ≤ M

/-- Definitional equality for `IsPerSampleNonnegBounded`. -/
theorem isPerSampleNonnegBounded_def {E Ξ : Type*} (M : ℝ) (loss : E → Ξ → ℝ) :
    IsPerSampleNonnegBounded M loss =
      (0 ≤ M ∧ ∀ (ξ : Ξ) (w : E), 0 ≤ loss w ξ ∧ loss w ξ ≤ M) := rfl

/-- Characterization of `IsPerSampleNonnegBounded`. -/
@[simp, grind =]
theorem isPerSampleNonnegBounded_iff {E Ξ : Type*} {M : ℝ} {loss : E → Ξ → ℝ} :
    IsPerSampleNonnegBounded M loss ↔
      0 ≤ M ∧ ∀ (ξ : Ξ) (w : E), 0 ≤ loss w ξ ∧ loss w ξ ≤ M := Iff.rfl

/-- Difference of two evaluations of a `[0, M]`-bounded loss is bounded in absolute value by `M`. -/
theorem IsPerSampleNonnegBounded.abs_sub_le {E Ξ : Type*} {M : ℝ} {loss : E → Ξ → ℝ}
    (hM : IsPerSampleNonnegBounded M loss) (ξ : Ξ) (w v : E) :
    |loss w ξ - loss v ξ| ≤ M := by
  obtain ⟨hw₀, hwM⟩ := hM.2 ξ w
  obtain ⟨hv₀, hvM⟩ := hM.2 ξ v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Assumptions

/-! ### 5. Uniform Product Sample Space and Expectations -/

section SampleSpaceBase

/-- Product sample space `Fin T → V → Fin K → Fin n` of uniform with-replacement local dataset
draws across `T` communication rounds, `V` clients, and `K` local updates. -/
abbrev SampleSpace (T K : ℕ) (V : Type*) (n : ℕ) : Type _ :=
  Fin T → V → Fin K → Fin n

/-- `Fintype` instance on `SampleSpace T K V n` for any finite client type `V`. -/
instance instFintypeSampleSpace (T K : ℕ) (V : Type*) [Fintype V] (n : ℕ) :
    Fintype (SampleSpace T K V n) := by
  classical
  exact inferInstance

/-- Cardinality of `SampleSpace T K V n`. -/
theorem card_sampleSpace (T K : ℕ) (V : Type*) [Fintype V] (n : ℕ) :
    Fintype.card (SampleSpace T K V n) = n ^ (T * Fintype.card V * K) := by
  classical
  simp only [SampleSpace, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  congr 1; ring

/-- Uniform probability mass function on `SampleSpace T K V n` for `n > 0`. -/
def uniformSamplePMF (T K : ℕ) (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    PMF (SampleSpace T K V n) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (SampleSpace T K V n) : ℝ≥0∞)⁻¹) (by
    have hpos : 0 < Fintype.card (SampleSpace T K V n) := Fintype.card_pos
    have hne : (Fintype.card (SampleSpace T K V n) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on `SampleSpace T K V n` induced by `uniformSamplePMF`. -/
def uniformSampleMeasure (T K : ℕ) (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    MeasureTheory.Measure (SampleSpace T K V n) :=
  (uniformSamplePMF T K V n).toMeasure

/-- `uniformSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformSampleMeasure
    (T K : ℕ) (V : Type*) [Fintype V] (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (uniformSampleMeasure T K V n) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Extension of a finite-horizon sample path `ξ : SampleSpace T K V n` to an infinite-horizon
index sequence `ℕ → V → ℕ → Fin n` (padded by `0 : Fin n` outside `[0, T) × [0, K)`). -/
def sampleToSeq {T K n : ℕ} [NeZero n] {V : Type*} (ξ : SampleSpace T K V n)
    (t : ℕ) (i : V) (k : ℕ) : Fin n :=
  if ht : t < T then if hk : k < K then ξ ⟨t, ht⟩ i ⟨k, hk⟩ else 0 else 0

/-- Definitional unfolding of `sampleToSeq`. -/
theorem sampleToSeq_def {T K n : ℕ} [NeZero n] {V : Type*} (ξ : SampleSpace T K V n) :
    sampleToSeq ξ = fun t i k ↦
      if ht : t < T then if hk : k < K then ξ ⟨t, ht⟩ i ⟨k, hk⟩ else 0 else 0 := rfl

/-- Evaluation of `sampleToSeq`. -/
theorem sampleToSeq_apply {T K n : ℕ} [NeZero n] {V : Type*} (ξ : SampleSpace T K V n)
    (t : ℕ) (i : V) (k : ℕ) :
    sampleToSeq ξ t i k =
      if ht : t < T then if hk : k < K then ξ ⟨t, ht⟩ i ⟨k, hk⟩ else 0 else 0 := rfl

/-- Evaluation of `sampleToSeq` within the horizon `t : Fin T`, `k : Fin K`. -/
@[simp]
theorem sampleToSeq_fin {T K n : ℕ} [NeZero n] {V : Type*} (ξ : SampleSpace T K V n)
    (t : Fin T) (i : V) (k : Fin K) :
    sampleToSeq ξ t.1 i k.1 = ξ t i k := by
  simp [sampleToSeq, t.2, k.2]

/-- Single-coordinate update `ξ[(t, i, k) ↦ l]` on `SampleSpace T K V n`. -/
def updateSample {T K n : ℕ} {V : Type*} (ξ : SampleSpace T K V n)
    (t : Fin T) (i : V) (k : Fin K) (l : Fin n) : SampleSpace T K V n :=
  fun t' i' k' ↦
    let _ := Classical.decEq V
    if t' = t ∧ i' = i ∧ k' = k then l else ξ t' i' k'

/-- Definitional unfolding of `updateSample`. -/
theorem updateSample_def {T K n : ℕ} {V : Type*} (ξ : SampleSpace T K V n)
    (t : Fin T) (i : V) (k : Fin K) (l : Fin n) :
    updateSample ξ t i k l = fun t' i' k' ↦
      let _ := Classical.decEq V
      if t' = t ∧ i' = i ∧ k' = k then l else ξ t' i' k' := rfl

/-- Evaluation of `updateSample` at an arbitrary coordinate `(t', i', k')`. -/
theorem updateSample_apply {T K n : ℕ} {V : Type*} (ξ : SampleSpace T K V n)
    (t : Fin T) (i : V) (k : Fin K) (l : Fin n) (t' : Fin T) (i' : V) (k' : Fin K) :
    updateSample ξ t i k l t' i' k' =
      let _ := Classical.decEq V
      if t' = t ∧ i' = i ∧ k' = k then l else ξ t' i' k' := rfl

/-- Evaluation of `updateSample` at the updated coordinate `(t, i, k)`. -/
@[simp]
theorem updateSample_apply_self {T K n : ℕ} {V : Type*} (ξ : SampleSpace T K V n)
    (t : Fin T) (i : V) (k : Fin K) (l : Fin n) :
    updateSample ξ t i k l t i k = l := by
  simp [updateSample]

end SampleSpaceBase

section SampleMeasure

variable {T K n : ℕ} [NeZero n] {V : Type*} [Fintype V]

/-- Expectation of a real-valued function under `uniformSampleMeasure` as a uniform finite sum. -/
theorem integral_uniformSampleMeasure (f : SampleSpace T K V n → ℝ) :
    ∫ ξ, f ξ ∂(uniformSampleMeasure T K V n) =
      (Fintype.card (SampleSpace T K V n) : ℝ)⁻¹ * ∑ ξ : SampleSpace T K V n, f ξ := by
  rw [uniformSampleMeasure, PMF.integral_eq_sum]
  simp only [uniformSamplePMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]

/-- Expectation of a Banach-space-valued function under `uniformSampleMeasure` as a uniform
finite sum. -/
theorem integral_uniformSampleMeasure_vec {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : SampleSpace T K V n → F) :
    ∫ ξ, f ξ ∂(uniformSampleMeasure T K V n) =
      (Fintype.card (SampleSpace T K V n) : ℝ)⁻¹ • ∑ ξ : SampleSpace T K V n, f ξ := by
  rw [uniformSampleMeasure, PMF.integral_eq_sum]
  simp only [uniformSamplePMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.smul_sum]

/-- Round-`T` client-averaged output `meanClientState (dfedAvgMRoundInit ... T)` of DFedAvgM on
a finite-horizon sample realization `ξ : SampleSpace T K V n`. -/
def dfedAvgMOutput {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ξ : SampleSpace T K V n) : E :=
  meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) T)

/-- Definitional equality for `dfedAvgMOutput`. -/
theorem dfedAvgMOutput_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ) (wInit : V → E) :
    dfedAvgMOutput (T := T) (K := K) M η β gradSample D wInit = fun ξ ↦
      meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) T) := rfl

/-- Evaluation of `dfedAvgMOutput`. -/
@[simp, grind =]
theorem dfedAvgMOutput_apply {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ξ : SampleSpace T K V n) :
    dfedAvgMOutput (T := T) (K := K) M η β gradSample D wInit ξ =
      meanClientState (dfedAvgMRoundInit K M η β gradSample D wInit (sampleToSeq ξ) T) := rfl

/-- Conditioning / double-counting identity for `integral_uniformSampleMeasure` along a single
coordinate `(t, i, k)`. -/
theorem integral_uniformSampleMeasure_updateSample
    (t : Fin T) (i : V) (k : Fin K) (F : SampleSpace T K V n → ℝ) :
    ∫ ξ, F ξ ∂(uniformSampleMeasure T K V n) =
      ∫ ξ, ((n : ℝ)⁻¹ * ∑ l : Fin n, F (updateSample ξ t i k l))
        ∂(uniformSampleMeasure T K V n) := by
  classical
  simp only [integral_uniformSampleMeasure]
  congr 1
  have hsum :
      ∑ ξ : SampleSpace T K V n, ∑ l : Fin n, F (updateSample ξ t i k l) =
        ∑ _m : Fin n, ∑ ξ : SampleSpace T K V n, F ξ := by
    have hreidx :
        (∑ ξ : SampleSpace T K V n, ∑ l : Fin n, F (updateSample ξ t i k l)) =
          ∑ ξ : SampleSpace T K V n, ∑ m : Fin n, F (updateSample ξ t i k (ξ t i k + m)) := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      exact (Fintype.sum_equiv (Equiv.addLeft (ξ t i k))
        (fun m ↦ F (updateSample ξ t i k (ξ t i k + m)))
        (fun l ↦ F (updateSample ξ t i k l)) fun _ ↦ rfl).symm
    rw [hreidx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let e : SampleSpace T K V n ≃ SampleSpace T K V n :=
      { toFun := fun ξ ↦ updateSample ξ t i k (ξ t i k + m)
        invFun := fun ξ ↦ updateSample ξ t i k (ξ t i k - m)
        left_inv := fun ξ ↦ by
          ext t' i' k'; by_cases h : t' = t ∧ i' = i ∧ k' = k
          · obtain ⟨rfl, rfl, rfl⟩ := h; simp [updateSample]
          · simp [updateSample, h]
        right_inv := fun ξ ↦ by
          ext t' i' k'; by_cases h : t' = t ∧ i' = i ∧ k' = k
          · obtain ⟨rfl, rfl, rfl⟩ := h; simp [updateSample]
          · simp [updateSample, h] }
    exact Fintype.sum_equiv e (fun ξ ↦ F (e ξ)) F fun _ ↦ rfl
  rw [← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Marginal expectation of a function depending only on the single draw `ξ t i k`. -/
theorem integral_uniformSampleMeasure_coord (t : Fin T) (i : V) (k : Fin K) (g : Fin n → ℝ) :
    ∫ ξ : SampleSpace T K V n, g (ξ t i k) ∂(uniformSampleMeasure T K V n) =
      (n : ℝ)⁻¹ * ∑ l : Fin n, g l := by
  rw [integral_uniformSampleMeasure_updateSample t i k (fun ξ ↦ g (ξ t i k))]
  have hconst : ∀ ξ : SampleSpace T K V n,
      (n : ℝ)⁻¹ * ∑ l : Fin n, g (updateSample ξ t i k l t i k) =
        (n : ℝ)⁻¹ * ∑ l : Fin n, g l := fun ξ ↦ by
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [updateSample]
  simp_rw [hconst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Invariance of `dfedAvgMClientState` at `(t.1, s.1, i)` under resampling `(t, i, s)`. -/
theorem dfedAvgMClientState_sampleToSeq_updateSample {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ) (gradSample : E → Ξ → E) (D : V → Fin n → Ξ)
    (wInit : V → E) (ξ : SampleSpace T K V n) (t : Fin T) (i : V) (s : Fin K) (l : Fin n) :
    dfedAvgMClientState K M η β gradSample D wInit
        (sampleToSeq (updateSample ξ t i s l)) t.1 s.1 i =
      dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i := by
  classical
  refine congrFun (dfedAvgMClientState_congr ?_ ?_) i
  · intro t' ht' i' s' hs'
    congr 1; simp only [sampleToSeq, ht'.trans t.2, ↓reduceDIte, hs', updateSample]
    split_ifs with h
    · exact False.elim (ht'.ne (congrArg Fin.val h.1))
    · rfl
  · intro i' s' hs'
    congr 1; simp only [sampleToSeq, t.2, ↓reduceDIte, hs'.trans s.2, updateSample]
    split_ifs with h
    · exact False.elim (hs'.ne (congrArg Fin.val h.2.2))
    · rfl

/-- Conditional-variance bound along the realized DFedAvgM trajectory under
`HasBoundedLocalGradVar`. -/
theorem integral_uniformSampleMeasure_grad_sq_le {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix V V ℝ) (η : ℕ → ℝ) (β : ℝ)
    {σ : ℝ} {gradF : V → E → E} {gradSample : E → Ξ → E} {D : V → Fin n → Ξ}
    (hvar : HasBoundedLocalGradVar σ gradF gradSample D)
    (wInit : V → E) (t : Fin T) (i : V) (s : Fin K) :
    ∫ ξ : SampleSpace T K V n,
      ‖gradSample
        (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
        (D i (ξ t i s)) -
        gradF i
          (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)‖ ^ 2
      ∂(uniformSampleMeasure T K V n) ≤ σ ^ 2 := by
  rw [integral_uniformSampleMeasure_updateSample t i s]
  have hpt : ∀ ξ : SampleSpace T K V n,
      (n : ℝ)⁻¹ * ∑ l : Fin n,
        ‖gradSample
          (dfedAvgMClientState K M η β gradSample D wInit
            (sampleToSeq (updateSample ξ t i s l)) t.1 s.1 i)
          (D i (updateSample ξ t i s l t i s)) -
          gradF i (dfedAvgMClientState K M η β gradSample D wInit
            (sampleToSeq (updateSample ξ t i s l)) t.1 s.1 i)‖ ^ 2 ≤ σ ^ 2 := by
    intro ξ
    have hinner : ∀ l : Fin n,
        ‖gradSample
          (dfedAvgMClientState K M η β gradSample D wInit
            (sampleToSeq (updateSample ξ t i s l)) t.1 s.1 i)
          (D i (updateSample ξ t i s l t i s)) -
          gradF i (dfedAvgMClientState K M η β gradSample D wInit
            (sampleToSeq (updateSample ξ t i s l)) t.1 s.1 i)‖ ^ 2 =
        ‖gradSample
          (dfedAvgMClientState K M η β gradSample D wInit (sampleToSeq ξ) t.1 s.1 i)
          (D i l) -
          gradF i (dfedAvgMClientState K M η β gradSample D wInit
            (sampleToSeq ξ) t.1 s.1 i)‖ ^ 2 := by
      intro l; rw [dfedAvgMClientState_sampleToSeq_updateSample]; simp [updateSample]
    simp_rw [hinner]; exact hvar.2 i _
  calc ∫ ξ : SampleSpace T K V n, _ ∂(uniformSampleMeasure T K V n)
      ≤ ∫ _ξ : SampleSpace T K V n, σ ^ 2 ∂(uniformSampleMeasure T K V n) :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = σ ^ 2 := by simp

private lemma card_forall_mem_ne {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : α → Prop) [DecidablePred P] (lStar : Fin m) :
    Fintype.card {f : α → Fin m // ∀ a, P a → f a ≠ lStar} =
      (m - 1) ^ Fintype.card {a // P a} * m ^ (Fintype.card α - Fintype.card {a // P a}) := by
  let e : {f : α → Fin m // ∀ a, P a → f a ≠ lStar} ≃
      ({a // P a} → {l : Fin m // l ≠ lStar}) × ({a // ¬ P a} → Fin m) :=
    { toFun := fun f ↦ (fun a ↦ ⟨f.1 a.1, f.2 a.1 a.2⟩, fun a ↦ f.1 a.1)
      invFun := fun g ↦
        ⟨fun a ↦ if ha : P a then (g.1 ⟨a, ha⟩).1 else g.2 ⟨a, ha⟩,
          fun a ha ↦ by simpa [ha] using (g.1 ⟨a, ha⟩).2⟩
      left_inv := fun f ↦ by ext a; by_cases ha : P a <;> simp [ha]
      right_inv := fun g ↦ by ext a <;> simp [a.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin]
  have hne : Fintype.card {l : Fin m // l ≠ lStar} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  rw [hne, Fintype.card_subtype_compl P]

private lemma uniformSampleMeasure_avoid_coordSet
    (P : Fin T × V × Fin K → Prop) (m : ℕ) (hm : m ≤ T * Fintype.card V * K)
    (hcardP : ∃ _ : DecidablePred P, Fintype.card {p // P p} = m) (lStar : Fin n) :
    (uniformSampleMeasure T K V n
        {ξ | ∀ p : Fin T × V × Fin K, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar}).toReal =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m := by
  classical
  obtain ⟨decP, hcard⟩ := hcardP
  let s : Set (SampleSpace T K V n) :=
    {ξ | ∀ p : Fin T × V × Fin K, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar}
  rw [uniformSampleMeasure, PMF.toMeasure_apply_fintype]
  have hsum :
      (∑ ξ : SampleSpace T K V n, s.indicator (uniformSamplePMF T K V n) ξ) =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) *
        (Fintype.card (SampleSpace T K V n) : ℝ≥0∞)⁻¹ := by
    simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter]
    simp [uniformSamplePMF, PMF.ofFintype_apply, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  let e : {ξ : SampleSpace T K V n // ∀ p, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar} ≃
      {f : Fin T × V × Fin K → Fin n // ∀ p, P p → f p ≠ lStar} :=
    { toFun := fun ξ ↦ ⟨fun p ↦ ξ.1 p.1 p.2.1 p.2.2, ξ.2⟩
      invFun := fun f ↦ ⟨fun t i k ↦ f.1 (t, i, k), f.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (Finset.univ.filter (· ∈ s)).card =
      Fintype.card {ξ : SampleSpace T K V n // ∀ p, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar} := by
    rw [Fintype.card_subtype]; congr 1
  have hfilter : (Finset.univ.filter (· ∈ s)).card =
      (n - 1) ^ m * n ^ (T * Fintype.card V * K - m) := by
    rw [hsub, Fintype.card_congr e, card_forall_mem_ne P lStar, hcard]
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hcard_total :
      Fintype.card (SampleSpace T K V n) = n ^ m * n ^ (T * Fintype.card V * K - m) := by
    rw [card_sampleSpace, ← pow_add, Nat.add_sub_of_le hm]
  rw [hfilter, hcard_total]; push_cast
  have hn_pow : (n : ℝ) ^ (T * Fintype.card V * K - m) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [← div_eq_mul_inv, mul_div_mul_right _ _ hn_pow, ← div_pow, div_eq_mul_inv]

/-- Single-round collision-avoidance probability `((n - 1) / n) ^ K`: the probability under
`uniformSampleMeasure` that client `iStar` never draws index `lStar` during round `t`. -/
theorem uniformSampleMeasure_avoid_round (t : Fin T) (iStar : V) (lStar : Fin n) :
    (uniformSampleMeasure T K V n {ξ | ∀ k : Fin K, ξ t iStar k ≠ lStar}).toReal =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ K := by
  classical
  let P : Fin T × V × Fin K → Prop := fun p ↦ p.1 = t ∧ p.2.1 = iStar
  have hset :
      ({ξ : SampleSpace T K V n | ∀ k : Fin K, ξ t iStar k ≠ lStar}) =
        {ξ | ∀ p : Fin T × V × Fin K, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar} := by
    ext ξ; exact ⟨fun h ⟨t', i', k'⟩ ⟨ht', hi'⟩ ↦ by subst ht'; subst hi'; exact h k',
      fun h k' ↦ h (t, iStar, k') ⟨rfl, rfl⟩⟩
  have hle : K ≤ T * Fintype.card V * K := by
    have hT : 1 ≤ T := Nat.succ_le_of_lt (Nat.zero_lt_of_lt t.2)
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨iStar⟩
    calc K = 1 * 1 * K := by ring
      _ ≤ T * Fintype.card V * K := Nat.mul_le_mul_right K (Nat.mul_le_mul hT hV)
  have hcardP : Fintype.card {p : Fin T × V × Fin K // P p} = K := by
    let eP : {p : Fin T × V × Fin K // P p} ≃ Fin K :=
      { toFun := fun p ↦ p.1.2.2, invFun := fun k ↦ ⟨(t, iStar, k), ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨⟨t', i', k'⟩, ⟨ht', hi'⟩⟩ ↦ by subst ht'; subst hi'; rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr eP).trans (Fintype.card_fin K)
  rw [hset]; exact uniformSampleMeasure_avoid_coordSet P K hle ⟨inferInstance, hcardP⟩ lStar

/-- Multi-round collision-avoidance probability `((n - 1) / n) ^ (t₀ * K)` across `t₀ ≤ T`
rounds. -/
theorem uniformSampleMeasure_avoid_prefix {t₀ : ℕ} (ht₀ : t₀ ≤ T) (iStar : V) (lStar : Fin n) :
    (uniformSampleMeasure T K V n
        {ξ | ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar}).toReal =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K) := by
  classical
  let P : Fin T × V × Fin K → Prop := fun p ↦ p.1.1 < t₀ ∧ p.2.1 = iStar
  have hset :
      ({ξ : SampleSpace T K V n | ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar}) =
        {ξ | ∀ p : Fin T × V × Fin K, P p → ξ p.1 p.2.1 p.2.2 ≠ lStar} := by
    ext ξ; exact ⟨fun h ⟨t', i', k'⟩ ⟨hlt, hi'⟩ ↦ by subst hi'; exact h t' hlt k',
      fun h t' hlt k' ↦ h (t', iStar, k') ⟨hlt, rfl⟩⟩
  have hle : t₀ * K ≤ T * Fintype.card V * K := by
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨iStar⟩
    calc t₀ * K = t₀ * 1 * K := by ring
      _ ≤ T * Fintype.card V * K := Nat.mul_le_mul_right K (Nat.mul_le_mul ht₀ hV)
  have hcardP : Fintype.card {p : Fin T × V × Fin K // P p} = t₀ * K := by
    let eP : {p : Fin T × V × Fin K // P p} ≃ Fin t₀ × Fin K :=
      { toFun := fun p ↦ (⟨p.1.1.1, p.2.1⟩, p.1.2.2)
        invFun := fun q ↦ ⟨(⟨q.1.1, q.1.2.trans_le ht₀⟩, iStar, q.2), ⟨q.1.2, rfl⟩⟩
        left_inv := fun ⟨⟨⟨t', ht'⟩, i', k'⟩, ⟨hlt, hi'⟩⟩ ↦ by subst hi'; rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr eP).trans (by simp [Fintype.card_prod, Fintype.card_fin])
  rw [hset]
  exact uniformSampleMeasure_avoid_coordSet P (t₀ * K) hle ⟨inferInstance, hcardP⟩ lStar

/-- Complement collision probability `1 - ((n - 1) / n) ^ (t₀ * K)` that client `iStar` draws
index `lStar` at least once during the first `t₀ ≤ T` rounds. -/
theorem uniformSampleMeasure_hit_prefix {t₀ : ℕ} (ht₀ : t₀ ≤ T) (iStar : V) (lStar : Fin n) :
    (uniformSampleMeasure T K V n
        {ξ | ∃ t : Fin T, t.1 < t₀ ∧ ∃ k : Fin K, ξ t iStar k = lStar}).toReal =
      1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (t₀ * K) := by
  classical
  let s : Set (SampleSpace T K V n) :=
    {ξ | ∀ t : Fin T, t.1 < t₀ → ∀ k : Fin K, ξ t iStar k ≠ lStar}
  have hcompl :
      {ξ : SampleSpace T K V n | ∃ t : Fin T, t.1 < t₀ ∧ ∃ k : Fin K, ξ t iStar k = lStar} =
        sᶜ := by ext ξ; simp [s]
  rw [hcompl, MeasureTheory.prob_compl_eq_one_sub (Set.toFinite s).measurableSet,
    ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, uniformSampleMeasure_avoid_prefix ht₀ iStar lStar]

/-- Union-style upper bound `(t₀ * K : ℝ) / n` on the probability that client `iStar` draws
index `lStar` during the first `t₀ ≤ T` rounds. -/
theorem uniformSampleMeasure_hit_prefix_le {t₀ : ℕ} (ht₀ : t₀ ≤ T) (iStar : V) (lStar : Fin n) :
    (uniformSampleMeasure T K V n
        {ξ | ∃ t : Fin T, t.1 < t₀ ∧ ∃ k : Fin K, ξ t iStar k = lStar}).toReal ≤
      (t₀ * K : ℝ) / (n : ℝ) := by
  rw [uniformSampleMeasure_hit_prefix ht₀ iStar lStar]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn1)
  let x : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n 1) hn_pos.le
  have h1mx : 1 - x = 1 / (n : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
    dsimp only [x]; rw [hsub]; field_simp [hn_pos.ne']; ring
  have hgeom : (∑ j ∈ Finset.range (t₀ * K), x ^ j) * (1 - x) = 1 - x ^ (t₀ * K) := by
    have h := geom_sum_mul x (t₀ * K); linarith
  have hsum_le : ∑ j ∈ Finset.range (t₀ * K), x ^ j ≤ (t₀ * K : ℝ) := by
    calc ∑ j ∈ Finset.range (t₀ * K), x ^ j
        ≤ ∑ _j ∈ Finset.range (t₀ * K), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hx0 hx1
      _ = (t₀ * K : ℝ) := by simp
  calc 1 - x ^ (t₀ * K)
      = (∑ j ∈ Finset.range (t₀ * K), x ^ j) * (1 - x) := hgeom.symm
    _ ≤ (t₀ * K : ℝ) * (1 / (n : ℝ)) := by
        rw [h1mx]; exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = (t₀ * K : ℝ) / (n : ℝ) := by ring

end SampleMeasure

end Papers.arxiv_2112_15486
