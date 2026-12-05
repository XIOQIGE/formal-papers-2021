module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic

/-!
# Time-Varying Periodic Network Consensus and Decay Estimates

Formalization of the time-varying network assumptions, transition-matrix convergence bound, and
deterministic Hilbert-space consensus recurrence estimates from Koppel, Bedi, Ganguly, and
Aggarwal, *Convergence Rates of Average-Reward Multi-agent Reinforcement Learning via Randomized
Linear Programming* (`arXiv:2110.12929`, CC0 1.0 public domain per `SOURCE_LICENSE.txt`).

## Main declarations

* `Papers.arxiv_2110_12929.IsPeriodicNetwork`,
  `Papers.arxiv_2110_12929.isPeriodicNetwork_def`,
  `Papers.arxiv_2110_12929.isPeriodicNetwork_iff`,
  `Papers.arxiv_2110_12929.IsPeriodicNetwork.to_isPeriodicStronglyConnected`:
  periodically strongly connected symmetric doubly stochastic weight networks with uniform positive
  diagonal and edge lower bound `η ∈ (0, 1)`.
* `Papers.arxiv_2110_12929.norm_kronIdMap_one_sub_completeConsensus_le`:
  nonexpansiveness of the lifted centering projector `(1 - completeConsensus ι) ⊗ I_E` on `PiLp 2`.
* `Papers.arxiv_2110_12929.transitionMatrixPhi`,
  `Papers.arxiv_2110_12929.gammaConst`, `Papers.arxiv_2110_12929.rhoConst`,
  `Papers.arxiv_2110_12929.networkConst`,
  `Papers.arxiv_2110_12929.partialNetworkConst`,
  `Papers.arxiv_2110_12929.zero_lt_rhoConst`,
  `Papers.arxiv_2110_12929.rhoConst_lt_one`,
  `Papers.arxiv_2110_12929.one_le_gammaConst`,
  `Papers.arxiv_2110_12929.zero_lt_networkConst`,
  `Papers.arxiv_2110_12929.zero_lt_partialNetworkConst`,
  `Papers.arxiv_2110_12929.inv_eta_lt_networkConst_div_eight`,
  `Papers.arxiv_2110_12929.partialNetworkConst_le_networkConst`:
  backward transition matrix `\Phi(t, s)` and exact network decay constants `\Gamma`, `\rho`,
  `D(\Gamma, \rho)`, and `Z_t(\Gamma, \rho)`.
* `Papers.arxiv_2110_12929.abs_transitionMatrixPhi_sub_inv_card_le`:
  entrywise geometric convergence of `\Phi(t, s)` to `(Fintype.card ι)⁻¹`.
* `Papers.arxiv_2110_12929.norm_consensusDiff_le_sum_partial`,
  `Papers.arxiv_2110_12929.one_add_sum_gamma_mul_rho_eq`:
  deterministic `PiLp 2` Kronecker-lifted consensus error bound and partial geometric sum identity.
* `Papers.arxiv_2110_12929.sum_norm_piLp_le_sqrt_card_mul_norm`,
  `Papers.arxiv_2110_12929.sum_abs_le_sqrt_card_mul_norm_euclidean`,
  `Papers.arxiv_2110_12929.norm_euclidean_le_sum_abs`:
  finite-sum `L¹`–`L²` norm bridges on `PiLp 2` and `EuclideanSpace ℝ κ`.
* `Papers.arxiv_2110_12929.isPeriodicNetwork_lazyPeriodicFinThree`:
  time-varying `B = 2`, `η = 1 / 2` non-vacuity witness on `Fin 3`.

## Source correspondence

* `prob_formulation.tex` (`` introduces symmetric nonnegative weights
  `w_{ij}^t = w_{ji}^t`), `conv_analysis.tex` (``,
  ``, ``, ``,
  ``), `algo.tex` (``):
  `IsPeriodicNetwork`, `IsPeriodicNetwork.to_isPeriodicStronglyConnected`,
  `isPeriodicNetwork_lazyPeriodicFinThree`.
* `appendix.tex` (``): `transitionMatrixPhi`.
* `appendix.tex` (``): `gammaConst`, `rhoConst`,
  `abs_transitionMatrixPhi_sub_inv_card_le`.
* `conv_analysis.tex` (``),
  `appendix.tex` (``, ``,
  ``–``,
  ``):
  `networkConst`, `partialNetworkConst`, `inv_eta_lt_networkConst_div_eight`,
  `partialNetworkConst_le_networkConst`, `norm_kronIdMap_one_sub_completeConsensus_le`,
  `norm_consensusDiff_le_sum_partial`, `one_add_sum_gamma_mul_rho_eq`,
  `sum_norm_piLp_le_sqrt_card_mul_norm`, `sum_abs_le_sqrt_card_mul_norm_euclidean`,
  `norm_euclidean_le_sum_abs`.

## Formalization Notes

* `conv_analysis.tex` (``): the statement requires `w_{ij}^t ≥ η` for
  neighbors `j ∈ \mathcal{N}_i^t` without explicitly stating positive self-loops `w_{ii}^t ≥ η`;
  this standard tacit hypothesis of Nedić–Ozdaglar (2009) is made explicit in
  `IsPeriodicNetwork`.
* `appendix.tex` (``, ``,
  ``): the proof bounds
  `‖(Φ(t, l+1) - (1/n) e eᵀ) ⊗ I‖_F` by `Γ ρ^{t-(l+1)}` (which holds for the induced `L²`
  operator norm rather than the Frobenius norm, whose direct bound carries a dimension factor) and
  evaluates `∑_{l=0}^{t-1} ρ^{t-(l+1)}` for `δ^{t+1}` as `(1 - ρ^{t-1}) / (1 - ρ)` rather than
  `(1 - ρ^t) / (1 - ρ)`. At iterate `t ≥ 1` (`δ^t`), the partial geometric sum has `t - 1` terms
  and equals `Z_t(Γ, ρ) = partialNetworkConst`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2110_12929

/-! ### 1. Network Assumptions and Centering Projector Contraction -/

section NetworkAssumptions

/-- A time-varying network `W : ℕ → Matrix ι ι ℝ` is `(B, η)`-periodic if `1 ≤ B`, `η ∈ (0, 1)`,
every `W t` is symmetric doubly stochastic with diagonal entries `≥ η` and positive entries `≥ η`,
and every `B`-step union `{t, ..., t + B - 1}` of positive arcs `(j, i)` (meaning
`0 < W (t + l) i j`) forms a strongly connected digraph. -/
def IsPeriodicNetwork {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (B : ℕ) (η : ℝ) : Prop :=
  1 ≤ B ∧ 0 < η ∧ η < 1 ∧ (∀ t, W t ∈ doublyStochastic ℝ ι) ∧
    (∀ t i j, W t i j = W t j i) ∧ (∀ t i, η ≤ W t i i) ∧
    (∀ t i j, 0 < W t i j → η ≤ W t i j) ∧
    (∀ t : ℕ, (Digraph.ofArcSet {(j, i) | ∃ l < B, 0 < W (t + l) i j}).IsStronglyConnected)

/-- Definitional unfolding of `IsPeriodicNetwork`. -/
theorem isPeriodicNetwork_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (B : ℕ) (η : ℝ) :
    IsPeriodicNetwork W B η ↔
      1 ≤ B ∧ 0 < η ∧ η < 1 ∧ (∀ t, W t ∈ doublyStochastic ℝ ι) ∧
        (∀ t i j, W t i j = W t j i) ∧ (∀ t i, η ≤ W t i i) ∧
        (∀ t i j, 0 < W t i j → η ≤ W t i j) ∧
        (∀ t : ℕ,
          (Digraph.ofArcSet {(j, i) | ∃ l < B, 0 < W (t + l) i j}).IsStronglyConnected) :=
  Iff.rfl

/-- Characterization of `IsPeriodicNetwork`. -/
@[simp, grind =] theorem isPeriodicNetwork_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (B : ℕ) (η : ℝ) :
    IsPeriodicNetwork W B η ↔
      1 ≤ B ∧ 0 < η ∧ η < 1 ∧ (∀ t, W t ∈ doublyStochastic ℝ ι) ∧
        (∀ t i j, W t i j = W t j i) ∧ (∀ t i, η ≤ W t i i) ∧
        (∀ t i j, 0 < W t i j → η ≤ W t i j) ∧
        (∀ t : ℕ,
          (Digraph.ofArcSet {(j, i) | ∃ l < B, 0 < W (t + l) i j}).IsStronglyConnected) :=
  Iff.rfl

namespace IsPeriodicNetwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ}

/-- Period lower bound `1 ≤ B` from `IsPeriodicNetwork`. -/
theorem one_le (h : IsPeriodicNetwork W B η) : 1 ≤ B := h.1

/-- Positivity `0 < η` of the weight lower bound from `IsPeriodicNetwork`. -/
theorem eta_pos (h : IsPeriodicNetwork W B η) : 0 < η := h.2.1

/-- Upper bound `η < 1` on the weight lower bound from `IsPeriodicNetwork`. -/
theorem eta_lt_one (h : IsPeriodicNetwork W B η) : η < 1 := h.2.2.1

/-- Double stochasticity of each `W t` from `IsPeriodicNetwork`. -/
theorem doublyStochastic (h : IsPeriodicNetwork W B η) (t : ℕ) :
    W t ∈ doublyStochastic ℝ ι :=
  h.2.2.2.1 t

/-- Symmetry of each weight matrix `W t` from `IsPeriodicNetwork`. -/
theorem symm (h : IsPeriodicNetwork W B η) (t : ℕ) (i j : ι) : W t i j = W t j i :=
  h.2.2.2.2.1 t i j

/-- Uniform self-loop lower bound `η ≤ W t i i` from `IsPeriodicNetwork`. -/
theorem diag_ge (h : IsPeriodicNetwork W B η) (t : ℕ) (i : ι) : η ≤ W t i i :=
  h.2.2.2.2.2.1 t i

/-- Uniform positive-entry lower bound `η ≤ W t i j` from `IsPeriodicNetwork`. -/
theorem pos_ge (h : IsPeriodicNetwork W B η) (t : ℕ) (i j : ι) (hij : 0 < W t i j) :
    η ≤ W t i j :=
  h.2.2.2.2.2.2.1 t i j hij

/-- Strong connectivity of each `B`-step arc union from `IsPeriodicNetwork`. -/
theorem stronglyConnected (h : IsPeriodicNetwork W B η) (t : ℕ) :
    (Digraph.ofArcSet {(j, i) | ∃ l < B, 0 < W (t + l) i j}).IsStronglyConnected :=
  h.2.2.2.2.2.2.2 t

/-- Bridge from `IsPeriodicNetwork` (window `0 .. B - 1`) to
`Matrix.IsPeriodicStronglyConnected` (window `1 .. B`). -/
theorem to_isPeriodicStronglyConnected (h : IsPeriodicNetwork W B η) :
    Matrix.IsPeriodicStronglyConnected W B := by
  refine ⟨h.one_le, fun k ↦ (h.stronglyConnected (k + 1)).mono fun u v huv ↦ ?_⟩
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at huv ⊢
  obtain ⟨l, hlB, hlpos⟩ := huv
  refine ⟨l + 1, ⟨Nat.succ_pos l, hlB⟩, ?_⟩
  rwa [show k + (l + 1) = k + 1 + l by omega]

end IsPeriodicNetwork

/-- Nonexpansiveness of the lifted centering projector `(1 - Matrix.completeConsensus ι) ⊗ I_E`
on `PiLp 2 fun _ : ι ↦ E`. -/
theorem norm_kronIdMap_one_sub_completeConsensus_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (1 - Matrix.completeConsensus ι) y‖ ≤ ‖y‖ := by
  let M : Matrix ι ι ℝ := 1 - Matrix.completeConsensus ι
  have hHerm : ((1 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPSD : ((1 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, one_pow, one_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, sub_nonneg]
    have hMx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) =
        ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 := by
      simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.completeConsensus_mulVec_apply,
        dotProduct, Pi.sub_apply, sq]
    rw [hMx]
    exact Matrix.sum_sub_mean_sq_le_dotProduct x
  simpa only [one_mul] using Matrix.norm_kronIdMap_le_of_mul_transpose zero_le_one hPSD y

end NetworkAssumptions

/-! ### 2. Transition Matrix and Network Constants -/

section TransitionAndConstants

/-- Backward transition matrix `Φ(t, s) = W t * W (t - 1) * ⋯ * W s` (`1` when `t < s`). -/
def transitionMatrixPhi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t s : ℕ) : Matrix ι ι ℝ :=
  Matrix.timeVaryingTransition W t s

/-- Definitional unfolding of `transitionMatrixPhi`. -/
theorem transitionMatrixPhi_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t s : ℕ) :
    transitionMatrixPhi W t s = Matrix.timeVaryingTransition W t s := rfl

@[simp, grind =] theorem transitionMatrixPhi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    transitionMatrixPhi W t s i j = Matrix.timeVaryingTransition W t s i j := rfl

@[simp, grind =] theorem transitionMatrixPhi_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    transitionMatrixPhi W t t = W t :=
  Matrix.timeVaryingTransition_self W t

@[simp, grind =] theorem transitionMatrixPhi_succ_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    transitionMatrixPhi W t (t + 1) = 1 :=
  Matrix.timeVaryingTransition_succ_right W t

/-- Leading geometric decay prefactor `Γ = (1 - η / (4 n²))⁻²`. -/
noncomputable def gammaConst (ι : Type*) [Fintype ι] (η : ℝ) : ℝ :=
  (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def (ι : Type*) [Fintype ι] (η : ℝ) :
    gammaConst ι η = (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ ^ 2 := rfl

/-- Geometric decay base `ρ = (1 - η / (4 n²))^(1 / B)`. -/
noncomputable def rhoConst (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) : ℝ :=
  (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹)

/-- Definitional unfolding of `rhoConst`. -/
theorem rhoConst_def (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) :
    rhoConst ι B η = (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)) ^ ((B : ℝ)⁻¹) := rfl

/-- Uniform network constant `D(Γ, ρ) = (1 + Γ) / (1 - ρ)`. -/
noncomputable def networkConst (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) : ℝ :=
  (1 + gammaConst ι η) / (1 - rhoConst ι B η)

/-- Definitional unfolding of `networkConst`. -/
theorem networkConst_def (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) :
    networkConst ι B η = (1 + gammaConst ι η) / (1 - rhoConst ι B η) := rfl

/-- Partial geometric network factor `Z_t(Γ, ρ) = 1 + Γ * (1 - ρ ^ (t - 1)) / (1 - ρ)`. -/
noncomputable def partialNetworkConst (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) (t : ℕ) : ℝ :=
  1 + gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η)

/-- Definitional unfolding of `partialNetworkConst`. -/
theorem partialNetworkConst_def (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) (t : ℕ) :
    partialNetworkConst ι B η t =
      1 + gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η) := rfl

@[simp, grind =] theorem partialNetworkConst_zero (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) :
    partialNetworkConst ι B η 0 = 1 := by
  simp [partialNetworkConst_def]

@[simp, grind =] theorem partialNetworkConst_one (ι : Type*) [Fintype ι] (B : ℕ) (η : ℝ) :
    partialNetworkConst ι B η 1 = 1 := by
  simp [partialNetworkConst_def]

private lemma base_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    let q := 1 - η / (4 * (Fintype.card ι : ℝ) ^ 2)
    0 < q ∧ q < 1 := by
  intro q
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden : 4 ≤ 4 * (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < η / (4 * (Fintype.card ι : ℝ) ^ 2) := by positivity
  have hlt : η / (4 * (Fintype.card ι : ℝ) ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < rhoConst ι B η` for `η ∈ (0, 1)` on a nonempty node set. -/
theorem zero_lt_rhoConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < rhoConst ι B η :=
  Real.rpow_pos_of_pos (base_mem_Ioo (ι := ι) hη₀ hη₁).1 _

/-- Strict upper bound `rhoConst ι B η < 1` for `1 ≤ B` and `η ∈ (0, 1)` on a nonempty node
set. -/
theorem rhoConst_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) :
    rhoConst ι B η < 1 := by
  obtain ⟨hq₀, hq₁⟩ := base_mem_Ioo (ι := ι) hη₀ hη₁
  have hB_pos : (0 : ℝ) < (B : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hB)
  exact Real.rpow_lt_one hq₀.le hq₁ hB_pos

private lemma one_lt_gammaConst {ι : Type*} [Fintype ι] [Nonempty ι] {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 < gammaConst ι η := by
  obtain ⟨hq₀, hq₁⟩ := base_mem_Ioo (ι := ι) hη₀ hη₁
  have hinv : 1 < (1 - η / (4 * (Fintype.card ι : ℝ) ^ 2))⁻¹ := (one_lt_inv₀ hq₀).mpr hq₁
  rw [gammaConst_def]
  exact one_lt_pow₀ hinv (by norm_num)

/-- Lower bound `1 ≤ gammaConst ι η` for `η ∈ (0, 1)` on a nonempty node set. -/
theorem one_le_gammaConst {ι : Type*} [Fintype ι] [Nonempty ι] {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 ≤ gammaConst ι η :=
  (one_lt_gammaConst hη₀ hη₁).le

/-- Strict positivity `0 < networkConst ι B η` for `1 ≤ B` and `η ∈ (0, 1)`. -/
theorem zero_lt_networkConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < networkConst ι B η := by
  have hgam := one_le_gammaConst (ι := ι) hη₀ hη₁
  have hrho := rhoConst_lt_one (ι := ι) hB hη₀ hη₁
  rw [networkConst_def]
  positivity

/-- Strict positivity `0 < partialNetworkConst ι B η t` for `1 ≤ B` and `η ∈ (0, 1)`. -/
theorem zero_lt_partialNetworkConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) (t : ℕ) :
    0 < partialNetworkConst ι B η t := by
  have hgam : 0 ≤ gammaConst ι η := le_trans zero_le_one (one_le_gammaConst (ι := ι) hη₀ hη₁)
  have hrho₀ := zero_lt_rhoConst (ι := ι) (B := B) hη₀ hη₁
  have hrho₁ := rhoConst_lt_one (ι := ι) hB hη₀ hη₁
  have hpow_le : rhoConst ι B η ^ (t - 1) ≤ 1 := pow_le_one₀ hrho₀.le hrho₁.le
  rw [partialNetworkConst_def]
  have hnum : 0 ≤ gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η) :=
    div_nonneg (mul_nonneg hgam (sub_nonneg.mpr hpow_le)) (sub_pos.mpr hrho₁).le
  linarith

/-- Lower bound `1 / η < networkConst ι B η / 8` comparing the inverse edge threshold against the
uniform network constant. -/
theorem inv_eta_lt_networkConst_div_eight {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 / η < networkConst ι B η / 8 := by
  obtain ⟨hq₀, hq₁⟩ := base_mem_Ioo (ι := ι) hη₀ hη₁
  have hgam : 1 < gammaConst ι η := one_lt_gammaConst hη₀ hη₁
  have hrho₁ : rhoConst ι B η < 1 := rhoConst_lt_one hB hη₀ hη₁
  have hB1 : (B : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hB)
  have hq_le_rho : 1 - η / (4 * (Fintype.card ι : ℝ) ^ 2) ≤ rhoConst ι B η := by
    rw [rhoConst_def]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le hB1
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden : 4 ≤ 4 * (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hx_le : η / (4 * (Fintype.card ι : ℝ) ^ 2) ≤ η / 4 :=
    div_le_div_of_nonneg_left hη₀.le (by norm_num) hden
  have hsub_le : 1 - rhoConst ι B η ≤ η / 4 := by linarith
  have hsub_pos : 0 < 1 - rhoConst ι B η := sub_pos.mpr hrho₁
  have hstep1 : 8 / η ≤ 2 / (1 - rhoConst ι B η) := by
    calc 8 / η = 2 / (η / 4) := by ring
      _ ≤ 2 / (1 - rhoConst ι B η) :=
          div_le_div_of_nonneg_left (by norm_num) hsub_pos hsub_le
  have hstep2 : 2 / (1 - rhoConst ι B η) < networkConst ι B η := by
    rw [networkConst_def]
    exact div_lt_div_of_pos_right (by linarith) hsub_pos
  have hlt : 8 / η < networkConst ι B η := hstep1.trans_lt hstep2
  calc 1 / η = (8 / η) / 8 := by ring
    _ < networkConst ι B η / 8 := div_lt_div_of_pos_right hlt (by norm_num)

/-- Uniform dominance `partialNetworkConst ι B η t ≤ networkConst ι B η` for all `t : ℕ`. -/
theorem partialNetworkConst_le_networkConst {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) (t : ℕ) :
    partialNetworkConst ι B η t ≤ networkConst ι B η := by
  have hgam : 0 ≤ gammaConst ι η := le_trans zero_le_one (one_le_gammaConst (ι := ι) hη₀ hη₁)
  have hrho₀ := zero_lt_rhoConst (ι := ι) (B := B) hη₀ hη₁
  have hrho₁ := rhoConst_lt_one (ι := ι) hB hη₀ hη₁
  have hsub_pos : 0 < 1 - rhoConst ι B η := sub_pos.mpr hrho₁
  have hpow_nn : 0 ≤ rhoConst ι B η ^ (t - 1) := pow_nonneg hrho₀.le (t - 1)
  have h1 : 1 - rhoConst ι B η ^ (t - 1) ≤ 1 := by linarith
  rw [partialNetworkConst_def, networkConst_def]
  have hfrac : gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η) ≤
      gammaConst ι η / (1 - rhoConst ι B η) := by
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    exact mul_le_of_le_one_right hgam h1
  calc 1 + gammaConst ι η * (1 - rhoConst ι B η ^ (t - 1)) / (1 - rhoConst ι B η)
      ≤ 1 + gammaConst ι η / (1 - rhoConst ι B η) := by linarith
    _ = (1 - rhoConst ι B η + gammaConst ι η) / (1 - rhoConst ι B η) := by
        rw [add_div, div_self hsub_pos.ne']
    _ ≤ (1 + gammaConst ι η) / (1 - rhoConst ι B η) :=
        div_le_div_of_nonneg_right (by linarith [hrho₀]) hsub_pos.le

end TransitionAndConstants

/-! ### 3. Entrywise Transition Decay and Hilbert-Space Consensus Recurrence -/

section ConsensusDecay

/-- Entrywise geometric convergence of `transitionMatrixPhi W t s` to `(Fintype.card ι)⁻¹` for
`s ≤ t` under `IsPeriodicNetwork W B η`. -/
theorem abs_transitionMatrixPhi_sub_inv_card_le
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hW : IsPeriodicNetwork W B η)
    {t s : ℕ} (hst : s ≤ t) (i j : ι) :
    |(transitionMatrixPhi W t s) i j - (Fintype.card ι : ℝ)⁻¹| ≤
      gammaConst ι η * rhoConst ι B η ^ (t - s) := by
  rw [transitionMatrixPhi_apply, gammaConst_def, rhoConst_def]
  exact Matrix.abs_timeVaryingTransition_sub_inv_card_le hW.eta_pos hW.eta_lt_one
    hW.doublyStochastic hW.diag_ge hW.pos_ge hW.to_isPeriodicStronglyConnected hst i j

/-- Deterministic Hilbert-space consensus recurrence decay on `PiLp 2 fun _ : ι ↦ E`:
if `y (t + 1) = Matrix.kronIdMap (W t) (y t) + u t` with consensus initialization
`Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (y 0) = 0`, then consensus disagreement vanishes
at `t = 0` and satisfies the geometric convolution bound at `t ≥ 1`. -/
theorem norm_consensusDiff_le_sum_partial
    {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η : ℝ} (hW : IsPeriodicNetwork W B η)
    (y u : ℕ → PiLp 2 fun _ : ι ↦ E)
    (hy : ∀ t, y (t + 1) = Matrix.kronIdMap (W t) (y t) + u t)
    (hy0 : Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (y 0) = 0) :
    ‖Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (y 0)‖ = 0 ∧
      ∀ {t : ℕ}, 1 ≤ t →
        ‖Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (y t)‖ ≤
          ‖u (t - 1)‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) * ‖u r‖ := by
  refine ⟨by rw [hy0, norm_zero], fun {t} ht ↦ ?_⟩
  let P : Matrix ι ι ℝ := 1 - Matrix.completeConsensus ι
  have hPM : ∀ M ∈ doublyStochastic ℝ ι, P * M = M - Matrix.completeConsensus ι := fun M hM ↦ by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.completeConsensus_mul_of_mem_doublyStochastic hM]
  have hMP : ∀ M ∈ doublyStochastic ℝ ι,
      (M - Matrix.completeConsensus ι) * P = M - Matrix.completeConsensus ι := fun M hM ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_completeConsensus_of_mem_doublyStochastic hM, Matrix.completeConsensus_mul_self]
    abel
  have hyt :=
    Matrix.kronIdMap_recurrence_eq_timeVaryingTransition_of_pos W y u hy ht (Nat.zero_le t)
  have hPyt : Matrix.kronIdMap P (y t) =
      Matrix.kronIdMap (P * Matrix.timeVaryingTransition W (t - 1) 0) (y 0) +
        ∑ r ∈ Finset.Ico 0 t,
          Matrix.kronIdMap (P * Matrix.timeVaryingTransition W (t - 1) (r + 1)) (u r) := by
    conv_lhs => rw [hyt]
    rw [map_add, map_sum, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul]
  have hinit : Matrix.kronIdMap (P * Matrix.timeVaryingTransition W (t - 1) 0) (y 0) = 0 := by
    have hds := Matrix.timeVaryingTransition_mem_doublyStochastic hW.doublyStochastic (t - 1) 0
    rw [hPM _ hds, ← hMP _ hds, Matrix.kronIdMap_mul, LinearMap.comp_apply]
    change Matrix.kronIdMap (Matrix.timeVaryingTransition W (t - 1) 0 - Matrix.completeConsensus ι)
      (Matrix.kronIdMap (1 - Matrix.completeConsensus ι) (y 0)) = 0
    rw [hy0, map_zero]
  rw [hinit, zero_add] at hPyt
  have hIco : Finset.Ico 0 t = Finset.Ico 0 ((t - 1) + 1) := by rw [Nat.sub_add_cancel ht]
  rw [hIco, Finset.sum_Ico_succ_top (Nat.zero_le (t - 1)),
    Matrix.timeVaryingTransition_succ_right, Matrix.mul_one, add_comm] at hPyt
  have hlast : ‖Matrix.kronIdMap P (u (t - 1))‖ ≤ ‖u (t - 1)‖ :=
    norm_kronIdMap_one_sub_completeConsensus_le (u (t - 1))
  have hsum : ‖∑ r ∈ Finset.Ico 0 (t - 1),
        Matrix.kronIdMap (P * Matrix.timeVaryingTransition W (t - 1) (r + 1)) (u r)‖ ≤
      ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) * ‖u r‖ := by
    rw [Nat.Ico_zero_eq_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_lt : r < t - 1 := Finset.mem_range.mp hr
    have hds :=
      Matrix.timeVaryingTransition_mem_doublyStochastic hW.doublyStochastic (t - 1) (r + 1)
    rw [hPM _ hds]
    have hdec := Matrix.norm_kronIdMap_timeVaryingTransition_sub_le (E := E)
      hW.eta_pos hW.eta_lt_one hW.doublyStochastic hW.diag_ge hW.pos_ge
      hW.to_isPeriodicStronglyConnected (by omega : r + 1 ≤ t - 1) (u r)
    rw [show t - 1 - (r + 1) = t - 2 - r by omega, ← gammaConst_def, ← rhoConst_def] at hdec
    exact hdec
  change ‖Matrix.kronIdMap P (y t)‖ ≤ _
  rw [hPyt]
  exact (norm_add_le _ _).trans (add_le_add hlast hsum)

/-- Exact evaluation of the reversed geometric weight sum `1 + ∑ r < t - 1, Γ ρ^{t - 2 - r}` as
`partialNetworkConst ι B η t` for `t ≥ 1`. -/
theorem one_add_sum_gamma_mul_rho_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} {η : ℝ}
    (hB : 1 ≤ B) (hη₀ : 0 < η) (hη₁ : η < 1) {t : ℕ} (ht : 1 ≤ t) :
    1 + ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) =
      partialNetworkConst ι B η t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hrho₁ : rhoConst ι B η < 1 := rhoConst_lt_one hB hη₀ hη₁
  have hne : rhoConst ι B η ≠ 1 := hrho₁.ne
  have hsub_ne : 1 - rhoConst ι B η ≠ 0 := (sub_pos.mpr hrho₁).ne'
  have hreflect :
      ∑ r ∈ Finset.range (m + 1 - 1), rhoConst ι B η ^ (m + 1 - 2 - r) =
        ∑ k ∈ Finset.range m, rhoConst ι B η ^ k := by
    rw [Nat.add_sub_cancel]
    calc ∑ r ∈ Finset.range m, rhoConst ι B η ^ (m + 1 - 2 - r)
        = ∑ r ∈ Finset.range m, rhoConst ι B η ^ (m - 1 - r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [show m + 1 - 2 - r = m - 1 - r by omega]
      _ = ∑ k ∈ Finset.range m, rhoConst ι B η ^ k :=
          Finset.sum_range_reflect (fun k ↦ rhoConst ι B η ^ k) m
  rw [← Finset.mul_sum, hreflect, geom_sum_eq hne, partialNetworkConst_def, Nat.add_sub_cancel]
  field_simp [hsub_ne]
  ring

/-- `L¹`–`L²` coordinate-norm bridge on `PiLp 2 fun _ : ι ↦ E`:
`∑ i, ‖y i‖ ≤ √(card ι) * ‖y‖`. -/
theorem sum_norm_piLp_le_sqrt_card_mul_norm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, ‖y i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖y‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖y i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← PiLp.norm_sq_eq_of_L2] at hcs
  have hsq : (∑ i : ι, ‖y i‖) ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))

/-- `L¹`–`L²` norm bridge on `EuclideanSpace ℝ κ`:
`∑ k, |x k| ≤ √(card κ) * ‖WithLp.toLp 2 x‖`. -/
theorem sum_abs_le_sqrt_card_mul_norm_euclidean {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    ∑ k : κ, |x k| ≤ Real.sqrt (Fintype.card κ : ℝ) * ‖WithLp.toLp 2 x‖ := by
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
    sum_norm_piLp_le_sqrt_card_mul_norm (WithLp.toLp 2 x)

/-- `L²`–`L¹` norm domination on `EuclideanSpace ℝ κ`: `‖WithLp.toLp 2 x‖ ≤ ∑ k, |x k|`. -/
theorem norm_euclidean_le_sum_abs {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ ∑ k : κ, |x k| := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (∑ k : κ, |x k|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (x k)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k))

end ConsensusDecay

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness: `Matrix.lazyPeriodicFinThree` satisfies `IsPeriodicNetwork` with period
`B = 2` and threshold `η = 1 / 2`. -/
theorem isPeriodicNetwork_lazyPeriodicFinThree :
    IsPeriodicNetwork Matrix.lazyPeriodicFinThree 2 (1 / 2) := by
  obtain ⟨hW, hdiag, hpos, hconn, -, -, -⟩ :=
    Matrix.lazyPeriodicFinThree_properties (E := ℝ)
  refine ⟨by norm_num, by norm_num, by norm_num, hW, ?_, hdiag, hpos, ?_⟩
  · intro t i j
    by_cases ht : Even t <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.lazyPeriodicFinThree_def, ht]
  · intro t
    refine (hconn.isStronglyConnected t).mono fun u v huv ↦ ?_
    simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc] at huv ⊢
    obtain ⟨l, ⟨hl1, hl2⟩, hlpos⟩ := huv
    have hl : l = 1 ∨ l = 2 := by omega
    rcases hl with rfl | rfl
    · exact ⟨1, by norm_num, hlpos⟩
    · refine ⟨0, by norm_num, ?_⟩
      have hev : Even (t + 2) ↔ Even t := by simp [Nat.even_add]
      by_cases ht : Even t
      · have ht2 : Even (t + 2) := hev.mpr ht
        simpa [Matrix.lazyPeriodicFinThree_def, ht, ht2] using hlpos
      · have ht2 : ¬ Even (t + 2) := fun h ↦ ht (hev.mp h)
        simpa [Matrix.lazyPeriodicFinThree_def, ht, ht2] using hlpos

end Witness

end Papers.arxiv_2110_12929
