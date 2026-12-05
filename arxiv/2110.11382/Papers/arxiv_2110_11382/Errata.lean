module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Bubacarr Bah, "Efficient and
   Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks",
   arXiv:2110.11382v2, https://arxiv.org/abs/2110.11382v2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11382.DataSplitting
public import Papers.arxiv_2110_11382.LocalSearch
public import Papers.arxiv_2110_11382.MINLPFormulation
public import Papers.arxiv_2110_11382.RobustBDNN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexample and Joint Non-Vacuity Witness

Formal verification of:
1. A concrete counterexample on a 2-layer classification BDNN (`K = 2`, widths `[1, 1, 2]`,
   `m = 1`, `r = 1`) showing that the exact Big-M constants `M₁ = d_0 r + 1` and
   `M_k = d_{k-1} + 1` in Lemma 1 allow boundary violations of the strict inequalities
   (Equations (6) and (8)) at `λ_k = -1 ∈ [-1, 1]`.
2. A concrete non-degenerate 2-layer, 2-input, 2-hidden, 2-output binary classification BDNN
   witness (`K = 2`, widths `[2, 2, 2]`, `m = 2`) jointly satisfying the MINLP, local search,
   data-splitting, and `ℓ_∞`-robust optimization formulations with zero classification error.

## Main declarations

- `Papers.arxiv_2110_11382.lem1_unguarded_bigM_counterexample`: genuine BDNN counterexample to
  strict-inequality feasibility at `M₁ = d_0 r + 1`, `M_k = d_{k-1} + 1`, `λ_k = -1`.
- `Papers.arxiv_2110_11382.joint_nonvacuity_witness`: concrete 2-layer classification BDNN
  jointly inhabiting all main formulations and certifying `ℓ_∞`-adversarial invariance.

## Source correspondence

- `main_paper.tex`, Lemma 1, Equations (6) and (8), and Sections 2.1–3 (`arXiv:2110.11382v2`).
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix

public section

/-! ### Counterexample to Unguarded Strict-Inequality Big-M Constants in Lemma 1 -/

/-- Layer widths `(1, 1, 2)` for the Lemma 1 boundary counterexample. -/
@[expose] def counterexampleDims : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

/-- Boundary BDNN parameters `W^k = 1`, `λ_k = -1` for the Lemma 1 counterexample. -/
noncomputable def counterexampleParams : BDNNParams 2 counterexampleDims where
  W := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  lam := fun _ ↦ (-1 : ℝ)

/-- Unit-norm training sample `x^0 = (1)` for the Lemma 1 counterexample. -/
def counterexampleX : Fin 1 → Fin (counterexampleDims 0) → ℝ :=
  fun _ _ ↦ (1 : ℝ)

/-- Exact forward-pass layer activations for `counterexampleParams` on `counterexampleX`. -/
noncomputable def counterexampleU :
    Fin 1 → (k : Fin 2) → Fin (counterexampleDims k.succ) → ℝ :=
  fun i k ↦ bdnnLayerOut counterexampleParams (counterexampleX i) k

/-- **Boundary Counterexample for Lemma 1**:
For `K = 2`, `d = (1, 1, 2)`, `m = 1`, `r = 1`, `x^1 = (1)`, `W^1 = (1)`, `λ_1 = -1`,
`W^2 = (1, 1)^⊤`, `λ_2 = -1`, all standing assumptions of Lemma 1 hold (`‖x^1‖_2 = 1 ≤ r`,
`W^k ∈ [-1, 1]^{d_k × d_{k-1}}`, `λ_k ∈ [-1, 1]`, and `u^{1,k} = σ^k(⋯) ∈ {0, 1}^{d_k}`),
yet with the paper's constants `M₁ = d_0 r + 1 = 2` and `M₂ = d_1 + 1 = 2`, both strict
inequalities in Equations (6) (`1 < 2·1 - 1 = 1`) and (8) (`1 < 2·1 - 1 = 1`) fail. -/
theorem lem1_unguarded_bigM_counterexample :
    euclidNorm (counterexampleX 0) ≤ 1 ∧
    IsUnitBoxParams counterexampleParams ∧
    (∀ k : Fin 2, counterexampleU 0 k = bdnnLayerOut counterexampleParams (counterexampleX 0) k) ∧
    ¬ IsMINLPFeasible (1 * 1 + 1 : ℝ) (fun _ ↦ (1 + 1 : ℝ))
        counterexampleX counterexampleParams counterexampleU := by
  refine ⟨?_, ?_, fun _ ↦ rfl, ?_⟩
  · rw [euclidNorm_def, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [counterexampleX]
    simp [counterexampleDims]
  · rw [isUnitBoxParams_def]
    refine ⟨fun k j l ↦ ?_, fun k ↦ ?_⟩
    · simp [counterexampleParams]
    · simp [counterexampleParams]
  · intro hfeas
    rw [isMINLPFeasible_def] at hfeas
    obtain ⟨_, _, hfirst, _⟩ := hfeas
    have h0 : (0 : ℕ) < 2 := by norm_num
    let j0 : Fin (counterexampleDims (⟨0, h0⟩ : Fin 2).succ) :=
      ⟨0, by simp [counterexampleDims]⟩
    obtain ⟨hlt, _⟩ := hfirst h0 0 j0
    have hmul : (counterexampleParams.W ⟨0, h0⟩ *ᵥ counterexampleX 0) j0 = 1 := by
      simp [counterexampleParams, counterexampleX, Matrix.mulVec, dotProduct]
      norm_num [counterexampleDims]
    have hu0 : counterexampleU 0 ⟨0, h0⟩ j0 = 1 := by
      change bdnnLayerOut counterexampleParams (counterexampleX 0) ⟨0, h0⟩ j0 = 1
      rw [bdnnLayerOut_zero, bdnnLayerStep_apply, hmul]
      apply stepAct_of_le
      simp [counterexampleParams]
    rw [hmul, hu0] at hlt
    have hlam : counterexampleParams.lam ⟨0, h0⟩ = -1 := rfl
    rw [hlam] at hlt
    linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Layer widths `(2, 2, 2)` for the 2-layer classification witness network. -/
abbrev witnessDims : Fin 3 → ℕ := fun _ ↦ 2

/-- Identity weight matrices `W^k = I_2` and thresholds `λ_k = 1/2` for the witness network. -/
noncomputable def witnessParams : BDNNParams 2 witnessDims where
  W := fun _ ↦ Matrix.of fun j l ↦ if j.val = l.val then (1 : ℝ) else 0
  lam := fun _ ↦ (1 / 2 : ℝ)

/-- Orthonormal training samples `x^0 = (1, 0)` and `x^1 = (0, 1)`. -/
def witnessX : Fin 2 → Fin 2 → ℝ :=
  fun i l ↦ if i.val = l.val then (1 : ℝ) else 0

/-- Binary class labels `y^0 = false` and `y^1 = true`. -/
def witnessY : Fin 2 → Bool
  | 0 => false
  | 1 => true

/-- Forward-pass layer activations of `witnessParams` on `witnessX`. -/
noncomputable def witnessU :
    Fin 2 → (k : Fin 2) → Fin 2 → ℝ :=
  fun i k ↦ bdnnLayerOut witnessParams (witnessX i) k

private lemma witness_mulVec0 (i j : Fin 2) :
    (witnessParams.W ⟨0, by norm_num⟩ *ᵥ witnessX i) j = if i.val = j.val then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessParams, witnessX]

private lemma witness_layer0_eq (i j : Fin 2) :
    witnessU i ⟨0, by norm_num⟩ j = if i.val = j.val then 1 else 0 := by
  change bdnnLayerOut witnessParams (witnessX i) ⟨0, by norm_num⟩ j = _
  rw [bdnnLayerOut_zero, bdnnLayerStep_apply, witness_mulVec0]
  have hlam : witnessParams.lam ⟨0, by norm_num⟩ = 1 / 2 := rfl
  rw [hlam]
  split_ifs
  · apply stepAct_of_le; norm_num
  · apply stepAct_of_lt; norm_num

private lemma witness_mulVec1 (i j : Fin 2) :
    (witnessParams.W ⟨1, by norm_num⟩ *ᵥ witnessU i ⟨0, by norm_num⟩) j =
      if i.val = j.val then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessParams, Matrix.of_apply,
      witness_layer0_eq] <;>
    norm_num

private lemma witness_layer1_eq (i j : Fin 2) :
    witnessU i ⟨1, by norm_num⟩ j = if i.val = j.val then 1 else 0 := by
  change bdnnLayerOut witnessParams (witnessX i) ⟨1, by norm_num⟩ j = _
  rw [bdnnLayerOut_succ, bdnnLayerStep_apply]
  have hprev : bdnnLayerOut witnessParams (witnessX i) ⟨0, by norm_num⟩ =
      witnessU i ⟨0, by norm_num⟩ := rfl
  rw [hprev, witness_mulVec1]
  have hlam : witnessParams.lam ⟨1, by norm_num⟩ = 1 / 2 := rfl
  rw [hlam]
  split_ifs
  · apply stepAct_of_le; norm_num
  · apply stepAct_of_lt; norm_num

/-- **Joint Intended-Domain Non-Vacuity Witness**:
A non-degenerate 2-layer binary classification BDNN (`K = 2`, widths `[2, 2, 2]`, `m = 2`) with
ternary identity weight matrices `W^k = I_2`, thresholds `λ_k = 1/2`, linearly independent samples
`x^0 = (1, 0)` (class `0`) and `x^1 = (0, 1)` (class `1`) jointly inhabits:
- `IsTernaryParams` and `IsUnitBoxParams`,
- `IsMINLPFeasible` (Section 2.1),
- `IsValidMINLPState` (Section 2.2),
- `IsReducedMINLPFeasible` (Section 2.3),
- `IsRobustMINLPFeasible` under `ℓ_∞` perturbations of radius `1/4` (Section 3),
achieving zero training error (`bdnnEmpiricalRisk = -2`) and certified adversarial invariance. -/
theorem joint_nonvacuity_witness :
    IsTernaryParams witnessParams ∧
    IsMINLPFeasible 4 (fun _ ↦ 4) witnessX witnessParams witnessU ∧
    IsValidMINLPState 4 (fun _ ↦ 4) witnessX ⟨witnessParams, witnessU⟩ ∧
    IsReducedMINLPFeasible 4 (fun _ ↦ 4) id witnessX witnessParams witnessU ∧
    IsRobustMINLPFeasible (linftySeminorm 2) (fun _ ↦ 1 / 4) (fun _ ↦ 4) (fun _ ↦ 4)
      witnessX witnessParams witnessU ∧
    bdnnEmpiricalRisk empiricalClassificationLoss witnessX witnessY witnessParams = -2 := by
  have hbox : IsTernaryParams witnessParams := by
    rw [isTernaryParams_def]
    refine ⟨fun k j l ↦ ?_, fun k ↦ ?_⟩
    · simp only [witnessParams, Matrix.of_apply]
      split_ifs <;> simp
    · simp [witnessParams]
      norm_num
  have hminlp : IsMINLPFeasible 4 (fun _ ↦ 4) witnessX witnessParams witnessU := by
    rw [isMINLPFeasible_def]
    refine ⟨hbox.isUnitBoxParams, fun i k ↦ isBinaryVec_bdnnLayerOut _ _ _, ?_, ?_⟩
    · intro hK i j
      have hKeq : (⟨0, hK⟩ : Fin 2) = ⟨0, by norm_num⟩ := rfl
      rw [hKeq, witness_layer0_eq, witness_mulVec0]
      have hlam : witnessParams.lam ⟨0, by norm_num⟩ = 1 / 2 := rfl
      rw [hlam]
      split_ifs <;> constructor <;> norm_num
    · intro k' hk i j
      have hk0 : k' = 0 := by omega
      subst hk0
      have h1eq : (⟨1, hk⟩ : Fin 2) = ⟨1, by norm_num⟩ := rfl
      have h0eq : (⟨0, Nat.lt_of_succ_lt hk⟩ : Fin 2) = ⟨0, by norm_num⟩ := rfl
      rw [h1eq, h0eq, witness_layer1_eq, witness_mulVec1]
      have hlam : witnessParams.lam ⟨1, by norm_num⟩ = 1 / 2 := rfl
      rw [hlam]
      split_ifs <;> constructor <;> norm_num
  have hvalid : IsValidMINLPState 4 (fun _ ↦ 4) witnessX ⟨witnessParams, witnessU⟩ := by
    rw [isValidMINLPState_def]
    rw [isMINLPFeasible_def] at hminlp
    exact ⟨hminlp.1, hminlp.2.1, hminlp.2.2.1, hminlp.2.2.2⟩
  have hred : IsReducedMINLPFeasible 4 (fun _ ↦ 4) id witnessX witnessParams witnessU := by
    rw [isReducedMINLPFeasible_def]
    rw [isMINLPFeasible_def] at hminlp
    refine ⟨hminlp.1, hminlp.2.1, ?_, hminlp.2.2.2⟩
    intro hK j i hij r
    subst hij
    exact hminlp.2.2.1 hK i r
  have hrob : IsRobustMINLPFeasible (linftySeminorm 2) (fun _ ↦ 1 / 4) (fun _ ↦ 4) (fun _ ↦ 4)
      witnessX witnessParams witnessU := by
    rw [isRobustMINLPFeasible_def]
    rw [isMINLPFeasible_def] at hminlp
    refine ⟨hminlp.1, hminlp.2.1, ?_, hminlp.2.2.2⟩
    intro hK i j
    have hKeq : (⟨0, hK⟩ : Fin 2) = ⟨0, by norm_num⟩ := rfl
    rw [hKeq, witness_layer0_eq, witness_mulVec0]
    have hdn : dualNorm (linftySeminorm 2) (witnessParams.W ⟨0, by norm_num⟩ j) = 1 := by
      rw [dualNorm_linftySeminorm_eq]
      fin_cases j <;> simp [Fin.sum_univ_two, witnessParams]
    have hlam : witnessParams.lam ⟨0, by norm_num⟩ = 1 / 2 := rfl
    rw [hdn, hlam]
    split_ifs <;> constructor <;> norm_num
  have hrisk :
      bdnnEmpiricalRisk empiricalClassificationLoss witnessX witnessY witnessParams = -2 := by
    rw [bdnnEmpiricalRisk_def, Fin.sum_univ_two, bdnnEval_def, bdnnEval_def]
    simp only [witnessY, empiricalClassificationLoss_false, empiricalClassificationLoss_true]
    change (witnessU 0 ⟨1, by norm_num⟩ 1 - witnessU 0 ⟨1, by norm_num⟩ 0) +
      (witnessU 1 ⟨1, by norm_num⟩ 0 - witnessU 1 ⟨1, by norm_num⟩ 1) = -2
    simp only [witness_layer1_eq]
    norm_num
  exact ⟨hbox, hminlp, hvalid, hred, hrob, hrisk⟩

end

end Papers.arxiv_2110_11382
