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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binarized Deep Neural Networks: Core Definitions

Core definitions for Binarized Deep Neural Networks (BDNNs), binary step activation functions,
parameter domains, empirical classification and regression loss functions, and empirical risk
minimization.

## Main declarations

- `Papers.arxiv_2110_11382.stepAct`: scalar binary step activation with threshold `lam`.
- `Papers.arxiv_2110_11382.IsBinary` / `IsBinaryVec`: `{0, 1}` membership predicates.
- `Papers.arxiv_2110_11382.BDNNParams`: weight matrices and activation thresholds for a `K`-layer
  network with layer widths `d : Fin (K + 1) → ℕ`.
- `Papers.arxiv_2110_11382.bdnnLayerOut` / `bdnnEval`: forward propagation through layers `0..k`
  and full `K`-layer network evaluation.
- `Papers.arxiv_2110_11382.empiricalClassificationLoss` / `regressionSquaredLoss` /
  `bdnnEmpiricalRisk`: classification and regression loss functions and empirical risk objective.

## Source correspondence

- `main_paper.tex`, Section 2.1, Equations (1)–(4) (`arXiv:2110.11382v2`).
- See `README.md#formalization-notes` and `Papers/arxiv_2110_11382/Errata.lean` for the Big-M
  strict-inequality boundary analysis in Lemma 1.
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix

public section

/-- Binary step activation function with threshold `lam : ℝ`: returns `0` when `α < lam` and `1`
when `lam ≤ α`. -/
noncomputable def stepAct (lam α : ℝ) : ℝ :=
  if α < lam then 0 else 1

lemma stepAct_def (lam α : ℝ) : stepAct lam α = if α < lam then 0 else 1 := by
  simp [stepAct]

@[simp]
lemma stepAct_of_lt {lam α : ℝ} (h : α < lam) : stepAct lam α = 0 := by
  simp [stepAct, h]

@[simp]
lemma stepAct_of_le {lam α : ℝ} (h : lam ≤ α) : stepAct lam α = 1 := by
  simp [stepAct, not_lt.mpr h]

lemma stepAct_eq_zero_iff {lam α : ℝ} : stepAct lam α = 0 ↔ α < lam := by
  rw [stepAct_def]
  split_ifs with h <;> simp [h]

lemma stepAct_eq_one_iff {lam α : ℝ} : stepAct lam α = 1 ↔ lam ≤ α := by
  rw [stepAct_def]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- A real scalar `u` is binary if `u = 0` or `u = 1`. -/
def IsBinary (u : ℝ) : Prop :=
  u = 0 ∨ u = 1

lemma isBinary_def (u : ℝ) : IsBinary u ↔ u = 0 ∨ u = 1 := Iff.rfl

@[simp]
lemma isBinary_zero : IsBinary 0 := Or.inl rfl

@[simp]
lemma isBinary_one : IsBinary 1 := Or.inr rfl

@[simp]
lemma isBinary_stepAct (lam α : ℝ) : IsBinary (stepAct lam α) := by
  rw [stepAct_def]
  split_ifs <;> simp

lemma IsBinary.zero_le {u : ℝ} (hu : IsBinary u) : 0 ≤ u := by
  rcases hu with rfl | rfl <;> norm_num

lemma IsBinary.le_one {u : ℝ} (hu : IsBinary u) : u ≤ 1 := by
  rcases hu with rfl | rfl <;> norm_num

/-- A vector `u : Fin m → ℝ` is binary if every entry lies in `{0, 1}`. -/
def IsBinaryVec {m : ℕ} (u : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, IsBinary (u j)

lemma isBinaryVec_def {m : ℕ} (u : Fin m → ℝ) : IsBinaryVec u ↔ ∀ j : Fin m, IsBinary (u j) :=
  Iff.rfl

@[simp]
lemma isBinaryVec_zero (m : ℕ) : IsBinaryVec (0 : Fin m → ℝ) := fun _ ↦ isBinary_zero

@[simp]
lemma isBinaryVec_one (m : ℕ) : IsBinaryVec (fun _ : Fin m ↦ (1 : ℝ)) := fun _ ↦ isBinary_one

/-- Convert a boolean vector into a `{0, 1}`-valued real vector. -/
def boolVecToReal {m : ℕ} (b : Fin m → Bool) : Fin m → ℝ :=
  fun j ↦ if b j then 1 else 0

lemma boolVecToReal_def {m : ℕ} (b : Fin m → Bool) :
    boolVecToReal b = fun j ↦ if b j then 1 else 0 := by
  ext j
  simp [boolVecToReal]

@[simp]
lemma boolVecToReal_apply {m : ℕ} (b : Fin m → Bool) (j : Fin m) :
    boolVecToReal b j = if b j then 1 else 0 := by
  simp [boolVecToReal]

@[simp]
lemma isBinaryVec_boolVecToReal {m : ℕ} (b : Fin m → Bool) :
    IsBinaryVec (boolVecToReal b) := by
  intro j
  rw [boolVecToReal_apply]
  split_ifs <;> simp

/-- Convert a real vector into a boolean vector by testing equality with `1`. -/
noncomputable def realVecToBool {m : ℕ} (u : Fin m → ℝ) : Fin m → Bool :=
  fun j ↦ decide (u j = 1)

lemma realVecToBool_def {m : ℕ} (u : Fin m → ℝ) :
    realVecToBool u = fun j ↦ decide (u j = 1) := by
  ext j
  simp [realVecToBool]

@[simp]
lemma boolVecToReal_realVecToBool {m : ℕ} {u : Fin m → ℝ} (hu : IsBinaryVec u) :
    boolVecToReal (realVecToBool u) = u := by
  ext j
  rw [boolVecToReal_apply, realVecToBool_def]
  rcases hu j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Parameters `(W, lam)` of a `K`-layer Binarized Deep Neural Network with layer widths
`d : Fin (K + 1) → ℕ`, where layer `k : Fin K` maps `ℝ^(d k.castSucc)` to `ℝ^(d k.succ)`. -/
structure BDNNParams (K : ℕ) (d : Fin (K + 1) → ℕ) where
  /-- Weight matrix `W^k ∈ ℝ^{d_{k+1} × d_k}` for each layer `k`. -/
  W : (k : Fin K) → Matrix (Fin (d k.succ)) (Fin (d k.castSucc)) ℝ
  /-- Activation threshold `λ_k ∈ ℝ` for each layer `k`. -/
  lam : Fin K → ℝ

/-- Parameter constraint requiring all weights and thresholds to lie in `[-1, 1]`. -/
def IsUnitBoxParams {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) : Prop :=
  (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
    P.W k j l ∈ Set.Icc (-1 : ℝ) 1) ∧
  (∀ k : Fin K, P.lam k ∈ Set.Icc (-1 : ℝ) 1)

lemma isUnitBoxParams_def {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) :
    IsUnitBoxParams P ↔
      (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
        P.W k j l ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k : Fin K, P.lam k ∈ Set.Icc (-1 : ℝ) 1) :=
  Iff.rfl

/-- Parameter constraint requiring weights to be ternary `{-1, 0, 1}` and thresholds in
`[-1, 1]`. -/
def IsTernaryParams {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) : Prop :=
  (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
    P.W k j l = -1 ∨ P.W k j l = 0 ∨ P.W k j l = 1) ∧
  (∀ k : Fin K, P.lam k ∈ Set.Icc (-1 : ℝ) 1)

lemma isTernaryParams_def {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) :
    IsTernaryParams P ↔
      (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
        P.W k j l = -1 ∨ P.W k j l = 0 ∨ P.W k j l = 1) ∧
      (∀ k : Fin K, P.lam k ∈ Set.Icc (-1 : ℝ) 1) :=
  Iff.rfl

lemma IsTernaryParams.isUnitBoxParams {K : ℕ} {d : Fin (K + 1) → ℕ} {P : BDNNParams K d}
    (hP : IsTernaryParams P) : IsUnitBoxParams P := by
  refine ⟨fun k j l ↦ ?_, hP.2⟩
  rcases hP.1 k j l with h | h | h <;> simp [h]

/-- Single layer forward map `h ↦ σ^k(W^k h)`. -/
noncomputable def bdnnLayerStep {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (h : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ stepAct lam ((W *ᵥ h) j)

lemma bdnnLayerStep_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : Fin n → ℝ) :
    bdnnLayerStep W lam h = fun j ↦ stepAct lam ((W *ᵥ h) j) := by
  ext j
  simp [bdnnLayerStep]

@[simp]
lemma bdnnLayerStep_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : Fin n → ℝ)
    (j : Fin m) : bdnnLayerStep W lam h j = stepAct lam ((W *ᵥ h) j) := by
  simp [bdnnLayerStep]

@[simp]
lemma isBinaryVec_bdnnLayerStep {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (h : Fin n → ℝ) : IsBinaryVec (bdnnLayerStep W lam h) :=
  fun _ ↦ isBinary_stepAct _ _

/-- Positive scalar rescaling of a weight matrix and threshold leaves `bdnnLayerStep` unchanged. -/
lemma bdnnLayerStep_smul {m n : ℕ} {c : ℝ} (hc : 0 < c) (W : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : Fin n → ℝ) :
    bdnnLayerStep (c • W) (c * lam) h = bdnnLayerStep W lam h := by
  ext j
  rw [bdnnLayerStep_apply, bdnnLayerStep_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    stepAct_def, stepAct_def]
  have hlt : c * (W *ᵥ h) j < c * lam ↔ (W *ᵥ h) j < lam :=
    mul_lt_mul_iff_right₀ hc
  by_cases h1 : c * (W *ᵥ h) j < c * lam
  · simp [h1, hlt.mp h1]
  · have h2 : ¬(W *ᵥ h) j < lam := fun h2 ↦ h1 (hlt.mpr h2)
    simp [h1, h2]

/-- Activation output of layer `k : Fin K` when evaluating `P` on input `x : Fin (d 0) → ℝ`. -/
noncomputable def bdnnLayerOut {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) : (k : Fin K) → Fin (d k.succ) → ℝ
  | ⟨0, hK⟩ => bdnnLayerStep (P.W ⟨0, hK⟩) (P.lam ⟨0, hK⟩) x
  | ⟨k + 1, hK⟩ =>
      bdnnLayerStep (P.W ⟨k + 1, hK⟩) (P.lam ⟨k + 1, hK⟩)
        (bdnnLayerOut P x ⟨k, Nat.lt_of_succ_lt hK⟩)

@[simp]
lemma bdnnLayerOut_zero {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) (hK : 0 < K) :
    bdnnLayerOut P x ⟨0, hK⟩ = bdnnLayerStep (P.W ⟨0, hK⟩) (P.lam ⟨0, hK⟩) x := by
  simp [bdnnLayerOut]

@[simp]
lemma bdnnLayerOut_succ {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) (k : ℕ) (hk : k + 1 < K) :
    bdnnLayerOut P x ⟨k + 1, hk⟩ =
      bdnnLayerStep (P.W ⟨k + 1, hk⟩) (P.lam ⟨k + 1, hk⟩)
        (bdnnLayerOut P x ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp [bdnnLayerOut]

@[simp]
lemma isBinaryVec_bdnnLayerOut {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) (k : Fin K) : IsBinaryVec (bdnnLayerOut P x k) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      rw [bdnnLayerOut_zero]
      exact isBinaryVec_bdnnLayerStep _ _ _
  | succ k _ =>
      rw [bdnnLayerOut_succ]
      exact isBinaryVec_bdnnLayerStep _ _ _

/-- Full output vector `f(x) ∈ ℝ^{d_K}` of a `K`-layer BDNN (`K ≥ 1`). -/
noncomputable def bdnnEval {K : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) : Fin (d (Fin.last K)) → ℝ :=
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hlast : (⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ : Fin K).succ = Fin.last K := by
    ext
    simp [Nat.sub_add_cancel hK]
  hlast ▸ bdnnLayerOut P x ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩

lemma bdnnEval_def {K : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) :
    bdnnEval P x =
      (by
        have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
        ext
        simp [Nat.sub_add_cancel hK] :
        (⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩ :
          Fin K).succ = Fin.last K) ▸
      bdnnLayerOut P x ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩ := by
  simp [bdnnEval]

/-- Empirical binary classification error `ℓ(y, z) = (2y - 1) z_0 + (1 - 2y) z_1` for
`y ∈ {false, true}` and `z ∈ ℝ^2` (Equation (4)). -/
def empiricalClassificationLoss (y : Bool) (z : Fin 2 → ℝ) : ℝ :=
  let yr : ℝ := if y then 1 else 0
  (2 * yr - 1) * z 0 + (1 - 2 * yr) * z 1

lemma empiricalClassificationLoss_def (y : Bool) (z : Fin 2 → ℝ) :
    empiricalClassificationLoss y z =
      (2 * (if y then (1 : ℝ) else 0) - 1) * z 0 +
      (1 - 2 * (if y then (1 : ℝ) else 0)) * z 1 := by
  simp [empiricalClassificationLoss]

@[simp]
lemma empiricalClassificationLoss_false (z : Fin 2 → ℝ) :
    empiricalClassificationLoss false z = z 1 - z 0 := by
  simp [empiricalClassificationLoss]
  ring

@[simp]
lemma empiricalClassificationLoss_true (z : Fin 2 → ℝ) :
    empiricalClassificationLoss true z = z 0 - z 1 := by
  simp [empiricalClassificationLoss]
  ring

/-- On binary output vectors `z ∈ {0, 1}^2`, `empiricalClassificationLoss y z ≥ -1`, with equality
iff `z = (1, 0)` when `y = false` and `z = (0, 1)` when `y = true`. -/
theorem neg_one_le_empiricalClassificationLoss {y : Bool} {z : Fin 2 → ℝ}
    (hz : IsBinaryVec z) : -1 ≤ empiricalClassificationLoss y z := by
  rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> cases y <;> simp [h0, h1]

theorem empiricalClassificationLoss_eq_neg_one_iff {y : Bool} {z : Fin 2 → ℝ}
    (hz : IsBinaryVec z) :
    empiricalClassificationLoss y z = -1 ↔
      (y = false ∧ z 0 = 1 ∧ z 1 = 0) ∨ (y = true ∧ z 0 = 0 ∧ z 1 = 1) := by
  rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> cases y <;>
    simp [h0, h1] <;> norm_num

/-- Predicted class index in `Fin 2` maximizing `z_j` (breaking ties toward class `0`). -/
noncomputable def predictedClass (z : Fin 2 → ℝ) : Fin 2 :=
  if z 1 ≤ z 0 then 0 else 1

lemma predictedClass_def (z : Fin 2 → ℝ) :
    predictedClass z = if z 1 ≤ z 0 then 0 else 1 := by
  simp [predictedClass]

/-- Regression squared error loss `ℓ_r(y, z) = (y - z)^2`. -/
def regressionSquaredLoss (y z : ℝ) : ℝ :=
  (y - z) ^ 2

lemma regressionSquaredLoss_def (y z : ℝ) : regressionSquaredLoss y z = (y - z) ^ 2 := by
  simp [regressionSquaredLoss]

/-- Empirical risk objective `∑_{i=1}^m ℓ(y^i, f(x^i))` (Equation (3)). -/
noncomputable def bdnnEmpiricalRisk {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (y : Fin m → Bool) (P : BDNNParams K d) : ℝ :=
  ∑ i : Fin m, ℓ (y i) (bdnnEval P (x i))

lemma bdnnEmpiricalRisk_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (y : Fin m → Bool) (P : BDNNParams K d) :
    bdnnEmpiricalRisk ℓ x y P = ∑ i : Fin m, ℓ (y i) (bdnnEval P (x i)) := by
  simp [bdnnEmpiricalRisk]

/-- Euclidean norm of a coordinate vector `v : Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖

lemma euclidNorm_def {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v = ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ := by
  simp [euclidNorm]

lemma abs_apply_le_euclidNorm {n : ℕ} (v : Fin n → ℝ) (l : Fin n) :
    |v l| ≤ euclidNorm v := by
  rw [euclidNorm_def]
  have h := PiLp.norm_apply_le ((WithLp.equiv 2 (Fin n → ℝ)).symm v) l
  simpa [Real.norm_eq_abs] using h

end

end Papers.arxiv_2110_11382
