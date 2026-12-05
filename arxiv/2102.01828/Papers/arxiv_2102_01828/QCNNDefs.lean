module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.TreeTensorNetworkDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: QCNN Ansatz Definitions, Block Routing, and Sublayer Peeling

Formalizes the `O(log n)`-depth Quantum Convolutional Neural Network (QCNN) ansatz (`eq-gao43`,
`main.tex:641-687, 1084-1111`), its 2-qubit Assumption-1 convolutional/pooling block
`qcnnBlockPQC` satisfying the exact `≥ 1/8` routing bound (`eq:QCNN-analysis`, `main.tex:665`),
the nonnegative input functional `tildeI_QCNN ≥ 0` (`main.tex:677-680`, which evaluates to `1/2`
on `|0⋯0⟩⟨0⋯0|` for every single-`v₂` tuple), **Theorem 7** (`qcnn_variance_lower_bound`,
`main.tex:670-681`) with explicit `Ω(1 / n⁹)` lower bound for every parameter strictly before the
final root `R_X` gate, and the compiling boundary counterexample
`qcnn_final_rotX_pauliX_variance_zero` showing that the final `R_X` gate commutes with `H = X`.

## Main definitions

* `qcnnVecWeight`, `qcnnRep`, `tildeI_QCNN`: QCNN `{v₁₃, v₂, v₁₃⁻}` basis weights (in the
  `R_X` basis `{I, (Y+Z)/2, X}`) and input functional.
* `qcnnBlockPQC`, `qcnnBlockOp`, `qcnnDiffBlockOp`: 2-qubit Assumption-1 QCNN block and its
  diagonal Pauli pullback operators.
* `QCNNBlockSpec`, `qcnnLayerSublayers`, `qcnnAllSublayers`, `qcnnPQC`: concrete `n = 2^d`-qubit,
  `d`-layer QCNN ansatz (`3d - 1` pairwise-disjoint sublayers + root `R_X, R_Z, R_X`).

## Main results

* `tildeI_QCNN_nonneg`, `tildeI_QCNN_pos_exists`, `tildeI_QCNN_pureStateZero_single`.
* `qcnnBlockOp_route`, `qcnnDiffBlockOp_route`: exact `≥ 1/8` single-`v₂` routing
  (`eq:QCNN-analysis`).
* `qcnnPQC_isAssumptionOne`, `qcnnPQC_distinctParams`.
* `qcnn_variance_lower_bound`: **Theorem 7** (`main.tex:670-681`).
* `qcnn_final_rotX_pauliX_variance_zero`: boundary witness for the final `R_X` gate at `H = X`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Part 1: QCNN Basis Weights and Input Functional `tildeI_QCNN` -/

/-- Single-qubit Pauli weight for QCNN in the `R_X` basis:
`0 ↦ v₁₃ = I`, `1 ↦ v₂ = (Y + Z)/2`, `2 ↦ v₁₃⁻ = X`. -/
@[expose] noncomputable def qcnnVecWeight : Fin 3 → Fin 4 → ℝ
  | 0, 0 => 1
  | 1, 2 => 1 / 2
  | 1, 3 => 1 / 2
  | 2, 1 => 1
  | _, _ => 0

/-- Evaluation of `qcnnVecWeight` on basis label `0` (`v₁₃ = I`). -/
@[simp] theorem qcnnVecWeight_zero (b : Fin 4) :
    qcnnVecWeight 0 b = if b = 0 then 1 else 0 := by
  fin_cases b <;> rfl

/-- Evaluation of `qcnnVecWeight` on basis label `1` (`v₂ = (Y + Z)/2`). -/
@[simp] theorem qcnnVecWeight_one (b : Fin 4) :
    qcnnVecWeight 1 b = if b = 2 ∨ b = 3 then 1 / 2 else 0 := by
  fin_cases b <;> rfl

/-- Evaluation of `qcnnVecWeight` on basis label `2` (`v₁₃⁻ = X`). -/
@[simp] theorem qcnnVecWeight_two (b : Fin 4) :
    qcnnVecWeight 2 b = if b = 1 then 1 else 0 := by
  fin_cases b <;> rfl

/-- Canonical Pauli representative of each QCNN basis label (`0 ↦ I`, `1 ↦ Y`, `2 ↦ X`). -/
@[expose] def qcnnRep : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1

/-- QCNN input-state functional `tildeI_QCNN ρ u` (`main.tex:677-680`), expanded as a nonnegative
sum of squared Pauli expectations. -/
@[expose] noncomputable def tildeI_QCNN {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : Fin n → Fin 3) : ℝ :=
  ∑ p : Fin n → Fin 4, (∏ i : Fin n, qcnnVecWeight (u i) (p i)) * (pauliExpect ρ p) ^ 2

/-- `tildeI_QCNN ρ u ≥ 0` for every state `ρ` and every tuple `u : Fin n → Fin 3`
(`main.tex:669, 1092`). -/
theorem tildeI_QCNN_nonneg {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : Fin n → Fin 3) : 0 ≤ tildeI_QCNN ρ u := by
  have hw_nn : ∀ a : Fin 3, ∀ b : Fin 4, 0 ≤ qcnnVecWeight a b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [qcnnVecWeight]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw_nn (u i) (p i)) (sq_nonneg _)

/-- For every `n : ℕ` and every `u : Fin n → Fin 3`, there exists a valid density matrix `ρ` with
`tildeI_QCNN ρ u > 0`. -/
theorem tildeI_QCNN_pos_exists {n : ℕ} (u : Fin n → Fin 3) :
    ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsDensityMatrix ρ ∧ 0 < tildeI_QCNN ρ u := by
  let p₀ : Fin n → Fin 4 := fun i => qcnnRep (u i)
  refine ⟨pauliState n p₀, pauliState_isDensityMatrix n p₀, ?_⟩
  unfold tildeI_QCNN
  have hterm : 0 < (∏ i : Fin n,
    qcnnVecWeight (u i) (p₀ i)) * (pauliExpect (pauliState n p₀) p₀) ^ 2 := by
    rw [pauliExpect_pauliState]; simp only [or_true, ↓reduceIte, one_pow, mul_one]
    refine Finset.prod_pos fun i _ => ?_
    simp only [p₀]; generalize u i = a; fin_cases a <;> simp [qcnnRep, qcnnVecWeight]
  have hnn : ∀ p : Fin n → Fin 4,
      0 ≤ (∏ i : Fin n, qcnnVecWeight (u i) (p i)) * (pauliExpect (pauliState n p₀) p) ^ 2 := by
    intro p; refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (sq_nonneg _)
    generalize u i = a, p i = b; fin_cases a <;> fin_cases b <;> simp [qcnnVecWeight]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun p _ => hnn p) (Finset.mem_univ p₀))

/-- On the computational basis state `|0⋯0⟩⟨0⋯0|`, every single-`v₂` tuple `Function.update 0 q 1`
satisfies `tildeI_QCNN (pureStateZero n) (Function.update 0 q 1) = 1 / 2` (constant `Ω(1)`,
confirming the absence of barren plateaus in Theorem 7). -/
theorem tildeI_QCNN_pureStateZero_single {n : ℕ} (q : Fin n) :
    tildeI_QCNN (pureStateZero n) (Function.update 0 q 1) = 1 / 2 := by
  unfold tildeI_QCNN
  let pZ : Fin n → Fin 4 := Function.update 0 q 3
  rw [Finset.sum_eq_single pZ]
  · have hprod :
        (∏ i : Fin n, qcnnVecWeight (Function.update (0 : Fin n →
          Fin 3) q 1 i) (pZ i)) = 1 / 2 := by
      rw [Finset.prod_eq_single q]
      · simp [pZ, qcnnVecWeight]
      · intro i _ hiq; simp [pZ, hiq, qcnnVecWeight]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexp : pauliExpect (pureStateZero n) pZ = 1 := by
      rw [pauliExpect_pureStateZero]
      have hall : ∀ i : Fin n, pZ i = 0 ∨ pZ i = 3 := fun i => by
        by_cases hi : i = q
        · subst hi; right; simp [pZ]
        · left; simp [pZ, hi]
      simp [hall]
    rw [hprod, hexp]; norm_num
  · intro p _ hpZ
    by_cases hother : ∀ i : Fin n, i ≠ q → p i = 0
    · have hne3 : p q ≠ 3 := fun h3 => hpZ (funext fun i => by
        by_cases hi : i = q
        · subst hi; simp [pZ, h3]
        · simp [pZ, hi, hother i hi])
      by_cases h2 : p q = 2
      · have hexp0 : pauliExpect (pureStateZero n) p = 0 := by
          rw [pauliExpect_pureStateZero]
          have hnot : ¬∀ i : Fin n, p i = 0 ∨ p i = 3 := fun hall => by
            rcases hall q with h0 | h3
            · simp [h2] at h0
            · simp [h2] at h3
          simp [hnot]
        rw [hexp0]; ring
      · have hprod0 :
            (∏ i : Fin n, qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (p i)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
          simp only [Function.update_self]
          generalize p q = c at hne3 h2; fin_cases c <;> simp [qcnnVecWeight] at hne3 h2 ⊢
        rw [hprod0, zero_mul]
    · push Not at hother; rcases hother with ⟨i, hiq, hpi⟩
      have hprod0 :
          (∏ j : Fin n, qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 j) (p j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [Function.update_of_ne hiq, Pi.zero_apply]
        generalize p i = c at hpi; fin_cases c <;> simp [qcnnVecWeight] at hpi ⊢
      rw [hprod0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: 2-Qubit QCNN Block and Exact `≥ 1/8` Single-`v₂` Routing (`eq:QCNN-analysis`) -/

/-- Single-`v₂` diagonal Pauli weight concentrated on wire `q : Fin n` (`v₂ = (Y + Z)/2` on `q`,
`v₁₃ = I` on all other wires). -/
@[expose] noncomputable def qcnnSingleWeight {n : ℕ} (q : Fin n) (p : Fin n → Fin 4) : ℝ :=
  ∏ i : Fin n, qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (p i)

/-- Every single-`v₂` QCNN Pauli weight is nonnegative. -/
theorem qcnnSingleWeight_nonneg {n : ℕ} (q : Fin n) (p : Fin n → Fin 4) :
    0 ≤ qcnnSingleWeight q p :=
  Finset.prod_nonneg fun i _ => by
    generalize Function.update (0 : Fin n → Fin 3) q 1 i = a, p i = b
    fin_cases a <;> fin_cases b <;> simp

/-- Pointwise evaluation of `qcnnSingleWeight q p`: nonzero iff all wires besides `q` carry `I`. -/
theorem qcnnSingleWeight_eq_ite {n : ℕ} (q : Fin n) (p : Fin n → Fin 4) :
    qcnnSingleWeight q p =
      if ∀ i : Fin n, i ≠ q → p i = 0 then qcnnVecWeight 1 (p q) else 0 := by
  unfold qcnnSingleWeight
  by_cases hall : ∀ i : Fin n, i ≠ q → p i = 0
  · simp only [iff_true_intro hall, ↓reduceIte]
    rw [Finset.prod_eq_single q]
    · simp
    · intro i _ hiq; simp [hiq, hall i hiq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [iff_false_intro hall, ↓reduceIte]
    push Not at hall; rcases hall with ⟨i, hiq, hpi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Function.update_of_ne hiq, Pi.zero_apply]
    generalize p i = c at hpi; fin_cases c <;> simp at hpi ⊢

/-- Expansion of `tildeI_QCNN` on a single-`v₂` tuple `Function.update 0 q 1`. -/
theorem tildeI_QCNN_single {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (q : Fin n) :
    tildeI_QCNN ρ (Function.update 0 q 1) =
      ∑ p : Fin n → Fin 4, qcnnSingleWeight q p * (pauliExpect ρ p) ^ 2 := rfl

/-- 2-qubit Assumption-1 QCNN convolutional/pooling block on distinct qubits `(a, b)`:
`R_X(p0)_a, R_X(p1)_b, CZ(a, b), R_X(p2)_a, R_X(p3)_b, CZ(a, b)`. -/
noncomputable def qcnnBlockPQC {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 : Fin m) : PQC n m :=
  RotAxis.X.gadget a p0 ++ RotAxis.X.gadget b p1 ++ czGadget a b hab ++
  RotAxis.X.gadget a p2 ++ RotAxis.X.gadget b p3 ++ czGadget a b hab

/-- Every gate in `qcnnBlockPQC` satisfies Assumption 1(1). -/
theorem qcnnBlockPQC_isAssumptionOne {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 : Fin m) : (qcnnBlockPQC a b hab p0 p1 p2 p3).IsAssumptionOne := by
  have hcz : (czGadget (m := m) a b hab).IsAssumptionOne := czGadget_isAssumptionOne a b hab
  have hrx : ∀ (q : Fin n) (k : Fin m), (RotAxis.X.gadget q k).IsAssumptionOne := fun q k => by
    rw [RotAxis.gadget_X, PQC.isAssumptionOne_iff]; intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact ParameterizedGate.isAssumptionOne_rotX _ _
  simp only [qcnnBlockPQC, PQC.isAssumptionOne_append]
  exact ⟨⟨⟨⟨⟨hrx a p0, hrx b p1⟩, hcz⟩, hrx a p2⟩, hrx b p3⟩, hcz⟩

private theorem qcnnBlockPQC_paramCount {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 j : Fin m) :
    (qcnnBlockPQC a b hab p0 p1 p2 p3).paramCount j =
      (if j = p0 then 1 else 0) + (if j = p1 then 1 else 0) +
      (if j = p2 then 1 else 0) + (if j = p3 then 1 else 0) := by
  simp only [qcnnBlockPQC, PQC.paramCount_append, RotAxis.gadget_paramCount,
    czGadget_paramCount, add_zero]

/-- Exact diagonal Pauli pullback of `qcnnBlockPQC` (all 4 `R_X` gates averaged). -/
noncomputable def qcnnBlockOp {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b
    (diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b w)))))

/-- Exact differentiated diagonal Pauli pullback of `qcnnBlockPQC` at slot `s : Fin 4`. -/
noncomputable def qcnnDiffBlockOp {n : ℕ} (a b : Fin n) (s : Fin 4) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  match s with
  | 0 => diagDerivRot .X a (diagAvgRot .X b (diagCzPullback a b
      (diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b w)))))
  | 1 => diagAvgRot .X a (diagDerivRot .X b (diagCzPullback a b
      (diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b w)))))
  | 2 => diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b
      (diagDerivRot .X a (diagAvgRot .X b (diagCzPullback a b w)))))
  | 3 => diagAvgRot .X a (diagAvgRot .X b (diagCzPullback a b
      (diagAvgRot .X a (diagDerivRot .X b (diagCzPullback a b w)))))

private theorem diagAvgRot_mono {n : ℕ} (ax : RotAxis) (q : Fin n)
    {u v : (Fin n → Fin 4) → ℝ} (h : ∀ p, u p ≤ v p) (p : Fin n → Fin 4) :
    diagAvgRot ax q u p ≤ diagAvgRot ax q v p := by
  rw [diagAvgRot_apply, diagAvgRot_apply]; split_ifs
  · exact h p
  · linarith [h p, h (Function.update p q (ax.partner (p q)))]

private theorem diagDerivRot_mono {n : ℕ} (ax : RotAxis) (q : Fin n)
    {u v : (Fin n → Fin 4) → ℝ} (h : ∀ p, u p ≤ v p) (p : Fin n → Fin 4) :
    diagDerivRot ax q u p ≤ diagDerivRot ax q v p := by
  rw [diagDerivRot_apply, diagDerivRot_apply]; split_ifs
  · exact le_rfl
  · linarith [h p, h (Function.update p q (ax.partner (p q)))]

private theorem diagCzPullback_mono {n : ℕ} (a b : Fin n)
    {u v : (Fin n → Fin 4) → ℝ} (h : ∀ p, u p ≤ v p) (p : Fin n → Fin 4) :
    diagCzPullback a b u p ≤ diagCzPullback a b v p := by
  rw [diagCzPullback_apply, diagCzPullback_apply]; exact h _

private theorem qcnnBlockOp_mono {n : ℕ} (a b : Fin n)
    {u v : (Fin n → Fin 4) → ℝ} (h : ∀ p, u p ≤ v p) (p : Fin n → Fin 4) :
    qcnnBlockOp a b u p ≤ qcnnBlockOp a b v p :=
  diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b
    (diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b h))))) p

private theorem qcnnDiffBlockOp_mono {n : ℕ} (a b : Fin n) (s : Fin 4)
    {u v : (Fin n → Fin 4) → ℝ} (h : ∀ p, u p ≤ v p) (p : Fin n → Fin 4) :
    qcnnDiffBlockOp a b s u p ≤ qcnnDiffBlockOp a b s v p := by
  fin_cases s
  · exact diagDerivRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b
      (diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b h))))) p
  · exact diagAvgRot_mono .X a (diagDerivRot_mono .X b (diagCzPullback_mono a b
      (diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b h))))) p
  · exact diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b
      (diagDerivRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b h))))) p
  · exact diagAvgRot_mono .X a (diagAvgRot_mono .X b (diagCzPullback_mono a b
      (diagAvgRot_mono .X a (diagDerivRot_mono .X b (diagCzPullback_mono a b h))))) p

private theorem qcnnBlockOp_smul {n : ℕ} (a b : Fin n) (c : ℝ) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    qcnnBlockOp a b (fun q => c * w q) p = c * qcnnBlockOp a b w p := by
  have havg : ∀ (q : Fin n) (f : (Fin n → Fin 4) → ℝ),
      diagAvgRot .X q (fun r => c * f r) = fun r => c * diagAvgRot .X q f r := by
    intro q f; funext r; simp only [diagAvgRot_apply]; split_ifs <;> ring
  have hcz : ∀ (f : (Fin n → Fin 4) → ℝ),
      diagCzPullback a b (fun r => c * f r) = fun r => c * diagCzPullback a b f r := by
    intro f; funext r; simp only [diagCzPullback_apply]
  unfold qcnnBlockOp; rw [hcz, havg, havg, hcz, havg, havg]

private theorem qcnnDiffBlockOp_smul {n : ℕ} (a b : Fin n) (s : Fin 4) (c : ℝ)
    (w : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4) :
    qcnnDiffBlockOp a b s (fun q => c * w q) p = c * qcnnDiffBlockOp a b s w p := by
  have havg : ∀ (q : Fin n) (f : (Fin n → Fin 4) → ℝ),
      diagAvgRot .X q (fun r => c * f r) = fun r => c * diagAvgRot .X q f r := by
    intro q f; funext r; simp only [diagAvgRot_apply]; split_ifs <;> ring
  have hder : ∀ (q : Fin n) (f : (Fin n → Fin 4) → ℝ),
      diagDerivRot .X q (fun r => c * f r) = fun r => c * diagDerivRot .X q f r := by
    intro q f; funext r; simp only [diagDerivRot_apply]; split_ifs <;> ring
  have hcz : ∀ (f : (Fin n → Fin 4) → ℝ),
      diagCzPullback a b (fun r => c * f r) = fun r => c * diagCzPullback a b f r := by
    intro f; funext r; simp only [diagCzPullback_apply]
  unfold qcnnDiffBlockOp; fin_cases s <;> simp only [hcz, havg, hder]

/-- Pure 2-qubit integer-scaled transition table (`16`-scaled) for `qcnnBlockOp` and
`qcnnDiffBlockOp`, enabling instant kernel `decide` verification of `eq:QCNN-analysis`! -/
private def qcnnStepAvgZ (onFirst : Bool) (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  if onFirst then
    if u = 0 ∨ u = 1 then 2 * g u v else g u v + g (RotAxis.X.partner u) v
  else
    if v = 0 ∨ v = 1 then 2 * g u v else g u v + g u (RotAxis.X.partner v)

private def qcnnStepDerZ (onFirst : Bool) (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  if onFirst then
    if u = 0 ∨ u = 1 then 0 else g u v + g (RotAxis.X.partner u) v
  else
    if v = 0 ∨ v = 1 then 0 else g u v + g u (RotAxis.X.partner v)

private def qcnnStepCzZ (g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  g (czPerm (u, v)).1 (czPerm (u, v)).2

private def qcnnInitZ (onFirst : Bool) (u v : Fin 4) : ℤ :=
  if onFirst then
    if (u = 2 ∨ u = 3) ∧ v = 0 then 1 else 0
  else
    if u = 0 ∧ (v = 2 ∨ v = 3) then 1 else 0

private def qcnnBlockZ (inFirst : Bool) : Fin 4 → Fin 4 → ℤ :=
  qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ
    (qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ (qcnnInitZ inFirst))))))

private def qcnnDiffBlockZ (s : Fin 4) (inFirst : Bool) : Fin 4 → Fin 4 → ℤ :=
  match s with
  | 0 => qcnnStepDerZ true (qcnnStepAvgZ false (qcnnStepCzZ
      (qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ (qcnnInitZ inFirst))))))
  | 1 => qcnnStepAvgZ true (qcnnStepDerZ false (qcnnStepCzZ
      (qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ (qcnnInitZ inFirst))))))
  | 2 => qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ
      (qcnnStepDerZ true (qcnnStepAvgZ false (qcnnStepCzZ (qcnnInitZ inFirst))))))
  | 3 => qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ
      (qcnnStepAvgZ true (qcnnStepDerZ false (qcnnStepCzZ (qcnnInitZ inFirst))))))

/-- Exact integer-verified `≥ 1/8` routing (`2 * init ≤ 16 * block`) for `qcnnBlockOp`! -/
private theorem qcnnBlockZ_ge :
    ∀ (inFirst outFirst : Bool) (u v : Fin 4),
      2 * qcnnInitZ outFirst u v ≤ qcnnBlockZ inFirst u v := by
  decide

/-- Exact integer-verified `≥ 1/8` routing for `qcnnDiffBlockOp`: slots `0, 2` route to wire `a`
(`true`), slots `1, 3` route to wire `b` (`false`), both with coefficient `≥ 1/8`! -/
private theorem qcnnDiffBlockZ_ge :
    ∀ (s : Fin 4) (inFirst : Bool) (u v : Fin 4),
      2 * qcnnInitZ (s = 0 ∨ s = 2) u v ≤ qcnnDiffBlockZ s inFirst u v := by
  decide

/-- Helper factoring `qcnnSingleWeight` into outside-`{a, b}` wires × `(a, b)` wires. -/
private theorem qcnnSingleWeight_split {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (q : Fin n) (hq : q = a ∨ q = b) (p : Fin n → Fin 4) :
    qcnnSingleWeight q p =
      (∏ i : Fin n, if i = a ∨ i = b then 1 else qcnnVecWeight 0 (p i)) *
        ((qcnnInitZ (decide (q = a)) (p a) (p b) : ℝ) / 2) := by
  unfold qcnnSingleWeight
  have hmem2 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ hmem2,
    ← Finset.mul_prod_erase Finset.univ (fun i => if i = a ∨
      i = b then (1 : ℝ) else qcnnVecWeight 0 (p i))
      (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a)
      (fun i => if i = a ∨ i = b then (1 : ℝ) else qcnnVecWeight 0 (p i)) hmem2]
  simp only [true_or, or_true, ↓reduceIte, one_mul]
  have hrest :
      (∏ i ∈ (Finset.univ.erase a).erase b,
        qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (p i)) =
      ∏ i ∈ (Finset.univ.erase a).erase b,
        if i = a ∨ i = b then 1 else qcnnVecWeight 0 (p i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hiq : i ≠ q := by rcases hq with rfl | rfl <;> assumption
    simp [hia, hib, hiq]
  rw [hrest, ← mul_assoc, mul_comm (qcnnVecWeight _ (p a) * qcnnVecWeight _ (p b))]
  congr 1
  rcases hq with rfl | rfl
  · simp only [Function.update_self, Function.update_of_ne hab.symm, Pi.zero_apply, decide_true]
    generalize p q = u, p b = v
    fin_cases u <;> fin_cases v <;> simp [qcnnVecWeight, qcnnInitZ]
  · simp only [Function.update_self, Function.update_of_ne hab, Pi.zero_apply,
      iff_false_intro hab.symm, decide_false]
    generalize p a = u, p q = v
    fin_cases u <;> fin_cases v <;> simp [qcnnVecWeight, qcnnInitZ]

/-- Bridge a 2-qubit integer pullback (`qcnnStepAvgZ` / `qcnnStepDerZ` / `qcnnStepCzZ`) to the
`n`-qubit diagonal Pauli operators on `(a, b)` with a fixed outside factor `rest`. -/
private theorem qcnn2Qubit_lift {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (rest : (Fin n → Fin 4) → ℝ)
    (hrest : ∀ p q : Fin n → Fin 4, (∀ i, i ≠ a → i ≠ b → p i = q i) → rest p = rest q) :
    (∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagAvgRot .X a (fun p => rest p * ((g (p a) (p b) : ℝ) / d)) =
        fun p => rest p * ((qcnnStepAvgZ true g (p a) (p b) : ℝ) / (2 * d))) ∧
    (∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagAvgRot .X b (fun p => rest p * ((g (p a) (p b) : ℝ) / d)) =
        fun p => rest p * ((qcnnStepAvgZ false g (p a) (p b) : ℝ) / (2 * d))) ∧
    (∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagDerivRot .X a (fun p => rest p * ((g (p a) (p b) : ℝ) / d)) =
        fun p => rest p * ((qcnnStepDerZ true g (p a) (p b) : ℝ) / (2 * d))) ∧
    (∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagDerivRot .X b (fun p => rest p * ((g (p a) (p b) : ℝ) / d)) =
        fun p => rest p * ((qcnnStepDerZ false g (p a) (p b) : ℝ) / (2 * d))) ∧
    (∀ (g : Fin 4 → Fin 4 → ℤ) (d : ℝ),
      diagCzPullback a b (fun p => rest p * ((g (p a) (p b) : ℝ) / d)) =
        fun p => rest p * ((qcnnStepCzZ g (p a) (p b) : ℝ) / d)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d; funext p
    have hru : rest (Function.update p a (RotAxis.X.partner (p a))) = rest p :=
      hrest _ _ fun i hia _ => by simp [Function.update_of_ne hia]
    simp only [diagAvgRot_apply, RotAxis.idx_X, Function.update_self,
      Function.update_of_ne hab.symm, hru, qcnnStepAvgZ, ↓reduceIte]
    split_ifs <;> (push_cast; ring)
  · intro g d; funext p
    have hru : rest (Function.update p b (RotAxis.X.partner (p b))) = rest p :=
      hrest _ _ fun i _ hib => by simp [Function.update_of_ne hib]
    simp only [diagAvgRot_apply, RotAxis.idx_X, Function.update_self,
      Function.update_of_ne hab, hru, qcnnStepAvgZ, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> (push_cast; ring)
  · intro g d; funext p
    have hru : rest (Function.update p a (RotAxis.X.partner (p a))) = rest p :=
      hrest _ _ fun i hia _ => by simp [Function.update_of_ne hia]
    simp only [diagDerivRot_apply, RotAxis.idx_X, Function.update_self,
      Function.update_of_ne hab.symm, hru, qcnnStepDerZ, ↓reduceIte]
    split_ifs <;> (push_cast; ring)
  · intro g d; funext p
    have hru : rest (Function.update p b (RotAxis.X.partner (p b))) = rest p :=
      hrest _ _ fun i _ hib => by simp [Function.update_of_ne hib]
    simp only [diagDerivRot_apply, RotAxis.idx_X, Function.update_self,
      Function.update_of_ne hab, hru, qcnnStepDerZ, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> (push_cast; ring)
  · intro g d; funext p
    have hru : rest (Function.update (Function.update p a (czPerm (p a, p b)).1) b
        (czPerm (p a, p b)).2) = rest p :=
      hrest _ _ fun i hia hib => by simp [Function.update_of_ne hib, Function.update_of_ne hia]
    simp only [diagCzPullback_apply, Function.update_self, Function.update_of_ne hab,
      hru, qcnnStepCzZ]

/-- **Eq. (19) (`eq:QCNN-analysis`, `main.tex:665`)**: `qcnnBlockOp a b` routes a single `v₂` from
either wire `q ∈ {a, b}` to EITHER wire `q' ∈ {a, b}` with coefficient `≥ 1/8`, and fixes any
disjoint wire `q ∉ {a, b}` identically! -/
theorem qcnnBlockOp_route {n : ℕ} (a b : Fin n) (hab : a ≠ b) (q : Fin n) :
    ((q = a ∨ q = b) → ∀ q' : Fin n, (q' = a ∨ q' = b) →
      ∀ p : Fin n → Fin 4, (1 / 8 : ℝ) * qcnnSingleWeight q' p ≤
        qcnnBlockOp a b (qcnnSingleWeight q) p) ∧
    ((q ≠ a ∧ q ≠ b) → ∀ p : Fin n → Fin 4,
      qcnnBlockOp a b (qcnnSingleWeight q) p = qcnnSingleWeight q p) := by
  let rest : (Fin n → Fin 4) → ℝ := fun p =>
    ∏ i : Fin n, if i = a ∨ i = b then 1 else qcnnVecWeight 0 (p i)
  have hrest_nn : ∀ p, 0 ≤ rest p := fun p => Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact zero_le_one
    · generalize p i = c; fin_cases c <;> simp [qcnnVecWeight]
  have hrest_indep : ∀ p₁ p₂ : Fin n → Fin 4,
      (∀ i, i ≠ a → i ≠ b → p₁ i = p₂ i) → rest p₁ = rest p₂ := by
    intro p₁ p₂ h12; refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · push Not at hi; rw [h12 i hi.1 hi.2]
  rcases qcnn2Qubit_lift a b hab rest hrest_indep with ⟨hAa, hAb, _, _, hCz⟩
  constructor
  · intro hq q' hq' p
    have hinit : qcnnSingleWeight q =
        fun r => rest r * ((qcnnInitZ (decide (q = a)) (r a) (r b) : ℝ) / 2) :=
      funext fun r => qcnnSingleWeight_split a b hab q hq r
    have hout : qcnnSingleWeight q' p =
        rest p * ((qcnnInitZ (decide (q' = a)) (p a) (p b) : ℝ) / 2) :=
      qcnnSingleWeight_split a b hab q' hq' p
    rw [qcnnBlockOp, hinit, hCz, hAb, hAa, hCz, hAb, hAa, hout]
    have hgeZ : ((2 * qcnnInitZ (decide (q' = a)) (p a) (p b) : ℤ) : ℝ) ≤
        ((qcnnBlockZ (decide (q = a)) (p a) (p b) : ℤ) : ℝ) :=
      Int.cast_le.mpr (qcnnBlockZ_ge (decide (q = a)) (decide (q' = a)) (p a) (p b))
    change (1 / 8 : ℝ) * (rest p * ((qcnnInitZ (decide (q' = a)) (p a) (p b) : ℝ) / 2)) ≤
      rest p * ((qcnnBlockZ (decide (q = a)) (p a) (p b) : ℝ) / (2 * (2 * (2 * (2 * 2)))))
    have hle : (1 / 8 : ℝ) * ((qcnnInitZ (decide (q' = a)) (p a) (p b) : ℝ) / 2) ≤
        (qcnnBlockZ (decide (q = a)) (p a) (p b) : ℝ) / (2 * (2 * (2 * (2 * 2)))) := by
      push_cast at hgeZ; linarith
    have := mul_le_mul_of_nonneg_left hle (hrest_nn p)
    linarith
  · rintro ⟨hqa, hqb⟩ p
    let restQ : (Fin n → Fin 4) → ℝ := fun r =>
      ∏ i : Fin n,
        if i = a ∨ i = b then 1 else qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (r i)
    have hrestQ_indep : ∀ p₁ p₂ : Fin n → Fin 4,
        (∀ i, i ≠ a → i ≠ b → p₁ i = p₂ i) → restQ p₁ = restQ p₂ := by
      intro p₁ p₂ h12; refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · push Not at hi; rw [h12 i hi.1 hi.2]
    let idZ : Fin 4 → Fin 4 → ℤ := fun u v => if u = 0 ∧ v = 0 then 1 else 0
    have hfac : qcnnSingleWeight q = fun r => restQ r * ((idZ (r a) (r b) : ℝ) / 1) := by
      funext r; unfold qcnnSingleWeight restQ
      have hmem2 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _ hmem2,
        ← Finset.mul_prod_erase Finset.univ
          (fun i => if i = a ∨ i = b then (1 : ℝ) else
            qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (r i))
          (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a)
          (fun i => if i = a ∨ i = b then (1 : ℝ) else
            qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (r i))
          hmem2]
      simp only [true_or, or_true, ↓reduceIte, one_mul, Function.update_of_ne hqa.symm,
        Function.update_of_ne hqb.symm, Pi.zero_apply]
      have hrest :
          (∏ i ∈ (Finset.univ.erase a).erase b,
            qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (r i)) =
          ∏ i ∈ (Finset.univ.erase a).erase b,
            if i = a ∨ i = b then 1 else
              qcnnVecWeight (Function.update (0 : Fin n → Fin 3) q 1 i) (r i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hia, hib]
      rw [hrest, ← mul_assoc, mul_comm (qcnnVecWeight 0 (r a) * qcnnVecWeight 0 (r b))]
      congr 1
      generalize r a = u, r b = v; fin_cases u <;> fin_cases v <;> simp [qcnnVecWeight, idZ]
    rcases qcnn2Qubit_lift a b hab restQ hrestQ_indep with ⟨hAa', hAb', _, _, hCz'⟩
    have hid_fix : ∀ u v : Fin 4,
        qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ
          (qcnnStepAvgZ true (qcnnStepAvgZ false (qcnnStepCzZ idZ))))) u v = 16 * idZ u v := by
      decide
    rw [qcnnBlockOp, hfac, hCz', hAb', hAa', hCz', hAb', hAa']
    dsimp only
    rw [hid_fix]
    push_cast; ring

/-- Differentiated `qcnnDiffBlockOp a b s` routes a single `v₂` from either wire `q ∈ {a, b}`
to `q' = if s = 0 ∨ s = 2 then a else b` with coefficient `≥ 1/8`! -/
theorem qcnnDiffBlockOp_route {n : ℕ} (a b : Fin n) (hab : a ≠ b) (s : Fin 4)
    (q : Fin n) (hq : q = a ∨ q = b) (p : Fin n → Fin 4) :
    (1 / 8 : ℝ) * qcnnSingleWeight (if s = 0 ∨ s = 2 then a else b) p ≤
      qcnnDiffBlockOp a b s (qcnnSingleWeight q) p := by
  let rest : (Fin n → Fin 4) → ℝ := fun r =>
    ∏ i : Fin n, if i = a ∨ i = b then 1 else qcnnVecWeight 0 (r i)
  have hrest_nn : 0 ≤ rest p := Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact zero_le_one
    · generalize p i = c; fin_cases c <;> simp [qcnnVecWeight]
  have hrest_indep : ∀ p₁ p₂ : Fin n → Fin 4,
      (∀ i, i ≠ a → i ≠ b → p₁ i = p₂ i) → rest p₁ = rest p₂ := by
    intro p₁ p₂ h12; refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · push Not at hi; rw [h12 i hi.1 hi.2]
  rcases qcnn2Qubit_lift a b hab rest hrest_indep with ⟨hAa, hAb, hDa, hDb, hCz⟩
  let q' : Fin n := if s = 0 ∨ s = 2 then a else b
  have hq' : q' = a ∨ q' = b := by dsimp [q']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hq'_dec : decide (q' = a) = decide (s = 0 ∨ s = 2) := by
    dsimp [q']; split_ifs with hs <;> simp [hs, hab.symm]
  have hinit : qcnnSingleWeight q =
      fun r => rest r * ((qcnnInitZ (decide (q = a)) (r a) (r b) : ℝ) / 2) :=
    funext fun r => qcnnSingleWeight_split a b hab q hq r
  have hout : qcnnSingleWeight q' p =
      rest p * ((qcnnInitZ (decide (s = 0 ∨ s = 2)) (p a) (p b) : ℝ) / 2) := by
    rw [qcnnSingleWeight_split a b hab q' hq' p, hq'_dec]
  have hgeZ : ((2 * qcnnInitZ (decide (s = 0 ∨ s = 2)) (p a) (p b) : ℤ) : ℝ) ≤
      ((qcnnDiffBlockZ s (decide (q = a)) (p a) (p b) : ℤ) : ℝ) :=
    Int.cast_le.mpr (qcnnDiffBlockZ_ge s (decide (q = a)) (p a) (p b))
  have hle : (1 / 8 : ℝ) * ((qcnnInitZ (decide (s = 0 ∨ s = 2)) (p a) (p b) : ℝ) / 2) ≤
      (qcnnDiffBlockZ s (decide (q = a)) (p a) (p b) : ℝ) / (2 * (2 * (2 * (2 * 2)))) := by
    push_cast at hgeZ; linarith
  have hstep : qcnnDiffBlockOp a b s (qcnnSingleWeight q) p =
      rest p * ((qcnnDiffBlockZ s (decide (q =
        a)) (p a) (p b) : ℝ) / (2 * (2 * (2 * (2 * 2))))) := by
    unfold qcnnDiffBlockOp qcnnDiffBlockZ
    fin_cases s
    · dsimp only; rw [hinit, hCz, hAb, hAa, hCz, hAb, hDa]
    · dsimp only; rw [hinit, hCz, hAb, hAa, hCz, hDb, hAa]
    · dsimp only; rw [hinit, hCz, hAb, hDa, hCz, hAb, hAa]
    · dsimp only; rw [hinit, hCz, hDb, hAa, hCz, hAb, hAa]
  change (1 / 8 : ℝ) * qcnnSingleWeight q' p ≤ _
  rw [hout, hstep]
  have := mul_le_mul_of_nonneg_left hle hrest_nn
  linarith

/-! ### Part 3: Concrete `2^d`-Qubit QCNN Ansatz (`eq-gao43`, `main.tex:648`) and Peeling -/

/-- A single 2-qubit QCNN block specification `(a, b, hab)` inside an `n`-qubit QCNN. -/
@[ext] structure QCNNBlockSpec (n : ℕ) where
  /-- First qubit index. -/
  a : Fin n
  /-- Second qubit index. -/
  b : Fin n
  /-- The two qubits are distinct. -/
  hab : a ≠ b

/-- A sublayer of pairwise-disjoint 2-qubit QCNN blocks. -/
abbrev QCNNSublayer (n : ℕ) := List (QCNNBlockSpec n)

/-- Predicate that all blocks in a sublayer act on pairwise-disjoint qubit pairs. -/
def QCNNSublayer.PairwiseDisjoint {n : ℕ} : QCNNSublayer n → Prop
  | [] => True
  | blk :: rest =>
      (∀ blk' ∈ rest, blk.a ≠ blk'.a ∧ blk.a ≠ blk'.b ∧ blk.b ≠ blk'.a ∧ blk.b ≠ blk'.b) ∧
      QCNNSublayer.PairwiseDisjoint rest

/-- Diagonal Pauli pullback of an un-differentiated sublayer `L`. -/
noncomputable def qcnnSublayerOp {n : ℕ} : QCNNSublayer n → ((Fin n → Fin 4) → ℝ) →
    (Fin n → Fin 4) → ℝ
  | [], w => w
  | blk :: rest, w => qcnnBlockOp blk.a blk.b (qcnnSublayerOp rest w)

/-- Diagonal Pauli pullback of a sublayer `L` with block `idx` differentiated at slot `s`. -/
noncomputable def qcnnDiffSublayerOp {n : ℕ} : QCNNSublayer n → ℕ → Fin 4 →
    ((Fin n → Fin 4) → ℝ) → (Fin n → Fin 4) → ℝ
  | [], _, _, w => w
  | blk :: rest, 0, s, w => qcnnDiffBlockOp blk.a blk.b s (qcnnSublayerOp rest w)
  | blk :: rest, idx + 1, s, w => qcnnBlockOp blk.a blk.b (qcnnDiffSublayerOp rest idx s w)

/-- Monotonicity of `qcnnSublayerOp`. -/
theorem qcnnSublayerOp_mono {n : ℕ} :
    ∀ (L : QCNNSublayer n) {u v : (Fin n → Fin 4) → ℝ},
      (∀ p, u p ≤ v p) → ∀ p, qcnnSublayerOp L u p ≤ qcnnSublayerOp L v p
  | [], _, _, h, p => h p
  | blk :: rest, _, _, h, p => qcnnBlockOp_mono blk.a blk.b (qcnnSublayerOp_mono rest h) p

/-- Scalar homogeneity of `qcnnSublayerOp`. -/
theorem qcnnSublayerOp_smul {n : ℕ} :
    ∀ (L : QCNNSublayer n) (c : ℝ) (w : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      qcnnSublayerOp L (fun q => c * w q) p = c * qcnnSublayerOp L w p
  | [], _, _, _ => rfl
  | blk :: rest, c, w, p => by
    simp only [qcnnSublayerOp]
    have hrest : qcnnSublayerOp rest (fun q => c * w q) = fun q => c * qcnnSublayerOp rest w q :=
      funext fun q => qcnnSublayerOp_smul rest c w q
    rw [hrest, qcnnBlockOp_smul]

/-- Monotonicity of `qcnnDiffSublayerOp`. -/
theorem qcnnDiffSublayerOp_mono {n : ℕ} :
    ∀ (L : QCNNSublayer n) (idx : ℕ) (s : Fin 4) {u v : (Fin n → Fin 4) → ℝ},
      (∀ p, u p ≤ v p) → ∀ p, qcnnDiffSublayerOp L idx s u p ≤ qcnnDiffSublayerOp L idx s v p
  | [], _, _, _, _, h, p => h p
  | blk :: rest, 0, s, _, _, h, p =>
      qcnnDiffBlockOp_mono blk.a blk.b s (qcnnSublayerOp_mono rest h) p
  | blk :: rest, idx + 1, s, _, _, h, p =>
      qcnnBlockOp_mono blk.a blk.b (qcnnDiffSublayerOp_mono rest idx s h) p

/-- Scalar homogeneity of `qcnnDiffSublayerOp`. -/
theorem qcnnDiffSublayerOp_smul {n : ℕ} :
    ∀ (L : QCNNSublayer n) (idx : ℕ) (s : Fin 4) (c : ℝ) (w : (Fin n → Fin 4) → ℝ)
      (p : Fin n → Fin 4),
      qcnnDiffSublayerOp L idx s (fun q => c * w q) p = c * qcnnDiffSublayerOp L idx s w p
  | [], _, _, _, _, _ => rfl
  | blk :: rest, 0, s, c, w, p => by
    simp only [qcnnDiffSublayerOp]
    have hrest : qcnnSublayerOp rest (fun q => c * w q) = fun q => c * qcnnSublayerOp rest w q :=
      funext fun q => qcnnSublayerOp_smul rest c w q
    rw [hrest, qcnnDiffBlockOp_smul]
  | blk :: rest, idx + 1, s, c, w, p => by
    simp only [qcnnDiffSublayerOp]
    have hrest : qcnnDiffSublayerOp rest idx s (fun q => c * w q) =
        fun q => c * qcnnDiffSublayerOp rest idx s w q :=
      funext fun q => qcnnDiffSublayerOp_smul rest idx s c w q
    rw [hrest, qcnnBlockOp_smul]

/-- Routing across a pairwise-disjoint sublayer `L`:
- If `q` does not appear in `L`, `qcnnSublayerOp L (qcnnSingleWeight q) = qcnnSingleWeight q`.
- If `q` appears in some block `blk ∈ L`, `qcnnSublayerOp L (qcnnSingleWeight q)` bounds
  `(1/8) * qcnnSingleWeight q'` for BOTH `q' ∈ {blk.a, blk.b}`!
- In ALL cases, `∃ q', (1/8) * qcnnSingleWeight q' ≤ qcnnSublayerOp L (qcnnSingleWeight q)`! -/
theorem qcnnSublayerOp_route {n : ℕ} :
    ∀ (L : QCNNSublayer n), QCNNSublayer.PairwiseDisjoint L →
      (∀ q : Fin n, (∀ blk ∈ L, q ≠ blk.a ∧ q ≠ blk.b) →
        ∀ p, qcnnSublayerOp L (qcnnSingleWeight q) p = qcnnSingleWeight q p) ∧
      (∀ blk ∈ L, ∀ q q' : Fin n, (q = blk.a ∨ q = blk.b) → (q' = blk.a ∨ q' = blk.b) →
        ∀ p, (1 / 8 : ℝ) * qcnnSingleWeight q' p ≤ qcnnSublayerOp L (qcnnSingleWeight q) p)
  | [], _ => ⟨fun _ _ _ => rfl, fun _ h => absurd h (by simp)⟩
  | blk :: rest, ⟨hdisj, hrest_pd⟩ => by
    rcases qcnnSublayerOp_route rest hrest_pd with ⟨hnone, hmem⟩
    refine ⟨?_, ?_⟩
    · intro q hq p
      have hq_blk := hq blk (by simp)
      have hq_rest : ∀ blk' ∈ rest, q ≠ blk'.a ∧ q ≠ blk'.b :=
        fun blk' hb' => hq blk' (by simp [hb'])
      have hr : qcnnSublayerOp rest (qcnnSingleWeight q) = qcnnSingleWeight q :=
        funext fun r => hnone q hq_rest r
      rw [qcnnSublayerOp, hr]
      exact (qcnnBlockOp_route blk.a blk.b blk.hab q).2 hq_blk p
    · intro blk₀ hblk₀ q q' hq hq' p
      simp only [List.mem_cons] at hblk₀
      rcases hblk₀ with hEq | hmem_rest
      · subst hEq
        have hq_rest : ∀ blk' ∈ rest, q ≠ blk'.a ∧ q ≠ blk'.b := fun blk' hb' => by
          rcases hdisj blk' hb' with ⟨h1, h2, h3, h4⟩
          rcases hq with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
        have hr : qcnnSublayerOp rest (qcnnSingleWeight q) = qcnnSingleWeight q :=
          funext fun r => hnone q hq_rest r
        rw [qcnnSublayerOp, hr]
        exact (qcnnBlockOp_route blk₀.a blk₀.b blk₀.hab q).1 hq q' hq' p
      · have hq'_ne : q' ≠ blk.a ∧ q' ≠ blk.b := by
          rcases hdisj blk₀ hmem_rest with ⟨h1, h2, h3, h4⟩
          rcases hq' with rfl | rfl <;> exact ⟨Ne.symm ‹_›, Ne.symm ‹_›⟩
        calc (1 / 8 : ℝ) * qcnnSingleWeight q' p
            = (1 / 8 : ℝ) * qcnnBlockOp blk.a blk.b (qcnnSingleWeight q') p := by
                rw [(qcnnBlockOp_route blk.a blk.b blk.hab q').2 hq'_ne p]
          _ = qcnnBlockOp blk.a blk.b (fun r => (1 / 8 : ℝ) * qcnnSingleWeight q' r) p :=
                (qcnnBlockOp_smul blk.a blk.b (1 / 8) (qcnnSingleWeight q') p).symm
          _ ≤ qcnnBlockOp blk.a blk.b (qcnnSublayerOp rest (qcnnSingleWeight q)) p :=
                qcnnBlockOp_mono blk.a blk.b (hmem blk₀ hmem_rest q q' hq hq') p

/-- Differentiated sublayer routing: for a pairwise-disjoint sublayer `L`, index `idx < L.length`,
slot `s : Fin 4`, and wire `q ∈ {L[idx].a, L[idx].b}`, `qcnnDiffSublayerOp L idx s` routes
`qcnnSingleWeight q` to `≥ (1/8) * qcnnSingleWeight q'` for explicit `q' ∈ {L[idx].a, L[idx].b}`! -/
theorem qcnnDiffSublayerOp_route {n : ℕ} :
    ∀ (L : QCNNSublayer n), QCNNSublayer.PairwiseDisjoint L →
      ∀ (idx : ℕ) (hidx : idx < L.length) (s : Fin 4) (q : Fin n),
        (q = (L[idx]'hidx).a ∨ q = (L[idx]'hidx).b) →
        ∃ q' : Fin n, (q' = (L[idx]'hidx).a ∨ q' = (L[idx]'hidx).b) ∧
          ∀ p, (1 / 8 : ℝ) * qcnnSingleWeight q' p ≤
            qcnnDiffSublayerOp L idx s (qcnnSingleWeight q) p
  | [], _, idx, hidx, _, _, _ => by simp at hidx
  | blk :: rest, ⟨hdisj, hrest_pd⟩, 0, _, s, q, hq => by
    refine ⟨if s = 0 ∨ s = 2 then blk.a else blk.b,
      by split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl], fun p => ?_⟩
    have hq_rest : ∀ blk' ∈ rest, q ≠ blk'.a ∧ q ≠ blk'.b := fun blk' hb' => by
      rcases hdisj blk' hb' with ⟨h1, h2, h3, h4⟩
      rcases hq with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hr : qcnnSublayerOp rest (qcnnSingleWeight q) = qcnnSingleWeight q :=
      funext fun r => (qcnnSublayerOp_route rest hrest_pd).1 q hq_rest r
    rw [qcnnDiffSublayerOp, hr]
    exact qcnnDiffBlockOp_route blk.a blk.b blk.hab s q hq p
  | blk :: rest, ⟨hdisj, hrest_pd⟩, idx + 1, hidx, s, q, hq => by
    have hidx' : idx < rest.length := by simp at hidx; omega
    rcases qcnnDiffSublayerOp_route rest hrest_pd idx hidx' s q hq with ⟨q', hq', hle⟩
    refine ⟨q', hq', fun p => ?_⟩
    have hmem : rest[idx]'hidx' ∈ rest := List.getElem_mem hidx'
    have hq'_ne : q' ≠ blk.a ∧ q' ≠ blk.b := by
      rcases hdisj _ hmem with ⟨h1, h2, h3, h4⟩
      rcases hq' with rfl | rfl <;> exact ⟨Ne.symm ‹_›, Ne.symm ‹_›⟩
    calc (1 / 8 : ℝ) * qcnnSingleWeight q' p
        = (1 / 8 : ℝ) * qcnnBlockOp blk.a blk.b (qcnnSingleWeight q') p := by
            rw [(qcnnBlockOp_route blk.a blk.b blk.hab q').2 hq'_ne p]
      _ = qcnnBlockOp blk.a blk.b (fun r => (1 / 8 : ℝ) * qcnnSingleWeight q' r) p :=
            (qcnnBlockOp_smul blk.a blk.b (1 / 8) (qcnnSingleWeight q') p).symm
      _ ≤ qcnnBlockOp blk.a blk.b (qcnnDiffSublayerOp rest idx s (qcnnSingleWeight q)) p :=
            qcnnBlockOp_mono blk.a blk.b hle p

/-- Active qubit wire index at QCNN scale `s` (`0 ≤ s ≤ d`): wire `k` of `2^(d - s)` active wires
lives at physical qubit `(k + 1) * 2^s - 1`. -/
@[expose] def qcnnActiveWire (d s : ℕ) (hs : s ≤ d) (k : ℕ) (hk : k < 2 ^ (d - s)) : Fin (2 ^ d) :=
  ⟨(k + 1) * 2 ^ s - 1, by
    have hmul : 2 ^ (d - s) * 2 ^ s = 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hs]
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ (k + 1) * 2 ^ s := by nlinarith
    have hle : (k + 1) * 2 ^ s ≤ 2 ^ (d - s) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    omega⟩

/-- Underlying physical qubit index of `qcnnActiveWire`. -/
@[simp] theorem qcnnActiveWire_val (d s : ℕ) (hs : s ≤ d) (k : ℕ) (hk : k < 2 ^ (d - s)) :
    (qcnnActiveWire d s hs k hk).1 = (k + 1) * 2 ^ s - 1 := rfl

/-- Injectivity of `qcnnActiveWire` in the active wire index. -/
theorem qcnnActiveWire_inj (d s : ℕ) (hs : s ≤ d) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 2 ^ (d - s)) (hk₂ : k₂ < 2 ^ (d - s))
    (h : qcnnActiveWire d s hs k₁ hk₁ = qcnnActiveWire d s hs k₂ hk₂) : k₁ = k₂ := by
  have hval := congrArg Fin.val h
  dsimp [qcnnActiveWire] at hval
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 1 ≤ (k₁ + 1) * 2 ^ s := by nlinarith
  have h2 : 1 ≤ (k₂ + 1) * 2 ^ s := by nlinarith
  have heq : (k₁ + 1) * 2 ^ s = (k₂ + 1) * 2 ^ s := by omega
  have hmul := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 ^ s) heq
  omega

/-- Even-pair blocks `(2k, 2k+1)` at QCNN scale `s < d` (used for both even-convolution and
pooling sublayers). -/
@[expose] def qcnnEvenPairs (d s : ℕ) (hs : s < d) : QCNNSublayer (2 ^ d) :=
  (List.finRange (2 ^ (d - s - 1))).map fun k =>
    have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
      have : d - s = (d - s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    { a := qcnnActiveWire d s (by omega) (2 * k.1) (by omega)
      b := qcnnActiveWire d s (by omega) (2 * k.1 + 1) (by omega)
      hab := fun heq => by
        have := qcnnActiveWire_inj d s (by omega) (by omega) (by omega) heq; omega }

/-- Odd-pair convolutional blocks `(2k+1, (2k+2) mod 2^(d-s))` at QCNN scale `s` when `s + 2 ≤ d`
(`m = 2^(d - s) ≥ 4` active qubits). -/
@[expose] def qcnnOddPairs (d s : ℕ) (hs : s + 2 ≤ d) : QCNNSublayer (2 ^ d) :=
  (List.finRange (2 ^ (d - s - 1))).map fun k =>
    have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
      have : d - s = (d - s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hge2 : 2 ≤ 2 ^ (d - s - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    let j2 := (2 * k.1 + 2) % 2 ^ (d - s)
    { a := qcnnActiveWire d s (by omega) (2 * k.1 + 1) (by omega)
      b := qcnnActiveWire d s (by omega) j2 (Nat.mod_lt _ (by omega))
      hab := fun heq => by
        have := qcnnActiveWire_inj d s (by omega) (by omega) (Nat.mod_lt _ (by omega)) heq
        by_cases hlast : 2 * k.1 + 2 < 2 ^ (d - s)
        · rw [Nat.mod_eq_of_lt hlast] at this; omega
        · have heq2 : 2 * k.1 + 2 = 2 ^ (d - s) := by omega
          rw [heq2, Nat.mod_self] at this; omega }

/-- Sublayers for QCNN scale `s < d`:
- When `s + 2 ≤ d` (`≥ 4` active qubits): `[evenConv, oddConv, pool]` (3 sublayers).
- When `s + 1 = d` (`2` active qubits): `[conv, pool]` (2 sublayers). -/
@[expose] def qcnnScaleSublayers (d s : ℕ) (hs : s < d) : List (QCNNSublayer (2 ^ d)) :=
  if h2 : s + 2 ≤ d then
    [qcnnEvenPairs d s hs, qcnnOddPairs d s h2, qcnnEvenPairs d s hs]
  else
    [qcnnEvenPairs d s hs, qcnnEvenPairs d s hs]

/-- Full list of sublayers across scales `0, 1, …, d - 1` (ordered input-to-output).
Total sublayer count is `3 d - 1` for every `d ≥ 1`! -/
@[expose] def qcnnAllSublayersAux (d : ℕ) : (t : ℕ) → t ≤ d → List (QCNNSublayer (2 ^ d))
  | 0, _ => []
  | t + 1, ht => qcnnAllSublayersAux d t (by omega) ++ qcnnScaleSublayers d t (by omega)

/-- Full list of all `3d - 1` pairwise-disjoint sublayers of the `2^d`-qubit QCNN. -/
@[expose] def qcnnAllSublayers (d : ℕ) : List (QCNNSublayer (2 ^ d)) :=
  qcnnAllSublayersAux d d le_rfl

/-- Length of `qcnnEvenPairs d s hs`. -/
@[simp] theorem qcnnEvenPairs_length (d s : ℕ) (hs : s < d) :
    (qcnnEvenPairs d s hs).length = 2 ^ (d - s - 1) := by
  simp [qcnnEvenPairs]

/-- Wire `b` of block `i` in `qcnnEvenPairs d s hs` equals active wire `2 * i + 1` at scale `s`. -/
theorem qcnnEvenPairs_getElem_b (d s : ℕ) (hs : s < d) (i : ℕ)
    (hi : i < (qcnnEvenPairs d s hs).length) :
    ((qcnnEvenPairs d s hs)[i]'hi).b = qcnnActiveWire d s (by omega) (2 * i + 1) (by
      have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
        have : d - s = (d - s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [qcnnEvenPairs_length] at hi; omega) := by
  simp [qcnnEvenPairs]

/-- Every block in `qcnnEvenPairs d s hs` has first wire `blk.a` active at scale `s`. -/
theorem qcnnEvenPairs_mem_a (d s : ℕ) (hs : s < d) (blk : QCNNBlockSpec (2 ^ d))
    (hblk : blk ∈ qcnnEvenPairs d s hs) :
    ∃ (k : ℕ) (hk : k < 2 ^ (d - s)), blk.a = qcnnActiveWire d s (by omega) k hk := by
  rw [qcnnEvenPairs, List.mem_map] at hblk
  rcases hblk with ⟨k, _, rfl⟩
  have h2p : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
    have : d - s = (d - s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  exact ⟨2 * k.1, by omega, rfl⟩

/-- Every block in `qcnnOddPairs d s hs` has first wire `blk.a` active at scale `s`. -/
theorem qcnnOddPairs_mem_a (d s : ℕ) (hs : s + 2 ≤ d) (blk : QCNNBlockSpec (2 ^ d))
    (hblk : blk ∈ qcnnOddPairs d s hs) :
    ∃ (k : ℕ) (hk : k < 2 ^ (d - s)), blk.a = qcnnActiveWire d s (by omega) k hk := by
  rw [qcnnOddPairs, List.mem_map] at hblk
  rcases hblk with ⟨k, _, rfl⟩
  have h2p : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
    have : d - s = (d - s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  exact ⟨2 * k.1 + 1, by omega, rfl⟩

/-- Explicit 3-sublayer expansion of `qcnnScaleSublayers` when `s + 2 ≤ d`. -/
theorem qcnnScaleSublayers_of_le (d s : ℕ) (hs : s < d) (h2 : s + 2 ≤ d) :
    qcnnScaleSublayers d s hs =
      [qcnnEvenPairs d s hs, qcnnOddPairs d s h2, qcnnEvenPairs d s hs] := by
  simp [qcnnScaleSublayers, h2]

/-- Explicit 2-sublayer expansion of `qcnnScaleSublayers` at the top scale `¬s + 2 ≤ d`. -/
theorem qcnnScaleSublayers_of_not_le (d s : ℕ) (hs : s < d) (h2 : ¬s + 2 ≤ d) :
    qcnnScaleSublayers d s hs = [qcnnEvenPairs d s hs, qcnnEvenPairs d s hs] := by
  simp [qcnnScaleSublayers, h2]

/-- Base case of `qcnnAllSublayersAux`. -/
@[simp] theorem qcnnAllSublayersAux_zero (d : ℕ) (h0 : 0 ≤ d) :
    qcnnAllSublayersAux d 0 h0 = [] := rfl

/-- Step equation of `qcnnAllSublayersAux`. -/
theorem qcnnAllSublayersAux_succ (d t : ℕ) (ht : t + 1 ≤ d) :
    qcnnAllSublayersAux d (t + 1) ht =
      qcnnAllSublayersAux d t (by omega) ++ qcnnScaleSublayers d t (by omega) := rfl

/-- Prefix-suffix split of `qcnnAllSublayers d` at scale `s ≤ d`. -/
theorem qcnnAllSublayers_eq_append_drop (d s : ℕ) (hs : s ≤ d) :
    qcnnAllSublayers d =
      qcnnAllSublayersAux d s hs ++
        (qcnnAllSublayers d).drop (qcnnAllSublayersAux d s hs).length := by
  have hpref : ∀ (t : ℕ) (ht : t ≤ d), s ≤ t →
      ∃ suf, qcnnAllSublayersAux d t ht = qcnnAllSublayersAux d s hs ++ suf := by
    intro t; induction t with
    | zero =>
      intro _ hst
      have hs0 : s = 0 := by omega
      subst hs0
      exact ⟨[], by simp⟩
    | succ t ih =>
      intro ht hst
      by_cases hst' : s = t + 1
      · subst hst'; exact ⟨[], by simp⟩
      · rcases ih (by omega) (by omega) with ⟨suf, hsuf⟩
        exact ⟨suf ++ qcnnScaleSublayers d t (by omega), by
          rw [qcnnAllSublayersAux_succ, hsuf, List.append_assoc]⟩
  rcases hpref d le_rfl hs with ⟨suf, hsuf⟩
  rw [qcnnAllSublayers, hsuf, List.drop_left]

/-- Dropping all `qcnnAllSublayersAux d d le_rfl` elements from `qcnnAllSublayers d` leaves `[]`. -/
theorem qcnnAllSublayers_drop_self (d : ℕ) :
    (qcnnAllSublayers d).drop (qcnnAllSublayersAux d d le_rfl).length = [] := by
  simp [qcnnAllSublayers]

/-- The `2^d`-qubit QCNN has exactly `3d - 1` sublayers (`d ≥ 1`). -/
theorem qcnnAllSublayers_length (d : ℕ) (hd : 1 ≤ d) :
    (qcnnAllSublayers d).length = 3 * d - 1 := by
  have haux : ∀ (t : ℕ) (ht : t ≤ d),
      (qcnnAllSublayersAux d t ht).length = if t < d then 3 * t else 3 * d - 1 := by
    intro t
    induction t with
    | zero => intro _; simp [qcnnAllSublayersAux]; omega
    | succ t ih =>
      intro ht
      rw [qcnnAllSublayersAux, List.length_append, ih (by omega), qcnnScaleSublayers]
      have hlt : t < d := by omega
      simp only [iff_true_intro hlt, ↓reduceIte]
      split_ifs with h2 hlt1
      · simp; omega
      · omega
      · omega
      · simp; omega
  have h := haux d le_rfl
  simpa [qcnnAllSublayers] using h

/-- `qcnnEvenPairs` acts on pairwise-disjoint qubit pairs. -/
theorem qcnnEvenPairs_pairwiseDisjoint (d s : ℕ) (hs : s < d) :
    QCNNSublayer.PairwiseDisjoint (qcnnEvenPairs d s hs) := by
  have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
    have : d - s = (d - s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hgen : ∀ (l : List (Fin (2 ^ (d - s - 1)))), l.Nodup →
      QCNNSublayer.PairwiseDisjoint (l.map fun k =>
        ({ a := qcnnActiveWire d s (by omega) (2 * k.1) (by omega)
           b := qcnnActiveWire d s (by omega) (2 * k.1 + 1) (by omega)
           hab := fun heq => by
             have := qcnnActiveWire_inj d s (by omega) (by omega) (by omega) heq; omega } :
          QCNNBlockSpec (2 ^ d))) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons k rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      refine ⟨?_, ih hnd.2⟩
      intro blk' hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨k', hk', rfl⟩
      have hne : k.1 ≠ k'.1 := fun h => hnd.1 (by have : k = k' := Fin.ext h; rwa [this])
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := qcnnActiveWire_inj d s (by omega) (by omega) (by omega) h; omega)
  exact hgen (List.finRange _) (List.nodup_finRange _)

/-- `qcnnOddPairs` acts on pairwise-disjoint qubit pairs. -/
theorem qcnnOddPairs_pairwiseDisjoint (d s : ℕ) (hs : s + 2 ≤ d) :
    QCNNSublayer.PairwiseDisjoint (qcnnOddPairs d s hs) := by
  have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
    have : d - s = (d - s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hge2 : 2 ≤ 2 ^ (d - s - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d - s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgen : ∀ (l : List (Fin (2 ^ (d - s - 1)))), l.Nodup →
      QCNNSublayer.PairwiseDisjoint (l.map fun k =>
        let j2 := (2 * k.1 + 2) % 2 ^ (d - s)
        ({ a := qcnnActiveWire d s (by omega) (2 * k.1 + 1) (by omega)
           b := qcnnActiveWire d s (by omega) j2 (Nat.mod_lt _ (by omega))
           hab := fun heq => by
             have := qcnnActiveWire_inj d s (by omega) (by omega) (Nat.mod_lt _ (by omega)) heq
             by_cases hlast : 2 * k.1 + 2 < 2 ^ (d - s)
             · rw [Nat.mod_eq_of_lt hlast] at this; omega
             · have heq2 : 2 * k.1 + 2 = 2 ^ (d - s) := by omega
               rw [heq2, Nat.mod_self] at this; omega } :
          QCNNBlockSpec (2 ^ d))) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons k rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      refine ⟨?_, ih hnd.2⟩
      intro blk' hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨k', hk', rfl⟩
      have hne : k.1 ≠ k'.1 := fun h => hnd.1 (by have : k = k' := Fin.ext h; rwa [this])
      have heven : ∀ x : Fin (2 ^ (d - s - 1)), ((2 * x.1 + 2) % 2 ^ (d - s)) % 2 = 0 := by
        intro x
        by_cases hlast : 2 * x.1 + 2 < 2 ^ (d - s)
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have heq2 : 2 * x.1 + 2 = 2 ^ (d - s) := by omega
          rw [heq2, Nat.mod_self]
      have hinj_even : (2 * k.1 + 2) % 2 ^ (d - s) ≠ (2 * k'.1 + 2) % 2 ^ (d - s) := by
        intro heq
        by_cases h1 : 2 * k.1 + 2 < 2 ^ (d - s)
        · by_cases h2' : 2 * k'.1 + 2 < 2 ^ (d - s)
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at heq; omega
          · have he2 : 2 * k'.1 + 2 = 2 ^ (d - s) := by omega
            rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at heq; omega
        · have he1 : 2 * k.1 + 2 = 2 ^ (d - s) := by omega
          by_cases h2' : 2 * k'.1 + 2 < 2 ^ (d - s)
          · rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2'] at heq; omega
          · have he2 : 2 * k'.1 + 2 = 2 ^ (d - s) := by omega
            omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; have := qcnnActiveWire_inj d s (by omega) (by omega) (by omega) h; omega
      · intro h; have := qcnnActiveWire_inj d s (by omega) (by omega) (Nat.mod_lt _ (by omega)) h
        have := heven k'; omega
      · intro h; have := qcnnActiveWire_inj d s (by omega) (Nat.mod_lt _ (by omega)) (by omega) h
        have := heven k; omega
      · intro h
        have := qcnnActiveWire_inj d s (by omega) (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) h
        exact hinj_even this
  exact hgen (List.finRange _) (List.nodup_finRange _)

/-- Every sublayer in `qcnnAllSublayers d` acts on pairwise-disjoint qubit pairs. -/
theorem qcnnAllSublayers_pairwiseDisjoint (d : ℕ) :
    ∀ L ∈ qcnnAllSublayers d, QCNNSublayer.PairwiseDisjoint L := by
  have haux : ∀ (t : ℕ) (ht : t ≤ d),
      ∀ L ∈ qcnnAllSublayersAux d t ht, QCNNSublayer.PairwiseDisjoint L := by
    intro t
    induction t with
    | zero => intro _ L hL; simp [qcnnAllSublayersAux] at hL
    | succ t ih =>
      intro ht L hL
      rw [qcnnAllSublayersAux, List.mem_append] at hL
      rcases hL with h1 | h2
      · exact ih (by omega) L h1
      · simp only [qcnnScaleSublayers] at h2
        split_ifs at h2 with hs2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · exact qcnnEvenPairs_pairwiseDisjoint d t (by omega)
          · exact qcnnOddPairs_pairwiseDisjoint d t hs2
          · exact qcnnEvenPairs_pairwiseDisjoint d t (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> exact qcnnEvenPairs_pairwiseDisjoint d t (by omega)
  exact haux d le_rfl

/-- Total number of parameters of a list of QCNN sublayers: `4` per 2-qubit block. -/
@[expose] def qcnnLayersParamCount {n : ℕ} (Ls : List (QCNNSublayer n)) : ℕ :=
  (Ls.map List.length).sum * 4

/-- Parameter count of an empty list of QCNN sublayers. -/
@[simp] theorem qcnnLayersParamCount_nil {n : ℕ} :
    qcnnLayersParamCount ([] : List (QCNNSublayer n)) = 0 := rfl

/-- Parameter count of `L :: rest`. -/
@[simp] theorem qcnnLayersParamCount_cons {n : ℕ} (L : QCNNSublayer n)
    (rest : List (QCNNSublayer n)) :
    qcnnLayersParamCount (L :: rest) = L.length * 4 + qcnnLayersParamCount rest := by
  simp [qcnnLayersParamCount, add_mul]

/-- Parameter count of concatenated QCNN sublayer lists. -/
@[simp] theorem qcnnLayersParamCount_append {n : ℕ} (A B : List (QCNNSublayer n)) :
    qcnnLayersParamCount (A ++ B) = qcnnLayersParamCount A + qcnnLayersParamCount B := by
  simp [qcnnLayersParamCount, add_mul]

/-- Total number of parameters of `qcnnPQC d`: `4` per QCNN block + `3` root Euler gates
(`R_X, R_Z, R_X`). -/
@[expose] def qcnnParamCount (d : ℕ) : ℕ :=
  qcnnLayersParamCount (qcnnAllSublayers d) + 3

/-- Exact relation between `qcnnParamCount d` and the sublayer parameter count. -/
theorem qcnnParamCount_eq (d : ℕ) :
    qcnnParamCount d = qcnnLayersParamCount (qcnnAllSublayers d) + 3 := rfl

/-- Compile a single sublayer `L` into a `PQC n m` starting at parameter offset `pbase`. -/
noncomputable def qcnnSublayerPQC {n m : ℕ} :
    (L : QCNNSublayer n) → (pbase : ℕ) → pbase + L.length * 4 ≤ m → PQC n m
  | [], _, _ => []
  | blk :: rest, pbase, hp =>
      qcnnBlockPQC blk.a blk.b blk.hab
        ⟨pbase, by simp at hp; omega⟩
        ⟨pbase + 1, by simp at hp; omega⟩
        ⟨pbase + 2, by simp at hp; omega⟩
        ⟨pbase + 3, by simp at hp; omega⟩ ++
      qcnnSublayerPQC rest (pbase + 4) (by simp at hp; omega)

/-- Compile a list of sublayers `Ls` into a `PQC n m` starting at parameter offset `pbase`. -/
@[expose] noncomputable def qcnnSublayersPQC {n m : ℕ} :
    (Ls : List (QCNNSublayer n)) → (pbase : ℕ) → pbase + qcnnLayersParamCount Ls ≤ m → PQC n m
  | [], _, _ => []
  | L :: rest, pbase, hp =>
      have hpc : qcnnLayersParamCount (L :: rest) = L.length * 4 + qcnnLayersParamCount rest := by
        simp [qcnnLayersParamCount, add_mul]
      qcnnSublayerPQC L pbase (by omega) ++
        qcnnSublayersPQC rest (pbase + L.length * 4) (by omega)

/-- Base case of `qcnnSublayersPQC`. -/
@[simp] theorem qcnnSublayersPQC_nil {n m : ℕ} (pbase : ℕ)
    (hp : pbase + qcnnLayersParamCount ([] : List (QCNNSublayer n)) ≤ m) :
    qcnnSublayersPQC ([] : List (QCNNSublayer n)) pbase hp = [] := rfl

/-- Recursive step of `qcnnSublayersPQC`. -/
theorem qcnnSublayersPQC_cons {n m : ℕ} (L : QCNNSublayer n) (rest : List (QCNNSublayer n))
    (pbase : ℕ) (hp : pbase + qcnnLayersParamCount (L :: rest) ≤ m) :
    qcnnSublayersPQC (L :: rest) pbase hp =
      qcnnSublayerPQC L pbase (by rw [qcnnLayersParamCount_cons] at hp; omega) ++
        qcnnSublayersPQC rest (pbase + L.length * 4)
          (by rw [qcnnLayersParamCount_cons] at hp; omega) := rfl

/-- Concrete `2^d`-qubit, `O(d) = O(log n)`-depth QCNN ansatz (`eq-gao43`, `main.tex:648`),
consisting of all `3d - 1` convolutional and pooling sublayers followed by the root 1-qubit
Euler layer `R_X, R_Z, R_X` on the root wire `2^d - 1`. -/
@[expose] noncomputable def qcnnPQC (d : ℕ) : PQC (2 ^ d) (qcnnParamCount d) :=
  let r : Fin (2 ^ d) := ⟨2 ^ d - 1, by
    have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩
  let base := qcnnLayersParamCount (qcnnAllSublayers d)
  qcnnSublayersPQC (qcnnAllSublayers d) 0 (by simp [qcnnParamCount]) ++
    RotAxis.X.gadget r ⟨base, by dsimp [base, qcnnParamCount]; omega⟩ ++
    RotAxis.Z.gadget r ⟨base + 1, by dsimp [base, qcnnParamCount]; omega⟩ ++
    RotAxis.X.gadget r ⟨base + 2, by dsimp [base, qcnnParamCount]; omega⟩

private theorem qcnnSublayerPQC_isAssumptionOne {n m : ℕ} :
    ∀ (L : QCNNSublayer n) (pbase : ℕ) (hp : pbase + L.length * 4 ≤ m),
      (qcnnSublayerPQC L pbase hp).IsAssumptionOne
  | [], _, _ => by rw [qcnnSublayerPQC, PQC.isAssumptionOne_iff]; simp
  | blk :: rest, pbase, hp => by
    rw [qcnnSublayerPQC, PQC.isAssumptionOne_append]
    exact ⟨qcnnBlockPQC_isAssumptionOne _ _ _ _ _ _ _,
      qcnnSublayerPQC_isAssumptionOne rest (pbase + 4) (by simp at hp; omega)⟩

private theorem qcnnSublayersPQC_isAssumptionOne {n m : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) (pbase : ℕ) (hp : pbase + qcnnLayersParamCount Ls ≤ m),
      (qcnnSublayersPQC Ls pbase hp).IsAssumptionOne
  | [], _, _ => by rw [qcnnSublayersPQC, PQC.isAssumptionOne_iff]; simp
  | L :: rest, pbase, hp => by
    have hpc : qcnnLayersParamCount (L :: rest) = L.length * 4 + qcnnLayersParamCount rest := by
      simp [qcnnLayersParamCount, add_mul]
    rw [qcnnSublayersPQC, PQC.isAssumptionOne_append]
    exact ⟨qcnnSublayerPQC_isAssumptionOne L pbase (by omega),
      qcnnSublayersPQC_isAssumptionOne rest (pbase + L.length * 4) (by omega)⟩

/-- `qcnnPQC d` satisfies Assumption 1(1) (`main.tex:192, 654`). -/
theorem qcnnPQC_isAssumptionOne (d : ℕ) : (qcnnPQC d).IsAssumptionOne := by
  have hrx : ∀ (q : Fin (2 ^ d)) (k : Fin (qcnnParamCount d)),
      (RotAxis.X.gadget q k).IsAssumptionOne := fun q k => by
    rw [RotAxis.gadget_X, PQC.isAssumptionOne_iff]; intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact ParameterizedGate.isAssumptionOne_rotX _ _
  have hrz : ∀ (q : Fin (2 ^ d)) (k : Fin (qcnnParamCount d)),
      (RotAxis.Z.gadget q k).IsAssumptionOne := fun q k => by
    rw [RotAxis.gadget_Z, PQC.isAssumptionOne_iff]; intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact ParameterizedGate.isAssumptionOne_rotZ _ _
  simp only [qcnnPQC, PQC.isAssumptionOne_append]
  exact ⟨⟨⟨qcnnSublayersPQC_isAssumptionOne _ _ _, hrx _ _⟩, hrz _ _⟩, hrx _ _⟩

/-- Parameter count of a single QCNN sublayer circuit. -/
theorem qcnnSublayerPQC_paramCount {n m : ℕ} :
    ∀ (L : QCNNSublayer n) (pbase : ℕ) (hp : pbase + L.length * 4 ≤ m) (j : Fin m),
      (qcnnSublayerPQC L pbase hp).paramCount j =
        if pbase ≤ j.1 ∧ j.1 < pbase + L.length * 4 then 1 else 0
  | [], pbase, _, j => by simp [qcnnSublayerPQC]
  | blk :: rest, pbase, hp, j => by
    rw [qcnnSublayerPQC, PQC.paramCount_append, qcnnBlockPQC_paramCount,
      qcnnSublayerPQC_paramCount rest (pbase + 4) (by simp at hp; omega) j]
    have hiff : ∀ c : ℕ, ∀ hc : pbase + c < m,
        (j = (⟨pbase + c, hc⟩ : Fin m) ↔ j.1 = pbase + c) := fun c hc =>
      ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    have h0 : ∀ hc : pbase < m, j = (⟨pbase, hc⟩ : Fin m) ↔ j.1 = pbase := fun _ =>
      ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    simp only [h0, hiff 1, hiff 2, hiff 3, List.length_cons]
    split_ifs <;> omega

/-- Parameter count of a list of QCNN sublayer circuits. -/
theorem qcnnSublayersPQC_paramCount {n m : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) (pbase : ℕ) (hp : pbase + qcnnLayersParamCount Ls ≤ m)
      (j : Fin m),
      (qcnnSublayersPQC Ls pbase hp).paramCount j =
        if pbase ≤ j.1 ∧ j.1 < pbase + qcnnLayersParamCount Ls then 1 else 0
  | [], pbase, _, j => by simp [qcnnSublayersPQC, qcnnLayersParamCount]
  | L :: rest, pbase, hp, j => by
    have hpc : qcnnLayersParamCount (L :: rest) = L.length * 4 + qcnnLayersParamCount rest := by
      simp [qcnnLayersParamCount, add_mul]
    rw [qcnnSublayersPQC, PQC.paramCount_append, qcnnSublayerPQC_paramCount,
      qcnnSublayersPQC_paramCount rest (pbase + L.length * 4) (by omega) j, hpc]
    split_ifs <;> omega

/-- Every parameter in `qcnnPQC d` occurs exactly once (`DistinctParams`). -/
theorem qcnnPQC_distinctParams (d : ℕ) : (qcnnPQC d).DistinctParams := by
  rw [PQC.distinctParams_iff]; intro j
  simp only [qcnnPQC, PQC.paramCount_append, qcnnSublayersPQC_paramCount,
    RotAxis.gadget_paramCount, zero_add]
  have hiff : ∀ c : ℕ, ∀ hc : qcnnLayersParamCount (qcnnAllSublayers d) + c < qcnnParamCount d,
      (j = (⟨qcnnLayersParamCount (qcnnAllSublayers d) + c, hc⟩ : Fin (qcnnParamCount d)) ↔
        j.1 = qcnnLayersParamCount (qcnnAllSublayers d) + c) := fun c hc =>
    ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  have h0 : ∀ hc : qcnnLayersParamCount (qcnnAllSublayers d) < qcnnParamCount d,
      j = (⟨qcnnLayersParamCount (qcnnAllSublayers d), hc⟩ : Fin (qcnnParamCount d)) ↔
      j.1 = qcnnLayersParamCount (qcnnAllSublayers d) := fun _ =>
    ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  simp only [h0, hiff 1, hiff 2]
  split_ifs <;> omega

/-! ### Part 4: Exact Circuit Peeling for `qcnnSublayersPQC` -/

private theorem qcnnBlock_peel_setup {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 : Fin m)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (C : PQC n m)
    (hC0 : C.paramCount p0 = 0 ∧ C.paramCount p1 = 0 ∧ C.paramCount p2 = 0 ∧ C.paramCount p3 = 0) :
    let c1 := C ++ RotAxis.X.gadget a p0
    let c2 := c1 ++ RotAxis.X.gadget b p1
    let c3 := c2 ++ czGadget a b hab
    let c4 := c3 ++ RotAxis.X.gadget a p2
    let c5 := c4 ++ RotAxis.X.gadget b p3
    C ++ qcnnBlockPQC a b hab p0 p1 p2 p3 = c5 ++ czGadget a b hab ∧
    c4.paramCount p3 = 0 ∧ c3.paramCount p2 = 0 ∧ c1.paramCount p1 = 0 := by
  refine ⟨by simp only [qcnnBlockPQC, List.append_assoc], ?_, ?_, ?_⟩
  · simp only [PQC.paramCount_append, hC0.2.2.2, czGadget_paramCount,
      RotAxis.gadget_paramCount_ne .X a h03.symm, RotAxis.gadget_paramCount_ne .X b h13.symm,
      RotAxis.gadget_paramCount_ne .X a h23.symm, add_zero]
  · simp only [PQC.paramCount_append, hC0.2.2.1, czGadget_paramCount,
      RotAxis.gadget_paramCount_ne .X a h02.symm, RotAxis.gadget_paramCount_ne .X b h12.symm,
      add_zero]
  · simp only [PQC.paramCount_append, hC0.2.1,
      RotAxis.gadget_paramCount_ne .X a h01.symm, add_zero]

private theorem peel_qcnnBlock_expect {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 : Fin m)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (C : PQC n m)
    (hC0 : C.paramCount p0 = 0 ∧ C.paramCount p1 = 0 ∧ C.paramCount p2 = 0 ∧ C.paramCount p3 = 0)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m (circuit2CopyExpect (C ++ qcnnBlockPQC a b hab p0 p1 p2 p3) (pauliDiag w) ρ) =
      uniformExpect m (circuit2CopyExpect C (pauliDiag (qcnnBlockOp a b w)) ρ) := by
  rcases qcnnBlock_peel_setup a b hab p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 C hC0 with
    ⟨happ, hc4, hc3, hc1⟩
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyExpect_append_czGadget _ a b hab _ _ θ,
    czPullback_pauliDiag a b hab,
    uniformExpect_circuit2CopyExpect_append_rot _ .X b p3 hc4, avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyExpect_append_rot _ .X a p2 hc3, avgRotPullback_pauliDiag,
    uniformExpect_congr fun θ => circuit2CopyExpect_append_czGadget _ a b hab _ _ θ,
    czPullback_pauliDiag a b hab,
    uniformExpect_circuit2CopyExpect_append_rot _ .X b p1 hc1, avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyExpect_append_rot C .X a p0 hC0.1, avgRotPullback_pauliDiag]
  rfl

private theorem peel_qcnnBlock_derivSq_ne {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 j : Fin m)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hj : p0 ≠ j ∧ p1 ≠ j ∧ p2 ≠ j ∧ p3 ≠ j)
    (C : PQC n m)
    (hC0 : C.paramCount p0 = 0 ∧ C.paramCount p1 = 0 ∧ C.paramCount p2 = 0 ∧ C.paramCount p3 = 0)
    (hdist : (C ++ qcnnBlockPQC a b hab p0 p1 p2 p3).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m
        (circuit2CopyDerivSq (C ++ qcnnBlockPQC a b hab p0 p1 p2 p3) j (pauliDiag w) ρ) =
      uniformExpect m (circuit2CopyDerivSq C j (pauliDiag (qcnnBlockOp a b w)) ρ) := by
  rcases qcnnBlock_peel_setup a b hab p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 C hC0 with
    ⟨happ, hc4, hc3, hc1⟩
  have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hd5 := hdl (happ ▸ hdist)
  have hd4 := hdl hd5
  have hd2 := hdl (hdl hd4)
  have hd1 := hdl hd2
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget _ j a b hab _ _ θ,
    czPullback_pauliDiag a b hab,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b hj.2.2.2 hc4 hd5,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X a hj.2.2.1 hc3 hd4,
    avgRotPullback_pauliDiag,
    uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget _ j a b hab _ _ θ,
    czPullback_pauliDiag a b hab,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b hj.2.1 hc1 hd2,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne C .X a hj.1 hC0.1 hd1,
    avgRotPullback_pauliDiag]
  rfl

private theorem peel_qcnnBlock_derivSq_eq {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (p0 p1 p2 p3 : Fin m) (s : Fin 4)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (C : PQC n m)
    (hC0 : C.paramCount p0 = 0 ∧ C.paramCount p1 = 0 ∧ C.paramCount p2 = 0 ∧ C.paramCount p3 = 0)
    (hdist : (C ++ qcnnBlockPQC a b hab p0 p1 p2 p3).DistinctParams)
    (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m
        (circuit2CopyDerivSq (C ++ qcnnBlockPQC a b hab p0 p1 p2 p3)
          (match s with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3) (pauliDiag w) ρ) =
      uniformExpect m (circuit2CopyExpect C (pauliDiag (qcnnDiffBlockOp a b s w)) ρ) := by
  rcases qcnnBlock_peel_setup a b hab p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 C hC0 with
    ⟨happ, hc4, hc3, hc1⟩
  have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro r
    have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
  have hd5 := hdl (happ ▸ hdist)
  have hd4 := hdl hd5
  have hd2 := hdl (hdl hd4)
  have hd1 := hdl hd2
  rw [happ,
    uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget _ _ a b hab _ _ θ,
    czPullback_pauliDiag a b hab]
  fin_cases s
  · change uniformExpect m (circuit2CopyDerivSq _ p0 (pauliDiag _) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b h03.symm hc4 hd5,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X a h02.symm hc3 hd4,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget _ p0 a b hab _ _ θ,
      czPullback_pauliDiag a b hab,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b h01.symm hc1 hd2,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq C .X a p0 hC0.1 hd1,
      derivRotPullback_pauliDiag]; rfl
  · change uniformExpect m (circuit2CopyDerivSq _ p1 (pauliDiag _) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b h13.symm hc4 hd5,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X a h12.symm hc3 hd4,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget _ p1 a b hab _ _ θ,
      czPullback_pauliDiag a b hab,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .X b p1 hc1 hd2,
      derivRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot C .X a p0 hC0.1,
      avgRotPullback_pauliDiag]; rfl
  · change uniformExpect m (circuit2CopyDerivSq _ p2 (pauliDiag _) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .X b h23.symm hc4 hd5,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .X a p2 hc3 hd4,
      derivRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyExpect_append_czGadget _ a b hab _ _ θ,
      czPullback_pauliDiag a b hab,
      uniformExpect_circuit2CopyExpect_append_rot _ .X b p1 hc1,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot C .X a p0 hC0.1,
      avgRotPullback_pauliDiag]; rfl
  · change uniformExpect m (circuit2CopyDerivSq _ p3 (pauliDiag _) ρ) = _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .X b p3 hc4 hd5,
      derivRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot _ .X a p2 hc3,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyExpect_append_czGadget _ a b hab _ _ θ,
      czPullback_pauliDiag a b hab,
      uniformExpect_circuit2CopyExpect_append_rot _ .X b p1 hc1,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyExpect_append_rot C .X a p0 hC0.1,
      avgRotPullback_pauliDiag]; rfl

private theorem qcnnSublayer_peel_setup {n m : ℕ} (blk : QCNNBlockSpec n)
    (rest : QCNNSublayer n) (pbase : ℕ) (hp : pbase + (blk :: rest).length * 4 ≤ m) (C : PQC n m)
    (hC0 : ∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (blk :: rest).length * 4 → C.paramCount r = 0) :
    let p0 : Fin m := ⟨pbase, by simp at hp; omega⟩
    let p1 : Fin m := ⟨pbase + 1, by simp at hp; omega⟩
    let p2 : Fin m := ⟨pbase + 2, by simp at hp; omega⟩
    let p3 : Fin m := ⟨pbase + 3, by simp at hp; omega⟩
    let B := qcnnBlockPQC blk.a blk.b blk.hab p0 p1 p2 p3
    C ++ qcnnSublayerPQC (blk :: rest) pbase hp =
      (C ++ B) ++ qcnnSublayerPQC rest (pbase + 4) (by simp at hp; omega) ∧
    (∀ r : Fin m, pbase + 4 ≤ r.1 → r.1 < pbase + 4 + rest.length * 4 →
      (C ++ B).paramCount r = 0) ∧
    (C.paramCount p0 = 0 ∧ C.paramCount p1 = 0 ∧ C.paramCount p2 = 0 ∧ C.paramCount p3 = 0) ∧
    (p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) := by
  refine ⟨by simp only [qcnnSublayerPQC, List.append_assoc], ?_, ?_, ?_⟩
  · intro r hlo hhi
    rw [PQC.paramCount_append, hC0 r (by omega) (by simp; omega), qcnnBlockPQC_paramCount]
    have hne : ∀ k : ℕ, ∀ hk : pbase + k < m, k < 4 → r ≠ (⟨pbase + k, hk⟩ : Fin m) :=
      fun k _ _ h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne0 : r ≠ ⟨pbase, by simp at hp; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne0, hne 1 _ (by omega), hne 2 _ (by omega), hne 3 _ (by omega)]
  · exact ⟨hC0 _ (by dsimp; omega) (by simp), hC0 _ (by dsimp; omega) (by simp; omega),
      hC0 _ (by dsimp; omega) (by simp; omega), hC0 _ (by dsimp; omega) (by simp; omega)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-- Exact expectation peeling across a single QCNN sublayer. -/
theorem peel_qcnnSublayer_expect {n m : ℕ} :
    ∀ (L : QCNNSublayer n) (pbase : ℕ) (hp : pbase + L.length * 4 ≤ m) (C : PQC n m),
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + L.length * 4 → C.paramCount r = 0) →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m (circuit2CopyExpect (C ++ qcnnSublayerPQC L pbase hp) (pauliDiag w) ρ) =
        uniformExpect m (circuit2CopyExpect C (pauliDiag (qcnnSublayerOp L w)) ρ)
  | [], _, _, _, _, _, _ => by simp [qcnnSublayerPQC, qcnnSublayerOp]
  | blk :: rest, pbase, hp, C, hC0, w, ρ => by
    rcases qcnnSublayer_peel_setup blk rest pbase hp C hC0 with
      ⟨happ, hCB0, hC0B, h01, h02, h03, h12, h13, h23⟩
    rw [happ, peel_qcnnSublayer_expect rest (pbase + 4) (by simp at hp; omega) _ hCB0,
      peel_qcnnBlock_expect blk.a blk.b blk.hab _ _ _ _ h01 h02 h03 h12 h13 h23 C hC0B]
    rfl

/-- Exact derivative-squared peeling across a single QCNN sublayer. -/
theorem peel_qcnnSublayer_derivSq {n m : ℕ} :
    ∀ (L : QCNNSublayer n) (pbase : ℕ) (hp : pbase + L.length * 4 ≤ m) (C : PQC n m) (j : Fin m),
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + L.length * 4 → C.paramCount r = 0) →
      (C ++ qcnnSublayerPQC L pbase hp).DistinctParams →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (pbase ≤ j.1 ∧ j.1 < pbase + L.length * 4 →
        uniformExpect m
            (circuit2CopyDerivSq (C ++ qcnnSublayerPQC L pbase hp) j (pauliDiag w) ρ) =
          uniformExpect m (circuit2CopyExpect C
            (pauliDiag (qcnnDiffSublayerOp L ((j.1 - pbase) / 4)
              ⟨(j.1 - pbase) % 4, Nat.mod_lt _ (by norm_num)⟩ w)) ρ)) ∧
      (¬(pbase ≤ j.1 ∧ j.1 < pbase + L.length * 4) →
        uniformExpect m
            (circuit2CopyDerivSq (C ++ qcnnSublayerPQC L pbase hp) j (pauliDiag w) ρ) =
          uniformExpect m (circuit2CopyDerivSq C j (pauliDiag (qcnnSublayerOp L w)) ρ))
  | [], pbase, _, C, j, _, _, w, ρ => ⟨fun h => by simp at h; omega,
    fun _ => by simp [qcnnSublayerPQC, qcnnSublayerOp]⟩
  | blk :: rest, pbase, hp, C, j, hC0, hdist, w, ρ => by
    rcases qcnnSublayer_peel_setup blk rest pbase hp C hC0 with
      ⟨happ, hCB0, hC0B, h01, h02, h03, h12, h13, h23⟩
    have hdl : ∀ {A B' : PQC n m}, (A ++ B').DistinctParams → A.DistinctParams := by
      intro A B' hAB; rw [PQC.distinctParams_iff]; intro r
      have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
    have hd_all := happ ▸ hdist
    have hd_CB := hdl hd_all
    constructor
    · intro hj
      by_cases hfirst : j.1 < pbase + 4
      · have hnotR : ¬(pbase + 4 ≤ j.1 ∧ j.1 < pbase + 4 + rest.length * 4) := by omega
        have hdiv : (j.1 - pbase) / 4 = 0 := by omega
        let s : Fin 4 := ⟨(j.1 - pbase) % 4, Nat.mod_lt _ (by norm_num)⟩
        have hjeq : (match s with
            | 0 => (⟨pbase, by simp at hp; omega⟩ : Fin m)
            | 1 => ⟨pbase + 1, by simp at hp; omega⟩
            | 2 => ⟨pbase + 2, by simp at hp; omega⟩
            | 3 => ⟨pbase + 3, by simp at hp; omega⟩) = j := by
          have hs_val : s.1 = j.1 - pbase := by dsimp [s]; omega
          generalize s = s' at hs_val ⊢
          fin_cases s' <;> exact Fin.ext (by dsimp at hs_val ⊢; omega)
        rw [happ,
          (peel_qcnnSublayer_derivSq rest (pbase + 4) (by simp at hp; omega) _ j hCB0
            hd_all w ρ).2 hnotR]
        conv_lhs => rw [← hjeq]
        rw [peel_qcnnBlock_derivSq_eq blk.a blk.b blk.hab _ _ _ _ s h01 h02 h03 h12 h13 h23
            C hC0B hd_CB,
          hdiv]; rfl
      · have hinR : pbase + 4 ≤ j.1 ∧ j.1 < pbase + 4 + rest.length * 4 := by
          simp only [List.length_cons] at hj; omega
        have hdiv : (j.1 - pbase) / 4 = (j.1 - (pbase + 4)) / 4 + 1 := by omega
        have hmod : (j.1 - pbase) % 4 = (j.1 - (pbase + 4)) % 4 := by omega
        rw [happ,
          (peel_qcnnSublayer_derivSq rest (pbase + 4) (by simp at hp; omega) _ j hCB0
            hd_all w ρ).1 hinR,
          peel_qcnnBlock_expect blk.a blk.b blk.hab _ _ _ _ h01 h02 h03 h12 h13 h23 C hC0B,
          hdiv]
        have hfin : (⟨(j.1 - pbase) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
            ⟨(j.1 - (pbase + 4)) % 4, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext hmod
        rw [hfin]; rfl
    · intro hj
      have hnotR : ¬(pbase + 4 ≤ j.1 ∧ j.1 < pbase + 4 + rest.length * 4) := by
        simp only [List.length_cons] at hj; omega
      have hjB : (⟨pbase, by simp at hp; omega⟩ : Fin m) ≠ j ∧
          ⟨pbase + 1, by simp at hp; omega⟩ ≠ j ∧
          ⟨pbase + 2, by simp at hp; omega⟩ ≠ j ∧
          ⟨pbase + 3, by simp at hp; omega⟩ ≠ j := by
        simp only [List.length_cons] at hj
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      rw [happ,
        (peel_qcnnSublayer_derivSq rest (pbase + 4) (by simp at hp; omega) _ j hCB0
          hd_all w ρ).2 hnotR,
        peel_qcnnBlock_derivSq_ne blk.a blk.b blk.hab _ _ _ _ j h01 h02 h03 h12 h13 h23
          hjB C hC0B hd_CB]
      rfl

end Papers.arxiv_2102_01828

end
