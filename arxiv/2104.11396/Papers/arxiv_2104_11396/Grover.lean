module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import Papers.arxiv_2104_11396.Gates

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover's Search Algorithm and Exact CP-Rank Analysis

Formalizes Sections 6.1–6.2 (`search.tex`) and Theorem B.1 (`appendix.tex`) of
`arXiv:2104.11396v1` on `QuantumInformation.QubitSpace n` inside
`namespace Papers.arxiv_2104_11396` under standard Lean axioms. (The rank-2 approximate Grover
analysis of Section 6.2 and Theorem B.2 is formalized in `Papers.arxiv_2104_11396.GroverApprox`.)

## Main declarations

- `uniformSuperposition`, `hadamardAll`, `groverOracle`, `groverDiffuser`, `groverIter`,
  `markedSuperposition`, `unmarkedSuperposition`, `cpRank_groverSingle_intermediate_le_two`,
  `cpRank_groverIter_le_card_succ`, `pureProjector`, `basisPhaseFlip`, `cpRank_groverOracle_le`,
  `cpRank_groverIter_step_le`, `thm_grover_step_rank`.

## Source correspondence

- `search.tex`: `uniformSuperposition`, `hadamardAll`, `groverOracle`, `groverDiffuser`,
  `groverIter`, `groverDiffuser_eq_hadamardAll_conj`, `fig3_neg_groverDiffuser`,
  `groverOracle_singleton_span`, `cpRank_groverSingle_intermediate_le_two`, `markedSuperposition`,
  `unmarkedSuperposition`, `groverIter_markedSuperposition`, `groverIter_unmarkedSuperposition`,
  `unmarkedSuperposition_eq_sub`, `cpRank_groverIter_le_card_succ`,
  `groverOracle_fiveQubit_twoMarked_comp`, `groverOracle_fiveQubit_twoMarked_elim`.
- `appendix.tex`: `pureProjector`, `basisPhaseFlip`,
  `basisPhaseFlip_eq_multiControlledGate`, `groverOracle_eq_foldr_basisPhaseFlip`,
  `groverOracle_eq_sub_sum_pureProjector`, `cpRank_groverOracle_le`, `cpRank_groverIter_step_le`,
  `thm_grover_step_rank`.

## Formalization Notes

- `search.tex` eq. (6.1) writes $U^{(o)} U^{(d)}$ while eq. (6.7), Fig. 3, and eqs. (B.5)–(B.6)
  use $U^{(d)} U^{(o)}$ (`grover_eq61_order_ne_eq67`); eq. (B.2) writes $U^{(g)}$ for $U^{(o)}$.
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Uniform superposition, Hadamard layer, Grover oracle, and diffusion operator -/

private lemma norm_ket_eq_one {n : ℕ} (x : Fin n → Bool) : ‖(ket x : QubitSpace n)‖ = 1 := by
  rw [ket_def, PiLp.norm_single, norm_one]

/-- Uniform superposition $|h\rangle = H^{\otimes n}|0^n\rangle$ in `QubitSpace n`. -/
noncomputable def uniformSuperposition (n : ℕ) : QubitSpace n :=
  pureQubitState (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)

theorem uniformSuperposition_def (n : ℕ) :
    uniformSuperposition n = pureQubitState (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by
  rw [uniformSuperposition]

@[simp, grind =]
theorem uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [uniformSuperposition_def, pureQubitState_apply]
  have hfac : ∀ i : Fin n,
      (hadamardMat *ᵥ qubitBasisVec false) (x i) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    fun _ ↦ by simp [Matrix.mulVec, dotProduct]
  have hpow : ∀ m : ℕ, (Real.sqrt 2) ^ m = Real.sqrt (2 ^ m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (by positivity)]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (show ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (Real.sqrt (2 ^ n : ℝ))⁻¹ by
    rw [inv_pow, hpow])

@[simp]
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ x : Fin n → Bool, ‖(uniformSuperposition n).ofLp x‖ ^ 2 = ((2 ^ n : ℝ))⁻¹ :=
      fun _ ↦ by
        rw [uniformSuperposition_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (uniformSuperposition n)]

/-- `uniformSuperposition n` is a normalized quantum state. -/
theorem isNormalizedState_uniformSuperposition (n : ℕ) :
    IsNormalizedState (uniformSuperposition n) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_self_eq_norm_sq_to_K,
    norm_uniformSuperposition]; simp

/-- For $n \ge 1$, `uniformSuperposition n` has exact CP rank $1$. -/
@[simp]
theorem cpRank_uniformSuperposition (n : ℕ) [NeZero n] : cpRank (uniformSuperposition n) = 1 := by
  rw [uniformSuperposition_def]
  refine cpRank_pureQubitState_eq_one fun _ h0 ↦ ?_
  have hval := congr_fun h0 false
  simp [Matrix.mulVec, dotProduct, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] at hval

@[simp]
theorem inner_uniformSuperposition_ket {n : ℕ} (x : Fin n → Bool) :
    ⟪uniformSuperposition n, ket x⟫_ℂ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [inner_ket_right, uniformSuperposition_apply, Complex.conj_ofReal]

@[simp]
theorem inner_ket_uniformSuperposition {n : ℕ} (x : Fin n → Bool) :
    ⟪ket x, uniformSuperposition n⟫_ℂ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [inner_ket_left, uniformSuperposition_apply]

private noncomputable def hadamardPrefix (n : ℕ) :
    ∀ k : ℕ, k ≤ n → QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n
  | 0, _ => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | k + 1, hk => (hadamardPrefix n k (Nat.le_of_succ_le hk)).trans
      (singleQubitUnitary ⟨k, hk⟩ hadamardMat conjTranspose_hadamardMat_mul_self)

private lemma hadamardPrefix_pure (n : ℕ) (a : Fin n → Bool → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n), hadamardPrefix n k hk (pureQubitState a) =
      pureQubitState (fun i ↦ if i.1 < k then hadamardMat *ᵥ a i else a i)
  | 0, _ => by simp [hadamardPrefix]
  | k + 1, hk => by
    simp only [hadamardPrefix, LinearIsometryEquiv.trans_apply, singleQubitUnitary_apply]
    rw [hadamardPrefix_pure n a k (Nat.le_of_succ_le hk), singleQubitGate_pureQubitState]
    refine congr_arg pureQubitState (funext fun i ↦ ?_)
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; simp
    · have : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
      rw [Function.update_of_ne hik]; simp [show (i.1 < k + 1) ↔ (i.1 < k) by omega]

/-- Multi-qubit Hadamard layer $H^{\otimes n}$ applying `hadamardMat` on all $n$ wires. -/
noncomputable def hadamardAll (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  hadamardPrefix n n le_rfl

@[simp]
theorem hadamardAll_pureQubitState {n : ℕ} (a : Fin n → Bool → ℂ) :
    hadamardAll n (pureQubitState a) = pureQubitState (fun i ↦ hadamardMat *ᵥ a i) := by
  simpa [hadamardAll] using hadamardPrefix_pure n a n le_rfl

@[simp]
theorem hadamardAll_ket_false (n : ℕ) :
    hadamardAll n (ket (fun _ : Fin n ↦ false)) = uniformSuperposition n := by
  rw [ket_eq_pureQubitState, hadamardAll_pureQubitState, uniformSuperposition_def]

@[simp]
theorem hadamardAll_involutive {n : ℕ} (ψ : QubitSpace n) :
    hadamardAll n (hadamardAll n ψ) = ψ := by
  have hexp : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by ext y; simp [WithLp.ofLp_sum]
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum]; conv_rhs => rw [hexp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, ket_eq_pureQubitState, hadamardAll_pureQubitState,
    hadamardAll_pureQubitState]
  congr 2; ext i b
  exact congr_fun (by rw [Matrix.mulVec_mulVec, hadamardMat_mul_self, Matrix.one_mulVec]) b

@[simp]
theorem hadamardAll_symm (n : ℕ) : (hadamardAll n).symm = hadamardAll n :=
  LinearIsometryEquiv.ext fun ψ ↦ (hadamardAll n).symm_apply_eq.mpr (hadamardAll_involutive ψ).symm

/-- `hadamardAll n` preserves `cpRank` on `QubitSpace n` for $n \ge 1$. -/
@[simp]
theorem cpRank_hadamardAll {n : ℕ} [NeZero n] (ψ : QubitSpace n) :
    cpRank (hadamardAll n ψ) = cpRank ψ := by
  have hle : ∀ φ : QubitSpace n, cpRank (hadamardAll n φ) ≤ cpRank φ := fun φ ↦ by
    obtain ⟨A, hA⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank φ)))
    rw [cpRank_le_iff, hasCPRankAtMost_iff]; refine ⟨fun i ↦ hadamardMat * A i, ?_⟩
    have hcalc : cpEval (fun i ↦ hadamardMat * A i) = hadamardAll n (cpEval A) := by
      rw [cpEval_def, cpEval_def, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hadamardAll_pureQubitState]
      exact congr_arg pureQubitState (funext fun i ↦ funext fun b ↦ by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])
    rw [hcalc, hA]
  exact le_antisymm (hle ψ) (by simpa [hadamardAll_involutive] using hle (hadamardAll n ψ))

/-- Grover phase-flip oracle $U^{(o)}$ negating computational basis states in $A$. -/
noncomputable def groverOracle {n : ℕ} (A : Finset (Fin n → Bool)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n := QuantumQuery.phaseFlip (· ∈ A)

theorem groverOracle_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    groverOracle A = QuantumQuery.phaseFlip (· ∈ A) := by rw [groverOracle]

@[simp, grind =]
theorem groverOracle_apply {n : ℕ} (A : Finset (Fin n → Bool)) (ψ : QubitSpace n)
    (x : Fin n → Bool) : (groverOracle A ψ).ofLp x = if x ∈ A then -ψ.ofLp x else ψ.ofLp x := by
  rw [groverOracle_def, QuantumQuery.phaseFlip_apply]

theorem groverOracle_ket {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    groverOracle A (ket x) = if x ∈ A then -ket x else ket x := by
  ext y; by_cases hyx : y = x
  · subst hyx; by_cases hx : y ∈ A <;> simp [hx]
  · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hyx, hx, hy]

/-- Householder reflection $2|0^n\rangle\langle 0^n| - I$ across $|0^n\rangle$. -/
noncomputable def zeroStateReflector (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.reflectUnitVec (ket (fun _ : Fin n ↦ false)) (norm_ket_eq_one _)

theorem zeroStateReflector_apply (n : ℕ) (ψ : QubitSpace n) :
    zeroStateReflector n ψ =
      (2 * ⟪ket (fun _ : Fin n ↦ false), ψ⟫_ℂ) • ket (fun _ : Fin n ↦ false) - ψ := by
  rw [zeroStateReflector, QuantumQuery.reflectUnitVec_apply]

@[simp, grind =]
theorem zeroStateReflector_ofLp (n : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (zeroStateReflector n ψ).ofLp x =
      if x = (fun _ : Fin n ↦ false) then ψ.ofLp x else -ψ.ofLp x := by
  rw [zeroStateReflector_apply, PiLp.sub_apply, PiLp.smul_apply, ket_apply, inner_ket_left,
    smul_eq_mul]
  by_cases hx : x = (fun _ : Fin n ↦ false)
  · subst hx; simp; ring
  · simp [hx]

/-- Grover diffusion operator $U^{(d)} = 2|h\rangle\langle h| - I$. -/
noncomputable def groverDiffuser (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.reflectUnitVec (uniformSuperposition n) (norm_uniformSuperposition n)

theorem groverDiffuser_def (n : ℕ) :
    groverDiffuser n =
      QuantumQuery.reflectUnitVec (uniformSuperposition n) (norm_uniformSuperposition n) := by
  rw [groverDiffuser]

theorem groverDiffuser_apply (n : ℕ) (ψ : QubitSpace n) :
    groverDiffuser n ψ = (2 * ⟪uniformSuperposition n, ψ⟫_ℂ) • uniformSuperposition n - ψ := by
  rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_apply]

/-- Factorization $U^{(d)} = H^{\otimes n}(2|0^n\rangle\langle 0^n| - I)H^{\otimes n}$. -/
theorem groverDiffuser_eq_hadamardAll_conj (n : ℕ) :
    groverDiffuser n = ((hadamardAll n).trans (zeroStateReflector n)).trans (hadamardAll n) := by
  apply LinearIsometryEquiv.ext; intro ψ
  have hconj := QuantumQuery.reflectUnitVec_conj (hadamardAll n) (ket (fun _ : Fin n ↦ false))
    (norm_ket_eq_one _)
  rw [hadamardAll_symm] at hconj; rw [groverDiffuser_def, zeroStateReflector]
  simpa only [QuantumQuery.reflectUnitVec_apply, hadamardAll_ket_false] using
    (LinearIsometryEquiv.congr_fun hconj ψ).symm

/-- Circuit identity implementing $-U^{(d)}$ for $n \ge 1$ via $H^{\otimes n}$, $X$ on wire
$n - 1$, $0$-controlled $Z$ on wires $0, \dots, n - 2$ targeting wire $n - 1$, $X$, and
$H^{\otimes n}$. -/
theorem fig3_neg_groverDiffuser (n : ℕ) [NeZero n] (ψ : QubitSpace n) :
    let t : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let ctrls : List (Fin n × Bool) := (List.finRange (n - 1)).map fun i ↦
      (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩, false)
    hadamardAll n (singleQubitGate t pauliXComplexMat (multiControlledGate ctrls t pauliZComplexMat
      (singleQubitGate t pauliXComplexMat (hadamardAll n ψ)))) = -groverDiffuser n ψ := by
  intro t ctrls
  have hmid : ∀ φ : QubitSpace n, singleQubitGate t pauliXComplexMat
      (multiControlledGate ctrls t pauliZComplexMat (singleQubitGate t pauliXComplexMat φ)) =
      -zeroStateReflector n φ := fun φ ↦ by
    ext x
    have hX : ∀ χ : QubitSpace n, ∀ y : Fin n → Bool,
        (singleQubitGate t pauliXComplexMat χ).ofLp y = χ.ofLp (Function.update y t (!y t)) :=
      fun _ y ↦ by cases hy : y t <;> simp [hy]
    have hall : ctrls.all (fun cb ↦ Function.update x t (!x t) cb.1 == cb.2) =
        decide (∀ i : Fin n, i ≠ t → x i = false) := by
      rw [Bool.eq_iff_iff]
      simp only [ctrls, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
        Function.comp_apply, beq_iff_eq, decide_eq_true_iff]
      refine ⟨fun h i hit ↦ ?_, fun h j ↦ ?_⟩
      · have hlt : i.1 < n - 1 := by
          have := i.2; have : i.1 ≠ n - 1 := fun e ↦ hit (Fin.ext e); omega
        have hjne : (⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.sub_le n 1)⟩ : Fin n) ≠ t :=
          fun e ↦ by have := congr_arg Fin.val e; dsimp [t] at this; omega
        have hi := h ⟨i.1, hlt⟩; rwa [Function.update_of_ne hjne] at hi
      · have hjne : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ : Fin n) ≠ t :=
          fun e ↦ by have := congr_arg Fin.val e; dsimp [t] at this; omega
        rw [Function.update_of_ne hjne]; exact h _ hjne
    rw [hX, multiControlledGate_apply, hall, PiLp.neg_apply, zeroStateReflector_ofLp]
    by_cases hctrl : ∀ i : Fin n, i ≠ t → x i = false
    · simp only [decide_eq_true hctrl, ↓reduceIte, Fintype.sum_bool, hX, Function.update_self,
        Function.update_idem, pauliZComplexMat_apply]
      cases hxt : x t
      · have hx0 : x = fun _ ↦ false := funext fun i ↦ by
          by_cases hit : i = t; · subst hit; exact hxt
          · exact hctrl i hit
        simp [hx0]
      · have hxne : x ≠ fun _ ↦ false := fun h ↦ by have := congr_fun h t; simp [hxt] at this
        have hup : Function.update x t true = x := by rw [← hxt, Function.update_eq_self]
        simp [hxne, hup]
    · have hxne : x ≠ fun _ ↦ false := fun h ↦ hctrl fun i _ ↦ congr_fun h i
      simp [hctrl, hxne, hX, Function.update_idem]
  rw [hmid, map_neg, groverDiffuser_eq_hadamardAll_conj]; rfl

/-- Standard Grover iteration $U^{(g)} = U^{(d)} U^{(o)}$. -/
noncomputable def groverIter {n : ℕ} (A : Finset (Fin n → Bool)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n := (groverOracle A).trans (groverDiffuser n)

theorem groverIter_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    groverIter A = (groverOracle A).trans (groverDiffuser n) := by rw [groverIter]

@[simp]
theorem groverIter_apply {n : ℕ} (A : Finset (Fin n → Bool)) (ψ : QubitSpace n) :
    groverIter A ψ = groverDiffuser n (groverOracle A ψ) := by
  rw [groverIter_def, LinearIsometryEquiv.trans_apply]

/-- Normalized uniform superposition $|A\rangle = |A|^{-1/2} \sum_{x \in A} |x\rangle$. -/
noncomputable def markedSuperposition {n : ℕ} (A : Finset (Fin n → Bool)) : QubitSpace n :=
  (((Real.sqrt (A.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x ∈ A, ket x

theorem markedSuperposition_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    markedSuperposition A = (((Real.sqrt (A.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x ∈ A, ket x := by
  rw [markedSuperposition]

/-- Normalized uniform superposition $|B\rangle = |A^c|^{-1/2} \sum_{x \notin A} |x\rangle$. -/
noncomputable def unmarkedSuperposition {n : ℕ} (A : Finset (Fin n → Bool)) : QubitSpace n :=
  markedSuperposition Aᶜ

theorem unmarkedSuperposition_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    unmarkedSuperposition A = markedSuperposition Aᶜ := by rw [unmarkedSuperposition]

@[simp]
private lemma card_compl_qubit {n : ℕ} (A : Finset (Fin n → Bool)) : Aᶜ.card = 2 ^ n - A.card := by
  rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

@[simp, grind =]
theorem markedSuperposition_apply {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (markedSuperposition A).ofLp x =
      if x ∈ A then (((Real.sqrt (A.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [markedSuperposition_def, PiLp.smul_apply, WithLp.ofLp_sum]

/-- Witness on $n = 2$ qubits showing $U^{(o)} U^{(d)}$ disagrees with both the invariant-subspace
formula for $U^{(d)} U^{(o)}|x^\ast\rangle$ and $U^{(d)} U^{(o)}|h\rangle$. -/
theorem grover_eq61_order_ne_eq67 :
    let xStar : Fin 2 → Bool := fun _ ↦ false
    groverOracle {xStar} (groverDiffuser 2 (ket xStar)) ≠
        (((1 - 2 * 1 / 4 : ℝ) : ℂ) • ket xStar -
          ((2 * Real.sqrt (1 * 3) / 4 : ℝ) : ℂ) • unmarkedSuperposition {xStar}) ∧
      groverOracle {xStar} (groverDiffuser 2 (uniformSuperposition 2)) ≠
        groverIter {xStar} (uniformSuperposition 2) := by
  intro xStar
  have hsqrt4 : Real.sqrt (2 ^ 2 : ℝ) = 2 := by
    rw [show (2 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let y : Fin 2 → Bool := fun _ ↦ true
  have hy_ne : y ≠ xStar := fun h ↦ by have := congr_fun h 0; simp [y, xStar] at this
  have hy_compl : y ∈ ({xStar} : Finset (Fin 2 → Bool))ᶜ := by simp [hy_ne]
  have hcard_compl : (({xStar} : Finset (Fin 2 → Bool))ᶜ).card = 3 := by decide
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hval := congr_arg (fun v : QubitSpace 2 ↦ v.ofLp y) heq
    simp only [groverOracle_apply, Finset.mem_singleton, hy_ne, ↓reduceIte, groverDiffuser_apply,
      inner_uniformSuperposition_ket, PiLp.sub_apply, PiLp.smul_apply, uniformSuperposition_apply,
      ket_apply, smul_eq_mul, unmarkedSuperposition_def, markedSuperposition_apply, hy_compl,
      hcard_compl, hsqrt4] at hval
    have h3 : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hre := congr_arg Complex.re hval
    have hlhs : ((2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) - 0).re = 1 / 2 := by
      norm_num
    have hrhs : (((1 - 2 * 1 / 4 : ℝ) : ℂ) * 0 -
        ((2 * Real.sqrt (1 * 3) / 4 : ℝ) : ℂ) * (((Real.sqrt (3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)).re =
        -(1 / 2) := by
      simp only [mul_zero, zero_sub, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re,
        one_mul, Nat.cast_ofNat]
      field_simp [h3]; ring
    rw [hlhs, hrhs] at hre; norm_num at hre
  · have hval := congr_arg (fun v : QubitSpace 2 ↦ v.ofLp xStar) heq
    have hhor : groverOracle {xStar} (uniformSuperposition 2) =
        uniformSuperposition 2 - ket xStar := by
      ext x; by_cases hx : x = xStar <;> simp [hx, hsqrt4]; ring
    have hinner_oh : ⟪uniformSuperposition 2, groverOracle {xStar} (uniformSuperposition 2)⟫_ℂ =
        (1 / 2 : ℂ) := by
      rw [hhor, inner_sub_right, inner_self_eq_norm_sq_to_K, norm_uniformSuperposition,
        inner_uniformSuperposition_ket, hsqrt4]; norm_num
    rw [show groverDiffuser 2 (uniformSuperposition 2) = uniformSuperposition 2 by
        rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_self],
      groverIter_apply, groverDiffuser_apply, hinner_oh] at hval
    simp only [groverOracle_apply, Finset.mem_singleton, ↓reduceIte, PiLp.sub_apply,
      PiLp.smul_apply, uniformSuperposition_apply, hsqrt4, smul_eq_mul] at hval
    norm_num at hval


/-! ### 2. Single-marked and multi-marked invariant subspaces and CP-rank bounds -/

/-- Action of `groverOracle {xStar}` on $\alpha|h\rangle + \beta|x^\ast\rangle$. -/
theorem groverOracle_singleton_span {n : ℕ} (xStar : Fin n → Bool) (α β : ℂ) :
    groverOracle {xStar} (α • uniformSuperposition n + β • ket xStar) =
      α • uniformSuperposition n -
        (α * ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) + β) • ket xStar := by
  ext y
  simp only [groverOracle_apply, Finset.mem_singleton, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, uniformSuperposition_apply, ket_apply]
  by_cases hy : y = xStar
  · subst hy; simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv]
    ring
  · simp [hy]

/-- Four-sublayer decomposition of $T$ single-marked Grover iterations. -/
noncomputable def groverSingleSublayer {n : ℕ} (xStar : Fin n → Bool) (T : ℕ)
    (k : Fin (4 * T)) : QubitSpace n → QubitSpace n :=
  match k.1 % 4 with
  | 0 => groverOracle {xStar} | 1 => hadamardAll n | 2 => zeroStateReflector n | _ => hadamardAll n

private lemma cpRank_le_two_of_mem_span_pair {n : ℕ} [NeZero n] {u v ψ : QubitSpace n}
    (hu : cpRank u ≤ 1) (hv : cpRank v ≤ 1)
    (hψ : ψ ∈ Submodule.span ℂ ({u, v} : Set (QubitSpace n))) : cpRank ψ ≤ 2 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hψ
  exact (cpRank_add_le _ _).trans
    (Nat.add_le_add ((cpRank_smul_le α u).trans hu) ((cpRank_smul_le β v).trans hv))

/-- Every intermediate state across all four sub-layers of $T$ single-marked Grover iterations
lies in a 2D subspace spanned by two rank-$1$ states and has `cpRank ≤ 2`. -/
theorem cpRank_groverSingle_intermediate_le_two {n : ℕ} [NeZero n] (xStar : Fin n → Bool)
    (T : ℕ) (k : ℕ) (hk : k ≤ 4 * T) :
    let ψ := circuitEvolution (4 * T) (groverSingleSublayer xStar T) (uniformSuperposition n) k hk
    (if k % 4 = 0 ∨ k % 4 = 1 then
      ψ ∈ Submodule.span ℂ ({uniformSuperposition n, ket xStar} : Set (QubitSpace n))
    else
      ψ ∈ Submodule.span ℂ
        ({ket (fun _ : Fin n ↦ false), hadamardAll n (ket xStar)} : Set (QubitSpace n))) ∧
      cpRank ψ ≤ 2 := by
  have hspan : ∀ (m : ℕ) (hm : m ≤ 4 * T),
      let ψ :=
        circuitEvolution (4 * T) (groverSingleSublayer xStar T) (uniformSuperposition n) m hm
      if m % 4 = 0 ∨ m % 4 = 1 then
        ψ ∈ Submodule.span ℂ ({uniformSuperposition n, ket xStar} : Set (QubitSpace n))
      else
        ψ ∈ Submodule.span ℂ
          ({ket (fun _ : Fin n ↦ false), hadamardAll n (ket xStar)} : Set (QubitSpace n)) := by
    intro m hm; induction m with
    | zero =>
      simp only [Nat.zero_mod, true_or, ↓reduceIte, circuitEvolution_zero]
      exact Submodule.subset_span (Set.mem_insert _ _)
    | succ m ih =>
      specialize ih (Nat.le_of_succ_le hm); simp only [circuitEvolution_succ]
      rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h0 | h1 | h2 | h3
      · simp only [h0, true_or, ↓reduceIte] at ih
        obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp ih
        simp only [show (m + 1) % 4 = 1 by omega, or_true, ↓reduceIte, groverSingleSublayer, h0]
        rw [← hψ, groverOracle_singleton_span, sub_eq_add_neg, ← neg_smul]
        exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
      · simp only [h1, or_true, ↓reduceIte] at ih
        obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp ih
        simp only [show ¬ ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1) by omega, ↓reduceIte,
          groverSingleSublayer, h1]
        have hh : hadamardAll n (uniformSuperposition n) = ket (fun _ : Fin n ↦ false) := by
          rw [← hadamardAll_ket_false, hadamardAll_involutive]
        rw [← hψ, map_add, map_smul, map_smul, hh]; exact Submodule.mem_span_pair.mpr ⟨α, β, rfl⟩
      · simp only [show ¬ (m % 4 = 0 ∨ m % 4 = 1) by omega, ↓reduceIte] at ih
        obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp ih
        simp only [show ¬ ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1) by omega, ↓reduceIte,
          groverSingleSublayer, h2]
        rw [← hψ, zeroStateReflector_apply, Submodule.mem_span_pair]
        exact ⟨2 * ⟪ket (fun _ : Fin n ↦ false),
          α • ket (fun _ : Fin n ↦ false) + β • hadamardAll n (ket xStar)⟫_ℂ - α, -β, by module⟩
      · simp only [show ¬ (m % 4 = 0 ∨ m % 4 = 1) by omega, ↓reduceIte] at ih
        obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp ih
        have hlayer : groverSingleSublayer xStar T ⟨m, hm⟩ = hadamardAll n := by
          simp [groverSingleSublayer, h3]
        simp only [show (m + 1) % 4 = 0 by omega, true_or, ↓reduceIte, hlayer]
        rw [← hψ, map_add, map_smul, map_smul, hadamardAll_ket_false, hadamardAll_involutive]
        exact Submodule.mem_span_pair.mpr ⟨α, β, rfl⟩
  have hk_span := hspan k hk
  refine ⟨hk_span, ?_⟩
  split_ifs at hk_span with hmod
  · exact cpRank_le_two_of_mem_span_pair
      (by rw [cpRank_uniformSuperposition]) (by rw [cpRank_ket]) hk_span
  · exact cpRank_le_two_of_mem_span_pair
      (by rw [cpRank_ket]) (by rw [cpRank_hadamardAll, cpRank_ket]) hk_span

/-- When $A$ is nonempty, `markedSuperposition A` is a normalized state. -/
theorem isNormalizedState_markedSuperposition {n : ℕ} {A : Finset (Fin n → Bool)}
    (hA : A.Nonempty) : IsNormalizedState (markedSuperposition A) := by
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_self_eq_norm_sq_to_K]
  have hsq : ‖markedSuperposition A‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ x : Fin n → Bool,
        ‖(markedSuperposition A).ofLp x‖ ^ 2 = if x ∈ A then (A.card : ℝ)⁻¹ else 0 := fun x ↦ by
      by_cases hx : x ∈ A <;>
        simp [markedSuperposition_apply, hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt hpos.le]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hsq, Complex.ofReal_one]

/-- When $|A| < 2^n$, `unmarkedSuperposition A` is a normalized state. -/
theorem isNormalizedState_unmarkedSuperposition {n : ℕ} {A : Finset (Fin n → Bool)}
    (hb : A.card < 2 ^ n) : IsNormalizedState (unmarkedSuperposition A) := by
  rw [unmarkedSuperposition_def]
  exact isNormalizedState_markedSuperposition (Finset.card_pos.mp (by rw [card_compl_qubit]; omega))

/-- Decomposition $|h\rangle = \sqrt{a/2^n}|A\rangle + \sqrt{(2^n - a)/2^n}|B\rangle$. -/
theorem uniformSuperposition_eq_marked_add_unmarked {n : ℕ} (A : Finset (Fin n → Bool)) :
    uniformSuperposition n =
      ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) • markedSuperposition A +
        ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) •
          unmarkedSuperposition A := by
  ext x
  simp only [uniformSuperposition_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    unmarkedSuperposition_def, markedSuperposition_apply, Finset.mem_compl, card_compl_qubit]
  by_cases hx : x ∈ A
  · have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
    simp only [hx, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, Real.sqrt_div hpos.le, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), one_div]
  · have hb_pos : (0 : ℝ) < ((2 ^ n - A.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by rw [← card_compl_qubit]; exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩)
    simp only [hx, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
    rw [← Complex.ofReal_mul, Real.sqrt_div hb_pos.le, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hb_pos), one_div]

/-- $|B\rangle = (\sqrt{2^n}|h\rangle - \sqrt{a}|A\rangle) / \sqrt{2^n - a}$. -/
theorem unmarkedSuperposition_eq_sub {n : ℕ} {A : Finset (Fin n → Bool)} (hb : A.card < 2 ^ n) :
    unmarkedSuperposition A =
      (((Real.sqrt ((2 ^ n - A.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n -
          ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) • markedSuperposition A) := by
  have hb_pos : (0 : ℝ) < ((2 ^ n - A.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [uniformSuperposition_eq_marked_add_unmarked A]
  have hc1 : Real.sqrt (2 ^ n : ℝ) * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) =
      Real.sqrt (A.card : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2n_pos)]
  have hc2 : Real.sqrt (2 ^ n : ℝ) * Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) =
      Real.sqrt ((2 ^ n - A.card : ℕ) : ℝ) := by
    rw [Real.sqrt_div hb_pos.le, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2n_pos)]
  have hc3 := inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hb_pos)
  rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hc1, hc2,
    add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul, hc3, Complex.ofReal_one, one_smul]

private lemma inner_h_marked {n : ℕ} (A : Finset (Fin n → Bool)) :
    ⟪uniformSuperposition n, markedSuperposition A⟫_ℂ =
      ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
  by_cases hA : A.Nonempty
  · have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    rw [markedSuperposition_def, inner_smul_right, inner_sum]
    simp only [inner_uniformSuperposition_ket, Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast (show (Real.sqrt (A.card : ℝ))⁻¹ * ((A.card : ℝ) * (Real.sqrt (2 ^ n : ℝ))⁻¹) =
      Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) by
      rw [Real.sqrt_div hpos.le, div_eq_mul_inv, ← mul_assoc]
      congr 1; rw [inv_mul_eq_div, Real.div_sqrt])
  · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA; simp [markedSuperposition_def]

private lemma two_mul_sqrt_div_prod {n : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a / (2 ^ n : ℝ)) * Real.sqrt (b / (2 ^ n : ℝ)) =
      2 * Real.sqrt (a * b) / (2 ^ n : ℝ) := by
  have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
  rw [Real.sqrt_div ha, Real.sqrt_div hb, Real.sqrt_mul ha]
  calc 2 * (Real.sqrt a / Real.sqrt (2 ^ n : ℝ)) * (Real.sqrt b / Real.sqrt (2 ^ n : ℝ))
      = 2 * (Real.sqrt a * Real.sqrt b) / (Real.sqrt (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by ring
    _ = 2 * (Real.sqrt a * Real.sqrt b) / (2 ^ n : ℝ) := by rw [Real.mul_self_sqrt h2n_pos.le]

/-- $U^{(g)}|A\rangle = (1 - \frac{2a}{2^n})|A\rangle - \frac{2\sqrt{a(2^n - a)}}{2^n}|B\rangle$.
-/
theorem groverIter_markedSuperposition {n : ℕ} (A : Finset (Fin n → Bool)) :
    groverIter A (markedSuperposition A) =
      ((1 - 2 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) • markedSuperposition A -
        ((2 * Real.sqrt ((A.card : ℝ) * ((2 ^ n - A.card : ℕ) : ℝ)) / (2 ^ n : ℝ) : ℝ) : ℂ) •
          unmarkedSuperposition A := by
  have horacle : groverOracle A (markedSuperposition A) = -markedSuperposition A := by
    ext x; by_cases hx : x ∈ A <;> simp [markedSuperposition_apply, hx]
  rw [groverIter_apply, horacle, map_neg, groverDiffuser_apply, inner_h_marked,
    uniformSuperposition_eq_marked_add_unmarked A]
  have hcA : (-(2 * ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ)) + 1) =
      ((1 - 2 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (show -(2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) *
      Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ))) + 1 = 1 - 2 * (A.card : ℝ) / (2 ^ n : ℝ) by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring)
  have hcB : (2 * ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ)) =
      ((2 * Real.sqrt ((A.card : ℝ) * ((2 ^ n - A.card : ℕ) : ℝ)) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast two_mul_sqrt_div_prod (n := n) _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [neg_sub, smul_add, smul_smul, smul_smul, ← hcA, ← hcB]; module

/-- $U^{(g)}|B\rangle = \frac{2\sqrt{a(2^n - a)}}{2^n}|A\rangle -
(1 - \frac{2(2^n - a)}{2^n})|B\rangle$. -/
theorem groverIter_unmarkedSuperposition {n : ℕ} (A : Finset (Fin n → Bool)) :
    groverIter A (unmarkedSuperposition A) =
      ((2 * Real.sqrt ((A.card : ℝ) * ((2 ^ n - A.card : ℕ) : ℝ)) / (2 ^ n : ℝ) : ℝ) : ℂ) •
        markedSuperposition A -
        ((1 - 2 * ((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) •
          unmarkedSuperposition A := by
  have horacle : groverOracle A (unmarkedSuperposition A) = unmarkedSuperposition A := by
    ext x; by_cases hx : x ∈ A <;> simp [unmarkedSuperposition_def, markedSuperposition_apply, hx]
  have hinner : ⟪uniformSuperposition n, unmarkedSuperposition A⟫_ℂ =
      ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
    rw [unmarkedSuperposition_def, inner_h_marked, card_compl_qubit]
  rw [groverIter_apply, horacle, groverDiffuser_apply, hinner,
    uniformSuperposition_eq_marked_add_unmarked A]
  have hcA : (2 * ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ)) =
      ((2 * Real.sqrt ((A.card : ℝ) * ((2 ^ n - A.card : ℕ) : ℝ)) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    have hr := two_mul_sqrt_div_prod (n := n) ((2 ^ n - A.card : ℕ) : ℝ) (A.card : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [mul_comm ((2 ^ n - A.card : ℕ) : ℝ)] at hr; exact_mod_cast hr
  have hcB : (2 * ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) - 1) =
      -((1 - 2 * ((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (show 2 * Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) *
      Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) - 1 =
      -(1 - 2 * ((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring)
  rw [smul_add, smul_smul, smul_smul, hcA]
  have hsub : ∀ u v : QubitSpace n, ∀ c : ℂ, (u + c • v) - v = u + (c - 1) • v :=
    fun _ _ _ ↦ by module
  rw [hsub, hcB, neg_smul, ← sub_eq_add_neg]

theorem cpRank_markedSuperposition_le {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool)) :
    cpRank (markedSuperposition A) ≤ A.card := by
  rw [markedSuperposition_def]
  exact (cpRank_smul_le _ _).trans (by simpa using cpRank_sum_smul_ket_le A (fun _ ↦ (1 : ℂ)) id)

theorem cpRank_unmarkedSuperposition_le {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool)) :
    cpRank (unmarkedSuperposition A) ≤ A.card + 1 := by
  have hle_univ : A.card ≤ 2 ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using A.card_le_univ
  rcases hle_univ.eq_or_lt with heq | hlt
  · have hemp : Aᶜ = ∅ := by rw [← Finset.card_eq_zero, card_compl_qubit, heq, Nat.sub_self]
    simp [unmarkedSuperposition_def, markedSuperposition_def, hemp, cpRank_eq_zero_iff.mpr rfl]
  · rw [unmarkedSuperposition_eq_sub hlt, sub_eq_add_neg, ← neg_smul]
    refine (cpRank_smul_le _ _).trans ((cpRank_add_le _ _).trans ?_)
    have h1 := (cpRank_smul_le (((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ)) (uniformSuperposition n)).trans
      (by rw [cpRank_uniformSuperposition])
    have h2 := (cpRank_smul_le (-((Real.sqrt (A.card : ℝ) : ℝ) : ℂ))
      (markedSuperposition A)).trans (cpRank_markedSuperposition_le A)
    omega

/-- $U^{(g)}|h\rangle = (1 - \frac{4a}{2^n})|h\rangle + 2\sqrt{\frac{a}{2^n}}|A\rangle$. -/
theorem groverIter_uniformSuperposition {n : ℕ} (A : Finset (Fin n → Bool)) :
    groverIter A (uniformSuperposition n) =
      ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n +
        ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) • markedSuperposition A := by
  by_cases hA : A.Nonempty
  · have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have horacle : groverOracle A (uniformSuperposition n) = uniformSuperposition n -
        ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) • markedSuperposition A := by
      ext x; by_cases hx : x ∈ A
      · simp only [groverOracle_apply, hx, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
          uniformSuperposition_apply, markedSuperposition_apply, smul_eq_mul]
        exact_mod_cast (show -((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) = (Real.sqrt (2 ^ n : ℝ))⁻¹ -
            2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) * (Real.sqrt (A.card : ℝ))⁻¹ by
          rw [Real.sqrt_div hpos.le, div_eq_mul_inv]
          have hc := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)
          calc -((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) = (Real.sqrt (2 ^ n : ℝ))⁻¹ -
                2 * 1 * (Real.sqrt (2 ^ n : ℝ))⁻¹ := by ring
            _ = _ := by rw [← hc]; ring)
      · simp [hx, markedSuperposition_apply]
    rw [groverIter_apply, horacle, map_sub, map_smul, groverDiffuser_def,
      QuantumQuery.reflectUnitVec_self, QuantumQuery.reflectUnitVec_apply, inner_h_marked]
    have hc : (1 : ℂ) - ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
        (2 * ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ)) =
        ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
      have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (A.card : ℝ) / (2 ^ n : ℝ))
      exact_mod_cast (show 1 - 2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) *
          (2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ))) = 1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) by
        calc 1 - 2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) *
              (2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)))
            = 1 - 4 * (Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) *
                Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ))) := by ring
          _ = _ := by rw [hsq]; ring)
    rw [smul_sub, smul_smul, ← hc]; module
  · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA
    have horacle : groverOracle ∅ (uniformSuperposition n) = uniformSuperposition n := by
      ext x; simp
    simp [horacle, groverDiffuser_def, markedSuperposition_def]

/-- For every $t \in \mathbb{N}$, `(groverIter A)^[t] |h⟩` lies in $\mathrm{span}\{|A\rangle,
|B\rangle\}$ and has `cpRank ≤ A.card + 1`. -/
theorem cpRank_groverIter_le_card_succ {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool)) (t : ℕ) :
    (groverIter A)^[t] (uniformSuperposition n) ∈
        Submodule.span ℂ ({markedSuperposition A, unmarkedSuperposition A} : Set (QubitSpace n)) ∧
      cpRank ((groverIter A)^[t] (uniformSuperposition n)) ≤ A.card + 1 := by
  have hmem_hA : ∀ k : ℕ, (groverIter A)^[k] (uniformSuperposition n) ∈
      Submodule.span ℂ ({uniformSuperposition n, markedSuperposition A} : Set (QubitSpace n)) := by
    intro k; induction k with
    | zero => exact Submodule.subset_span (Set.mem_insert _ _)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Submodule.mem_span_pair]
      obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp ih
      rw [← hψ, map_add, map_smul, map_smul, groverIter_uniformSuperposition]
      have hgA : groverIter A (markedSuperposition A) = markedSuperposition A -
          ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) • uniformSuperposition n := by
        have hor : groverOracle A (markedSuperposition A) = -markedSuperposition A := by
          ext x; by_cases hx : x ∈ A <;> simp [markedSuperposition_apply, hx]
        rw [groverIter_apply, hor, map_neg, groverDiffuser_apply, inner_h_marked]; module
      rw [hgA]
      exact ⟨α * ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) -
        β * ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ),
        α * ((2 * Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) + β, by module⟩
  obtain ⟨α, β, hψ⟩ := Submodule.mem_span_pair.mp (hmem_hA t)
  refine ⟨?_, ?_⟩
  · rw [← hψ, uniformSuperposition_eq_marked_add_unmarked A, Submodule.mem_span_pair]
    exact ⟨α * ((Real.sqrt ((A.card : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) + β,
      α * ((Real.sqrt (((2 ^ n - A.card : ℕ) : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ), by module⟩
  · rw [← hψ]
    calc cpRank (α • uniformSuperposition n + β • markedSuperposition A)
        ≤ cpRank (α • uniformSuperposition n) + cpRank (β • markedSuperposition A) :=
          cpRank_add_le _ _
      _ ≤ 1 + A.card := Nat.add_le_add
          ((cpRank_smul_le _ _).trans (by rw [cpRank_uniformSuperposition]))
          ((cpRank_smul_le _ _).trans (cpRank_markedSuperposition_le A))
      _ = A.card + 1 := Nat.add_comm 1 A.card


/-! ### 3. Basis projectors, controlled phase flips, 5-qubit example, and single-step rank bound -/

/-- Orthogonal rank-$1$ projector $|y\rangle\langle y| = E_{y_1} \otimes \cdots \otimes E_{y_n}$. -/
noncomputable def pureProjector {n : ℕ} (y : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := ⟪ket y, ψ⟫_ℂ • ket y
  map_add' ψ φ := by rw [inner_add_right, add_smul]
  map_smul' c ψ := by rw [inner_smul_right, RingHom.id_apply, mul_smul]

theorem pureProjector_apply {n : ℕ} (y : Fin n → Bool) (ψ : QubitSpace n) :
    pureProjector y ψ = ⟪ket y, ψ⟫_ℂ • ket y := by rw [pureProjector]; rfl

@[simp, grind =]
theorem pureProjector_ofLp {n : ℕ} (y : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pureProjector y ψ).ofLp x = if x = y then ψ.ofLp y else 0 := by
  rw [pureProjector_apply, PiLp.smul_apply, inner_ket_left, ket_apply, smul_eq_mul]
  by_cases hxy : x = y <;> simp [hxy]

/-- Factorization of `pureProjector y` as the product of single-qubit projectors $E_{y_i}$. -/
theorem pureProjector_eq_foldr_singleQubitGate {n : ℕ} (y : Fin n → Bool) :
    (List.finRange n).foldr (fun i acc ↦ (singleQubitGate i (projBitMat (y i))).comp acc)
      LinearMap.id = pureProjector y := by
  have hlist : ∀ (l : List (Fin n)) (ψ : QubitSpace n) (x : Fin n → Bool),
      ((l.foldr (fun i acc ↦ (singleQubitGate i (projBitMat (y i))).comp acc)
        LinearMap.id ψ).ofLp x) =
        if ∀ i ∈ l, x i = y i then ψ.ofLp x else 0 := by
    intro l; induction l with
    | nil => simp
    | cons q rest ih =>
      intro ψ x
      simp only [List.foldr_cons, LinearMap.comp_apply, singleQubitGate_apply, projBitMat_apply,
        Fintype.sum_bool, List.mem_cons]
      by_cases hxq : x q = y q
      · have hup : Function.update x q (y q) = x := by rw [← hxq, Function.update_eq_self]
        have hstep : (if x q = y q ∧ true = y q then (1 : ℂ) else 0) *
            (List.foldr (fun i acc ↦ (singleQubitGate i (projBitMat (y i))).comp acc) LinearMap.id
              rest ψ).ofLp (Function.update x q true) +
          (if x q = y q ∧ false = y q then (1 : ℂ) else 0) *
            (List.foldr (fun i acc ↦ (singleQubitGate i (projBitMat (y i))).comp acc) LinearMap.id
              rest ψ).ofLp (Function.update x q false) =
            if ∀ i ∈ rest, x i = y i then ψ.ofLp x else 0 := by
          cases hyq : y q <;> rw [hyq] at hxq hup <;> simp [hxq, hup, ih]
        rw [hstep]
        have hiff : (∀ i ∈ rest, x i = y i) ↔ ∀ i, i = q ∨ i ∈ rest → x i = y i :=
          ⟨fun h i hi ↦ by
            rcases hi with rfl | hi
            · exact hxq
            · exact h i hi,
           fun h i hi ↦ h i (Or.inr hi)⟩
        by_cases hr : ∀ i ∈ rest, x i = y i
        · simp [hiff.mp hr]
        · simp [hr]
      · simp [hxq]
  ext ψ x; rw [hlist, pureProjector_ofLp]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnot : ¬ ∀ i : Fin n, x i = y i := fun h ↦ hxy (funext h); simp [hxy, hnot]

/-- Pairwise orthogonality $(E_{u_1}\otimes\cdots\otimes E_{u_n})(E_{v_1}\otimes\cdots\otimes
E_{v_n}) = 0$ for $u \ne v$. -/
theorem pureProjector_comp_of_ne {n : ℕ} {u v : Fin n → Bool} (huv : u ≠ v) :
    (pureProjector u).comp (pureProjector v) = 0 := by
  ext ψ x
  simp only [LinearMap.comp_apply, pureProjector_ofLp, LinearMap.zero_apply, WithLp.ofLp_zero,
    Pi.zero_apply]
  by_cases hxu : x = u <;> simp [hxu, huv]

/-- Single-state phase flip $CU^{(y)} = I - 2 E_{y_1} \otimes \cdots \otimes E_{y_n}$. -/
noncomputable def basisPhaseFlip {n : ℕ} (y : Fin n → Bool) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := LinearMap.id - (2 : ℂ) • pureProjector y

theorem basisPhaseFlip_def {n : ℕ} (y : Fin n → Bool) :
    basisPhaseFlip y = LinearMap.id - (2 : ℂ) • pureProjector y := by rw [basisPhaseFlip]

@[simp, grind =]
theorem basisPhaseFlip_ofLp {n : ℕ} (y : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (basisPhaseFlip y ψ).ofLp x = if x = y then -ψ.ofLp x else ψ.ofLp x := by
  rw [basisPhaseFlip_def, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, pureProjector_ofLp, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · simp [hxy]

/-- Realization of `basisPhaseFlip y` for $n \ge 1$ as a generalized `multiControlledGate` with
unitary target matrix $Z$ (or $XZX$ when $y_{n-1} = 0$). -/
theorem basisPhaseFlip_eq_multiControlledGate {n : ℕ} [NeZero n] (y : Fin n → Bool) :
    let t : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let ctrls : List (Fin n × Bool) := (List.finRange (n - 1)).map fun i ↦
      (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩,
        y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩)
    let U : Matrix Bool Bool ℂ :=
      if y t then pauliZComplexMat else pauliXComplexMat * pauliZComplexMat * pauliXComplexMat
    (∀ cb ∈ ctrls, cb.1 ≠ t) ∧ Uᴴ * U = 1 ∧ basisPhaseFlip y = multiControlledGate ctrls t U := by
  intro t ctrls U; refine ⟨?_, ?_, ?_⟩
  · intro cb hcb; simp only [ctrls, List.mem_map, List.mem_finRange, true_and] at hcb
    obtain ⟨i, rfl⟩ := hcb; intro e; have := congr_arg Fin.val e; dsimp [t] at this; omega
  · dsimp [U]; cases y t <;> ext b₁ b₂ <;> cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
  · ext ψ x
    have hall : ctrls.all (fun cb ↦ x cb.1 == cb.2) = decide (∀ i : Fin n, i ≠ t → x i = y i) := by
      rw [Bool.eq_iff_iff]
      simp only [ctrls, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
        Function.comp_apply, beq_iff_eq, decide_eq_true_iff]
      refine ⟨fun h i hit ↦ ?_, fun h j ↦ ?_⟩
      · have hlt : i.1 < n - 1 := by
          have := i.2; have : i.1 ≠ n - 1 := fun e ↦ hit (Fin.ext e); omega
        exact h ⟨i.1, hlt⟩
      · have := j.2; exact h _ (fun e ↦ by have := congr_arg Fin.val e; dsimp [t] at this; omega)
    rw [basisPhaseFlip_ofLp, multiControlledGate_apply, hall]
    by_cases hctrl : ∀ i : Fin n, i ≠ t → x i = y i
    · simp only [decide_eq_true hctrl, ↓reduceIte, Fintype.sum_bool, U]
      have hxy_iff : x = y ↔ x t = y t :=
        ⟨fun h ↦ congr_fun h t, fun hxt ↦ funext fun i ↦ by
          by_cases hit : i = t; · subst hit; exact hxt
          · exact hctrl i hit⟩
      cases hxt : x t <;> cases hyt : y t
      · simp [hxy_iff.mpr (hxt.trans hyt.symm),
          show Function.update y t false = y by rw [← hyt, Function.update_eq_self],
          Matrix.mul_apply]
      · have hxy : x ≠ y := fun h ↦ by have := hxy_iff.mp h; rw [hxt, hyt] at this; cases this
        simp [hxy, show Function.update x t false = x by rw [← hxt, Function.update_eq_self]]
      · have hxy : x ≠ y := fun h ↦ by have := hxy_iff.mp h; rw [hxt, hyt] at this; cases this
        simp [hxy, show Function.update x t true = x by rw [← hxt, Function.update_eq_self],
          Matrix.mul_apply]
      · simp [hxy_iff.mpr (hxt.trans hyt.symm),
          show Function.update y t true = y by rw [← hyt, Function.update_eq_self]]
    · have hne : x ≠ y := fun h ↦ hctrl fun i _ ↦ congr_fun h i; simp [hctrl, hne]

/-- Product-to-sum expansion $\prod_{k=1}^a (I - 2P_{y_k}) = I - \sum_{k=1}^a 2P_{y_k}$ for a
duplicate-free list of basis states. -/
theorem foldr_basisPhaseFlip_eq_sub_sum {n : ℕ} (ys : List (Fin n → Bool)) (hys : ys.Nodup) :
    ys.foldr (fun y acc ↦ (basisPhaseFlip y).comp acc) LinearMap.id =
      LinearMap.id - ∑ y ∈ ys.toFinset, (2 : ℂ) • pureProjector y := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
    obtain ⟨hy_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hys
    rw [List.foldr_cons, ih hrest_nodup, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp hy_not_mem)]
    have horth : (pureProjector y).comp (∑ u ∈ rest.toFinset, (2 : ℂ) • pureProjector u) = 0 := by
      ext ψ x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : y ≠ u := fun h ↦ hy_not_mem (h ▸ List.mem_toFinset.mp hu)
      have hcomp := LinearMap.congr_fun (pureProjector_comp_of_ne hne) ψ
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp; simp [hcomp]
    rw [basisPhaseFlip_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.smul_comp,
      LinearMap.comp_sub, LinearMap.comp_id, horth, sub_zero]; abel

/-- Factorization of `groverOracle A` into $|A|$ single-state phase flips. -/
theorem groverOracle_eq_foldr_basisPhaseFlip {n : ℕ} (A : Finset (Fin n → Bool)) :
    (groverOracle A).toLinearMap =
      A.toList.foldr (fun y acc ↦ (basisPhaseFlip y).comp acc) LinearMap.id := by
  have htf : A.toList.toFinset = A := by ext y; simp
  rw [foldr_basisPhaseFlip_eq_sub_sum A.toList A.nodup_toList, htf]
  ext ψ x
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, groverOracle_apply,
    LinearMap.sub_apply, LinearMap.id_apply, PiLp.sub_apply, LinearMap.sum_apply, WithLp.ofLp_sum,
    LinearMap.smul_apply]
  by_cases hx : x ∈ A
  · simp [hx]; ring
  · simp [hx]

/-- Projector-sum expansion $U^{(o)}|\psi\rangle = |\psi\rangle - \sum_{y \in A} 2P_y|\psi\rangle$.
-/
theorem groverOracle_eq_sub_sum_pureProjector {n : ℕ} (A : Finset (Fin n → Bool))
    (ψ : QubitSpace n) : groverOracle A ψ = ψ - ∑ y ∈ A, (2 : ℂ) • pureProjector y ψ := by
  have htf : A.toList.toFinset = A := by ext y; simp
  have h := LinearMap.congr_fun (groverOracle_eq_foldr_basisPhaseFlip A) ψ
  rw [foldr_basisPhaseFlip_eq_sub_sum A.toList A.nodup_toList, htf] at h
  simpa [LinearMap.sub_apply, LinearMap.sum_apply] using h

/-- Five-qubit two-marked projector identity for $A = \{|00000\rangle, |11111\rangle\}$. -/
theorem groverOracle_fiveQubit_twoMarked_comp :
    let x0 : Fin 5 → Bool := fun _ ↦ false
    let x1 : Fin 5 → Bool := fun _ ↦ true
    (basisPhaseFlip x1).comp (basisPhaseFlip x0) =
      LinearMap.id - (2 : ℂ) • pureProjector x1 - (2 : ℂ) • pureProjector x0 ∧
    (groverOracle ({x0, x1} : Finset (Fin 5 → Bool))).toLinearMap =
      (basisPhaseFlip x1).comp (basisPhaseFlip x0) := by
  intro x0 x1
  have hne : x1 ≠ x0 := fun h ↦ by have := congr_fun h 0; simp [x0, x1] at this
  have hfold := foldr_basisPhaseFlip_eq_sub_sum [x1, x0] (by simp [hne])
  simp only [List.foldr_cons, List.foldr_nil, LinearMap.comp_id, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq] at hfold
  rw [Finset.sum_pair hne] at hfold
  refine ⟨by rw [hfold, sub_sub], ?_⟩
  ext ψ y; by_cases hy0 : y = x0
  · subst hy0; simp [hne.symm]
  · by_cases hy1 : y = x1
    · subst hy1; simp [hne]
    · simp [hy0, hy1]

/-- Five-qubit two-marked direct-elimination expansion on
$\alpha|00000\rangle + \beta|11111\rangle + \gamma|h\rangle$ reducing to `cpRank ≤ 3`. -/
theorem groverOracle_fiveQubit_twoMarked_elim (α β γ : ℂ) :
    let x0 : Fin 5 → Bool := fun _ ↦ false
    let x1 : Fin 5 → Bool := fun _ ↦ true
    let A : Finset (Fin 5 → Bool) := {x0, x1}
    groverOracle A (α • ket x0 + β • ket x1 + γ • uniformSuperposition 5) =
      α • (ket x0 - (2 : ℂ) • ket x0) + β • (ket x1 - (2 : ℂ) • ket x1) +
        γ • (uniformSuperposition 5 - ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x0 -
          ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x1) ∧
    cpRank (groverOracle A (α • ket x0 + β • ket x1 + γ • uniformSuperposition 5)) ≤ 3 := by
  intro x0 x1 A
  have hne : x0 ≠ x1 := fun h ↦ by have := congr_fun h 0; simp [x0, x1] at this
  have h32 : (2 : ℝ) * (Real.sqrt (2 ^ 5 : ℝ))⁻¹ = 1 / (2 * Real.sqrt 2) := by
    have hsq : Real.sqrt (2 ^ 5 : ℝ) = 4 * Real.sqrt 2 := by
      rw [show (2 ^ 5 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; field_simp; ring
  have hexp : groverOracle A (α • ket x0 + β • ket x1 + γ • uniformSuperposition 5) =
      α • (ket x0 - (2 : ℂ) • ket x0) + β • (ket x1 - (2 : ℂ) • ket x1) +
        γ • (uniformSuperposition 5 - ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x0 -
          ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x1) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hx0 : groverOracle A (ket x0) = ket x0 - (2 : ℂ) • ket x0 := by
      rw [groverOracle_ket]; simp [A]; module
    have hx1 : groverOracle A (ket x1) = ket x1 - (2 : ℂ) • ket x1 := by
      rw [groverOracle_ket]; simp [A]; module
    have hh : groverOracle A (uniformSuperposition 5) = uniformSuperposition 5 -
        ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x0 -
        ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • ket x1 := by
      rw [groverOracle_eq_sub_sum_pureProjector A _, Finset.sum_pair hne, pureProjector_apply,
        pureProjector_apply, inner_ket_uniformSuperposition, inner_ket_uniformSuperposition,
        smul_smul, smul_smul, show (2 : ℂ) * (((Real.sqrt (2 ^ 5 : ℝ))⁻¹ : ℝ) : ℂ) =
          ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) by exact_mod_cast h32, sub_sub]
    rw [hx0, hx1, hh]
  refine ⟨hexp, ?_⟩
  rw [show groverOracle A (α • ket x0 + β • ket x1 + γ • uniformSuperposition 5) =
      (-(α + γ * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ))) • ket x0 +
        (-(β + γ * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ))) • ket x1 +
        γ • uniformSuperposition 5 by rw [hexp]; module]
  have h1 : cpRank ((-(α + γ * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ))) • ket x0) ≤ 1 :=
    (cpRank_smul_le _ _).trans (by rw [cpRank_ket])
  have h2 : cpRank ((-(β + γ * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ))) • ket x1) ≤ 1 :=
    (cpRank_smul_le _ _).trans (by rw [cpRank_ket])
  have h3 : cpRank (γ • uniformSuperposition 5) ≤ 1 :=
    (cpRank_smul_le _ _).trans (by rw [cpRank_uniformSuperposition])
  exact (cpRank_add_le _ _).trans
    (Nat.add_le_add ((cpRank_add_le _ _).trans (Nat.add_le_add h1 h2)) h3)

/-- Applying `groverOracle A` multiplies `cpRank` by at most $|A| + 1$. -/
theorem cpRank_groverOracle_le {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool))
    (ψ : QubitSpace n) : cpRank (groverOracle A ψ) ≤ (A.card + 1) * cpRank ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [cpRank_eq_zero_iff.mpr rfl]
  · have hpos : 1 ≤ cpRank ψ := Nat.one_le_iff_ne_zero.mpr (mt cpRank_eq_zero_iff.mp hψ)
    rw [groverOracle_eq_sub_sum_pureProjector A ψ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    calc cpRank (ψ + ∑ y ∈ A, -((2 : ℂ) • pureProjector y ψ))
        ≤ cpRank ψ + ∑ y ∈ A, cpRank (-((2 : ℂ) • pureProjector y ψ)) :=
          (cpRank_add_le _ _).trans (Nat.add_le_add_left (cpRank_sum_le A _) _)
      _ ≤ cpRank ψ + ∑ _y ∈ A, cpRank ψ := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun y _ ↦ ?_) _
          rw [pureProjector_apply, smul_smul, ← neg_smul]
          exact ((cpRank_smul_le _ _).trans (by rw [cpRank_ket])).trans hpos
      _ = (A.card + 1) * cpRank ψ := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- Applying `groverDiffuser n` at most doubles `cpRank`. -/
theorem cpRank_groverDiffuser_le {n : ℕ} [NeZero n] (ψ : QubitSpace n) :
    cpRank (groverDiffuser n ψ) ≤ 2 * cpRank ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [cpRank_eq_zero_iff.mpr rfl]
  · have hpos : 1 ≤ cpRank ψ := Nat.one_le_iff_ne_zero.mpr (mt cpRank_eq_zero_iff.mp hψ)
    rw [groverDiffuser_apply, sub_eq_add_neg, ← neg_one_smul ℂ ψ]
    have h1 := (cpRank_add_le ((2 * ⟪uniformSuperposition n, ψ⟫_ℂ) • uniformSuperposition n)
      ((-1 : ℂ) • ψ)).trans (Nat.add_le_add
        ((cpRank_smul_le _ _).trans (by rw [cpRank_uniformSuperposition])) (cpRank_smul_le _ _))
    omega

/-- Single-step CP-rank bound `cpRank (groverIter A ψ) ≤ 2 * (A.card + 1) * cpRank ψ`. -/
theorem cpRank_groverIter_step_le {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool))
    (ψ : QubitSpace n) : cpRank (groverIter A ψ) ≤ 2 * (A.card + 1) * cpRank ψ := by
  rw [groverIter_apply, mul_assoc]
  exact (cpRank_groverDiffuser_le _).trans (Nat.mul_le_mul_left 2 (cpRank_groverOracle_le A ψ))

/-- CP-representation form of the single-step Grover rank bound. -/
theorem thm_grover_step_rank {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool)) {R : ℕ}
    {ψ : QubitSpace n} (hR : HasCPRankAtMost R ψ) :
    HasCPRankAtMost (2 * (A.card + 1) * R) (groverIter A ψ) := by
  rw [← cpRank_le_iff] at hR ⊢
  exact (cpRank_groverIter_step_le A ψ).trans (Nat.mul_le_mul_left _ hR)

end Papers.arxiv_2104_11396

