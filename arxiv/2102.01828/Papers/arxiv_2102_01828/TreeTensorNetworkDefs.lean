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

public import Papers.arxiv_2102_01828.PauliRotations
public import Papers.arxiv_2102_01828.ZXVariance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Section 4.2: Tree Tensor Network Definitions, Circuit, and Peeling Infrastructure

Core definitions and peeling lemmas for the tree tensor network (TTN) ansatz (`eq-gao42`,
`main.tex:520-639, 966-1082`), including single-qubit observables `singleQubitObs`, stabilizer
density matrices `pauliState`, the exact `3 × 3 × 3` tensor `tensorTTN` (`eq:integration-TTN`),
the backward propagation rules `ttnBackward_rules` (`eq:TTN-analysis-1`), the nonnegative input
functional `tildeI_TTN`, the recursive `2^d`-qubit binary-tree circuit `ttnPQC`, and its
recursive diagonal Pauli pullback operators `ttnSubExpectOp` and `ttnSubDerivOp`.

## Main definitions

* `singleQubitObs`, `pauliState`: 1-qubit Hermitian observables and Pauli stabilizer states.
* `tensorTTN`, `ttnBackward`, `tildeH_TTN`, `ttnVecWeight`, `ttnRep`, `tildeI_TTN`.
* `ttnSubPQC`, `ttnPQC`, `ttnSubExpectOp`, `ttnSubDerivOp`.
* `splitHalfEquiv`, `ttnTreeExpectCoeffs`, `ttnTreeDerivCoeffs`,
  `ttnSubRootWeight`, `ttnSubTupleWeight`.

## Main results

* `singleQubitObs_isHermitian`, `pauliCoord_singleQubitObs`, `pauliState_isDensityMatrix`,
  `pauliExpect_pauliState`.
* `ttnBackward_rules`, `tildeI_TTN_nonneg`, `tildeI_TTN_pauliState`, `tildeI_TTN_pos_exists`.
* `ttnPQC_distinctParams`, `peel_ttnSub_expect`, `peel_ttnSub_derivSq_ne`,
  `peel_ttnSub_derivSq_eq`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Part 1: Single-Qubit Observables and Pauli Stabilizer Density Matrices -/

/-- Single-qubit Hermitian observable `H = k₀ I + k₁ X + k₂ Y + k₃ Z` on qubit `r : Fin n`. -/
noncomputable def singleQubitObs {n : ℕ} (r : Fin n) (k₀ k₁ k₂ k₃ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (k₀ : ℂ) • pauliString (Function.update 0 r 0) +
  (k₁ : ℂ) • pauliString (Function.update 0 r 1) +
  (k₂ : ℂ) • pauliString (Function.update 0 r 2) +
  (k₃ : ℂ) • pauliString (Function.update 0 r 3)

/-- `singleQubitObs r k₀ k₁ k₂ k₃` is Hermitian for all real `k₀, k₁, k₂, k₃`. -/
theorem singleQubitObs_isHermitian {n : ℕ} (r : Fin n) (k₀ k₁ k₂ k₃ : ℝ) :
    (singleQubitObs r k₀ k₁ k₂ k₃).IsHermitian := by
  have hsm : ∀ (c : ℝ) (p : Fin n → Fin 4), ((c : ℂ) • pauliString p).IsHermitian := by
    intro c p
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliString_isHermitian p).eq]
  unfold singleQubitObs
  exact (((hsm k₀ _).add (hsm k₁ _)).add (hsm k₂ _)).add (hsm k₃ _)

/-- Pauli coordinates of `singleQubitObs r k₀ k₁ k₂ k₃`. -/
theorem pauliCoord_singleQubitObs {n : ℕ} (r : Fin n) (k₀ k₁ k₂ k₃ : ℝ) (p : Fin n → Fin 4) :
    (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) p).re =
      if ∀ i : Fin n, i ≠ r → p i = 0 then
        match p r with
        | 0 => k₀
        | 1 => k₁
        | 2 => k₂
        | 3 => k₃
      else 0 := by
  have hcoord : ∀ (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      pauliCoord A p = ((2 : ℂ) ^ n)⁻¹ * (A * pauliString p).trace := by
    intro A
    have htr : (A * pauliString p).trace = (2 : ℂ) ^ n * pauliCoord A p := by
      conv_lhs => rw [matrix_eq_sum_pauliCoord A]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, trace_pauliString_mul]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte]; ring
      · intro q _ hqp; simp only [iff_false_intro hqp, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  rw [hcoord, singleQubitObs]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_pauliString_mul]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hcancel : ∀ (c : ℝ) (q : Fin n → Fin 4),
      ((2 : ℂ) ^ n)⁻¹ * ((c : ℂ) * if q = p then (2 : ℂ) ^ n else 0) =
        if q = p then (c : ℂ) else 0 := fun c q => by
    split_ifs
    · field_simp [h2ne]
    · simp
  simp only [mul_add, hcancel]
  have hre : ∀ (c : ℝ) (q : Fin n → Fin 4),
      (if q = p then (c : ℂ) else 0).re = if q = p then c else 0 := fun c q => by
    split_ifs <;> simp
  simp only [Complex.add_re, hre]
  have hiff : ∀ a : Fin 4, Function.update (0 : Fin n → Fin 4) r a = p ↔
      (∀ i : Fin n, i ≠ r → p i = 0) ∧ p r = a := fun a => by
    constructor
    · rintro rfl; exact ⟨fun i hi => by simp [hi], by simp⟩
    · rintro ⟨h0, hr⟩; funext i
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi, h0 i hi]
  by_cases hall : ∀ i : Fin n, i ≠ r → p i = 0
  · simp only [iff_true_intro hall, ↓reduceIte, hiff, true_and]
    generalize p r = a; fin_cases a <;> simp
  · simp only [iff_false_intro hall, ↓reduceIte, hiff, false_and, add_zero]

/-- Stabilizer density matrix `(I + P_p) / 2ⁿ` (for `p ≠ 0`) or maximally mixed state `I / 2ⁿ`
(for `p = 0`). -/
noncomputable def pauliState (n : ℕ) (p : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if p = 0 then (((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  else (((2 : ℝ) ^ n)⁻¹ : ℂ) • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + pauliString p)

/-- `pauliState n p` is a valid density matrix for every `n : ℕ` and `p : Fin n → Fin 4`. -/
theorem pauliState_isDensityMatrix (n : ℕ) (p : Fin n → Fin 4) :
    IsDensityMatrix (pauliState n p) := by
  have h0 : pauliString (0 : Fin n → Fin 4) = 1 := by
    ext y x
    simp only [pauliString_apply, Pi.zero_apply, pauliOp_zero, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      rcases Function.ne_iff.mp hyx with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (2 : ℂ) ^ n := by
    have := trace_pauliString_mul (0 : Fin n → Fin 4) 0
    simp only [h0, Matrix.mul_one, ↓reduceIte] at this
    exact this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hinv_eq : (((2 : ℝ) ^ n)⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by push_cast; rfl
  unfold pauliState
  split_ifs with hp0
  · refine ⟨?_, ?_⟩
    · have hpsd1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).PosSemidef := by
        have : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1ᴴ * 1 := by simp
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self 1
      have hc : (0 : ℂ) ≤ (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
        exact_mod_cast inv_nonneg.mpr h2pos.le
      exact hpsd1.smul hc
    · rw [Matrix.trace_smul, smul_eq_mul, htr1, hinv_eq, inv_mul_cancel₀ h2ne]
  · refine ⟨?_, ?_⟩
    · let A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := 1 + pauliString p
      have hsq : Aᴴ * A = (2 : ℂ) • A := by
        have hher : Aᴴ = A := by
          simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
            (pauliString_isHermitian p).eq]
        rw [hher]
        simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          pauliString_mul_self]
        ext y x; simp; ring
      have heq : (((2 : ℝ) ^ n)⁻¹ : ℂ) • A =
          ((((2 : ℝ) ^ n * 2)⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by
        rw [hsq, smul_smul]; congr 1
        push_cast; field_simp [h2ne]
      rw [heq]
      have hc : (0 : ℂ) ≤ ((((2 : ℝ) ^ n * 2)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n * 2)⁻¹)
      exact (Matrix.posSemidef_conjTranspose_mul_self A).smul hc
    · have htrp : (pauliString p).trace = 0 := by
        have := trace_pauliString_mul p 0
        rw [h0, Matrix.mul_one] at this
        simpa [hp0] using this
      rw [Matrix.trace_smul, Matrix.trace_add, htr1, htrp, add_zero, smul_eq_mul, hinv_eq,
        inv_mul_cancel₀ h2ne]

/-- Exact Pauli expectations of `pauliState n p`: `1` at `q = 0` and `q = p`, and `0` otherwise. -/
theorem pauliExpect_pauliState (n : ℕ) (p q : Fin n → Fin 4) :
    pauliExpect (pauliState n p) q = if q = 0 ∨ q = p then 1 else 0 := by
  have h0 : pauliString (0 : Fin n → Fin 4) = 1 := by
    ext y x
    simp only [pauliString_apply, Pi.zero_apply, pauliOp_zero, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      rcases Function.ne_iff.mp hyx with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hinv_eq : (((2 : ℝ) ^ n)⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by push_cast; rfl
  have htr_q : (pauliString q).trace = if q = 0 then (2 : ℂ) ^ n else 0 := by
    have := trace_pauliString_mul q 0
    rwa [h0, Matrix.mul_one] at this
  rw [pauliExpect_eq, pauliState]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, or_self]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, htr_q, hinv_eq]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · simp [hq0]
  · simp only [iff_false_intro hp0, ↓reduceIte]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
      htr_q, trace_pauliString_mul, smul_eq_mul, hinv_eq]
    by_cases hq0 : q = 0
    · subst hq0
      have hne : p ≠ 0 := hp0
      simp [hne]
    · by_cases hqp : q = p
      · subst hqp
        simp [hq0]
      · have hpq : p ≠ q := fun h => hqp h.symm
        simp [hq0, hqp, hpq]

/-! ### Part 2: TTN Tensor `T_TTN`, Backward Rules `eq:TTN-analysis-1`, and `tildeI_TTN` -/

/-- Exact `3 × 3 × 3` TTN building-block tensor `T_TTN` (`eq:integration-TTN`,
`main.tex:553-568`). -/
@[expose] noncomputable def tensorTTN (a b c : Fin 3) : ℝ :=
  (1 / 16 : ℝ) *
    match a, b, c with
    | 0, 0, 0 => 1 | 0, 0, 2 => 1 | 0, 1, 1 => 1 | 0, 2, 0 => 1 | 0, 2, 2 => 1
    | 1, 0, 0 => 1 | 1, 0, 2 => -1 | 1, 1, 1 => 1 | 1, 2, 0 => -1 | 1, 2, 2 => 1
    | 2, 0, 0 => 1 | 2, 0, 2 => 1 | 2, 1, 1 => 1 | 2, 2, 0 => 1 | 2, 2, 2 => 1
    | _, _, _ => 0

/-- Backward contraction of `8 · T_TTN` against an output vector `x : Fin 3 → ℝ`
(`eq:TTN-analysis-1`, `main.tex:593-596`). -/
noncomputable def ttnBackward (x : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ c : Fin 3, (8 * tensorTTN a b c) * x c

/-- **Eq. (17) (`eq:TTN-analysis-1`, `main.tex:594-596`)**: exact backward propagation rules of
`8 · T_TTN` on `{v₁₃, v₂, v₁₃⁻}`:
1. `v₁₃ ↦ v₁₃ ⊗ v₁₃`;
2. `v₂ ↦ (1/2) (v₁₃ + v₂) ⊗ v₂`;
3. `v₁₃⁻ ↦ v₂ ⊗ v₁₃⁻`. -/
theorem ttnBackward_rules (a b : Fin 3) :
    ttnBackward vecV13 a b = vecV13 a * vecV13 b ∧
    ttnBackward vecV2 a b = (1 / 2 : ℝ) * (vecV13 a + vecV2 a) * vecV2 b ∧
    ttnBackward vecV13m a b = vecV2 a * vecV13m b := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ttnBackward, Fin.sum_univ_three,
        tensorTTN, vecV13_zero, vecV13_one, vecV13_two];
       norm_num)
  · fin_cases a <;> fin_cases b <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ttnBackward, Fin.sum_univ_three,
        tensorTTN, vecV13_zero, vecV13_one, vecV13_two, vecV2_zero, vecV2_one, vecV2_two];
       norm_num)
  · fin_cases a <;> fin_cases b <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ttnBackward, Fin.sum_univ_three,
        tensorTTN, vecV2_zero, vecV2_one, vecV2_two, vecV13m_zero, vecV13m_one, vecV13m_two];
       norm_num)

/-- Output observable vector `H̃ = 2 k₀² v₁₃ + 2(k₁² + k₃²) v₂ + 2 k₂² v₁₃⁻`
(`main.tex:579-586, 1063`). -/
noncomputable def tildeH_TTN (k₀ k₁ k₂ k₃ : ℝ) (a : Fin 3) : ℝ :=
  2 * k₀ ^ 2 * vecV13 a + 2 * (k₁ ^ 2 + k₃ ^ 2) * vecV2 a + 2 * k₂ ^ 2 * vecV13m a

/-- Single-qubit Pauli weight associated to each TTN basis vector (`0 ↦ v₁₃ = I`,
`1 ↦ v₂ = (X + Z)/2`, `2 ↦ v₁₃⁻ = Y`). -/
@[expose] noncomputable def ttnVecWeight : Fin 3 → Fin 4 → ℝ
  | 0, 0 => 1
  | 1, 1 => 1 / 2
  | 1, 3 => 1 / 2
  | 2, 2 => 1
  | _, _ => 0

/-- `ttnVecWeight` for basis vector `0` (`v₁₃ = I`). -/
@[simp] theorem ttnVecWeight_zero (c : Fin 4) : ttnVecWeight 0 c = if c = 0 then 1 else 0 := by
  fin_cases c <;> rfl

/-- `ttnVecWeight` for basis vector `1` (`v₂ = (X + Z)/2`). -/
@[simp] theorem ttnVecWeight_one (c : Fin 4) :
    ttnVecWeight 1 c = if c = 1 ∨ c = 3 then 1 / 2 else 0 := by
  fin_cases c <;> rfl

/-- `ttnVecWeight` for basis vector `2` (`v₁₃⁻ = Y`). -/
@[simp] theorem ttnVecWeight_two (c : Fin 4) : ttnVecWeight 2 c = if c = 2 then 1 else 0 := by
  fin_cases c <;> rfl

/-- Elementary power-of-two identities for binary tree heights `h`. -/
theorem ttn_pow_arith (h : ℕ) :
    2 ^ (h + 1) = 2 ^ h + 2 ^ h ∧
    2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 ∧
    1 ≤ 2 ^ h := by
  have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
  have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
    have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
    omega
  exact ⟨h2, h2p, Nat.one_le_pow _ _ (by norm_num)⟩

/-- Canonical Pauli representative of each TTN basis label (`0 ↦ I`, `1 ↦ X`, `2 ↦ Y`). -/
@[expose] def ttnRep : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Input-state functional `tildeI_TTN ρ u` (`eq:tilde-I-u`, `main.tex:609-612, 1042-1055`),
expanded directly as a nonnegative sum of squared Pauli expectations. -/
noncomputable def tildeI_TTN {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : Fin n → Fin 3) : ℝ :=
  ∑ p : Fin n → Fin 4, (∏ i : Fin n, ttnVecWeight (u i) (p i)) * (pauliExpect ρ p) ^ 2

/-- `tildeI_TTN ρ u ≥ 0` for every state `ρ` and every tuple `u : Fin n → Fin 3`
(`main.tex:612, 1042, 1054`). -/
theorem tildeI_TTN_nonneg {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : Fin n → Fin 3) : 0 ≤ tildeI_TTN ρ u := by
  have hw_nn : ∀ a : Fin 3, ∀ b : Fin 4, 0 ≤ ttnVecWeight a b := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [ttnVecWeight]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw_nn (u i) (p i)) (sq_nonneg _)

/-- Exact evaluation of `tildeI_TTN` on `pauliState n (fun i => ttnRep (u i))`:
for `u ≠ 0` and any `v ≠ 0`, `tildeI_TTN (pauliState n (ttnRep ∘ u)) v` vanishes unless `v = u`,
where it equals `2⁻¹ ^ #{i | u i = 1} > 0`. -/
theorem tildeI_TTN_pauliState {n : ℕ} (u : Fin n → Fin 3) (hu : u ≠ 0) (v : Fin n → Fin 3)
    (hv : v ≠ 0) :
    tildeI_TTN (pauliState n (fun i => ttnRep (u i))) v =
      if v = u then ∏ i : Fin n, (if u i = 1 then (1 / 2 : ℝ) else 1) else 0 := by
  let p₀ : Fin n → Fin 4 := fun i => ttnRep (u i)
  have hp0 : p₀ ≠ 0 := by
    intro h; apply hu; funext i
    have hi := congrFun h i
    simp only [p₀, Pi.zero_apply] at hi ⊢
    generalize u i = a at hi ⊢; fin_cases a <;> simp [ttnRep] at hi ⊢
  unfold tildeI_TTN
  change ∑ p, (∏ i, ttnVecWeight (v i) (p i)) * (pauliExpect (pauliState n p₀) p) ^ 2 = _
  simp_rw [pauliExpect_pauliState n p₀]
  have h0_term : (∏ i : Fin n, ttnVecWeight (v i) (0 : Fin 4)) = 0 := by
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    generalize v i = a at hi; fin_cases a <;> simp [ttnVecWeight] at hi ⊢
  rw [Finset.sum_eq_single p₀]
  · simp only [or_true, ↓reduceIte, one_pow, mul_one]
    by_cases hvu : v = u
    · subst hvu; simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [p₀]
      generalize v i = a; fin_cases a <;> simp [ttnRep, ttnVecWeight]
    · simp only [iff_false_intro hvu, ↓reduceIte]
      rcases Function.ne_iff.mp hvu with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [p₀]
      generalize v i = a, u i = b at hi ⊢
      fin_cases a <;> fin_cases b <;> simp [ttnRep, ttnVecWeight] at hi ⊢
  · intro q _ hqp
    by_cases hq0 : q = 0
    · subst hq0; simp [h0_term]
    · simp [hq0, hqp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For every `n : ℕ` and every `u : Fin n → Fin 3`, there exists a valid density matrix `ρ` with
strictly positive `tildeI_TTN ρ u > 0`. -/
theorem tildeI_TTN_pos_exists {n : ℕ} (u : Fin n → Fin 3) :
    ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsDensityMatrix ρ ∧ 0 < tildeI_TTN ρ u := by
  by_cases hu : u = 0
  · subst hu
    refine ⟨pauliState n 0, pauliState_isDensityMatrix n 0, ?_⟩
    unfold tildeI_TTN
    rw [Finset.sum_eq_single (0 : Fin n → Fin 4)]
    · simp [pauliExpect_pauliState, ttnVecWeight]
    · intro q _ hq0
      have : (q = 0 ∨ q = 0) ↔ False := by simp [hq0]
      simp [pauliExpect_pauliState, hq0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨pauliState n (fun i => ttnRep (u i)), pauliState_isDensityMatrix n _, ?_⟩
    rw [tildeI_TTN_pauliState u hu u hu]
    simp only [↓reduceIte]
    exact Finset.prod_pos fun i _ => by split_ifs <;> norm_num

/-! ### Part 3: Concrete Binary-Tree TTN Circuit `ttnPQC d` (`eq-gao42`, `main.tex:527-530`) -/

/-- `1 ≤ 2^(h+1) - 1` for all `h : ℕ`. -/
theorem two_pow_sub_one_pos (h : ℕ) : 1 ≤ 2 ^ (h + 1) - 1 := by
  have : 2 ≤ 2 ^ (h + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Recursive binary-tree TTN subcircuit of height `h` acting on qubits `[base, base + 2^h)` using
`2^(h+1) - 1` parameters `[pbase, pbase + 2^(h+1) - 1)`. Its output root wire is
`base + 2^h - 1`. -/
noncomputable def ttnSubPQC (n m : ℕ) :
    (h base pbase : ℕ) → base + 2 ^ h ≤ n → pbase + (2 ^ (h + 1) - 1) ≤ m → PQC n m
  | 0, base, pbase, hb, hp =>
      RotAxis.Y.gadget ⟨base, by simp at hb; omega⟩ ⟨pbase, by simp at hp; omega⟩
  | h + 1, base, pbase, hb, hp =>
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let leftPQC := ttnSubPQC n m h base pbase (by omega) (by omega)
      let rightPQC := ttnSubPQC n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
        (by omega) (by omega)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      let rparam : Fin m := ⟨pbase + (2 ^ (h + 2) - 2), by
        have := two_pow_sub_one_pos (h + 1); omega⟩
      leftPQC ++ rightPQC ++ [ParameterizedGate.cnot a b (by
        intro heq; have := congrArg Fin.val heq; dsimp [a, b] at this; omega)] ++
        RotAxis.Y.gadget b rparam

/-- Complete `2^d`-qubit binary-tree TTN ansatz (`eq-gao42`, `main.tex:527-530`) with
`2^(d+1) - 1` distinct `R_Y` parameters and `2^d - 1` `CNOT` entanglers. -/
noncomputable def ttnPQC (d : ℕ) : PQC (2 ^ d) (2 ^ (d + 1) - 1) :=
  ttnSubPQC (2 ^ d) (2 ^ (d + 1) - 1) d 0 0 (by simp) (by simp)

/-- Exact parameter count of `ttnSubPQC`. -/
theorem ttnSubPQC_paramCount (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (j : Fin m),
      (ttnSubPQC n m h base pbase hb hp).paramCount j =
        if pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1) then 1 else 0
  | 0, base, pbase, hb, hp, j => by
    simp only [ttnSubPQC, RotAxis.gadget_paramCount]
    have h1 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    rw [h1]
    have hiff : j = (⟨pbase, by simp at hp; omega⟩ : Fin m) ↔ pbase ≤ j.1 ∧ j.1 < pbase + 1 := by
      constructor
      · rintro rfl; simp
      · intro ⟨hlo, hhi⟩; exact Fin.ext (by dsimp; omega)
    simp only [hiff]
  | h + 1, base, pbase, hb, hp, j => by
    have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
      have := two_pow_sub_one_pos h
      have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
      omega
    have h2p2 : 2 ^ (h + 2) - 2 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) := by omega
    simp only [ttnSubPQC, PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
      ParameterizedGate.param?_cnot, add_zero, RotAxis.gadget_paramCount,
      ttnSubPQC_paramCount n m h]
    have h2pos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    have hr_iff : ∀ hc, (j = (⟨pbase + (2 ^ (h + 2) - 2), hc⟩ : Fin m)) ↔
        j.1 = pbase + (2 ^ (h + 2) - 2) := fun _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    simp only [hr_iff, reduceCtorEq, ↓reduceIte, add_zero]
    split_ifs <;> omega

/-- Every parameter in `ttnPQC d` occurs exactly once (`DistinctParams`). -/
theorem ttnPQC_distinctParams (d : ℕ) : (ttnPQC d).DistinctParams := by
  rw [PQC.distinctParams_iff]; intro j
  rw [ttnPQC, ttnSubPQC_paramCount]
  split_ifs <;> omega

/-! ### Part 4: Exact Recursive TTN Diagonal Operators and Tree Expansion Coefficients -/

/-- Exact diagonal Pauli pullback of `ttnSubPQC` with all rotations averaged. -/
noncomputable def ttnSubExpectOp (n : ℕ) :
    (h base : ℕ) → base + 2 ^ h ≤ n → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, base, hb, w => diagAvgRot .Y ⟨base, by simp at hb; omega⟩ w
  | h + 1, base, hb, w =>
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      ttnSubExpectOp n h base (by omega)
        (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (diagCnotPullback a b (diagAvgRot .Y b w)))

/-- Exact diagonal Pauli pullback of `ttnSubPQC` with parameter `j` differentiated (when `j` lies
in `[pbase, pbase + 2^(h+1) - 1)`). -/
noncomputable def ttnSubDerivOp (n m : ℕ) :
    (h base pbase : ℕ) → base + 2 ^ h ≤ n → pbase + (2 ^ (h + 1) - 1) ≤ m → Fin m →
      ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, base, _, hb, _, _, w => diagDerivRot .Y ⟨base, by simp at hb; omega⟩ w
  | h + 1, base, pbase, hb, hp, j, w =>
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      if j.1 < pbase + (2 ^ (h + 1) - 1) then
        ttnSubDerivOp n m h base pbase (by omega) (by omega) j
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagAvgRot .Y b w)))
      else if j.1 < pbase + (2 ^ (h + 2) - 2) then
        ttnSubExpectOp n h base (by omega)
          (ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j
            (diagCnotPullback a b (diagAvgRot .Y b w)))
      else
        ttnSubExpectOp n h base (by omega)
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagDerivRot .Y b w)))

private theorem ttnSub_peel_setup (n m h base pbase : ℕ)
    (hb : base + 2 ^ (h + 1) ≤ n) (hp : pbase + (2 ^ (h + 2) - 1) ≤ m)
    (_h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h)
    (h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1)
    (hpos : 1 ≤ 2 ^ h) (C : PQC n m)
    (hC0 : ∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 2) - 1) → C.paramCount r = 0) :
    let L := ttnSubPQC n m h base pbase (by omega) (by omega)
    let R := ttnSubPQC n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    let hab : a ≠ b := fun heq => by
      have := congrArg Fin.val heq; dsimp [a, b] at this; omega
    let rparam : Fin m := ⟨pbase + (2 ^ (h + 2) - 2), by
      have := two_pow_sub_one_pos (h + 1); omega⟩
    C ++ ttnSubPQC n m (h + 1) base pbase hb hp =
      (((C ++ L) ++ R) ++ [ParameterizedGate.cnot a b hab]) ++ RotAxis.Y.gadget b rparam ∧
    (((C ++ L) ++ R) ++ [ParameterizedGate.cnot a b hab]).paramCount rparam = 0 ∧
    (∀ r : Fin m, pbase + (2 ^ (h + 1) - 1) ≤ r.1 →
      r.1 < pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) → (C ++ L).paramCount r = 0) ∧
    (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) ∧
    a ≠ b := by
  refine ⟨by simp only [ttnSubPQC, List.append_assoc], ?_, ?_,
    fun r hlo hhi => hC0 r hlo (by omega), fun heq => by
      have := congrArg Fin.val heq; dsimp at this; omega⟩
  · simp only [PQC.paramCount_append, PQC.paramCount_cons, PQC.paramCount_nil,
      ParameterizedGate.param?_cnot, add_zero, ttnSubPQC_paramCount]
    have h0C := hC0 ⟨pbase + (2 ^ (h + 2) - 2), by have := two_pow_sub_one_pos (h + 1); omega⟩
      (by dsimp; omega) (by dsimp; omega)
    have hnotL : ¬(pbase ≤ pbase + (2 ^ (h + 2) - 2) ∧
        pbase + (2 ^ (h + 2) - 2) < pbase + (2 ^ (h + 1) - 1)) := by omega
    have hnotR : ¬(pbase + (2 ^ (h + 1) - 1) ≤ pbase + (2 ^ (h + 2) - 2) ∧
        pbase + (2 ^ (h + 2) - 2) <
          pbase + (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1)) := by omega
    simp only [h0C, iff_false_intro hnotL, iff_false_intro hnotR, ↓reduceIte, add_zero]
    simp
  · intro r hlo hhi
    rw [PQC.paramCount_append, hC0 r (by omega) (by omega), ttnSubPQC_paramCount]
    have hnotL : ¬(pbase ≤ r.1 ∧ r.1 < pbase + (2 ^ (h + 1) - 1)) := by omega
    simp only [iff_false_intro hnotL, ↓reduceIte, add_zero]

/-- Exact expectation peeling for `ttnSubPQC`. -/
theorem peel_ttnSub_expect (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (C : PQC n m),
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m
          (circuit2CopyExpect (C ++ ttnSubPQC n m h base pbase hb hp) (pauliDiag w) ρ) =
        uniformExpect m
          (circuit2CopyExpect C (pauliDiag (ttnSubExpectOp n h base hb w)) ρ)
  | 0, base, pbase, hb, hp, C, hC0, w, ρ => by
    have h1 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    rw [ttnSubPQC, ttnSubExpectOp,
      uniformExpect_circuit2CopyExpect_append_rot C .Y ⟨base, by simp at hb; omega⟩
        ⟨pbase, by simp at hp; omega⟩ (hC0 ⟨pbase, by simp at hp; omega⟩ le_rfl (by dsimp; omega)),
      avgRotPullback_pauliDiag]
  | h + 1, base, pbase, hb, hp, C, hC0, w, ρ => by
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    rcases ttnSub_peel_setup n m h base pbase hb hp h2 h2p hpos C hC0 with
      ⟨happ, hcr, hCL0, hC0L, hab⟩
    rw [happ,
      uniformExpect_circuit2CopyExpect_append_rot _ .Y _ _ hcr,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyExpect_append_cnot _ _ _ _ _ _ θ,
      cnotPullback_pauliDiag _ _ hab,
      peel_ttnSub_expect n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
        (by omega) (by omega) _ hCL0,
      peel_ttnSub_expect n m h base pbase (by omega) (by omega) C hC0L]
    rfl

/-- Exact off-parameter derivative peeling for `ttnSubPQC`. -/
theorem peel_ttnSub_derivSq_ne (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (C : PQC n m) {j : Fin m},
      ¬(pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1)) →
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) →
      (C ++ ttnSubPQC n m h base pbase hb hp).DistinctParams →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m
          (circuit2CopyDerivSq (C ++ ttnSubPQC n m h base pbase hb hp) j (pauliDiag w) ρ) =
        uniformExpect m
          (circuit2CopyDerivSq C j (pauliDiag (ttnSubExpectOp n h base hb w)) ρ)
  | 0, base, pbase, hb, hp, C, j, hj, hC0, hdist, w, ρ => by
    have h1 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    have hne : (⟨pbase, by simp at hp; omega⟩ : Fin m) ≠ j := fun h => by
      apply hj; rw [← h]; simp
    rw [ttnSubPQC, ttnSubExpectOp,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne C .Y ⟨base, by simp at hb; omega⟩ hne
        (hC0 ⟨pbase, by simp at hp; omega⟩ le_rfl (by dsimp; omega)) hdist,
      avgRotPullback_pauliDiag]
  | h + 1, base, pbase, hb, hp, C, j, hj, hC0, hdist, w, ρ => by
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    rcases ttnSub_peel_setup n m h base pbase hb hp h2 h2p hpos C hC0 with
      ⟨happ, hcr, hCL0, hC0L, hab⟩
    have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
      intro A B hAB; rw [PQC.distinctParams_iff]; intro r
      have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
    have hd_all := happ ▸ hdist
    have hd_cn := hdl hd_all
    have hd_R := hdl hd_cn
    have hd_L := hdl hd_R
    have hrne : (⟨pbase + (2 ^ (h + 2) - 2), by
        have := two_pow_sub_one_pos (h + 1); omega⟩ : Fin m) ≠ j := fun h => by
      apply hj; rw [← h]; dsimp; omega
    rw [happ,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y _ hrne hcr hd_all,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j _ _ _ _ _ θ,
      cnotPullback_pauliDiag _ _ hab,
      peel_ttnSub_derivSq_ne n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
        (by omega) (by omega) _ (by omega) hCL0 hd_R,
      peel_ttnSub_derivSq_ne n m h base pbase (by omega) (by omega) C (by omega) hC0L hd_L]
    rfl

/-- Exact in-subtree derivative peeling for `ttnSubPQC`. -/
theorem peel_ttnSub_derivSq_eq (n m : ℕ) :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (C : PQC n m) {j : Fin m},
      (pbase ≤ j.1 ∧ j.1 < pbase + (2 ^ (h + 1) - 1)) →
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + (2 ^ (h + 1) - 1) → C.paramCount r = 0) →
      (C ++ ttnSubPQC n m h base pbase hb hp).DistinctParams →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m
          (circuit2CopyDerivSq (C ++ ttnSubPQC n m h base pbase hb hp) j (pauliDiag w) ρ) =
        uniformExpect m
          (circuit2CopyExpect C (pauliDiag (ttnSubDerivOp n m h base pbase hb hp j w)) ρ)
  | 0, base, pbase, hb, hp, C, j, hj, hC0, hdist, w, ρ => by
    have h1 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    have hjeq : (⟨pbase, by simp at hp; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have hdist' : (C ++ RotAxis.Y.gadget ⟨base, by simp at hb; omega⟩ j).DistinctParams := by
      rw [← hjeq]; exact hdist
    rw [ttnSubPQC, ttnSubDerivOp, hjeq,
      uniformExpect_circuit2CopyDerivSq_append_rot_eq C .Y ⟨base, by simp at hb; omega⟩ j
        (hC0 j hj.1 hj.2) hdist',
      derivRotPullback_pauliDiag]
  | h + 1, base, pbase, hb, hp, C, j, hj, hC0, hdist, w, ρ => by
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    rcases ttnSub_peel_setup n m h base pbase hb hp h2 h2p hpos C hC0 with
      ⟨happ, hcr, hCL0, hC0L, hab⟩
    have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
      intro A B hAB; rw [PQC.distinctParams_iff]; intro r
      have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
    have hd_all := happ ▸ hdist
    have hd_cn := hdl hd_all
    have hd_R := hdl hd_cn
    have hd_L := hdl hd_R
    rw [happ, ttnSubDerivOp]
    by_cases hL : j.1 < pbase + (2 ^ (h + 1) - 1)
    · have hrne : (⟨pbase + (2 ^ (h + 2) - 2), by
          have := two_pow_sub_one_pos (h + 1); omega⟩ : Fin m) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [iff_true_intro hL, ↓reduceIte]
      rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y _ hrne hcr hd_all,
        avgRotPullback_pauliDiag,
        uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j _ _ _ _ _ θ,
        cnotPullback_pauliDiag _ _ hab,
        peel_ttnSub_derivSq_ne n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
          (by omega) (by omega) _ (by omega) hCL0 hd_R,
        peel_ttnSub_derivSq_eq n m h base pbase (by omega) (by omega) C ⟨hj.1, hL⟩ hC0L hd_L]
    · by_cases hR : j.1 < pbase + (2 ^ (h + 2) - 2)
      · have hrne : (⟨pbase + (2 ^ (h + 2) - 2), by
            have := two_pow_sub_one_pos (h + 1); omega⟩ : Fin m) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [iff_false_intro hL, iff_true_intro hR, ↓reduceIte]
        rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne _ .Y _ hrne hcr hd_all,
          avgRotPullback_pauliDiag,
          uniformExpect_congr fun θ => circuit2CopyDerivSq_append_cnot _ j _ _ _ _ _ θ,
          cnotPullback_pauliDiag _ _ hab,
          peel_ttnSub_derivSq_eq n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) _ ⟨by omega, by omega⟩ hCL0 hd_R,
          peel_ttnSub_expect n m h base pbase (by omega) (by omega) C hC0L]
      · have hr_eq : (⟨pbase + (2 ^ (h + 2) - 2), by
            have := two_pow_sub_one_pos (h + 1); omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp; omega)
        simp only [iff_false_intro hL, iff_false_intro hR, ↓reduceIte]
        rw [hr_eq,
          uniformExpect_circuit2CopyDerivSq_append_rot_eq _ .Y _ j (hr_eq ▸ hcr) (hr_eq ▸ hd_all),
          derivRotPullback_pauliDiag,
          uniformExpect_congr fun θ => circuit2CopyExpect_append_cnot _ _ _ _ _ _ θ,
          cnotPullback_pauliDiag _ _ hab,
          peel_ttnSub_expect n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) _ hCL0,
          peel_ttnSub_expect n m h base pbase (by omega) (by omega) C hC0L]

/-- Left/right split equivalence `(Fin (2^(h+1)) → α) ≃ (Fin (2^h) → α) × (Fin (2^h) → α)`. -/
@[expose] def splitHalfEquiv {α : Type*} (h : ℕ) :
    (Fin (2 ^ (h + 1)) → α) ≃ (Fin (2 ^ h) → α) × (Fin (2 ^ h) → α) where
  toFun u :=
    (fun i => u ⟨i.1, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                         omega⟩,
     fun i => u ⟨i.1 + 2 ^ h, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                                 omega⟩)
  invFun p i :=
    if hi : i.1 < 2 ^ h then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - 2 ^ h, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                              omega⟩
  left_inv u := by
    funext i; by_cases hi : i.1 < 2 ^ h
    · simp [hi]
    · simp only [iff_false_intro hi, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨uL, uR⟩ => by
    apply Prod.ext
    · funext i; simp [i.2]
    · funext i
      have hnot : ¬(i.1 + 2 ^ h < 2 ^ h) := by omega
      simp only [iff_false_intro hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- First-half projection formula for `splitHalfEquiv`. -/
@[simp] theorem splitHalfEquiv_fst {α : Type*} (h : ℕ) (u : Fin (2 ^ (h + 1)) → α)
    (i : Fin (2 ^ h)) :
    (splitHalfEquiv h u).1 i =
      u ⟨i.1, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                 omega⟩ := rfl

/-- Second-half projection formula for `splitHalfEquiv`. -/
@[simp] theorem splitHalfEquiv_snd {α : Type*} (h : ℕ) (u : Fin (2 ^ (h + 1)) → α)
    (i : Fin (2 ^ h)) :
    (splitHalfEquiv h u).2 i =
      u ⟨i.1 + 2 ^ h, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                         omega⟩ := rfl

/-- Inverse application formula for `splitHalfEquiv`. -/
@[simp] theorem splitHalfEquiv_symm_apply {α : Type*} (h : ℕ)
    (p : (Fin (2 ^ h) → α) × (Fin (2 ^ h) → α)) (i : Fin (2 ^ (h + 1))) :
    (splitHalfEquiv h).symm p i =
      if hi : i.1 < 2 ^ h then p.1 ⟨i.1, hi⟩
      else p.2 ⟨i.1 - 2 ^ h, by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
                                omega⟩ := rfl

/-- Exact recursive TTN expectation coefficients in the `{v₁₃, v₂, v₁₃⁻}` basis for height `h`
and root label `x : Fin 3`. -/
noncomputable def ttnTreeExpectCoeffs : (h : ℕ) → Fin 3 → (Fin (2 ^ h) → Fin 3) → ℝ
  | 0, x, u => if u 0 = x then 1 else 0
  | h + 1, x, u =>
      let uL := (splitHalfEquiv h u).1
      let uR := (splitHalfEquiv h u).2
      match x with
      | 0 => ttnTreeExpectCoeffs h 0 uL * ttnTreeExpectCoeffs h 0 uR
      | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
          ttnTreeExpectCoeffs h 1 uR
      | 2 => ttnTreeExpectCoeffs h 1 uL * ttnTreeExpectCoeffs h 2 uR

/-- Exact recursive TTN differentiated coefficients in the `{v₁₃, v₂, v₁₃⁻}` basis for height `h`,
parameter `pos : Fin (2^(h+1) - 1)`, and root label `x : Fin 3`. -/
noncomputable def ttnTreeDerivCoeffs :
    (h : ℕ) → Fin (2 ^ (h + 1) - 1) → Fin 3 → (Fin (2 ^ h) → Fin 3) → ℝ
  | 0, _, x, u => if x = 1 ∧ u 0 = 1 then 1 else 0
  | h + 1, pos, x, u =>
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      let uL := (splitHalfEquiv h u).1
      let uR := (splitHalfEquiv h u).2
      if hL : pos.1 < 2 ^ (h + 1) - 1 then
        let posL : Fin (2 ^ (h + 1) - 1) := ⟨pos.1, hL⟩
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * ttnTreeDerivCoeffs h posL 1 uL * ttnTreeExpectCoeffs h 1 uR
        | 2 => ttnTreeDerivCoeffs h posL 1 uL * ttnTreeExpectCoeffs h 2 uR
      else if hR : pos.1 < 2 ^ (h + 2) - 2 then
        let posR : Fin (2 ^ (h + 1) - 1) := ⟨pos.1 - (2 ^ (h + 1) - 1), by omega⟩
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
            ttnTreeDerivCoeffs h posR 1 uR
        | 2 => ttnTreeExpectCoeffs h 1 uL * ttnTreeDerivCoeffs h posR 2 uR
      else
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
            ttnTreeExpectCoeffs h 1 uR
        | 2 => 0

/-- Linearity of `ttnSubExpectOp` in finite linear combinations. -/
theorem ttnSubExpectOp_linear {n : ℕ} :
    ∀ (h base : ℕ) (hb : base + 2 ^ h ≤ n) {ι : Type} (S : Finset ι)
      (c : ι → ℝ) (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      ttnSubExpectOp n h base hb (fun q => ∑ i ∈ S, c i * f i q) p =
        ∑ i ∈ S, c i * ttnSubExpectOp n h base hb (f i) p := by
  have havg_lin : ∀ {ι : Type} (q : Fin n) (S : Finset ι) (c : ι → ℝ)
      (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      diagAvgRot .Y q (fun r => ∑ i ∈ S, c i * f i r) p =
        ∑ i ∈ S, c i * diagAvgRot .Y q (f i) p := by
    intro ι q S c f p
    simp only [diagAvgRot_apply]
    split_ifs
    · rfl
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hcn_lin : ∀ {ι : Type} (a b : Fin n) (S : Finset ι) (c : ι → ℝ)
      (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      diagCnotPullback a b (fun r => ∑ i ∈ S, c i * f i r) p =
        ∑ i ∈ S, c i * diagCnotPullback a b (f i) p := by
    intro ι a b S c f p; simp only [diagCnotPullback_apply]
  intro h
  induction h with
  | zero => intro base hb ι S c f p; exact havg_lin _ S c f p
  | succ h ih =>
    intro base hb ι S c f p
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    simp only [ttnSubExpectOp]
    have h1 : diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (fun r => ∑ i ∈ S, c i * f i r) =
        fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r :=
      funext fun r => havg_lin _ S c f r
    have h2' : diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
          (fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r) =
        fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
          ⟨base + 2 ^ (h + 1) - 1, by omega⟩
          (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r :=
      funext fun r => hcn_lin _ _ S c _ r
    have h3 : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
            ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r) =
        fun r => ∑ i ∈ S, c i * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i))) r :=
      funext fun r => ih (base + 2 ^ h) (by omega) S c _ r
    rw [h1, h2', h3]
    exact ih base (by omega) S c _ p

/-- Linearity of `ttnSubDerivOp` in finite linear combinations. -/
theorem ttnSubDerivOp_linear {n m : ℕ} :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (j : Fin m) {ι : Type} (S : Finset ι)
      (c : ι → ℝ) (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      ttnSubDerivOp n m h base pbase hb hp j (fun q => ∑ i ∈ S, c i * f i q) p =
        ∑ i ∈ S, c i * ttnSubDerivOp n m h base pbase hb hp j (f i) p := by
  have havg_lin : ∀ {ι : Type} (q : Fin n) (S : Finset ι) (c : ι → ℝ)
      (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      diagAvgRot .Y q (fun r => ∑ i ∈ S, c i * f i r) p =
        ∑ i ∈ S, c i * diagAvgRot .Y q (f i) p := by
    intro ι q S c f p; simp only [diagAvgRot_apply]; split_ifs
    · rfl
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hder_lin : ∀ {ι : Type} (q : Fin n) (S : Finset ι) (c : ι → ℝ)
      (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      diagDerivRot .Y q (fun r => ∑ i ∈ S, c i * f i r) p =
        ∑ i ∈ S, c i * diagDerivRot .Y q (f i) p := by
    intro ι q S c f p; simp only [diagDerivRot_apply]; split_ifs
    · simp
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hcn_lin : ∀ {ι : Type} (a b : Fin n) (S : Finset ι) (c : ι → ℝ)
      (f : ι → (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      diagCnotPullback a b (fun r => ∑ i ∈ S, c i * f i r) p =
        ∑ i ∈ S, c i * diagCnotPullback a b (f i) p := by
    intro ι a b S c f p; simp only [diagCnotPullback_apply]
  intro h
  induction h with
  | zero => intro base pbase hb hp j ι S c f p; exact hder_lin _ S c f p
  | succ h ih =>
    intro base pbase hb hp j ι S c f p
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    simp only [ttnSubDerivOp]
    split_ifs
    · have h1 : diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (fun r => ∑ i ∈ S, c i * f i r) =
          fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r :=
        funext fun r => havg_lin _ S c f r
      have h2' : diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r) =
          fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
            ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r :=
        funext fun r => hcn_lin _ _ S c _ r
      have h3 : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
              ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r) =
          fun r => ∑ i ∈ S, c i * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i))) r :=
        funext fun r => ttnSubExpectOp_linear h (base + 2 ^ h) (by omega) S c _ r
      rw [h1, h2', h3]; exact ih base pbase (by omega) (by omega) j S c _ p
    · have h1 : diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (fun r => ∑ i ∈ S, c i * f i r) =
          fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r :=
        funext fun r => havg_lin _ S c f r
      have h2' : diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (fun r => ∑ i ∈ S, c i * diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r) =
          fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
            ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r :=
        funext fun r => hcn_lin _ _ S c _ r
      have h3 : ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j
            (fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
              ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r) =
          fun r => ∑ i ∈ S, c i * ttnSubDerivOp n m h (base + 2 ^ h)
            (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) j
            (diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagAvgRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i))) r :=
        funext fun r => ih (base + 2 ^ h) (pbase + (2 ^ (h +
          1) - 1)) (by omega) (by omega) j S c _ r
      rw [h1, h2', h3]; exact ttnSubExpectOp_linear h base (by omega) S c _ p
    · have h1 : diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (fun r => ∑ i ∈ S, c i * f i r) =
          fun r => ∑ i ∈ S, c i * diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r :=
        funext fun r => hder_lin _ S c f r
      have h2' : diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (fun r => ∑ i ∈ S, c i * diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i) r) =
          fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
            ⟨base + 2 ^ (h + 1) - 1, by omega⟩
            (diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r :=
        funext fun r => hcn_lin _ _ S c _ r
      have h3 : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun r => ∑ i ∈ S, c i * diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩
              ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i)) r) =
          fun r => ∑ i ∈ S, c i * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback ⟨base + 2 ^ h - 1, by omega⟩ ⟨base + 2 ^ (h + 1) - 1, by omega⟩
              (diagDerivRot .Y ⟨base + 2 ^ (h + 1) - 1, by omega⟩ (f i))) r :=
        funext fun r => ttnSubExpectOp_linear h (base + 2 ^ h) (by omega) S c _ r
      rw [h1, h2', h3]; exact ttnSubExpectOp_linear h base (by omega) S c _ p

/-- Factoring outside-subtree weights through `ttnSubExpectOp`. -/
theorem ttnSubExpectOp_factor_outside {n : ℕ} :
    ∀ (h base : ℕ) (hb : base + 2 ^ h ≤ n)
      (g_out g_in : (Fin n → Fin 4) → ℝ),
      (∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → p i = q i) → g_out p = g_out q) →
      ∀ p : Fin n → Fin 4,
        ttnSubExpectOp n h base hb (fun q => g_out q * g_in q) p =
          g_out p * ttnSubExpectOp n h base hb g_in p := by
  intro h
  induction h with
  | zero =>
    intro base hb g_out g_in hout p
    let q : Fin n := ⟨base, by simp at hb; omega⟩
    simp only [ttnSubExpectOp, diagAvgRot_apply]
    have hupd : g_out (Function.update p q (RotAxis.Y.partner (p q))) = g_out p := by
      apply hout; intro i hi
      have hne : i ≠ q := fun heq => by apply hi; subst heq; dsimp [q]; simp
      simp [Function.update_of_ne hne]
    split_ifs
    · rfl
    · rw [hupd]; ring
  | succ h ih =>
    intro base hb g_out g_in hout p
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hout_L : ∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → p i = q i) → g_out p = g_out q :=
      fun p q hpq => hout p q fun i hi => hpq i (by omega)
    have hout_R : ∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base + 2 ^ h ≤ i.1 ∧ i.1 < base + 2 ^ h + 2 ^ h) → p i = q i) →
          g_out p = g_out q :=
      fun p q hpq => hout p q fun i hi => hpq i (by omega)
    have havg_b : diagAvgRot .Y b (fun q => g_out q * g_in q) =
        fun q => g_out q * diagAvgRot .Y b g_in q := by
      funext q; simp only [diagAvgRot_apply]
      have hupd : g_out (Function.update q b (RotAxis.Y.partner (q b))) = g_out q := by
        apply hout; intro i hi
        have hne : i ≠ b := fun heq => by apply hi; subst heq; dsimp [b]; omega
        simp [Function.update_of_ne hne]
      split_ifs
      · rfl
      · rw [hupd]; ring
    have hcn_ab : diagCnotPullback a b (fun q => g_out q * diagAvgRot .Y b g_in q) =
        fun q => g_out q * diagCnotPullback a b (diagAvgRot .Y b g_in) q := by
      funext q; simp only [diagCnotPullback_apply]
      have hupd : g_out (Function.update (Function.update q a (cnotPerm (q a, q b)).1) b
          (cnotPerm (q a, q b)).2) = g_out q := by
        apply hout; intro i hi
        have hnea : i ≠ a := fun heq => by apply hi; subst heq; dsimp [a]; omega
        have hneb : i ≠ b := fun heq => by apply hi; subst heq; dsimp [b]; omega
        simp [Function.update_of_ne hneb, Function.update_of_ne hnea]
      rw [hupd]
    rw [ttnSubExpectOp, havg_b, hcn_ab]
    have hR : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (fun q => g_out q * diagCnotPullback a b (diagAvgRot .Y b g_in) q) =
        fun q => g_out q * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (diagCnotPullback a b (diagAvgRot .Y b g_in)) q :=
      funext fun q => ih (base + 2 ^ h) (by omega) g_out _ hout_R q
    rw [hR]
    exact ih base (by omega) g_out _ hout_L p

/-- Factoring outside-subtree weights through `ttnSubDerivOp`. -/
theorem ttnSubDerivOp_factor_outside {n m : ℕ} :
    ∀ (h base pbase : ℕ) (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m)
      (j : Fin m) (g_out g_in : (Fin n → Fin 4) → ℝ),
      (∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → p i = q i) → g_out p = g_out q) →
      ∀ p : Fin n → Fin 4,
        ttnSubDerivOp n m h base pbase hb hp j (fun q => g_out q * g_in q) p =
          g_out p * ttnSubDerivOp n m h base pbase hb hp j g_in p := by
  intro h
  induction h with
  | zero =>
    intro base pbase hb hp j g_out g_in hout p
    let q : Fin n := ⟨base, by simp at hb; omega⟩
    simp only [ttnSubDerivOp, diagDerivRot_apply]
    have hupd : g_out (Function.update p q (RotAxis.Y.partner (p q))) = g_out p := by
      apply hout; intro i hi
      have hne : i ≠ q := fun heq => by apply hi; subst heq; dsimp [q]; simp
      simp [Function.update_of_ne hne]
    split_ifs
    · ring
    · rw [hupd]; ring
  | succ h ih =>
    intro base pbase hb hp j g_out g_in hout p
    rcases ttn_pow_arith h with ⟨h2, h2p, hpos⟩
    let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
    let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
    have hout_L : ∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base ≤ i.1 ∧ i.1 < base + 2 ^ h) → p i = q i) → g_out p = g_out q :=
      fun p q hpq => hout p q fun i hi => hpq i (by omega)
    have hout_R : ∀ p q : Fin n → Fin 4,
        (∀ i : Fin n, ¬(base + 2 ^ h ≤ i.1 ∧ i.1 < base + 2 ^ h + 2 ^ h) → p i = q i) →
          g_out p = g_out q :=
      fun p q hpq => hout p q fun i hi => hpq i (by omega)
    have havg_b : diagAvgRot .Y b (fun q => g_out q * g_in q) =
        fun q => g_out q * diagAvgRot .Y b g_in q := by
      funext q; simp only [diagAvgRot_apply]
      have hupd : g_out (Function.update q b (RotAxis.Y.partner (q b))) = g_out q := by
        apply hout; intro i hi
        have hne : i ≠ b := fun heq => by apply hi; subst heq; dsimp [b]; omega
        simp [Function.update_of_ne hne]
      split_ifs
      · rfl
      · rw [hupd]; ring
    have hder_b : diagDerivRot .Y b (fun q => g_out q * g_in q) =
        fun q => g_out q * diagDerivRot .Y b g_in q := by
      funext q; simp only [diagDerivRot_apply]
      have hupd : g_out (Function.update q b (RotAxis.Y.partner (q b))) = g_out q := by
        apply hout; intro i hi
        have hne : i ≠ b := fun heq => by apply hi; subst heq; dsimp [b]; omega
        simp [Function.update_of_ne hne]
      split_ifs
      · ring
      · rw [hupd]; ring
    have hcn_ab : ∀ f : (Fin n → Fin 4) → ℝ,
        diagCnotPullback a b (fun q => g_out q * f q) =
          fun q => g_out q * diagCnotPullback a b f q := by
      intro f; funext q; simp only [diagCnotPullback_apply]
      have hupd : g_out (Function.update (Function.update q a (cnotPerm (q a, q b)).1) b
          (cnotPerm (q a, q b)).2) = g_out q := by
        apply hout; intro i hi
        have hnea : i ≠ a := fun heq => by apply hi; subst heq; dsimp [a]; omega
        have hneb : i ≠ b := fun heq => by apply hi; subst heq; dsimp [b]; omega
        simp [Function.update_of_ne hneb, Function.update_of_ne hnea]
      rw [hupd]
    simp only [ttnSubDerivOp]
    split_ifs
    · rw [havg_b, hcn_ab]
      have hR : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun q => g_out q * diagCnotPullback a b (diagAvgRot .Y b g_in) q) =
          fun q => g_out q * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagAvgRot .Y b g_in)) q :=
        funext fun q => ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) g_out _ hout_R q
      rw [hR]; exact ih base pbase (by omega) (by omega) j g_out _ hout_L p
    · rw [havg_b, hcn_ab]
      have hR : ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j
            (fun q => g_out q * diagCnotPullback a b (diagAvgRot .Y b g_in) q) =
          fun q => g_out q * ttnSubDerivOp n m h (base + 2 ^ h)
            (pbase + (2 ^ (h + 1) - 1)) (by omega) (by omega) j
            (diagCnotPullback a b (diagAvgRot .Y b g_in)) q :=
        funext fun q => ih (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
          (by omega) (by omega) j g_out _ hout_R q
      rw [hR]; exact ttnSubExpectOp_factor_outside h base (by omega) g_out _ hout_L p
    · rw [hder_b, hcn_ab]
      have hR : ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (fun q => g_out q * diagCnotPullback a b (diagDerivRot .Y b g_in) q) =
          fun q => g_out q * ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagDerivRot .Y b g_in)) q :=
        funext fun q => ttnSubExpectOp_factor_outside h (base + 2 ^ h) (by omega) g_out _ hout_R q
      rw [hR]; exact ttnSubExpectOp_factor_outside h base (by omega) g_out _ hout_L p

private theorem diagAvgRot_idem {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    diagAvgRot ax q (diagAvgRot ax q w) = diagAvgRot ax q w := by
  funext p; simp only [diagAvgRot_apply]
  by_cases hfix : p q = 0 ∨ p q = ax.idx
  · simp only [iff_true_intro hfix, ↓reduceIte]
  · have hfix' : ¬(Function.update p q (ax.partner (p q)) q = 0 ∨
        Function.update p q (ax.partner (p q)) q = ax.idx) := by
      simp only [Function.update_self]
      generalize p q = c at hfix ⊢
      cases ax <;> fin_cases c <;> simp at hfix ⊢
    have hinv : ax.partner (ax.partner (p q)) = p q := by
      generalize p q = c; cases ax <;> fin_cases c <;> rfl
    have hupd2 : Function.update (Function.update p q (ax.partner (p q))) q
        (ax.partner (Function.update p q (ax.partner (p q)) q)) = p := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hinv]
      · simp [hi]
    simp only [iff_false_intro hfix, iff_false_intro hfix', ↓reduceIte, hupd2]
    ring

private theorem diagDerivRot_comp_diagAvgRot {n : ℕ} (ax : RotAxis) (q : Fin n)
    (w : (Fin n → Fin 4) → ℝ) :
    diagDerivRot ax q (diagAvgRot ax q w) = diagDerivRot ax q w := by
  funext p; simp only [diagDerivRot_apply, diagAvgRot_apply]
  by_cases hfix : p q = 0 ∨ p q = ax.idx
  · simp only [iff_true_intro hfix, ↓reduceIte]
  · have hfix' : ¬(Function.update p q (ax.partner (p q)) q = 0 ∨
        Function.update p q (ax.partner (p q)) q = ax.idx) := by
      simp only [Function.update_self]
      generalize p q = c at hfix ⊢
      cases ax <;> fin_cases c <;> simp at hfix ⊢
    have hinv : ax.partner (ax.partner (p q)) = p q := by
      generalize p q = c; cases ax <;> fin_cases c <;> rfl
    have hupd2 : Function.update (Function.update p q (ax.partner (p q))) q
        (ax.partner (Function.update p q (ax.partner (p q)) q)) = p := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hinv]
      · simp [hi]
    simp only [iff_false_intro hfix, iff_false_intro hfix', ↓reduceIte, hupd2]
    ring

/-- Absorption of `diagAvgRot .Y` on the root wire into `ttnSubExpectOp`. -/
theorem ttnSubExpectOp_absorb_root {n : ℕ} (h base : ℕ) (hb : base + 2 ^ h ≤ n)
    (w : (Fin n → Fin 4) → ℝ) :
    ttnSubExpectOp n h base hb (diagAvgRot .Y ⟨base + 2 ^ h - 1, by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num); omega⟩ w) =
      ttnSubExpectOp n h base hb w := by
  cases h with
  | zero =>
    have hq : (⟨base + 2 ^ 0 - 1, by simp at hb; omega⟩ : Fin n) =
        ⟨base, by simp at hb; omega⟩ := Fin.ext (by simp)
    rw [hq, ttnSubExpectOp, diagAvgRot_idem]; rfl
  | succ h =>
    simp only [ttnSubExpectOp, diagAvgRot_idem]

/-- Absorption of `diagAvgRot .Y` on the root wire into `ttnSubDerivOp`. -/
theorem ttnSubDerivOp_absorb_root {n m : ℕ} (h base pbase : ℕ)
    (hb : base + 2 ^ h ≤ n) (hp : pbase + (2 ^ (h + 1) - 1) ≤ m) (j : Fin m)
    (w : (Fin n → Fin 4) → ℝ) :
    ttnSubDerivOp n m h base pbase hb hp j (diagAvgRot .Y ⟨base + 2 ^ h - 1, by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num); omega⟩ w) =
      ttnSubDerivOp n m h base pbase hb hp j w := by
  cases h with
  | zero =>
    have hq : (⟨base + 2 ^ 0 - 1, by simp at hb; omega⟩ : Fin n) =
        ⟨base, by simp at hb; omega⟩ := Fin.ext (by simp)
    rw [hq, ttnSubDerivOp, diagDerivRot_comp_diagAvgRot]; rfl
  | succ h =>
    simp only [ttnSubDerivOp]
    split_ifs <;> simp only [diagAvgRot_idem, diagDerivRot_comp_diagAvgRot]


/-- Base unfolding lemma for `ttnSubPQC`. -/
theorem ttnSubPQC_zero (n m base pbase : ℕ) (hb : base + 2 ^ 0 ≤ n)
    (hp : pbase + (2 ^ (0 + 1) - 1) ≤ m) :
    ttnSubPQC n m 0 base pbase hb hp =
      RotAxis.Y.gadget ⟨base, by simp at hb; omega⟩ ⟨pbase, by simp at hp; omega⟩ := by rfl

/-- Step unfolding lemma for `ttnSubPQC`. -/
theorem ttnSubPQC_succ (n m h base pbase : ℕ) (hb : base + 2 ^ (h + 1) ≤ n)
    (hp : pbase + (2 ^ (h + 1 + 1) - 1) ≤ m) :
    ttnSubPQC n m (h + 1) base pbase hb hp =
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let leftPQC := ttnSubPQC n m h base pbase (by omega) (by omega)
      let rightPQC := ttnSubPQC n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
        (by omega) (by omega)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      let rparam : Fin m := ⟨pbase + (2 ^ (h + 2) - 2), by
        have := two_pow_sub_one_pos (h + 1); omega⟩
      leftPQC ++ rightPQC ++ [ParameterizedGate.cnot a b (by
        intro heq; have := congrArg Fin.val heq; dsimp [a, b] at this; omega)] ++
        RotAxis.Y.gadget b rparam := by rfl

/-- Unfolding lemma for `ttnPQC`. -/
theorem ttnPQC_eq (d : ℕ) :
    ttnPQC d = ttnSubPQC (2 ^ d) (2 ^ (d + 1) - 1) d 0 0 (by simp) (by simp) := by rfl

/-- Base unfolding lemma for `ttnSubExpectOp`. -/
theorem ttnSubExpectOp_zero (n base : ℕ) (hb : base + 2 ^ 0 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    ttnSubExpectOp n 0 base hb w = diagAvgRot .Y ⟨base, by simp at hb; omega⟩ w := by rfl

/-- Step unfolding lemma for `ttnSubExpectOp`. -/
theorem ttnSubExpectOp_succ (n h base : ℕ) (hb : base + 2 ^ (h + 1) ≤ n)
    (w : (Fin n → Fin 4) → ℝ) :
    ttnSubExpectOp n (h + 1) base hb w =
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      ttnSubExpectOp n h base (by omega)
        (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
          (diagCnotPullback a b (diagAvgRot .Y b w))) := by rfl

/-- Base unfolding lemma for `ttnSubDerivOp`. -/
theorem ttnSubDerivOp_zero (n m base pbase : ℕ) (hb : base + 2 ^ 0 ≤ n)
    (hp : pbase + (2 ^ (0 + 1) - 1) ≤ m) (j : Fin m) (w : (Fin n → Fin 4) → ℝ) :
    ttnSubDerivOp n m 0 base pbase hb hp j w =
      diagDerivRot .Y ⟨base, by simp at hb; omega⟩ w := by rfl

/-- Step unfolding lemma for `ttnSubDerivOp`. -/
theorem ttnSubDerivOp_succ (n m h base pbase : ℕ) (hb : base + 2 ^ (h + 1) ≤ n)
    (hp : pbase + (2 ^ (h + 1 + 1) - 1) ≤ m) (j : Fin m) (w : (Fin n → Fin 4) → ℝ) :
    ttnSubDerivOp n m (h + 1) base pbase hb hp j w =
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
      let a : Fin n := ⟨base + 2 ^ h - 1, by omega⟩
      let b : Fin n := ⟨base + 2 ^ (h + 1) - 1, by omega⟩
      if j.1 < pbase + (2 ^ (h + 1) - 1) then
        ttnSubDerivOp n m h base pbase (by omega) (by omega) j
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagAvgRot .Y b w)))
      else if j.1 < pbase + (2 ^ (h + 2) - 2) then
        ttnSubExpectOp n h base (by omega)
          (ttnSubDerivOp n m h (base + 2 ^ h) (pbase + (2 ^ (h + 1) - 1))
            (by omega) (by omega) j
            (diagCnotPullback a b (diagAvgRot .Y b w)))
      else
        ttnSubExpectOp n h base (by omega)
          (ttnSubExpectOp n h (base + 2 ^ h) (by omega)
            (diagCnotPullback a b (diagDerivRot .Y b w))) := by rfl

/-- Base unfolding lemma for `ttnTreeExpectCoeffs`. -/
theorem ttnTreeExpectCoeffs_zero (x : Fin 3) (u : Fin (2 ^ 0) → Fin 3) :
    ttnTreeExpectCoeffs 0 x u = if u 0 = x then 1 else 0 := by rfl

/-- Step unfolding lemma for `ttnTreeExpectCoeffs`. -/
theorem ttnTreeExpectCoeffs_succ (h : ℕ) (x : Fin 3) (u : Fin (2 ^ (h + 1)) → Fin 3) :
    ttnTreeExpectCoeffs (h + 1) x u =
      let uL := (splitHalfEquiv h u).1
      let uR := (splitHalfEquiv h u).2
      match x with
      | 0 => ttnTreeExpectCoeffs h 0 uL * ttnTreeExpectCoeffs h 0 uR
      | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
          ttnTreeExpectCoeffs h 1 uR
      | 2 => ttnTreeExpectCoeffs h 1 uL * ttnTreeExpectCoeffs h 2 uR := by rfl

/-- Base unfolding lemma for `ttnTreeDerivCoeffs`. -/
theorem ttnTreeDerivCoeffs_zero (pos : Fin (2 ^ (0 + 1) - 1)) (x : Fin 3)
    (u : Fin (2 ^ 0) → Fin 3) :
    ttnTreeDerivCoeffs 0 pos x u = if x = 1 ∧ u 0 = 1 then 1 else 0 := by rfl

/-- Step unfolding lemma for `ttnTreeDerivCoeffs`. -/
theorem ttnTreeDerivCoeffs_succ (h : ℕ) (pos : Fin (2 ^ (h + 1 + 1) - 1)) (x : Fin 3)
    (u : Fin (2 ^ (h + 1)) → Fin 3) :
    ttnTreeDerivCoeffs (h + 1) pos x u =
      have h2p : 2 ^ (h + 2) - 1 = (2 ^ (h + 1) - 1) + (2 ^ (h + 1) - 1) + 1 := by
        have := two_pow_sub_one_pos h
        have : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by ring
        omega
      let uL := (splitHalfEquiv h u).1
      let uR := (splitHalfEquiv h u).2
      if hL : pos.1 < 2 ^ (h + 1) - 1 then
        let posL : Fin (2 ^ (h + 1) - 1) := ⟨pos.1, hL⟩
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * ttnTreeDerivCoeffs h posL 1 uL * ttnTreeExpectCoeffs h 1 uR
        | 2 => ttnTreeDerivCoeffs h posL 1 uL * ttnTreeExpectCoeffs h 2 uR
      else if hR : pos.1 < 2 ^ (h + 2) - 2 then
        let posR : Fin (2 ^ (h + 1) - 1) := ⟨pos.1 - (2 ^ (h + 1) - 1), by omega⟩
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
            ttnTreeDerivCoeffs h posR 1 uR
        | 2 => ttnTreeExpectCoeffs h 1 uL * ttnTreeDerivCoeffs h posR 2 uR
      else
        match x with
        | 0 => 0
        | 1 => (1 / 2 : ℝ) * (ttnTreeExpectCoeffs h 0 uL + ttnTreeExpectCoeffs h 1 uL) *
            ttnTreeExpectCoeffs h 1 uR
        | 2 => 0 := by rfl

/-- Subtree root-only weight on `[base, base + 2^h)`: `ttnVecWeight x` on the root wire
`base + 2^h - 1`, and `ttnVecWeight 0` on all other wires in `[base, base + 2^h)`. -/
noncomputable def ttnSubRootWeight {n : ℕ} (h base : ℕ) (hb : base + 2 ^ h ≤ n)
    (x : Fin 3) (p : Fin n → Fin 4) : ℝ :=
  ∏ i : Fin (2 ^ h),
    ttnVecWeight (if i.1 = 2 ^ h - 1 then x else 0) (p ⟨base + i.1, by omega⟩)

/-- Unfolding lemma for `ttnSubRootWeight`. -/
theorem ttnSubRootWeight_apply {n : ℕ} (h base : ℕ) (hb : base + 2 ^ h ≤ n)
    (x : Fin 3) (p : Fin n → Fin 4) :
    ttnSubRootWeight h base hb x p =
      ∏ i : Fin (2 ^ h),
        ttnVecWeight (if i.1 = 2 ^ h - 1 then x else 0) (p ⟨base + i.1, by omega⟩) := by rfl

/-- Subtree full-tuple weight `∏ i : Fin (2^h), ttnVecWeight (u i) (p (base + i))`. -/
noncomputable def ttnSubTupleWeight {n : ℕ} (h base : ℕ) (hb : base + 2 ^ h ≤ n)
    (u : Fin (2 ^ h) → Fin 3) (p : Fin n → Fin 4) : ℝ :=
  ∏ i : Fin (2 ^ h), ttnVecWeight (u i) (p ⟨base + i.1, by omega⟩)

/-- Unfolding lemma for `ttnSubTupleWeight`. -/
theorem ttnSubTupleWeight_apply {n : ℕ} (h base : ℕ) (hb : base + 2 ^ h ≤ n)
    (u : Fin (2 ^ h) → Fin 3) (p : Fin n → Fin 4) :
    ttnSubTupleWeight h base hb u p =
      ∏ i : Fin (2 ^ h), ttnVecWeight (u i) (p ⟨base + i.1, by omega⟩) := by rfl

/-- Unfolding lemma for `tildeI_TTN`. -/
theorem tildeI_TTN_eq {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : Fin n → Fin 3) :
    tildeI_TTN ρ u =
      ∑ p : Fin n → Fin 4, (∏ i : Fin n, ttnVecWeight (u i) (p i)) * (pauliExpect ρ p) ^ 2 :=
  by rfl

end Papers.arxiv_2102_01828

end
