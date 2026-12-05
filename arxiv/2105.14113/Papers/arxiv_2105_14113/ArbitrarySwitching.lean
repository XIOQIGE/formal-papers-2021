module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Xiang, "Necessary and Sufficient
   Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time",
   arXiv:2105.14113 (v1), https://arxiv.org/abs/2105.14113. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14113.CycleStability

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section III-C: Arbitrary-Switching Multi-Step and Switched Lyapunov Criteria

Formalizes the arbitrary-switching specialization ($\tau_{\min} = \tau_{\max} = 1$) in
Section III-C of Weiming Xiang (`arXiv:2105.14113v1`), covering the multi-step Lyapunov criteria,
the classical switched Lyapunov function criterion, their reductions from Theorem 1, and necessity
for sufficiently large step horizon $L$.

## Main declarations

- `arbitraryMultiStepTransition`: multi-step state transition product $\Phi_w$ along an
  unconstrained $L$-tuple of subsystem modes $w : \mathrm{Fin}\,L \to \mathrm{Fin}\,N$.
- `ArbitraryMultiStepConditionA`, `ArbitraryMultiStepConditionB`: multi-step Lyapunov matrix
  inequality criteria for arbitrary switching.
- `SwitchedLyapunovCondition`: classical switched Lyapunov function criterion
  $A_i^\top P_i A_i - P_j \prec 0$.
- `arbitraryMultiStepConditionA_iff_B`,
  `switchedLyapunovCondition_iff_arbitraryMultiStepConditionB_one`: equivalences among the
  arbitrary-switching criteria.
- `arbitraryMultiStepConditionA_imp_conditionA_one_one`,
  `arbitraryMultiStepConditionB_imp_conditionB_one_one`,
  `arbitraryMultiStepConditionA_imp_isUniformlyGUAS`,
  `arbitraryMultiStepConditionB_imp_isUniformlyGUAS`,
  `switchedLyapunovCondition_imp_isUniformlyGUAS`: specializations of Theorem 1 at
  $\tau_{\min} = \tau_{\max} = 1$.
- `IsUniformlyArbitraryGUAS`, `isUniformlyArbitraryGUAS_imp_exists_arbitraryMultiStepConditionB`,
  `isUniformlyArbitraryGUAS_iff`: necessity and non-conservativeness of the multi-step criteria
  for sufficiently large $L$.

## Source correspondence

- Arbitrary-switching multi-step criteria: `main.tex` lines 390–402 (Eq. (31)–(33)).
- Non-conservativeness for sufficiently large $L$: `main.tex` line 403.
- Classical switched Lyapunov function criterion: `main.tex` lines 403–407.
-/

public section

namespace Papers.arxiv_2105_14113

open Matrix Filter Topology

section MatrixHelpers

variable {nx : ℕ}

private lemma posDef_of_isSymm_dotProduct {M : Matrix (Fin nx) (Fin nx) ℝ}
    (hsymm : M.IsSymm) (hpos : ∀ x : Fin nx → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef := by
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm (fun v hv ↦ by simpa using hpos v hv)

private lemma posDef_sub_trans {A B C : Matrix (Fin nx) (Fin nx) ℝ}
    (hAB : (A - B).PosDef) (hBC : (B - C).PosDef) :
    (A - C).PosDef := by
  simpa only [sub_add_sub_cancel] using hAB.add hBC

private lemma posDef_sub_conj_trans {Q R P M : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : (Q - Mᵀ * R * M).PosDef) (h2 : (R - P).PosDef) :
    (Q - Mᵀ * P * M).PosDef := by
  have hid : Q - Mᵀ * P * M = (Q - Mᵀ * R * M) + Mᵀ * (R - P) * M := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hid]
  have hsem : (Mᵀ * (R - P) * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h2.posSemidef.conjTranspose_mul_mul_same M
  exact h1.add_posSemidef hsem

private lemma posDef_sub_mul_conj {Q R P M₁ M₂ : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : (Q - M₁ᵀ * R * M₁).PosDef) (h2 : (R - M₂ᵀ * P * M₂).PosDef) :
    (Q - (M₂ * M₁)ᵀ * P * (M₂ * M₁)).PosDef := by
  have hid : (M₂ * M₁)ᵀ * P * (M₂ * M₁) = M₁ᵀ * (M₂ᵀ * P * M₂) * M₁ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hid]
  exact posDef_sub_conj_trans h1 h2

private lemma exists_small_pos_sub_posSemidef {M G : Matrix (Fin nx) (Fin nx) ℝ}
    (hM : M.PosDef) (hG : G.PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → (M - δ • G).PosDef := by
  obtain ⟨c, hc0, hc⟩ := exists_quad_lower_bound_of_posDef hM
  obtain ⟨C, hC0, hC⟩ := exists_quad_upper_bound G
  refine ⟨c / (2 * (C + 1)), by positivity, fun δ hδ0 hδle ↦ ?_⟩
  refine posDef_of_isSymm_dotProduct ?_ fun x hx ↦ ?_
  · exact hM.isHermitian.isSymm.sub (hG.isHermitian.isSymm.smul δ)
  · let x₀ : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 x
    have hx₀ : x₀ ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have hlow : c * ‖x₀‖ ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by simpa [x₀] using hc x₀
    have hupp : x ⬝ᵥ (G *ᵥ x) ≤ (C + 1) * ‖x₀‖ ^ 2 := by
      have h1 : x ⬝ᵥ (G *ᵥ x) ≤ C * ‖x₀‖ ^ 2 := by simpa [x₀] using hC x₀
      have h2 : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg ‖x₀‖
      linarith
    have hδ_mul : δ * (x ⬝ᵥ (G *ᵥ x)) ≤ (c / 2) * ‖x₀‖ ^ 2 := by
      calc
        δ * (x ⬝ᵥ (G *ᵥ x)) ≤ δ * ((C + 1) * ‖x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupp hδ0.le
        _ ≤ (c / (2 * (C + 1))) * ((C + 1) * ‖x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hδle (by positivity)
        _ = (c / 2) * ‖x₀‖ ^ 2 := by
          field_simp [show C + 1 ≠ 0 by linarith]
    have hhalf_pos : 0 < (c / 2) * ‖x₀‖ ^ 2 := by positivity
    have hquad : x ⬝ᵥ ((M - δ • G) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) - δ * (x ⬝ᵥ (G *ᵥ x)) := by
      simp [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul]
    rw [hquad]
    linarith

private lemma posDef_one_sub_transpose_mul_of_unit_contraction
    {Φ : Matrix (Fin nx) (Fin nx) ℝ}
    (hunit : ∀ u : EuclideanSpace ℝ (Fin nx), ‖u‖ = 1 → ‖stepVec Φ u‖ < 1) :
    (1 - Φᵀ * 1 * Φ).PosDef := by
  refine posDef_of_isSymm_dotProduct ?_ fun x hx ↦ ?_
  · simp only [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_one]
  · let x₀ : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 x
    have hx₀ : x₀ ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let u : EuclideanSpace ℝ (Fin nx) := ‖x₀‖⁻¹ • x₀
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hx₀_eq : x₀ = ‖x₀‖ • u := by simp [u, smul_inv_smul₀ hnorm_pos.ne']
    have hstep_x₀ : ‖stepVec Φ x₀‖ < ‖x₀‖ := by
      calc
        ‖stepVec Φ x₀‖ = ‖stepVec Φ (‖x₀‖ • u)‖ := by rw [← hx₀_eq]
        _ = ‖‖x₀‖ • stepVec Φ u‖ := by rw [stepVec_smul]
        _ = ‖x₀‖ * ‖stepVec Φ u‖ := by
          rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le]
        _ < ‖x₀‖ * 1 := mul_lt_mul_of_pos_left (hunit u hu_norm) hnorm_pos
        _ = ‖x₀‖ := mul_one ‖x₀‖
    have hsq_lt : ‖stepVec Φ x₀‖ ^ 2 < ‖x₀‖ ^ 2 := by
      nlinarith [norm_nonneg (stepVec Φ x₀)]
    have hquad : x ⬝ᵥ ((1 - Φᵀ * 1 * Φ) *ᵥ x) = ‖x₀‖ ^ 2 - ‖stepVec Φ x₀‖ ^ 2 := by
      have h1 : x ⬝ᵥ ((1 - Φᵀ * 1 * Φ) *ᵥ x) =
          x₀.ofLp ⬝ᵥ (1 *ᵥ x₀.ofLp) - x₀.ofLp ⬝ᵥ ((Φᵀ * 1 * Φ) *ᵥ x₀.ofLp) := by
        simp [x₀, Matrix.sub_mulVec, dotProduct_sub]
      rw [h1, ← dotProduct_stepVec_mulVec]
      simp [norm_sq_eq_dotProduct, x₀]
    rw [hquad]
    linarith

end MatrixHelpers

section ArbitrarySwitchingComparison

variable {nx N L : ℕ}

/-- Multi-step transition matrix $\Phi_w = \prod_{\ell=0}^{L-1} A_{w(L-1-\ell)}$ for an
unconstrained $L$-tuple of subsystem modes $w : \mathrm{Fin}\,L \to \mathrm{Fin}\,N$. -/
def arbitraryMultiStepTransition
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (w : Fin L → Fin N) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  Fin.foldl L (fun acc ℓ ↦ A (w ℓ) * acc) 1

/-- Multi-step step-by-step Lyapunov matrix inequality criterion for arbitrary switching
($\tau_{\min} = \tau_{\max} = 1$, allowing $i_{h,\ell} = i_{h,\ell+1}$). -/
def ArbitraryMultiStepConditionA
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L : ℕ) : Prop :=
  0 < N ∧ 1 ≤ L ∧
    ∃ P : (Fin L → Fin N) → Fin (L + 1) → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ w k, (P w k).PosDef) ∧
      (∀ w (k : ℕ) (hk : k < L),
        ((P w ⟨k, by omega⟩) - (A (w ⟨k, hk⟩))ᵀ * P w ⟨k + 1, by omega⟩ * A (w ⟨k, hk⟩)).PosDef) ∧
      (∀ w₁ w₂, ((P w₂ ⟨L, Nat.lt_succ_self L⟩) - (P w₁ ⟨0, Nat.zero_lt_succ L⟩)).PosDef)

@[simp]
theorem arbitraryMultiStepConditionA_iff
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ} :
    ArbitraryMultiStepConditionA A L ↔
      0 < N ∧ 1 ≤ L ∧
        ∃ P : (Fin L → Fin N) → Fin (L + 1) → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ w k, (P w k).PosDef) ∧
          (∀ w (k : ℕ) (hk : k < L),
            ((P w ⟨k, by omega⟩) -
              (A (w ⟨k, hk⟩))ᵀ * P w ⟨k + 1, by omega⟩ * A (w ⟨k, hk⟩)).PosDef) ∧
          (∀ w₁ w₂, ((P w₂ ⟨L, Nat.lt_succ_self L⟩) - (P w₁ ⟨0, Nat.zero_lt_succ L⟩)).PosDef) :=
  Iff.rfl

/-- Multi-step transition-matrix Lyapunov inequality criterion for arbitrary switching. -/
def ArbitraryMultiStepConditionB
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L : ℕ) : Prop :=
  0 < N ∧ 1 ≤ L ∧
    ∃ P : (Fin L → Fin N) → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ w, (P w).PosDef) ∧
      (∀ w₁ w₂,
        ((P w₂) - (arbitraryMultiStepTransition A w₁)ᵀ * P w₁ *
          (arbitraryMultiStepTransition A w₁)).PosDef)

@[simp]
theorem arbitraryMultiStepConditionB_iff
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ} :
    ArbitraryMultiStepConditionB A L ↔
      0 < N ∧ 1 ≤ L ∧
        ∃ P : (Fin L → Fin N) → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ w, (P w).PosDef) ∧
          (∀ w₁ w₂,
            ((P w₂) - (arbitraryMultiStepTransition A w₁)ᵀ * P w₁ *
              (arbitraryMultiStepTransition A w₁)).PosDef) :=
  Iff.rfl

/-- Classical switched Lyapunov function criterion $A_i^\top P_i A_i - P_j \prec 0$
(Daafouz–Riedinger–Iung 2002). -/
def SwitchedLyapunovCondition (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  0 < N ∧
    ∃ P : Fin N → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ i, (P i).PosDef) ∧
      (∀ i j, ((P j) - (A i)ᵀ * P i * A i).PosDef)

@[simp]
theorem switchedLyapunovCondition_iff
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} :
    SwitchedLyapunovCondition A ↔
      0 < N ∧
        ∃ P : Fin N → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ i, (P i).PosDef) ∧
          (∀ i j, ((P j) - (A i)ᵀ * P i * A i).PosDef) :=
  Iff.rfl

/-- Uniform global uniform asymptotic stability (GUAS) of the discrete-time switched linear
system under all arbitrary switching signals $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
def IsUniformlyArbitraryGUAS (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ (σ : ℕ → Fin N) (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
      ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ)

@[simp]
theorem isUniformlyArbitraryGUAS_def {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} :
    IsUniformlyArbitraryGUAS A ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ (σ : ℕ → Fin N) (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
          ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ) := by
  unfold IsUniformlyArbitraryGUAS
  rfl

private def prefixWord (w : Fin L → Fin N) (m : ℕ) (hm : m ≤ L) : Fin m → Fin N :=
  fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

private lemma arbitraryMultiStepTransition_prefixWord_succ
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (w : Fin L → Fin N) (m : ℕ) (hm : m < L) :
    arbitraryMultiStepTransition A (prefixWord w (m + 1) (Nat.succ_le_of_lt hm)) =
      A (w ⟨m, hm⟩) * arbitraryMultiStepTransition A (prefixWord w m hm.le) := by
  unfold arbitraryMultiStepTransition prefixWord
  rw [Fin.foldl_succ_last]
  rfl

private def backwardLyapSeq (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (P_end : Matrix (Fin nx) (Fin nx) ℝ) (w : Fin L → Fin N) (δ : ℝ) :
    (k : ℕ) → k ≤ L → Matrix (Fin nx) (Fin nx) ℝ
  | k, _hk =>
    if hlt : k < L then
      (A (w ⟨k, hlt⟩))ᵀ * backwardLyapSeq A P_end w δ (k + 1) (Nat.succ_le_of_lt hlt) *
        A (w ⟨k, hlt⟩) + δ • 1
    else
      P_end
termination_by k => L - k

private def suffixTransition (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (w : Fin L → Fin N) : (k : ℕ) → k ≤ L → Matrix (Fin nx) (Fin nx) ℝ
  | k, _hk =>
    if hlt : k < L then
      suffixTransition A w (k + 1) (Nat.succ_le_of_lt hlt) * A (w ⟨k, hlt⟩)
    else
      1
termination_by k => L - k

private def suffixGram (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (w : Fin L → Fin N) : (k : ℕ) → k ≤ L → Matrix (Fin nx) (Fin nx) ℝ
  | k, _hk =>
    if hlt : k < L then
      (A (w ⟨k, hlt⟩))ᵀ * suffixGram A w (k + 1) (Nat.succ_le_of_lt hlt) * A (w ⟨k, hlt⟩) + 1
    else
      0
termination_by k => L - k

private lemma backwardLyapSeq_posDef (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    {P_end : Matrix (Fin nx) (Fin nx) ℝ} (hP : P_end.PosDef) (w : Fin L → Fin N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (hk : k ≤ L), (backwardLyapSeq A P_end w δ k hk).PosDef
  | k, _hk => by
    rw [backwardLyapSeq]
    split_ifs with hlt
    · have ih := backwardLyapSeq_posDef A hP w hδ (k + 1) (Nat.succ_le_of_lt hlt)
      have hsem : ((A (w ⟨k, hlt⟩))ᵀ *
          backwardLyapSeq A P_end w δ (k + 1) (Nat.succ_le_of_lt hlt) *
          A (w ⟨k, hlt⟩)).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          ih.posSemidef.conjTranspose_mul_mul_same (A (w ⟨k, hlt⟩))
      have hsum := (Matrix.PosDef.one.smul hδ).add_posSemidef hsem
      rwa [add_comm] at hsum
    · exact hP
termination_by k => L - k

private lemma suffixGram_posSemidef (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (w : Fin L → Fin N) :
    ∀ (k : ℕ) (hk : k ≤ L), (suffixGram A w k hk).PosSemidef
  | k, _hk => by
    rw [suffixGram]
    split_ifs with hlt
    · have ih := suffixGram_posSemidef A w (k + 1) (Nat.succ_le_of_lt hlt)
      have hsem : ((A (w ⟨k, hlt⟩))ᵀ * suffixGram A w (k + 1) (Nat.succ_le_of_lt hlt) *
          A (w ⟨k, hlt⟩)).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          ih.conjTranspose_mul_mul_same (A (w ⟨k, hlt⟩))
      exact hsem.add Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
termination_by k => L - k

private lemma backwardLyapSeq_eq_formula (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (P_end : Matrix (Fin nx) (Fin nx) ℝ) (w : Fin L → Fin N) (δ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L),
      backwardLyapSeq A P_end w δ k hk =
        (suffixTransition A w k hk)ᵀ * P_end * suffixTransition A w k hk +
          δ • suffixGram A w k hk
  | k, _hk => by
    rw [backwardLyapSeq, suffixTransition, suffixGram]
    split_ifs with hlt
    · rw [backwardLyapSeq_eq_formula A P_end w δ (k + 1) (Nat.succ_le_of_lt hlt)]
      simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_add, Matrix.mul_assoc]
      abel
    · simp
termination_by k => L - k

private lemma fin_foldl_mul_init {α : Type*} [Monoid α] (n : ℕ) (f : Fin n → α) (x : α) :
    Fin.foldl n (fun acc ℓ ↦ f ℓ * acc) x = Fin.foldl n (fun acc ℓ ↦ f ℓ * acc) 1 * x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih (fun i ↦ f i.succ) (f 0 * x),
      ih (fun i ↦ f i.succ) (f 0 * 1), mul_one, mul_assoc]

private lemma suffixTransition_zero_eq (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (w : Fin L → Fin N) :
    suffixTransition A w 0 (Nat.zero_le L) = arbitraryMultiStepTransition A w := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ L),
      suffixTransition A w (L - m) (Nat.sub_le L m) =
        Fin.foldl m (fun acc ℓ ↦ A (w ⟨L - m + ℓ.1, by have := ℓ.2; omega⟩) * acc) 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hsub0 : suffixTransition A w (L - 0) (Nat.sub_le L 0) =
          suffixTransition A w L le_rfl := by
        congr 1
      rw [hsub0, suffixTransition, dite_eq_right (Nat.lt_irrefl L)]
      simp
    | succ r ih =>
      intro hr
      have hlt : L - (r + 1) < L := by omega
      rw [suffixTransition, dite_eq_left hlt]
      have ih' := ih (Nat.le_of_succ_le hr)
      have hcongr : suffixTransition A w (L - (r + 1) + 1) (Nat.succ_le_of_lt hlt) =
          suffixTransition A w (L - r) (Nat.sub_le L r) := by
        congr 1
        omega
      rw [hcongr, ih', Fin.foldl_succ,
        fin_foldl_mul_init r
          (fun ℓ : Fin r ↦ A (w ⟨L - (r + 1) + ℓ.succ.1, by have := ℓ.2; omega⟩))]
      congr 1
      · congr 1
        ext acc ℓ
        have hfin : (⟨L - r + ℓ.1, by have := ℓ.2; omega⟩ : Fin L) =
            ⟨L - (r + 1) + (ℓ.1 + 1), by have := ℓ.2; omega⟩ := by
          ext
          dsimp
          have hstep_idx : L - (r + 1) + 1 = L - r := by omega
          rw [← hstep_idx]
          ring
        rw [hfin]
        rfl
      · rw [mul_one]
        congr 2
  have hsubL : suffixTransition A w (L - L) (Nat.sub_le L L) =
      suffixTransition A w 0 (Nat.zero_le L) := by
    congr 1
    exact Nat.sub_self L
  have hfnL :
      (fun acc (ℓ : Fin L) ↦ A (w ⟨L - L + ℓ.1, by have := ℓ.2; omega⟩) * acc) =
        (fun acc (ℓ : Fin L) ↦ A (w ℓ) * acc) := by
    ext acc ℓ
    simp
  rw [← hsubL, hgen L le_rfl, hfnL]
  unfold arbitraryMultiStepTransition
  rfl

/-- Equivalence of the multi-step step-by-step and transition-matrix Lyapunov criteria
under arbitrary switching. -/
theorem arbitraryMultiStepConditionA_iff_B
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ} :
    ArbitraryMultiStepConditionA A L ↔ ArbitraryMultiStepConditionB A L := by
  constructor
  · rintro ⟨hN, hL1, P, hP_pd, hP_step, hP_sw⟩
    refine ⟨hN, hL1, fun w ↦ P w ⟨L, Nat.lt_succ_self L⟩, fun w ↦ hP_pd w _, fun w₁ w₂ ↦ ?_⟩
    have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L),
        ((P w₁ ⟨0, Nat.zero_lt_succ L⟩) -
          (arbitraryMultiStepTransition A (prefixWord w₁ m hmL))ᵀ *
            P w₁ ⟨m, Nat.lt_succ_of_le hmL⟩ *
            (arbitraryMultiStepTransition A (prefixWord w₁ m hmL))).PosDef := by
      intro m hm1 hmL
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr
          have h0 := hP_step w₁ 0 hL1
          have htr : arbitraryMultiStepTransition A (prefixWord w₁ 1 hmL) =
              A (w₁ ⟨0, hL1⟩) := by
            rw [arbitraryMultiStepTransition_prefixWord_succ A w₁ 0 hL1]
            simp [arbitraryMultiStepTransition]
          rw [htr]
          exact h0
        · have hprev := ih (by omega) (Nat.le_of_succ_le hmL)
          have hcur := hP_step w₁ r (Nat.lt_of_succ_le hmL)
          rw [arbitraryMultiStepTransition_prefixWord_succ A w₁ r (Nat.lt_of_succ_le hmL)]
          exact posDef_sub_mul_conj hprev hcur
    have hfull := hpref L hL1 le_rfl
    have hpref_L : prefixWord w₁ L le_rfl = w₁ := by
      ext i
      rfl
    rw [hpref_L] at hfull
    exact posDef_sub_trans (hP_sw w₁ w₂) hfull
  · rintro ⟨hN, hL1, P_B, hB_pd, hB_step⟩
    have hN_nonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hex_pair : ∀ p : (Fin L → Fin N) × (Fin L → Fin N),
        ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
          ((P_B p.2) - (arbitraryMultiStepTransition A p.1)ᵀ * P_B p.1 *
            (arbitraryMultiStepTransition A p.1) -
            δ • suffixGram A p.1 0 (Nat.zero_le L)).PosDef :=
      fun p ↦ exists_small_pos_sub_posSemidef (hB_step p.1 p.2)
        (suffixGram_posSemidef A p.1 0 (Nat.zero_le L))
    choose ε_fn hε_pos hε_spec using hex_pair
    let S : Finset ((Fin L → Fin N) × (Fin L → Fin N)) := Finset.univ
    have hS_ne : S.Nonempty := Finset.univ_nonempty
    let δ : ℝ := S.inf' hS_ne ε_fn
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ hε_pos p
    have hδ_le : ∀ p, δ ≤ ε_fn p := fun p ↦ Finset.inf'_le ε_fn (Finset.mem_univ p)
    refine ⟨hN, hL1,
      fun w k ↦ backwardLyapSeq A (P_B w) w δ k.1 (Nat.le_of_lt_succ k.2),
      fun w k ↦ backwardLyapSeq_posDef A (hB_pd w) w hδ_pos k.1 (Nat.le_of_lt_succ k.2),
      fun w k hk ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · dsimp only
      have hrec : backwardLyapSeq A (P_B w) w δ k (by omega) =
          (A (w ⟨k, hk⟩))ᵀ * backwardLyapSeq A (P_B w) w δ (k + 1) (by omega) *
            A (w ⟨k, hk⟩) + δ • 1 := by
        rw [backwardLyapSeq, dite_eq_left hk]
      have hdiff : backwardLyapSeq A (P_B w) w δ k (by omega) -
          (A (w ⟨k, hk⟩))ᵀ * backwardLyapSeq A (P_B w) w δ (k + 1) (by omega) *
            A (w ⟨k, hk⟩) = δ • 1 := by
        rw [hrec, add_sub_cancel_left]
      rw [hdiff]
      exact Matrix.PosDef.one.smul hδ_pos
    · dsimp only
      have hend : backwardLyapSeq A (P_B w₂) w₂ δ L (Nat.le_of_lt_succ (Nat.lt_succ_self L)) =
          P_B w₂ := by
        rw [backwardLyapSeq, dite_eq_right (Nat.lt_irrefl L)]
      have hstart : backwardLyapSeq A (P_B w₁) w₁ δ 0 (Nat.zero_le L) =
          (arbitraryMultiStepTransition A w₁)ᵀ * P_B w₁ *
            (arbitraryMultiStepTransition A w₁) + δ • suffixGram A w₁ 0 (Nat.zero_le L) := by
        rw [backwardLyapSeq_eq_formula, suffixTransition_zero_eq]
      rw [hend, hstart, ← sub_sub]
      exact hε_spec (w₁, w₂) δ hδ_pos (hδ_le (w₁, w₂))

/-- Classical switched Lyapunov function criterion (Daafouz–Riedinger–Iung 2002) coincides with
`ArbitraryMultiStepConditionB A 1`. -/
theorem switchedLyapunovCondition_iff_arbitraryMultiStepConditionB_one
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} :
    SwitchedLyapunovCondition A ↔ ArbitraryMultiStepConditionB A 1 := by
  constructor
  · rintro ⟨hN, P, hP_pd, hP_step⟩
    refine ⟨hN, le_rfl, fun w ↦ P (w ⟨0, Nat.zero_lt_one⟩), fun w ↦ hP_pd _, fun w₁ w₂ ↦ ?_⟩
    have htr : arbitraryMultiStepTransition A w₁ = A (w₁ ⟨0, Nat.zero_lt_one⟩) := by
      unfold arbitraryMultiStepTransition
      simp [Fin.foldl_succ_last]
    rw [htr]
    exact hP_step (w₁ ⟨0, Nat.zero_lt_one⟩) (w₂ ⟨0, Nat.zero_lt_one⟩)
  · rintro ⟨hN, _, P, hP_pd, hP_step⟩
    refine ⟨hN, fun i ↦ P (fun _ ↦ i), fun i ↦ hP_pd _, fun i j ↦ ?_⟩
    have htr : arbitraryMultiStepTransition A (fun _ : Fin 1 ↦ i) = A i := by
      unfold arbitraryMultiStepTransition
      simp [Fin.foldl_succ_last]
    have hs := hP_step (fun _ ↦ i) (fun _ ↦ j)
    rw [htr] at hs
    exact hs

private lemma LSwitchingCycle.dwells_eq_one_of_one_one
    (h : LSwitchingCycle N L 1 1) (ℓ : Fin L) :
    h.dwells ℓ = 1 :=
  Nat.le_antisymm (h.dwells_le ℓ) (h.dwells_ge ℓ)

private lemma LSwitchingCycle.totalTime_eq_of_one_one
    (h : LSwitchingCycle N L 1 1) :
    h.totalTime = L := by
  rw [LSwitchingCycle.totalTime_def]
  simp [h.dwells_eq_one_of_one_one]

private lemma LSwitchingCycle.prefixTime_eq_of_one_one
    (h : LSwitchingCycle N L 1 1) {m : ℕ} (hm : m ≤ L) :
    h.prefixTime m = m := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hr : r < L := Nat.lt_of_succ_le hm
    rw [h.prefixTime_succ ⟨r, hr⟩, ih hr.le, h.dwells_eq_one_of_one_one]

private lemma LSwitchingCycle.modeAt_eq_of_one_one
    (h : LSwitchingCycle N L 1 1) (hN : 0 < N) {k : ℕ} (hk : k < L) :
    h.modeAt hN k = h.modes ⟨k, hk⟩ := by
  refine h.modeAt_of_mem_stage hN ⟨k, hk⟩ ?_ ?_
  · rw [h.prefixTime_eq_of_one_one hk.le]
  · rw [h.prefixTime_eq_of_one_one hk]
    exact Nat.lt_succ_self k

private lemma switchedTrajectory_arbitrary_block
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (n L : ℕ) :
    switchedTrajectory A σ x₀ (n * L + L) =
      stepVec (arbitraryMultiStepTransition A (fun ℓ : Fin L ↦ σ (n * L + ℓ.1)))
        (switchedTrajectory A σ x₀ (n * L)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ L),
      switchedTrajectory A σ x₀ (n * L + m) =
        stepVec (arbitraryMultiStepTransition A
          (prefixWord (fun ℓ : Fin L ↦ σ (n * L + ℓ.1)) m hm))
          (switchedTrajectory A σ x₀ (n * L)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [arbitraryMultiStepTransition]
    | succ r ih =>
      intro hr
      have hrL : r < L := Nat.lt_of_succ_le hr
      rw [← Nat.add_assoc, switchedTrajectory_succ, ih hrL.le,
        arbitraryMultiStepTransition_prefixWord_succ A _ r hrL, stepVec_mul]
  have hpf : prefixWord (fun ℓ : Fin L ↦ σ (n * L + ℓ.1)) L le_rfl =
      fun ℓ : Fin L ↦ σ (n * L + ℓ.1) := by
    ext ℓ
    rfl
  have hres := hgen L le_rfl
  rwa [hpf] at hres

private lemma LSwitchingCycle.transitionMatrix_eq_arbitraryMultiStep_of_one_one
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (hN : 0 < N) (h : LSwitchingCycle N L 1 1) :
    h.transitionMatrix A = arbitraryMultiStepTransition A h.modes := by
  ext i j
  let e : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (Pi.single j 1)
  have htraj1 : switchedTrajectory A (h.modeAt hN) e L =
      stepVec (h.transitionMatrix A) e := by
    have h0 := h.trajectory_eq_stepVec_transitionMatrix A hN (h.modeAt hN) e 0
      (fun _ _ ↦ by simp)
    simpa [h.totalTime_eq_of_one_one] using h0
  have htraj2 : switchedTrajectory A (h.modeAt hN) e L =
      stepVec (arbitraryMultiStepTransition A h.modes) e := by
    have h0 := switchedTrajectory_arbitrary_block A (h.modeAt hN) e 0 L
    simp only [Nat.zero_mul, Nat.zero_add, switchedTrajectory_zero] at h0
    have hword : (fun ℓ : Fin L ↦ h.modeAt hN ℓ.1) = h.modes := by
      ext ℓ
      rw [h.modeAt_eq_of_one_one hN ℓ.2]
    rwa [hword] at h0
  have hvec : stepVec (h.transitionMatrix A) e =
      stepVec (arbitraryMultiStepTransition A h.modes) e := htraj1.symm.trans htraj2
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin nx) ↦ v.ofLp i) hvec
  simpa [e, mulVec_single] using hcomp

/-- When $\tau_{\min} = \tau_{\max} = 1$, the multi-step step-by-step criterion implies
Condition (a) of Theorem 1. -/
theorem arbitraryMultiStepConditionA_imp_conditionA_one_one
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hA : ArbitraryMultiStepConditionA A L) :
    ConditionA A L 1 1 := by
  obtain ⟨hN, hL1, P, hP_pd, hP_step, hP_sw⟩ := hA
  refine (conditionA_iff A L 1 1).mpr ⟨hN, hL1, le_rfl, le_rfl,
    fun h k ↦ P h.modes ⟨k.1, by have := h.totalTime_eq_of_one_one; omega⟩,
    fun h k ↦ hP_pd _ _, fun h k hk ↦ ?_, fun h q ↦ ?_⟩
  · have hkL : k < L := by rwa [h.totalTime_eq_of_one_one] at hk
    rw [h.modeAt_eq_of_one_one hN hkL]
    exact hP_step h.modes k hkL
  · have hqL : q.totalTime = L := q.totalTime_eq_of_one_one
    simpa [hqL] using hP_sw h.modes q.modes

/-- When $\tau_{\min} = \tau_{\max} = 1$, the multi-step transition criterion implies
Condition (b) of Theorem 1. -/
theorem arbitraryMultiStepConditionB_imp_conditionB_one_one
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hB : ArbitraryMultiStepConditionB A L) :
    ConditionB A L 1 1 := by
  obtain ⟨hN, hL1, P, hP_pd, hP_step⟩ := hB
  refine (conditionB_iff A L 1 1).mpr ⟨hN, hL1, le_rfl, le_rfl, fun h ↦ P h.modes, fun h ↦ hP_pd _,
    fun h q ↦ ?_⟩
  rw [h.transitionMatrix_eq_arbitraryMultiStep_of_one_one A hN]
  exact hP_step h.modes q.modes

/-- Feasibility of the multi-step transition criterion implies uniform GUAS under all
arbitrary switching signals $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
theorem arbitraryMultiStepConditionB_imp_isUniformlyArbitraryGUAS
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hB : ArbitraryMultiStepConditionB A L) :
    IsUniformlyArbitraryGUAS A := by
  obtain ⟨hN, hL1, P, hP_pd, hP_step⟩ := hB
  have hN_ne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let W : Finset (Fin L → Fin N) := Finset.univ
  have hW_ne : W.Nonempty := Finset.univ_nonempty
  choose c_fn hc_pos hc_spec using fun w : Fin L → Fin N ↦
    exists_quad_lower_bound_of_posDef (hP_pd w)
  choose C_fn hC_pos hC_spec using fun w : Fin L → Fin N ↦ exists_quad_upper_bound (P w)
  choose ρ_fn hρ_pos hρ_lt1 hρ_spec using fun p : (Fin L → Fin N) × (Fin L → Fin N) ↦
    exists_contraction_factor_of_posDef (hP_pd p.1) (hP_step p.1 p.2)
  let c : ℝ := W.inf' hW_ne c_fn
  let C : ℝ := W.sup' hW_ne C_fn
  let ρ : ℝ := (Finset.univ : Finset ((Fin L → Fin N) × (Fin L → Fin N))).sup'
    Finset.univ_nonempty ρ_fn
  have hc0 : 0 < c := (Finset.lt_inf'_iff hW_ne).mpr fun w _ ↦ hc_pos w
  have hC0 : 0 < C := lt_of_lt_of_le (hC_pos fun _ ↦ ⟨0, hN⟩)
    (Finset.le_sup' C_fn (Finset.mem_univ _))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (hρ_pos (⟨fun _ ↦ ⟨0, hN⟩, fun _ ↦ ⟨0, hN⟩⟩))
    (Finset.le_sup' ρ_fn (Finset.mem_univ _))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun p _ ↦ hρ_lt1 p
  let M_step : ℝ := max 1 (Finset.univ.sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty)
    (fun i ↦ Classical.choose (exists_quad_upper_bound ((A i)ᵀ * A i))))
  have hM1 : 1 ≤ M_step := le_max_left 1 _
  have hstep_norm : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin nx)),
      ‖stepVec (A i) y‖ ^ 2 ≤ M_step * ‖y‖ ^ 2 := by
    intro i y
    have hspec := Classical.choose_spec (exists_quad_upper_bound ((A i)ᵀ * A i))
    have hle_M : Classical.choose (exists_quad_upper_bound ((A i)ᵀ * A i)) ≤ M_step :=
      (Finset.le_sup' (fun j ↦ Classical.choose (exists_quad_upper_bound ((A j)ᵀ * A j)))
        (Finset.mem_univ i)).trans (le_max_right 1 _)
    have hquad : ‖stepVec (A i) y‖ ^ 2 = y.ofLp ⬝ᵥ (((A i)ᵀ * A i) *ᵥ y.ofLp) := by
      have hd := dotProduct_stepVec_mulVec (A i) 1 y
      simp only [norm_sq_eq_dotProduct, Matrix.one_mulVec, Matrix.mul_one] at hd ⊢
      exact hd
    rw [hquad]
    calc
      y.ofLp ⬝ᵥ (((A i)ᵀ * A i) *ᵥ y.ofLp) ≤
          Classical.choose (exists_quad_upper_bound ((A i)ᵀ * A i)) * ‖y‖ ^ 2 := hspec.2 y
      _ ≤ M_step * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hle_M (sq_nonneg ‖y‖)
  let γ : ℝ := ρ ^ ((1 : ℝ) / (2 * (L : ℝ)))
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hρ0 _
  have hγ1 : γ < 1 := Real.rpow_lt_one hρ0.le hρ1 (by positivity)
  let K : ℝ := Real.sqrt ((M_step ^ L * C) / (c * ρ)) + 1
  have hK0 : 0 < K := by positivity
  refine isUniformlyArbitraryGUAS_def.mpr
    ⟨fun r s ↦ K * γ ^ s * r, isClassKL_exp_linear hK0 hγ0 hγ1, fun σ x₀ k ↦ ?_⟩
  let block : ℕ → Fin L → Fin N := fun n ℓ ↦ σ (n * L + ℓ.1)
  let prevBlock : ℕ → Fin L → Fin N := fun n ↦ if n = 0 then block 0 else block (n - 1)
  have hprev_succ : ∀ m : ℕ, prevBlock (m + 1) = block m := fun m ↦ by simp [prevBlock]
  have hblock_decay : ∀ n : ℕ,
      (switchedTrajectory A σ x₀ (n * L)).ofLp ⬝ᵥ
        (P (prevBlock n) *ᵥ (switchedTrajectory A σ x₀ (n * L)).ofLp) ≤
      ρ ^ n * (x₀.ofLp ⬝ᵥ (P (prevBlock 0) *ᵥ x₀.ofLp)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hmul : (m + 1) * L = m * L + L := by ring
      rw [hmul, switchedTrajectory_arbitrary_block, hprev_succ]
      have hstep := hρ_spec (block m, prevBlock m) (switchedTrajectory A σ x₀ (m * L))
      have hρ_le : ρ_fn (block m, prevBlock m) ≤ ρ :=
        Finset.le_sup' ρ_fn (Finset.mem_univ _)
      have hquad_nn : 0 ≤ (switchedTrajectory A σ x₀ (m * L)).ofLp ⬝ᵥ
          (P (prevBlock m) *ᵥ (switchedTrajectory A σ x₀ (m * L)).ofLp) :=
        (hP_pd (prevBlock m)).posSemidef.dotProduct_mulVec_nonneg _
      calc
        (stepVec (arbitraryMultiStepTransition A (block m))
            (switchedTrajectory A σ x₀ (m * L))).ofLp ⬝ᵥ
          (P (block m) *ᵥ
            (stepVec (arbitraryMultiStepTransition A (block m))
              (switchedTrajectory A σ x₀ (m * L))).ofLp)
          ≤ ρ_fn (block m, prevBlock m) *
              ((switchedTrajectory A σ x₀ (m * L)).ofLp ⬝ᵥ
                (P (prevBlock m) *ᵥ (switchedTrajectory A σ x₀ (m * L)).ofLp)) := hstep
        _ ≤ ρ * ((switchedTrajectory A σ x₀ (m * L)).ofLp ⬝ᵥ
              (P (prevBlock m) *ᵥ (switchedTrajectory A σ x₀ (m * L)).ofLp)) :=
          mul_le_mul_of_nonneg_right hρ_le hquad_nn
        _ ≤ ρ * (ρ ^ m * (x₀.ofLp ⬝ᵥ (P (prevBlock 0) *ᵥ x₀.ofLp))) :=
          mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (m + 1) * (x₀.ofLp ⬝ᵥ (P (prevBlock 0) *ᵥ x₀.ofLp)) := by
          rw [pow_succ']
          ring
  have hrem_norm : ∀ a r : ℕ,
      ‖switchedTrajectory A σ x₀ (a + r)‖ ^ 2 ≤
        M_step ^ r * ‖switchedTrajectory A σ x₀ a‖ ^ 2 := by
    intro a r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, switchedTrajectory_succ]
      calc
        ‖stepVec (A (σ (a + r))) (switchedTrajectory A σ x₀ (a + r))‖ ^ 2
            ≤ M_step * ‖switchedTrajectory A σ x₀ (a + r)‖ ^ 2 := hstep_norm _ _
        _ ≤ M_step * (M_step ^ r * ‖switchedTrajectory A σ x₀ a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        _ = M_step ^ (r + 1) * ‖switchedTrajectory A σ x₀ a‖ ^ 2 := by
          rw [pow_succ']
          ring
  let n : ℕ := k / L
  let rem : ℕ := k % L
  have hk_eq : k = n * L + rem := (Nat.div_add_mod' k L).symm
  have hrem_lt : rem < L := Nat.mod_lt k (by have : 0 < L := hL1; omega)
  have hn_bound : c * ‖switchedTrajectory A σ x₀ (n * L)‖ ^ 2 ≤
      ρ ^ n * (C * ‖x₀‖ ^ 2) := by
    have hc_le : c ≤ c_fn (prevBlock n) :=
      Finset.inf'_le c_fn (Finset.mem_univ (prevBlock n))
    have hC_le : C_fn (prevBlock 0) ≤ C :=
      Finset.le_sup' C_fn (Finset.mem_univ (prevBlock 0))
    calc
      c * ‖switchedTrajectory A σ x₀ (n * L)‖ ^ 2
          ≤ c_fn (prevBlock n) * ‖switchedTrajectory A σ x₀ (n * L)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      _ ≤ (switchedTrajectory A σ x₀ (n * L)).ofLp ⬝ᵥ
            (P (prevBlock n) *ᵥ (switchedTrajectory A σ x₀ (n * L)).ofLp) := hc_spec _ _
      _ ≤ ρ ^ n * (x₀.ofLp ⬝ᵥ (P (prevBlock 0) *ᵥ x₀.ofLp)) := hblock_decay n
      _ ≤ ρ ^ n * (C_fn (prevBlock 0) * ‖x₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hC_spec _ x₀) (pow_nonneg hρ0.le n)
      _ ≤ ρ ^ n * (C * ‖x₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
          (pow_nonneg hρ0.le n)
  have hM_pow : M_step ^ rem ≤ M_step ^ L := pow_le_pow_right₀ hM1 hrem_lt.le
  have hρ_pow_rel : ρ ^ (n : ℝ) ≤ ρ ^ (((k : ℝ) / (L : ℝ)) - 1) := by
    refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hL_pos_real]
    have hk_cast : (k : ℝ) = (n : ℝ) * (L : ℝ) + (rem : ℝ) := by exact_mod_cast hk_eq
    have hrem_cast : (rem : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hrem_lt.le
    nlinarith
  have hγ_sq : (γ ^ (k : ℝ)) ^ 2 = ρ ^ ((k : ℝ) / (L : ℝ)) := by
    dsimp [γ]
    rw [← Real.rpow_mul hρ0.le, sq, ← Real.rpow_add hρ0]
    congr 1
    ring
  have hρ_split : ρ ^ (((k : ℝ) / (L : ℝ)) - 1) * ρ = ρ ^ ((k : ℝ) / (L : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_neg_one, inv_mul_cancel_right₀ hρ0.ne']
  have hstep1 : ‖switchedTrajectory A σ x₀ k‖ ^ 2 ≤
      ((M_step ^ L * C) / (c * ρ)) * (γ ^ (k : ℝ)) ^ 2 * ‖x₀‖ ^ 2 := by
    have hk_rw : ‖switchedTrajectory A σ x₀ k‖ ^ 2 =
        ‖switchedTrajectory A σ x₀ (n * L + rem)‖ ^ 2 := by rw [← hk_eq]
    rw [hk_rw]
    calc
      ‖switchedTrajectory A σ x₀ (n * L + rem)‖ ^ 2
          ≤ M_step ^ rem * ‖switchedTrajectory A σ x₀ (n * L)‖ ^ 2 := hrem_norm _ _
      _ ≤ M_step ^ L * ((ρ ^ n * (C * ‖x₀‖ ^ 2)) / c) := by
        refine mul_le_mul hM_pow ?_ (sq_nonneg _) (pow_nonneg (by linarith) L)
        exact (le_div_iff₀ hc0).mpr (by linarith)
      _ = ((M_step ^ L * C) / c) * (ρ ^ (n : ℝ)) * ‖x₀‖ ^ 2 := by
        rw [Real.rpow_natCast]
        ring
      _ ≤ ((M_step ^ L * C) / c) * ρ ^ (((k : ℝ) / (L : ℝ)) - 1) * ‖x₀‖ ^ 2 := by gcongr
      _ = ((M_step ^ L * C) / (c * ρ)) * (ρ ^ (((k : ℝ) / (L : ℝ)) - 1) * ρ) * ‖x₀‖ ^ 2 := by
        field_simp [hc0.ne', hρ0.ne']
      _ = ((M_step ^ L * C) / (c * ρ)) * (γ ^ (k : ℝ)) ^ 2 * ‖x₀‖ ^ 2 := by
        rw [hρ_split, hγ_sq]
  have hratio_nn : 0 ≤ (M_step ^ L * C) / (c * ρ) := by positivity
  have hK_sq : (M_step ^ L * C) / (c * ρ) ≤ K ^ 2 := by
    have hsq : Real.sqrt ((M_step ^ L * C) / (c * ρ)) ^ 2 = (M_step ^ L * C) / (c * ρ) :=
      Real.sq_sqrt hratio_nn
    have hrt_nn : 0 ≤ Real.sqrt ((M_step ^ L * C) / (c * ρ)) := Real.sqrt_nonneg _
    dsimp [K]
    nlinarith
  have hsq_bound : ‖switchedTrajectory A σ x₀ k‖ ^ 2 ≤ (K * γ ^ (k : ℝ) * ‖x₀‖) ^ 2 := by
    calc
      ‖switchedTrajectory A σ x₀ k‖ ^ 2
          ≤ ((M_step ^ L * C) / (c * ρ)) * (γ ^ (k : ℝ)) ^ 2 * ‖x₀‖ ^ 2 := hstep1
      _ ≤ K ^ 2 * (γ ^ (k : ℝ)) ^ 2 * ‖x₀‖ ^ 2 := by gcongr
      _ = (K * γ ^ (k : ℝ) * ‖x₀‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ K * γ ^ (k : ℝ) * ‖x₀‖ :=
    mul_nonneg (mul_nonneg hK0.le (Real.rpow_nonneg hγ0.le _)) (norm_nonneg _)
  nlinarith [norm_nonneg (switchedTrajectory A σ x₀ k)]

/-- Feasibility of the multi-step transition criterion implies GUAS under every arbitrary
switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
theorem arbitraryMultiStepConditionB_imp_forall_isGUASUnder
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hB : ArbitraryMultiStepConditionB A L) (σ : ℕ → Fin N) :
    IsGUASUnder A σ := by
  obtain ⟨β, hβ, hbound⟩ := isUniformlyArbitraryGUAS_def.mp
    (arbitraryMultiStepConditionB_imp_isUniformlyArbitraryGUAS hB)
  exact isGUASUnder_iff.mpr ⟨β, hβ, hbound σ⟩

/-- Feasibility of the multi-step step-by-step criterion implies GUAS under every arbitrary
switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
theorem arbitraryMultiStepConditionA_imp_forall_isGUASUnder
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hA : ArbitraryMultiStepConditionA A L) (σ : ℕ → Fin N) :
    IsGUASUnder A σ :=
  arbitraryMultiStepConditionB_imp_forall_isGUASUnder
    (arbitraryMultiStepConditionA_iff_B.mp hA) σ

/-- Feasibility of the switched Lyapunov function criterion implies GUAS under every arbitrary
switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
theorem switchedLyapunovCondition_imp_forall_isGUASUnder
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    (hS : SwitchedLyapunovCondition A) (σ : ℕ → Fin N) :
    IsGUASUnder A σ :=
  arbitraryMultiStepConditionB_imp_forall_isGUASUnder
    (switchedLyapunovCondition_iff_arbitraryMultiStepConditionB_one.mp hS) σ

/-- Section III-C reduction: `ArbitraryMultiStepConditionA A L` implies
`IsUniformlyGUAS A 1 1`. -/
theorem arbitraryMultiStepConditionA_imp_isUniformlyGUAS
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hA : ArbitraryMultiStepConditionA A L) :
    IsUniformlyGUAS A 1 1 :=
  conditionA_imp_isUniformlyGUAS (arbitraryMultiStepConditionA_imp_conditionA_one_one hA)

/-- Section III-C reduction: `ArbitraryMultiStepConditionB A L` implies
`IsUniformlyGUAS A 1 1`. -/
theorem arbitraryMultiStepConditionB_imp_isUniformlyGUAS
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {L : ℕ}
    (hB : ArbitraryMultiStepConditionB A L) :
    IsUniformlyGUAS A 1 1 :=
  conditionA_imp_isUniformlyGUAS
    ((conditionA_iff_conditionB A L 1 1).mpr
      (arbitraryMultiStepConditionB_imp_conditionB_one_one hB))

/-- Section III-C reduction: `SwitchedLyapunovCondition A` implies `IsUniformlyGUAS A 1 1`. -/
theorem switchedLyapunovCondition_imp_isUniformlyGUAS
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    (hS : SwitchedLyapunovCondition A) :
    IsUniformlyGUAS A 1 1 :=
  arbitraryMultiStepConditionB_imp_isUniformlyGUAS
    (switchedLyapunovCondition_iff_arbitraryMultiStepConditionB_one.mp hS)

/-- Necessity for arbitrary switching: if the switched linear system is uniformly GUAS under
all arbitrary switching signals with $0 < N$, then `ArbitraryMultiStepConditionB A L` holds
for sufficiently large $L \ge 1$ (with $P_w = I_{n_x}$). -/
theorem isUniformlyArbitraryGUAS_imp_exists_arbitraryMultiStepConditionB
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} (hN : 0 < N)
    (hguas : IsUniformlyArbitraryGUAS A) :
    ∃ L ≥ 1, ArbitraryMultiStepConditionB A L := by
  obtain ⟨β, hβKL, hbound⟩ := isUniformlyArbitraryGUAS_def.mp hguas
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (hβKL.tendsto_right zero_le_one) 1 zero_lt_one
  let L : ℕ := max 1 (Nat.ceil S + 1)
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hSL : S ≤ (L : ℝ) := by
    have hceil : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil S
    have hL_ge : (Nat.ceil S + 1 : ℕ) ≤ L := le_max_right 1 _
    have hL_real : S ≤ (L : ℝ) := by
      have : ((Nat.ceil S + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_ge
      push_cast at this
      linarith
    linarith
  have hβ_lt : β 1 (L : ℝ) < 1 := by
    have hdist := hS (L : ℝ) hSL
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_lt.mp hdist).2
  refine ⟨L, hL1, hN, hL1, fun _ ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ),
    fun _ ↦ Matrix.PosDef.one, fun w _ ↦ ?_⟩
  refine posDef_one_sub_transpose_mul_of_unit_contraction fun u hu_norm ↦ ?_
  have hL_pos : 0 < L := by omega
  let σ : ℕ → Fin N := fun t ↦ w ⟨t % L, Nat.mod_lt t hL_pos⟩
  have htraj : switchedTrajectory A σ u L =
      stepVec (arbitraryMultiStepTransition A w) u := by
    have h0 := switchedTrajectory_arbitrary_block A σ u 0 L
    simp only [Nat.zero_mul, Nat.zero_add, switchedTrajectory_zero] at h0
    have hword : (fun ℓ : Fin L ↦ σ ℓ.1) = w := by
      ext ℓ
      simp [σ, Nat.mod_eq_of_lt ℓ.2]
    rwa [hword] at h0
  calc
    ‖stepVec (arbitraryMultiStepTransition A w) u‖ = ‖switchedTrajectory A σ u L‖ := by
      rw [htraj]
    _ ≤ β ‖u‖ (L : ℝ) := hbound σ u L
    _ = β 1 (L : ℝ) := by rw [hu_norm]
    _ < 1 := hβ_lt

/-- Non-conservativeness and necessity for arbitrary switching: the switched linear system is
uniformly GUAS under arbitrary switching if and only if the multi-step Lyapunov criterion
(Condition (a) or Condition (b)) holds for some sufficiently large step horizon $L \ge 1$. -/
theorem isUniformlyArbitraryGUAS_iff
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} (hN : 0 < N) :
    IsUniformlyArbitraryGUAS A ↔
      (∃ L ≥ 1, ArbitraryMultiStepConditionA A L) ∨
        (∃ L ≥ 1, ArbitraryMultiStepConditionB A L) := by
  constructor
  · intro hguas
    exact Or.inr (isUniformlyArbitraryGUAS_imp_exists_arbitraryMultiStepConditionB hN hguas)
  · rintro (⟨L, _, hA⟩ | ⟨L, _, hB⟩)
    · exact arbitraryMultiStepConditionB_imp_isUniformlyArbitraryGUAS
        (arbitraryMultiStepConditionA_iff_B.mp hA)
    · exact arbitraryMultiStepConditionB_imp_isUniformlyArbitraryGUAS hB

end ArbitrarySwitchingComparison

end Papers.arxiv_2105_14113

end
