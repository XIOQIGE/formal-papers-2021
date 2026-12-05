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

public import Papers.arxiv_2105_14113.SwitchingCycle

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Theorem 1: $L$-Switching-Cycle Stability Criteria

Formalizes Theorem 1 of Weiming Xiang (`arXiv:2105.14113v1`), establishing the equivalence of the
step-by-step $L$-switching-cycle Lyapunov criterion (`ConditionA`) and the cycle-transition
matrix criterion (`ConditionB`), together with global uniform asymptotic stability
(`IsUniformlyGUAS`) of the discrete-time switched linear system under ranged dwell-time switching
signals.

## Main declarations

- `ConditionA`, `conditionA_iff`: step-by-step Lyapunov matrix criterion (Condition (a) of
  Theorem 1).
- `ConditionB`, `conditionB_iff`: cycle transition-matrix Lyapunov criterion (Condition (b) of
  Theorem 1).
- `conditionA_imp_conditionB`: proof of $(a) \Rightarrow (b)$ by telescoping step inequalities along
  each $L$-switching-cycle.
- `conditionB_imp_conditionA`: proof of $(b) \Rightarrow (a)$ via backward Lyapunov recursion with
  uniformly scaled identity increments.
- `conditionA_iff_conditionB`: equivalence $(a) \Leftrightarrow (b)$.
- `conditionA_imp_isUniformlyGUAS`: proof of $(a) \Rightarrow \text{GUAS}$ via uniform Rayleigh
  quotient bounds and intra-cycle/concatenation contraction factors.
- `theorem1`: full statement of Theorem 1.

## Source correspondence

- Theorem 1 (`thm1`): `main.tex` lines 189–208.
- Proof of $(a) \Rightarrow \text{GUAS}$: `main.tex` lines 210–229 (`eq:pthm1_1`–`eq:pthm1_3_0`).
- Proof of $(a) \Rightarrow (b)$: `main.tex` lines 231–264 (`eq:pthm1_3`–`eq:pthm1_8`).
- Proof of $(b) \Rightarrow (a)$: `main.tex` lines 266–314 (`eq:pthm1_9`–`eq:pthm1_25`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14113

open Matrix

section MatrixHelpers

variable {nx : ℕ}

/-- Real positive semidefinite congruence $M^\top P M \succeq 0$ for $P \succeq 0$. -/
private lemma posSemidef_transpose_mul_mul_same {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosSemidef) (M : Matrix (Fin nx) (Fin nx) ℝ) :
    (Mᵀ * P * M).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.conjTranspose_mul_mul_same M

/-- Transitivity of strict matrix inequalities: $A - B \succ 0$ and $B - C \succ 0$ imply
$A - C \succ 0$. -/
private lemma posDef_sub_trans {A B C : Matrix (Fin nx) (Fin nx) ℝ}
    (hAB : (A - B).PosDef) (hBC : (B - C).PosDef) :
    (A - C).PosDef := by
  simpa only [sub_add_sub_cancel] using hAB.add hBC

/-- Single-step backward propagation of strict Lyapunov matrix inequalities:
if $R - N^\top Q N \succ 0$ and $Q - M^\top P M \succ 0$, then
$R - (M N)^\top P (M N) \succ 0$. -/
private lemma posDef_sub_comp {P Q R M N : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : (R - Nᵀ * Q * N).PosDef) (h2 : (Q - Mᵀ * P * M).PosDef) :
    (R - (M * N)ᵀ * P * (M * N)).PosDef := by
  have hcong : (Nᵀ * (Q - Mᵀ * P * M) * N).PosSemidef :=
    posSemidef_transpose_mul_mul_same h2.posSemidef N
  have heq : R - (M * N)ᵀ * P * (M * N) =
      (R - Nᵀ * Q * N) + Nᵀ * (Q - Mᵀ * P * M) * N := by
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [heq]
  exact h1.add_posSemidef hcong

/-- Every real matrix $M$ satisfies a symmetric quadratic upper bound
$x^\top M x \le C \|x\|^2$ with $C > 0$. -/
private lemma exists_quad_upper_bound_pos (M : Matrix (Fin nx) (Fin nx) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin nx), x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ C * ‖x‖ ^ 2 :=
  exists_quad_upper_bound M

/-- Construct real `Matrix.PosDef` from symmetry and strict positivity on nonzero vectors. -/
private lemma posDef_of_isSymm_dotProduct_pos {M : Matrix (Fin nx) (Fin nx) ℝ}
    (hsymm : M.IsSymm)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin nx), x ≠ 0 → 0 < x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) :
    M.PosDef := by
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun v hv ↦ ?_
  have hx : WithLp.toLp 2 v ≠ (0 : EuclideanSpace ℝ (Fin nx)) := by
    intro h0
    exact hv (congrArg WithLp.ofLp h0)
  simpa using hpos (WithLp.toLp 2 v) hx

/-- The real identity matrix $I_{n_x}$ is positive definite. -/
private lemma posDef_one : (1 : Matrix (Fin nx) (Fin nx) ℝ).PosDef := by
  refine posDef_of_isSymm_dotProduct_pos Matrix.isSymm_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, ← norm_sq_eq_dotProduct]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- Scalar multiple $\varepsilon I_{n_x}$ is positive definite for $\varepsilon > 0$. -/
private lemma posDef_smul_one {ε : ℝ} (hε : 0 < ε) :
    (ε • (1 : Matrix (Fin nx) (Fin nx) ℝ)).PosDef := by
  refine posDef_of_isSymm_dotProduct_pos (Matrix.isSymm_one.smul ε) fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dotProduct]
  exact mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- If $D \succ 0$ and $W \succeq 0$, then $D - \varepsilon W \succ 0$ whenever
$0 < \varepsilon < c / C$ where $c \|x\|^2 \le x^\top D x$ and $x^\top W x \le C \|x\|^2$. -/
private lemma posDef_sub_smul_of_bounds {D W : Matrix (Fin nx) (Fin nx) ℝ}
    (hD : D.PosDef) (hW : W.PosSemidef) {c C ε : ℝ}
    (hc_bound : ∀ x : EuclideanSpace ℝ (Fin nx), c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (D *ᵥ x.ofLp))
    (hC_pos : 0 < C)
    (hC_bound : ∀ x : EuclideanSpace ℝ (Fin nx), x.ofLp ⬝ᵥ (W *ᵥ x.ofLp) ≤ C * ‖x‖ ^ 2)
    (hε_pos : 0 < ε) (hε_lt : ε < c / C) :
    (D - ε • W).PosDef := by
  have hD_symm : D.IsSymm := by
    have h := hD.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hW_symm : W.IsSymm := by
    have h := hW.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine posDef_of_isSymm_dotProduct_pos (hD_symm.sub (hW_symm.smul ε)) fun x hx ↦ ?_
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hεC : ε * C < c := (lt_div_iff₀ hC_pos).mp hε_lt
  have h1 : c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) := hc_bound x
  have h2 : ε * (x.ofLp ⬝ᵥ (W *ᵥ x.ofLp)) ≤ ε * (C * ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hC_bound x) hε_pos.le
  have hsub : x.ofLp ⬝ᵥ ((D - ε • W) *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ (D *ᵥ x.ofLp) - ε * (x.ofLp ⬝ᵥ (W *ᵥ x.ofLp)) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  rw [hsub]
  nlinarith

end MatrixHelpers

section Theorem1

variable {nx N L τ_min τ_max : ℕ}

/-- Condition (a) of Theorem 1: there exists a family of positive definite matrices
$P_h(k) \succ 0$ ($k \in \{0, \ldots, T_h\}$) for every $L$-switching-cycle $h$ such that
$A_{i_{h,\ell}}^\top P_h(k+1) A_{i_{h,\ell}} - P_h(k) \prec 0$ along each step $k < T_h$ and
$P_h(0) - P_q(T_q) \prec 0$ across all cycle concatenations $h, q$. -/
def ConditionA (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L τ_min τ_max : ℕ) : Prop :=
  ∃ hN : 0 < N, 1 ≤ L ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
    ∃ P : (h : LSwitchingCycle N L τ_min τ_max) → Fin (h.totalTime + 1) →
      Matrix (Fin nx) (Fin nx) ℝ,
      (∀ h (k : Fin (h.totalTime + 1)), (P h k).PosDef) ∧
      (∀ h (k : ℕ) (hk : k < h.totalTime),
        ((P h ⟨k, by omega⟩) -
          (A (h.modeAt hN k))ᵀ * P h ⟨k + 1, by omega⟩ * A (h.modeAt hN k)).PosDef) ∧
      (∀ h q, ((P q ⟨q.totalTime, Nat.lt_succ_self _⟩) - (P h ⟨0, Nat.zero_lt_succ _⟩)).PosDef)

@[simp]
theorem conditionA_iff (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L τ_min τ_max : ℕ) :
    ConditionA A L τ_min τ_max ↔
      ∃ hN : 0 < N, 1 ≤ L ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
        ∃ P : (h : LSwitchingCycle N L τ_min τ_max) → Fin (h.totalTime + 1) →
          Matrix (Fin nx) (Fin nx) ℝ,
          (∀ h (k : Fin (h.totalTime + 1)), (P h k).PosDef) ∧
          (∀ h (k : ℕ) (hk : k < h.totalTime),
            ((P h ⟨k, by omega⟩) -
              (A (h.modeAt hN k))ᵀ * P h ⟨k + 1, by omega⟩ * A (h.modeAt hN k)).PosDef) ∧
          (∀ h q,
            ((P q ⟨q.totalTime, Nat.lt_succ_self _⟩) - (P h ⟨0, Nat.zero_lt_succ _⟩)).PosDef) :=
  Iff.rfl

/-- Condition (b) of Theorem 1: there exists a family of positive definite matrices
$P_h \succ 0$ for every $L$-switching-cycle $h$ such that
$\Phi_h^\top P_h \Phi_h - P_q \prec 0$ for all $L$-switching-cycles $h, q$. -/
def ConditionB (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L τ_min τ_max : ℕ) : Prop :=
  0 < N ∧ 1 ≤ L ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
    ∃ P : LSwitchingCycle N L τ_min τ_max → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ h, (P h).PosDef) ∧
      (∀ h q, ((P q) - (h.transitionMatrix A)ᵀ * P h * (h.transitionMatrix A)).PosDef)

@[simp]
theorem conditionB_iff (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L τ_min τ_max : ℕ) :
    ConditionB A L τ_min τ_max ↔
      0 < N ∧ 1 ≤ L ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
        ∃ P : LSwitchingCycle N L τ_min τ_max → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ h, (P h).PosDef) ∧
          (∀ h q, ((P q) - (h.transitionMatrix A)ᵀ * P h * (h.transitionMatrix A)).PosDef) :=
  Iff.rfl

/-- Cumulative forward transition matrix $\prod_{j=0}^{r-1} A_{\mathrm{modeAt}(h, j)}$ over the
first $r$ steps of cycle $h$. -/
private noncomputable def forwardProd
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => 1
  | r + 1 => A (h.modeAt hN r) * forwardProd A h hN r

private lemma stepVec_forwardProd
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin nx)) (r : ℕ) :
    stepVec (forwardProd A h hN r) x₀ = switchedTrajectory A (h.modeAt hN) x₀ r := by
  induction r with
  | zero => simp [forwardProd]
  | succ r ih =>
    simp only [forwardProd, stepVec_mul, switchedTrajectory_succ, ih]

private lemma forwardProd_totalTime_eq_transitionMatrix
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) :
    forwardProd A h hN h.totalTime = h.transitionMatrix A := by
  ext i j
  let e : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (Pi.single j 1)
  have htraj : switchedTrajectory A (h.modeAt hN) e h.totalTime =
      stepVec (h.transitionMatrix A) e := by
    have h0 := h.trajectory_eq_stepVec_transitionMatrix A hN (h.modeAt hN) e 0
      (fun _ _ ↦ by simp)
    simpa using h0
  have hvec : stepVec (forwardProd A h hN h.totalTime) e = stepVec (h.transitionMatrix A) e := by
    rw [stepVec_forwardProd, htraj]
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin nx) ↦ v.ofLp i) hvec
  simpa [e, mulVec_single] using hcomp

/-- Proof of $(a) \Rightarrow (b)$ in Theorem 1 (`main.tex` lines 231–264):
telescoping the step-by-step inequalities
$A_{i_{h,\ell}}^\top P_h(k+1) A_{i_{h,\ell}} - P_h(k) \prec 0$
over $k \in \{0, \ldots, T_h - 1\}$ gives $\Phi_h^\top P_h(T_h) \Phi_h - P_h(0) \prec 0$, which
combines with $P_h(0) - P_q(T_q) \prec 0$ to yield Condition (b) with $P_h := P_h(T_h)$. -/
theorem conditionA_imp_conditionB {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {L τ_min τ_max : ℕ} (hA : ConditionA A L τ_min τ_max) :
    ConditionB A L τ_min τ_max := by
  obtain ⟨hN, hL, hτ1, hτ2, P, hP_pd, hP_step, hP_concat⟩ := hA
  refine ⟨hN, hL, hτ1, hτ2, fun h ↦ P h ⟨h.totalTime, Nat.lt_succ_self _⟩,
    fun h ↦ hP_pd h _, fun h q ↦ ?_⟩
  have hcycle :
      ((P h ⟨0, Nat.zero_lt_succ _⟩) -
        (forwardProd A h hN h.totalTime)ᵀ * P h ⟨h.totalTime, Nat.lt_succ_self _⟩ *
          forwardProd A h hN h.totalTime).PosDef := by
    have hT_pos : 1 ≤ h.totalTime := h.one_le_totalTime hL hτ1
    have hind : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ h.totalTime),
        ((P h ⟨0, Nat.zero_lt_succ _⟩) -
          (forwardProd A h hN r)ᵀ * P h ⟨r, by omega⟩ * forwardProd A h hN r).PosDef := by
      intro r
      induction r with
      | zero => intro hr1 _; omega
      | succ r ih =>
        intro _ hr
        by_cases hr0 : r = 0
        · subst hr0
          simpa [forwardProd] using hP_step h 0 (by omega)
        · have hprev := ih (by omega) (by omega)
          have hcur := hP_step h r (by omega)
          simpa [forwardProd] using posDef_sub_comp hprev hcur
    exact hind h.totalTime hT_pos le_rfl
  rw [forwardProd_totalTime_eq_transitionMatrix] at hcycle
  exact posDef_sub_trans (hP_concat h q) hcycle

/-- Backward recursion $P_h(T_h - r)$ with unit increment $I_{n_x}$ at each step. -/
private noncomputable def backwardLyapSeq
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) (ε : ℝ) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => P h
  | r + 1 =>
    let k := h.totalTime - (r + 1)
    (A (h.modeAt hN k))ᵀ * backwardLyapSeq A P h hN ε r * A (h.modeAt hN k) + ε • 1

/-- Homogeneous backward propagation $(M_r)^\top P_h M_r$ over the final $r$ steps of cycle $h$. -/
private noncomputable def backwardHomSeq
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => P h
  | r + 1 =>
    let k := h.totalTime - (r + 1)
    (A (h.modeAt hN k))ᵀ * backwardHomSeq A P h hN r * A (h.modeAt hN k)

/-- Backward Gramian sum $W_{h,r}$ accumulating identity increments over the final $r$ steps. -/
private noncomputable def backwardGramSeq
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => 0
  | r + 1 =>
    let k := h.totalTime - (r + 1)
    (A (h.modeAt hN k))ᵀ * backwardGramSeq A h hN r * A (h.modeAt hN k) + 1

private lemma backwardLyapSeq_eq_add_smul
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) (ε : ℝ) (r : ℕ) :
    backwardLyapSeq A P h hN ε r =
      backwardHomSeq A P h hN r + ε • backwardGramSeq A h hN r := by
  induction r with
  | zero => simp [backwardLyapSeq, backwardHomSeq, backwardGramSeq]
  | succ r ih =>
    dsimp only [backwardLyapSeq, backwardHomSeq, backwardGramSeq]
    rw [ih, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_assoc]

private lemma backwardGramSeq_posSemidef
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) (r : ℕ) :
    (backwardGramSeq A h hN r).PosSemidef := by
  induction r with
  | zero => exact Matrix.PosSemidef.zero
  | succ r ih =>
    dsimp only [backwardGramSeq]
    exact (posSemidef_transpose_mul_mul_same ih _).add posDef_one.posSemidef

private lemma backwardLyapSeq_posDef
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) {P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ} (hP : ∀ h, (P h).PosDef)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    (backwardLyapSeq A P h hN ε r).PosDef := by
  induction r with
  | zero => exact hP h
  | succ r ih =>
    dsimp only [backwardLyapSeq]
    exact Matrix.PosDef.posSemidef_add
      (posSemidef_transpose_mul_mul_same ih.posSemidef _)
      (posDef_smul_one hε)

/-- Product of step matrices over the final $r$ steps of cycle $h$. -/
private noncomputable def backwardProd
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => 1
  | r + 1 => backwardProd A h hN r * A (h.modeAt hN (h.totalTime - (r + 1)))

private lemma backwardHomSeq_eq_backwardProd
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) (r : ℕ) :
    backwardHomSeq A P h hN r = (backwardProd A h hN r)ᵀ * P h * backwardProd A h hN r := by
  induction r with
  | zero => simp [backwardHomSeq, backwardProd]
  | succ r ih =>
    dsimp only [backwardHomSeq, backwardProd]
    rw [ih, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

private lemma backwardProd_mul_forwardProd
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (h : LSwitchingCycle N L τ_min τ_max)
    (hN : 0 < N) (r : ℕ) (hr : r ≤ h.totalTime) :
    backwardProd A h hN r * forwardProd A h hN (h.totalTime - r) =
      forwardProd A h hN h.totalTime := by
  induction r with
  | zero => simp [backwardProd]
  | succ r ih =>
    have hsub : h.totalTime - r = (h.totalTime - (r + 1)) + 1 := by omega
    rw [← ih (by omega), hsub]
    simp only [backwardProd, forwardProd, Matrix.mul_assoc]

private lemma backwardHomSeq_totalTime_eq
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (P : LSwitchingCycle N L τ_min τ_max →
      Matrix (Fin nx) (Fin nx) ℝ)
    (h : LSwitchingCycle N L τ_min τ_max) (hN : 0 < N) :
    backwardHomSeq A P h hN h.totalTime =
      (h.transitionMatrix A)ᵀ * P h * h.transitionMatrix A := by
  have hprod : backwardProd A h hN h.totalTime = h.transitionMatrix A := by
    have h0 := backwardProd_mul_forwardProd A h hN h.totalTime le_rfl
    simpa [forwardProd, forwardProd_totalTime_eq_transitionMatrix] using h0
  rw [backwardHomSeq_eq_backwardProd, hprod]

/-- Proof of $(b) \Rightarrow (a)$ in Theorem 1 (`main.tex` lines 266–314):
given $P_h \succ 0$ with $\Phi_h^\top P_h \Phi_h - P_q \prec 0$, define $P_h(k)$ backward from
$P_h(T_h) = P_h$ by $P_h(k) = A_{\mathrm{modeAt}(h,k)}^\top P_h(k+1) A_{\mathrm{modeAt}(h,k)} +
\varepsilon I$, yielding $P_h(0) = \Phi_h^\top P_h \Phi_h + \varepsilon W_h$ with $W_h \succeq 0$,
and choose $\varepsilon > 0$ uniformly small so that $P_h(0) - P_q(T_q) \prec 0$ for all $h, q$. -/
theorem conditionB_imp_conditionA {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {L τ_min τ_max : ℕ} (hB : ConditionB A L τ_min τ_max) :
    ConditionA A L τ_min τ_max := by
  classical
  obtain ⟨hN, hL, hτ1, hτ2, P, hP_pd, hP_step⟩ := hB
  let Cycle := LSwitchingCycle N L τ_min τ_max
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      ∀ h q : Cycle,
        (P q - ((h.transitionMatrix A)ᵀ * P h * h.transitionMatrix A +
          ε • backwardGramSeq A h hN h.totalTime)).PosDef := by
    by_cases hne : Nonempty Cycle
    · choose c hc_pos hc_bound using fun p : Cycle × Cycle ↦
        exists_quad_lower_bound_of_posDef (hP_step p.1 p.2)
      choose C hC_pos hC_bound using fun h : Cycle ↦
        exists_quad_upper_bound_pos (backwardGramSeq A h hN h.totalTime)
      let ratios : Finset ℝ :=
        (Finset.univ : Finset (Cycle × Cycle)).image (fun p ↦ c p / C p.1)
      have hratios_ne : ratios.Nonempty := by
        obtain ⟨h₀⟩ := hne
        exact ⟨c (h₀, h₀) / C h₀, Finset.mem_image.mpr ⟨(h₀, h₀), Finset.mem_univ _, rfl⟩⟩
      let ε : ℝ := ratios.min' hratios_ne / 2
      have hmin_pos : 0 < ratios.min' hratios_ne := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
        exact div_pos (hc_pos p) (hC_pos p.1)
      have hε_pos : 0 < ε := half_pos hmin_pos
      refine ⟨ε, hε_pos, fun h q ↦ ?_⟩
      have hε_lt : ε < c (h, q) / C h := by
        have hle : ratios.min' hratios_ne ≤ c (h, q) / C h :=
          Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨(h, q), Finset.mem_univ _, rfl⟩)
        dsimp only [ε]
        linarith
      have hsub_eq :
          P q - ((h.transitionMatrix A)ᵀ * P h * h.transitionMatrix A +
            ε • backwardGramSeq A h hN h.totalTime) =
          (P q - (h.transitionMatrix A)ᵀ * P h * h.transitionMatrix A) -
            ε • backwardGramSeq A h hN h.totalTime := by
        abel
      rw [hsub_eq]
      exact posDef_sub_smul_of_bounds (hP_step h q) (backwardGramSeq_posSemidef A h hN h.totalTime)
        (hc_bound (h, q)) (hC_pos h) (hC_bound h) hε_pos hε_lt
    · refine ⟨1, zero_lt_one, fun h _ ↦ False.elim (hne ⟨h⟩)⟩
  obtain ⟨ε, hε_pos, hε_concat⟩ := hex_eps
  let P_seq : (h : Cycle) → Fin (h.totalTime + 1) → Matrix (Fin nx) (Fin nx) ℝ :=
    fun h k ↦ backwardLyapSeq A P h hN ε (h.totalTime - k.1)
  refine ⟨hN, hL, hτ1, hτ2, P_seq,
    fun h k ↦ backwardLyapSeq_posDef A hP_pd h hN hε_pos _,
    fun h k hk ↦ ?_,
    fun h q ↦ ?_⟩
  · have hsub_eq : h.totalTime - k = (h.totalTime - (k + 1)) + 1 := by omega
    have hstep_eq :
        P_seq h ⟨k, by omega⟩ =
          (A (h.modeAt hN k))ᵀ * P_seq h ⟨k + 1, by omega⟩ * A (h.modeAt hN k) + ε • 1 := by
      dsimp only [P_seq]
      rw [hsub_eq]
      dsimp only [backwardLyapSeq]
      have hk_id : h.totalTime - ((h.totalTime - (k + 1)) + 1) = k := by omega
      rw [hk_id]
    rw [hstep_eq, add_sub_cancel_left]
    exact posDef_smul_one hε_pos
  · have hq_end : P_seq q ⟨q.totalTime, Nat.lt_succ_self _⟩ = P q := by
      simp [P_seq, backwardLyapSeq]
    have hh_start : P_seq h ⟨0, Nat.zero_lt_succ _⟩ =
        (h.transitionMatrix A)ᵀ * P h * h.transitionMatrix A +
          ε • backwardGramSeq A h hN h.totalTime := by
      dsimp only [P_seq]
      rw [Nat.sub_zero, backwardLyapSeq_eq_add_smul, backwardHomSeq_totalTime_eq]
    rw [hq_end, hh_start]
    exact hε_concat h q

/-- Equivalence between Conditions (a) and (b) in Theorem 1 (`main.tex` line 190). -/
theorem conditionA_iff_conditionB (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (L τ_min τ_max : ℕ) :
    ConditionA A L τ_min τ_max ↔ ConditionB A L τ_min τ_max :=
  ⟨conditionA_imp_conditionB, conditionB_imp_conditionA⟩

/-- Proof of $(a) \Rightarrow \text{GUAS}$ in Theorem 1 (`main.tex` lines 210–229):
under Condition (a), uniform Rayleigh quotient bounds $0 < \lambda_{\min} \le \lambda_{\max}$ and a
uniform contraction factor $\rho \in (0, 1)$ across both intra-cycle steps and cycle concatenations
yield exponential Lyapunov decay along every switching signal in $\mathcal{D}_{[\tau_{\min},
\tau_{\max}]}$, establishing global uniform asymptotic stability. -/
theorem conditionA_imp_isUniformlyGUAS {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {L τ_min τ_max : ℕ} (hA : ConditionA A L τ_min τ_max) :
    IsUniformlyGUAS A τ_min τ_max := by
  classical
  obtain ⟨hN, hL, hτ1, hτ2, P, hP_pd, hP_step, hP_concat⟩ := hA
  let Cycle := LSwitchingCycle N L τ_min τ_max
  by_cases hne : Nonempty Cycle
  · let StateIdx := Σ h : Cycle, Fin (h.totalTime + 1)
    let StepIdx := Σ h : Cycle, Fin h.totalTime
    have hState_ne : Nonempty StateIdx := by
      obtain ⟨h₀⟩ := hne
      exact ⟨⟨h₀, ⟨0, Nat.zero_lt_succ _⟩⟩⟩
    have hStep_ne : Nonempty StepIdx := by
      obtain ⟨h₀⟩ := hne
      exact ⟨⟨h₀, ⟨0, h₀.one_le_totalTime hL hτ1⟩⟩⟩
    choose c hc_pos hc_bound using fun p : StateIdx ↦
      exists_quad_lower_bound_of_posDef (hP_pd p.1 p.2)
    choose C hC_pos hC_bound using fun p : StateIdx ↦
      exists_quad_upper_bound_pos (P p.1 p.2)
    let lamMin : ℝ := (Finset.univ : Finset StateIdx).inf' Finset.univ_nonempty c
    let lamMax : ℝ := max lamMin ((Finset.univ : Finset StateIdx).sup' Finset.univ_nonempty C)
    have hlamMin_pos : 0 < lamMin := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact hc_pos p
    have hlamMin_le_max : lamMin ≤ lamMax := le_max_left _ _
    have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin_pos hlamMin_le_max
    have hlower : ∀ (h : Cycle) (j : Fin (h.totalTime + 1)) (x : EuclideanSpace ℝ (Fin nx)),
        lamMin * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (P h j *ᵥ x.ofLp) := by
      intro h j x
      have hle : lamMin ≤ c ⟨h, j⟩ := Finset.inf'_le c (Finset.mem_univ _)
      exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)) (hc_bound ⟨h, j⟩ x)
    have hupper : ∀ (h : Cycle) (j : Fin (h.totalTime + 1)) (x : EuclideanSpace ℝ (Fin nx)),
        x.ofLp ⬝ᵥ (P h j *ᵥ x.ofLp) ≤ lamMax * ‖x‖ ^ 2 := by
      intro h j x
      have hle : C ⟨h, j⟩ ≤ lamMax :=
        le_trans (Finset.le_sup' C (Finset.mem_univ _)) (le_max_right _ _)
      exact le_trans (hC_bound ⟨h, j⟩ x) (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖))
    choose ρ_step hρs_pos hρs_lt hρs_bound using fun p : StepIdx ↦
      exists_contraction_factor_of_posDef
        (hP_pd p.1 ⟨p.2.1 + 1, by omega⟩) (hP_step p.1 p.2.1 p.2.2)
    choose ρ_cat hρc_pos hρc_lt hρc_bound using fun p : Cycle × Cycle ↦
      exists_contraction_factor_of_posDef
        (hP_pd p.1 ⟨0, Nat.zero_lt_succ _⟩)
        (by simpa using hP_concat p.1 p.2 :
          (P p.2 ⟨p.2.totalTime, Nat.lt_succ_self _⟩ -
            (1 : Matrix (Fin nx) (Fin nx) ℝ)ᵀ * P p.1 ⟨0, Nat.zero_lt_succ _⟩ * 1).PosDef)
    let ρ : ℝ := max
      ((Finset.univ : Finset StepIdx).sup' Finset.univ_nonempty ρ_step)
      ((Finset.univ : Finset (Cycle × Cycle)).sup' Finset.univ_nonempty ρ_cat)
    have hρ_pos : 0 < ρ := by
      obtain ⟨p₀⟩ := hStep_ne
      exact lt_of_lt_of_le (hρs_pos p₀)
        (le_trans (Finset.le_sup' ρ_step (Finset.mem_univ p₀)) (le_max_left _ _))
    have hρ_lt_one : ρ < 1 := by
      refine max_lt ?_ ?_
      · rw [Finset.sup'_lt_iff]
        intro p _
        exact hρs_lt p
      · rw [Finset.sup'_lt_iff]
        intro p _
        exact hρc_lt p
    have hstep_decay : ∀ (h : Cycle) (s : ℕ) (hs : s < h.totalTime)
        (x : EuclideanSpace ℝ (Fin nx)),
        (stepVec (A (h.modeAt hN s)) x).ofLp ⬝ᵥ
          (P h ⟨s + 1, by omega⟩ *ᵥ (stepVec (A (h.modeAt hN s)) x).ofLp) ≤
            ρ * (x.ofLp ⬝ᵥ (P h ⟨s, by omega⟩ *ᵥ x.ofLp)) := by
      intro h s hs x
      have hle : ρ_step ⟨h, ⟨s, hs⟩⟩ ≤ ρ :=
        le_trans (Finset.le_sup' ρ_step (Finset.mem_univ _)) (le_max_left _ _)
      have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (P h ⟨s, by omega⟩ *ᵥ x.ofLp) :=
        (hP_pd h ⟨s, by omega⟩).posSemidef.dotProduct_mulVec_nonneg x.ofLp
      exact le_trans (hρs_bound ⟨h, ⟨s, hs⟩⟩ x) (mul_le_mul_of_nonneg_right hle hnonneg)
    have hcat_decay : ∀ (h q : Cycle) (x : EuclideanSpace ℝ (Fin nx)),
        x.ofLp ⬝ᵥ (P h ⟨0, Nat.zero_lt_succ _⟩ *ᵥ x.ofLp) ≤
          ρ * (x.ofLp ⬝ᵥ (P q ⟨q.totalTime, Nat.lt_succ_self _⟩ *ᵥ x.ofLp)) := by
      intro h q x
      have hle : ρ_cat (h, q) ≤ ρ :=
        le_trans (Finset.le_sup' ρ_cat (Finset.mem_univ _)) (le_max_right _ _)
      have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (P q ⟨q.totalTime, Nat.lt_succ_self _⟩ *ᵥ x.ofLp) :=
        (hP_pd q ⟨q.totalTime, Nat.lt_succ_self _⟩).posSemidef.dotProduct_mulVec_nonneg x.ofLp
      have h1 := hρc_bound (h, q) x
      rw [stepVec_one] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hle hnonneg)
    let K : ℝ := Real.sqrt (lamMax / lamMin)
    let r₀ : ℝ := Real.sqrt ρ
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos hlamMax_pos hlamMin_pos)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hρ_pos
    have hr₀_lt_one : r₀ < 1 := by
      simpa [r₀] using Real.sqrt_lt_sqrt hρ_pos.le hρ_lt_one
    rw [isUniformlyGUAS_iff]
    refine ⟨fun r s ↦ K * r₀ ^ s * r, isClassKL_exp_linear hK_pos hr₀_pos hr₀_lt_one, ?_⟩
    intro σ hσ x₀ t
    obtain ⟨_, _, k, m, hk0, hstep, hadj, hsig⟩ :=
      isRangedDwellSignal_iff.mp (mem_rangedDwellSet_iff.mp hσ)
    choose cyc hcyc_end hcyc_match _ using fun n : ℕ ↦
      exists_cycle_of_rangedDwell_block A hN hτ1 hstep hadj hsig n (L := L)
    let kL : ℕ → ℕ := fun n ↦ k (n * L)
    have hkL0 : kL 0 = 0 := by simp [kL, hk0]
    have hkL_step : ∀ n : ℕ, 1 ≤ kL (n + 1) - kL n := by
      intro n
      have heq := hcyc_end n
      have hT := (cyc n).one_le_totalTime hL hτ1
      dsimp only [kL]
      omega
    let V : ℕ → ℕ → ℝ := fun n s ↦
      if hs : s ≤ (cyc n).totalTime then
        (switchedTrajectory A σ x₀ (kL n + s)).ofLp ⬝ᵥ
          (P (cyc n) ⟨s, by omega⟩ *ᵥ (switchedTrajectory A σ x₀ (kL n + s)).ofLp)
      else 0
    have hV_nonneg : ∀ (n s : ℕ) (hs : s ≤ (cyc n).totalTime), 0 ≤ V n s := by
      intro n s hs
      simp only [V, dite_eq_left hs]
      exact (hP_pd (cyc n) ⟨s, by omega⟩).posSemidef.dotProduct_mulVec_nonneg _
    have hV_intra : ∀ (n s : ℕ) (hs : s ≤ (cyc n).totalTime), V n s ≤ ρ ^ s * V n 0 := by
      intro n s
      induction s with
      | zero =>
        intro hs
        simp [V, dite_eq_left hs]
      | succ s ih =>
        intro hs
        have hs_lt : s < (cyc n).totalTime := Nat.lt_of_succ_le hs
        have hprev := ih hs_lt.le
        simp only [V, dite_eq_left hs, dite_eq_left hs_lt.le,
          dite_eq_left (Nat.zero_le _)] at hprev ⊢
        have hstep_traj : switchedTrajectory A σ x₀ (kL n + (s + 1)) =
            stepVec (A ((cyc n).modeAt hN s)) (switchedTrajectory A σ x₀ (kL n + s)) := by
          rw [← Nat.add_assoc, switchedTrajectory_succ, hcyc_match n s hs_lt]
        rw [hstep_traj]
        calc
          (stepVec (A ((cyc n).modeAt hN s)) (switchedTrajectory A σ x₀ (kL n + s))).ofLp ⬝ᵥ
              (P (cyc n) ⟨s + 1, by omega⟩ *ᵥ
                (stepVec (A ((cyc n).modeAt hN s)) (switchedTrajectory A σ x₀ (kL n + s))).ofLp)
              ≤ ρ * ((switchedTrajectory A σ x₀ (kL n + s)).ofLp ⬝ᵥ
                  (P (cyc n) ⟨s, by omega⟩ *ᵥ (switchedTrajectory A σ x₀ (kL n + s)).ofLp)) :=
            hstep_decay (cyc n) s hs_lt _
          _ ≤ ρ * (ρ ^ s * ((switchedTrajectory A σ x₀ (kL n + 0)).ofLp ⬝ᵥ
                  (P (cyc n) ⟨0, by omega⟩ *ᵥ (switchedTrajectory A σ x₀ (kL n + 0)).ofLp))) :=
            mul_le_mul_of_nonneg_left hprev hρ_pos.le
          _ = ρ ^ (s + 1) * ((switchedTrajectory A σ x₀ (kL n + 0)).ofLp ⬝ᵥ
                  (P (cyc n) ⟨0, by omega⟩ *ᵥ (switchedTrajectory A σ x₀ (kL n + 0)).ofLp)) := by
            rw [pow_succ', mul_assoc]
    have hV_block : ∀ n : ℕ, V (n + 1) 0 ≤ ρ ^ (cyc n).totalTime * V n 0 := by
      intro n
      have h1 := hV_intra n (cyc n).totalTime le_rfl
      simp only [V, dite_eq_left (Nat.zero_le _), dite_eq_left le_rfl, Nat.add_zero] at h1 ⊢
      have hjoin : kL (n + 1) = kL n + (cyc n).totalTime := hcyc_end n
      calc
        (switchedTrajectory A σ x₀ (kL (n + 1))).ofLp ⬝ᵥ
            (P (cyc (n + 1)) ⟨0, Nat.zero_lt_succ _⟩ *ᵥ
              (switchedTrajectory A σ x₀ (kL (n + 1))).ofLp)
            ≤ ρ * ((switchedTrajectory A σ x₀ (kL (n + 1))).ofLp ⬝ᵥ
                (P (cyc n) ⟨(cyc n).totalTime, Nat.lt_succ_self _⟩ *ᵥ
                  (switchedTrajectory A σ x₀ (kL (n + 1))).ofLp)) :=
          hcat_decay (cyc (n + 1)) (cyc n) _
        _ ≤ 1 * ((switchedTrajectory A σ x₀ (kL (n + 1))).ofLp ⬝ᵥ
                (P (cyc n) ⟨(cyc n).totalTime, Nat.lt_succ_self _⟩ *ᵥ
                  (switchedTrajectory A σ x₀ (kL (n + 1))).ofLp)) := by
          refine mul_le_mul_of_nonneg_right hρ_lt_one.le ?_
          exact (hP_pd (cyc n) ⟨(cyc n).totalTime,
            Nat.lt_succ_self _⟩).posSemidef.dotProduct_mulVec_nonneg _
        _ = (switchedTrajectory A σ x₀ (kL n + (cyc n).totalTime)).ofLp ⬝ᵥ
              (P (cyc n) ⟨(cyc n).totalTime, Nat.lt_succ_self _⟩ *ᵥ
                (switchedTrajectory A σ x₀ (kL n + (cyc n).totalTime)).ofLp) := by
          rw [one_mul, hjoin]
        _ ≤ ρ ^ (cyc n).totalTime * ((switchedTrajectory A σ x₀ (kL n)).ofLp ⬝ᵥ
              (P (cyc n) ⟨0, by omega⟩ *ᵥ (switchedTrajectory A σ x₀ (kL n)).ofLp)) := h1
    have hV_outer : ∀ n : ℕ, V n 0 ≤ ρ ^ (kL n) * V 0 0 := by
      intro n
      induction n with
      | zero => simp [hkL0]
      | succ n ih =>
        calc
          V (n + 1) 0 ≤ ρ ^ (cyc n).totalTime * V n 0 := hV_block n
          _ ≤ ρ ^ (cyc n).totalTime * (ρ ^ (kL n) * V 0 0) :=
            mul_le_mul_of_nonneg_left ih (pow_nonneg hρ_pos.le _)
          _ = ρ ^ (kL n + (cyc n).totalTime) * V 0 0 := by
            rw [← mul_assoc, ← pow_add, Nat.add_comm]
          _ = ρ ^ (kL (n + 1)) * V 0 0 := by
            dsimp only [kL]
            rw [hcyc_end n]
    obtain ⟨n, hlo, hhi⟩ := exists_switch_interval le_rfl hkL0 hkL_step t
    let s := t - kL n
    have ht_eq : kL n + s = t := Nat.add_sub_of_le hlo
    have hs_lt : s < (cyc n).totalTime := by
      have hjoin : kL (n + 1) = kL n + (cyc n).totalTime := hcyc_end n
      omega
    have hV0_bound : V 0 0 ≤ lamMax * ‖x₀‖ ^ 2 := by
      simp only [V, dite_eq_left (Nat.zero_le _), hkL0, Nat.add_zero, switchedTrajectory_zero]
      exact hupper (cyc 0) ⟨0, by omega⟩ x₀
    have hVt_lower : lamMin * ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤ V n s := by
      simp only [V, dite_eq_left hs_lt.le, ht_eq]
      exact hlower (cyc n) ⟨s, by omega⟩ _
    have hquad_decay : lamMin * ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤
        ρ ^ t * (lamMax * ‖x₀‖ ^ 2) := by
      calc
        lamMin * ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤ V n s := hVt_lower
        _ ≤ ρ ^ s * V n 0 := hV_intra n s hs_lt.le
        _ ≤ ρ ^ s * (ρ ^ (kL n) * V 0 0) :=
          mul_le_mul_of_nonneg_left (hV_outer n) (pow_nonneg hρ_pos.le _)
        _ = ρ ^ (kL n + s) * V 0 0 := by
          rw [← mul_assoc, ← pow_add, Nat.add_comm]
        _ = ρ ^ t * V 0 0 := by rw [ht_eq]
        _ ≤ ρ ^ t * (lamMax * ‖x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV0_bound (pow_nonneg hρ_pos.le _)
    have hsq_bound : ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤ (K * r₀ ^ t * ‖x₀‖) ^ 2 := by
      have hdiv : ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤
          (lamMax / lamMin) * ρ ^ t * ‖x₀‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlamMin_pos]
        linarith
      have hK_sq : K ^ 2 = lamMax / lamMin :=
        Real.sq_sqrt (div_nonneg hlamMax_pos.le hlamMin_pos.le)
      have hr₀_sq : (r₀ ^ t) ^ 2 = ρ ^ t := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ_pos.le]
      calc
        ‖switchedTrajectory A σ x₀ t‖ ^ 2 ≤ (lamMax / lamMin) * ρ ^ t * ‖x₀‖ ^ 2 := hdiv
        _ = K ^ 2 * (r₀ ^ t) ^ 2 * ‖x₀‖ ^ 2 := by rw [hK_sq, hr₀_sq]
        _ = (K * r₀ ^ t * ‖x₀‖) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ K * r₀ ^ t * ‖x₀‖ := by
      positivity
    have hnorm_le : ‖switchedTrajectory A σ x₀ t‖ ≤ K * r₀ ^ t * ‖x₀‖ := by
      nlinarith [norm_nonneg (switchedTrajectory A σ x₀ t)]
    simpa [Real.rpow_natCast] using hnorm_le
  · rw [isUniformlyGUAS_iff]
    refine ⟨fun r s ↦ (1 / 2 : ℝ) ^ s * r, ?_, fun σ hσ _ _ ↦ ?_⟩
    · simpa using isClassKL_exp_linear zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    · obtain ⟨_, _, k, m, _, hstep, hadj, hsig⟩ :=
        isRangedDwellSignal_iff.mp (mem_rangedDwellSet_iff.mp hσ)
      obtain ⟨h₀, _⟩ := exists_cycle_of_rangedDwell_block A hN hτ1 hstep hadj hsig 0 (L := L)
      exact False.elim (hne ⟨h₀⟩)

/-- Theorem 1 (`main.tex` lines 189–208): for the discrete-time switched linear system and any
integer $L \ge 1$, Conditions (a) and (b) are equivalent, and if either condition holds then the
system is globally uniformly asymptotically stable (GUAS) for every switching signal
$\sigma \in \mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$. -/
theorem theorem1 (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (L τ_min τ_max : ℕ) :
    (ConditionA A L τ_min τ_max ↔ ConditionB A L τ_min τ_max) ∧
    ((ConditionA A L τ_min τ_max ∨ ConditionB A L τ_min τ_max) →
      IsUniformlyGUAS A τ_min τ_max) := by
  refine ⟨conditionA_iff_conditionB A L τ_min τ_max, fun h ↦ ?_⟩
  rcases h with hA | hB
  · exact conditionA_imp_isUniformlyGUAS hA
  · exact conditionA_imp_isUniformlyGUAS (conditionB_imp_conditionA hB)

end Theorem1

end Papers.arxiv_2105_14113

end
