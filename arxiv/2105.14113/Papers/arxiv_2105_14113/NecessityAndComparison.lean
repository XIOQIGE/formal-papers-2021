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
import Mathlib.Topology.MetricSpace.Basic

/-!
# Necessity of Cycle Stability and Comparison with Lemmas 1 and 2

Formalizes Theorem 2 (necessity and nonconservativeness for sufficiently large cycle length $L$)
and the comparison with Lemmas 1 and 2 from Weiming Xiang, "Necessary and Sufficient Conditions
for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time"
(`arXiv:2105.14113v1`), under standard Lean axioms.

## Main declarations

- `isUniformlyGUAS_imp_exists_conditionB`, `theorem2`: Theorem 2 (`main.tex` lines 344–379)
  establishing that uniform GUAS under ranged dwell time $[\tau_{\min}, \tau_{\max}]$ holds if
  and only if Condition (a) or Condition (b) holds for some $L \ge 1$.
- `Lemma1Condition`, `Lemma2Condition`, `lemma1`, `lemma2`, `lemma1_iff_lemma2_of_eq`: Lemmas 1
  and 2 (`main.tex` lines 146–166) as $L = 1$ specializations of Theorem 1.

## Source correspondence

- Lemma 1 and Lemma 2: `main.tex` lines 146–166 (`lemma1`, `lemma2`).
- Theorem 2 (necessity): `main.tex` lines 344–379 (`thm2`).

## Formalization Notes

None.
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

end MatrixHelpers

section Theorem2

variable {nx N : ℕ}

/-- Theorem 2 (necessity): If the switched system is uniformly GUAS over
$\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ with $N \ge 2$ and $1 \le \tau_{\min} \le \tau_{\max}$,
then there exists a cycle length $L \ge 1$ such that Condition (b) holds (with $P_h = I$). -/
theorem isUniformlyGUAS_imp_exists_conditionB
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (hN : 2 ≤ N) (hτ1 : 1 ≤ τ_min) (hτ2 : τ_min ≤ τ_max)
    (hguas : IsUniformlyGUAS A τ_min τ_max) :
    ∃ L ≥ 1, ConditionB A L τ_min τ_max := by
  obtain ⟨β, hβKL, hbound⟩ := isUniformlyGUAS_iff.mp hguas
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (hβKL.tendsto_right zero_le_one) 1 zero_lt_one
  let L : ℕ := max 1 (Nat.ceil S + 1)
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hSL : S ≤ ((L * τ_min : ℕ) : ℝ) := by
    have hceil : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil S
    have hL_ge : (Nat.ceil S + 1 : ℕ) ≤ L := le_max_right 1 _
    have hL_real : S ≤ (L : ℝ) := by
      have : ((Nat.ceil S + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_ge
      push_cast at this
      linarith
    have hmul : L ≤ L * τ_min := Nat.le_mul_of_pos_right L (by omega)
    have hmul_real : (L : ℝ) ≤ ((L * τ_min : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    linarith
  have hβ_lt : β 1 ((L * τ_min : ℕ) : ℝ) < 1 := by
    have hdist := hS ((L * τ_min : ℕ) : ℝ) hSL
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_lt.mp hdist).2
  refine ⟨L, hL1, (conditionB_iff A L τ_min τ_max).mpr
    ⟨by omega, hL1, hτ1, hτ2, fun _ ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ),
      fun _ ↦ Matrix.PosDef.one, fun h _ ↦ ?_⟩⟩
  let Φ : Matrix (Fin nx) (Fin nx) ℝ := h.transitionMatrix A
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
    obtain ⟨σ, hσ, htraj⟩ := exists_rangedDwell_starting_with_cycle A hN hL1 hτ1 hτ2 h
    have hstep_u : ‖stepVec Φ u‖ ≤ β 1 (h.totalTime : ℝ) := by
      have h1 := hbound σ hσ u h.totalTime
      rw [htraj u, hu_norm] at h1
      exact h1
    have htime_le : ((L * τ_min : ℕ) : ℝ) ≤ (h.totalTime : ℝ) :=
      Nat.cast_le.mpr h.mul_dwell_le_totalTime
    have hβ_mono : β 1 (h.totalTime : ℝ) ≤ β 1 ((L * τ_min : ℕ) : ℝ) :=
      hβKL.antitoneOn_right zero_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) htime_le
    have hstep_u_lt : ‖stepVec Φ u‖ < 1 := lt_of_le_of_lt (hstep_u.trans hβ_mono) hβ_lt
    have hx₀_eq : x₀ = ‖x₀‖ • u := by simp [u, smul_inv_smul₀ hnorm_pos.ne']
    have hstep_x₀ : ‖stepVec Φ x₀‖ < ‖x₀‖ := by
      calc
        ‖stepVec Φ x₀‖ = ‖stepVec Φ (‖x₀‖ • u)‖ := by rw [← hx₀_eq]
        _ = ‖‖x₀‖ • stepVec Φ u‖ := by rw [stepVec_smul]
        _ = ‖x₀‖ * ‖stepVec Φ u‖ := by
          rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le]
        _ < ‖x₀‖ * 1 := mul_lt_mul_of_pos_left hstep_u_lt hnorm_pos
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

/-- Theorem 2 (necessary and sufficient stability criterion): Switched linear system (1) is
uniformly GUAS over $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ if and only if there exists
$L \ge 1$ such that Condition (a) or Condition (b) holds. -/
theorem theorem2
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (hN : 2 ≤ N) (hτ1 : 1 ≤ τ_min) (hτ2 : τ_min ≤ τ_max) :
    IsUniformlyGUAS A τ_min τ_max ↔
      (∃ L ≥ 1, ConditionA A L τ_min τ_max) ∨ (∃ L ≥ 1, ConditionB A L τ_min τ_max) := by
  constructor
  · intro hguas
    exact Or.inr (isUniformlyGUAS_imp_exists_conditionB hN hτ1 hτ2 hguas)
  · rintro (⟨L, _, hA⟩ | ⟨L, _, hB⟩)
    · exact conditionA_imp_isUniformlyGUAS hA
    · exact conditionA_imp_isUniformlyGUAS ((conditionA_iff_conditionB A L τ_min τ_max).mpr hB)

end Theorem2

section Lemma1AndLemma2

variable {nx N τ_min τ_max : ℕ}

/-- Lemma 1 sufficient condition (`main.tex` lines 146–154): clock-dependent symmetric positive
definite matrix sequences $P_i : \{0, \ldots, \tau_{\max}\} \to \mathbb{S}^{n_x}_{\succ 0}$
satisfying (9)–(10). -/
def Lemma1Condition (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (τ_min τ_max : ℕ) : Prop :=
  0 < N ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
    ∃ P : Fin N → Fin (τ_max + 1) → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ i k, (P i k).PosDef) ∧
      (∀ i (k : ℕ) (hk : k < τ_max),
        ((P i ⟨k, by omega⟩) - (A i)ᵀ * P i ⟨k + 1, by omega⟩ * A i).PosDef) ∧
      (∀ i j (τ : ℕ) (hτ1 : τ_min ≤ τ) (hτ2 : τ ≤ τ_max),
        ((P j ⟨τ, by omega⟩) - (P i ⟨0, Nat.zero_lt_succ _⟩)).PosDef)

@[simp]
theorem lemma1Condition_iff {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} :
    Lemma1Condition A τ_min τ_max ↔
      0 < N ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
        ∃ P : Fin N → Fin (τ_max + 1) → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ i k, (P i k).PosDef) ∧
          (∀ i (k : ℕ) (hk : k < τ_max),
            ((P i ⟨k, by omega⟩) - (A i)ᵀ * P i ⟨k + 1, by omega⟩ * A i).PosDef) ∧
          (∀ i j (τ : ℕ) (_ : τ_min ≤ τ) (hτ2 : τ ≤ τ_max),
            ((P j ⟨τ, by omega⟩) - (P i ⟨0, Nat.zero_lt_succ _⟩)).PosDef) :=
  Iff.rfl

/-- Lemma 2 sufficient condition (`main.tex` lines 156–162): mode-dependent symmetric positive
definite matrices $P_i \in \mathbb{S}^{n_x}_{\succ 0}$ satisfying (11). -/
def Lemma2Condition (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (τ_min τ_max : ℕ) : Prop :=
  0 < N ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
    ∃ P : Fin N → Matrix (Fin nx) (Fin nx) ℝ,
      (∀ i, (P i).PosDef) ∧
      (∀ i j (τ : ℕ), τ_min ≤ τ → τ ≤ τ_max →
        ((P j) - ((A i) ^ τ)ᵀ * P i * ((A i) ^ τ)).PosDef)

@[simp]
theorem lemma2Condition_iff {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} :
    Lemma2Condition A τ_min τ_max ↔
      0 < N ∧ 1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
        ∃ P : Fin N → Matrix (Fin nx) (Fin nx) ℝ,
          (∀ i, (P i).PosDef) ∧
          (∀ i j (τ : ℕ), τ_min ≤ τ → τ ≤ τ_max →
            ((P j) - ((A i) ^ τ)ᵀ * P i * ((A i) ^ τ)).PosDef) :=
  Iff.rfl

private theorem LSwitchingCycle.totalTime_eq_dwells_zero
    (h : LSwitchingCycle N 1 τ_min τ_max) :
    h.totalTime = h.dwells ⟨0, Nat.zero_lt_one⟩ := by
  rw [LSwitchingCycle.totalTime_def, Fin.sum_univ_one]
  rfl

private theorem LSwitchingCycle.modeAt_one_eq
    (h : LSwitchingCycle N 1 τ_min τ_max) (hN : 0 < N) {k : ℕ} (hk : k < h.totalTime) :
    h.modeAt hN k = h.modes ⟨0, Nat.zero_lt_one⟩ := by
  refine h.modeAt_of_mem_stage hN ⟨0, Nat.zero_lt_one⟩ ?_ ?_
  · simp
  · rw [h.prefixTime_succ, h.prefixTime_zero, zero_add, ← h.totalTime_eq_dwells_zero]
    exact hk

private theorem LSwitchingCycle.transitionMatrix_one_eq
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (hN : 0 < N)
    (h : LSwitchingCycle N 1 τ_min τ_max) :
    h.transitionMatrix A = (A (h.modes ⟨0, Nat.zero_lt_one⟩)) ^ h.totalTime := by
  ext i j
  let e : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (Pi.single j 1)
  have htraj1 : switchedTrajectory A (h.modeAt hN) e h.totalTime =
      stepVec (h.transitionMatrix A) e := by
    have h0 := h.trajectory_eq_stepVec_transitionMatrix A hN (h.modeAt hN) e 0
      (fun _ _ ↦ by simp)
    simpa using h0
  have htraj2 : switchedTrajectory A (h.modeAt hN) e h.totalTime =
      stepVec ((A (h.modes ⟨0, Nat.zero_lt_one⟩)) ^ h.totalTime) e := by
    have h0 := switchedTrajectory_const_interval A (h.modeAt hN) e 0 h.totalTime
      (h.modes ⟨0, Nat.zero_lt_one⟩) (fun t ht ↦ by
        rw [zero_add]
        exact h.modeAt_one_eq hN ht)
    simpa using h0
  have hvec : stepVec (h.transitionMatrix A) e =
      stepVec ((A (h.modes ⟨0, Nat.zero_lt_one⟩)) ^ h.totalTime) e := htraj1.symm.trans htraj2
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin nx) ↦ v.ofLp i) hvec
  simpa [e, mulVec_single] using hcomp

/-- Lemma 1 is the $L = 1$ specialization of Condition (a) in Theorem 1. -/
theorem lemma1_imp_conditionA_one
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (h1 : Lemma1Condition A τ_min τ_max) :
    ConditionA A 1 τ_min τ_max := by
  obtain ⟨hN, hτ1, hτ2, P, hP_pd, hP_step, hP_sw⟩ := h1
  have hle_max : ∀ h : LSwitchingCycle N 1 τ_min τ_max, h.totalTime ≤ τ_max := fun h ↦ by
    rw [h.totalTime_eq_dwells_zero]
    exact h.dwells_le ⟨0, Nat.zero_lt_one⟩
  have hge_min : ∀ h : LSwitchingCycle N 1 τ_min τ_max, τ_min ≤ h.totalTime := fun h ↦ by
    rw [h.totalTime_eq_dwells_zero]
    exact h.dwells_ge ⟨0, Nat.zero_lt_one⟩
  refine (conditionA_iff A 1 τ_min τ_max).mpr ⟨hN, le_rfl, hτ1, hτ2,
    fun h k ↦ P (h.modes ⟨0, Nat.zero_lt_one⟩) ⟨k.1, by have := hle_max h; omega⟩,
    fun h k ↦ hP_pd _ _, fun h k hk ↦ ?_, fun h q ↦ ?_⟩
  · rw [h.modeAt_one_eq hN hk]
    exact hP_step (h.modes ⟨0, Nat.zero_lt_one⟩) k (by have := hle_max h; omega)
  · exact hP_sw (h.modes ⟨0, Nat.zero_lt_one⟩) (q.modes ⟨0, Nat.zero_lt_one⟩) q.totalTime
      (hge_min q) (hle_max q)

/-- Lemma 2 is the $L = 1$ specialization of Condition (b) in Theorem 1. -/
theorem lemma2_imp_conditionB_one
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (h2 : Lemma2Condition A τ_min τ_max) :
    ConditionB A 1 τ_min τ_max := by
  obtain ⟨hN, hτ1, hτ2, P, hP_pd, hP_step⟩ := h2
  refine (conditionB_iff A 1 τ_min τ_max).mpr ⟨hN, le_rfl, hτ1, hτ2,
    fun h ↦ P (h.modes ⟨0, Nat.zero_lt_one⟩), fun h ↦ hP_pd _, fun h q ↦ ?_⟩
  rw [h.transitionMatrix_one_eq A hN]
  have hge : τ_min ≤ h.totalTime := by
    rw [h.totalTime_eq_dwells_zero]
    exact h.dwells_ge ⟨0, Nat.zero_lt_one⟩
  have hle : h.totalTime ≤ τ_max := by
    rw [h.totalTime_eq_dwells_zero]
    exact h.dwells_le ⟨0, Nat.zero_lt_one⟩
  exact hP_step (h.modes ⟨0, Nat.zero_lt_one⟩) (q.modes ⟨0, Nat.zero_lt_one⟩) h.totalTime hge hle

/-- Lemma 1 (`main.tex` lines 146–154): feasibility of (9)–(10) implies uniform GUAS under
ranged dwell time $[\tau_{\min}, \tau_{\max}]$. -/
theorem lemma1
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (h1 : Lemma1Condition A τ_min τ_max) :
    IsUniformlyGUAS A τ_min τ_max :=
  conditionA_imp_isUniformlyGUAS (lemma1_imp_conditionA_one h1)

/-- Lemma 2 (`main.tex` lines 156–162): feasibility of (11) implies uniform GUAS under
ranged dwell time $[\tau_{\min}, \tau_{\max}]$. -/
theorem lemma2
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ}
    (h2 : Lemma2Condition A τ_min τ_max) :
    IsUniformlyGUAS A τ_min τ_max :=
  conditionA_imp_isUniformlyGUAS
    ((conditionA_iff_conditionB A 1 τ_min τ_max).mpr (lemma2_imp_conditionB_one h2))

private def singleCycle (i : Fin N) (τ : ℕ) (hτ1 : τ_min ≤ τ) (hτ2 : τ ≤ τ_max) :
    LSwitchingCycle N 1 τ_min τ_max where
  modes _ := i
  dwells _ := τ
  modes_adj_ne _ hℓ := by omega
  dwells_ge _ := hτ1
  dwells_le _ := hτ2

/-- For constant dwell time $\tau_{\min} = \tau_{\max}$, Lemma 1 coincides identically with
Condition (a) at $L = 1$. -/
theorem lemma1_iff_conditionA_one_of_eq
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} (hτ : τ_min = τ_max) :
    Lemma1Condition A τ_min τ_max ↔ ConditionA A 1 τ_min τ_max := by
  subst hτ
  refine ⟨lemma1_imp_conditionA_one, fun hA ↦ ?_⟩
  obtain ⟨hN, _, hτ1, hτ2, P, hP_pd, hP_step, hP_sw⟩ :=
    (conditionA_iff A 1 τ_min τ_min).mp hA
  have htot : ∀ i : Fin N, (singleCycle i τ_min le_rfl le_rfl).totalTime = τ_min := fun i ↦ by
    rw [(singleCycle i τ_min le_rfl le_rfl).totalTime_eq_dwells_zero]
    rfl
  refine ⟨hN, hτ1, hτ2,
    fun i k ↦ P (singleCycle i τ_min le_rfl le_rfl) ⟨k.1, by rw [htot i]; exact k.2⟩,
    fun i k ↦ hP_pd _ _, fun i k hk ↦ ?_, fun i j τ hτ_lo hτ_hi ↦ ?_⟩
  · have hmode : (singleCycle i τ_min le_rfl le_rfl).modeAt hN k = i := by
      rw [(singleCycle i τ_min le_rfl le_rfl).modeAt_one_eq hN (by rw [htot i]; exact hk)]
      rfl
    have hs := hP_step (singleCycle i τ_min le_rfl le_rfl) k (by rw [htot i]; exact hk)
    rw [hmode] at hs
    exact hs
  · have hτ_eq : τ = τ_min := by omega
    subst hτ_eq
    simpa [htot] using hP_sw (singleCycle i τ le_rfl le_rfl) (singleCycle j τ le_rfl le_rfl)

/-- For constant dwell time $\tau_{\min} = \tau_{\max}$, Lemma 2 coincides identically with
Condition (b) at $L = 1$. -/
theorem lemma2_iff_conditionB_one_of_eq
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} (hτ : τ_min = τ_max) :
    Lemma2Condition A τ_min τ_max ↔ ConditionB A 1 τ_min τ_max := by
  subst hτ
  refine ⟨lemma2_imp_conditionB_one, fun hB ↦ ?_⟩
  obtain ⟨hN, _, hτ1, hτ2, P, hP_pd, hP_step⟩ := (conditionB_iff A 1 τ_min τ_min).mp hB
  refine ⟨hN, hτ1, hτ2,
    fun i ↦ P (singleCycle i τ_min le_rfl le_rfl),
    fun i ↦ hP_pd _, fun i j τ hτ_lo hτ_hi ↦ ?_⟩
  have hτ_eq : τ = τ_min := by omega
  subst hτ_eq
  have hs := hP_step (singleCycle i τ le_rfl le_rfl) (singleCycle j τ le_rfl le_rfl)
  have htrans : (singleCycle i τ le_rfl le_rfl).transitionMatrix A = (A i) ^ τ := by
    rw [(singleCycle i τ le_rfl le_rfl).transitionMatrix_one_eq A hN,
      (singleCycle i τ le_rfl le_rfl).totalTime_eq_dwells_zero]
    rfl
  rw [htrans] at hs
  exact hs

/-- Remark 1 (`main.tex` lines 164–166): For constant dwell time $\tau_{\min} = \tau_{\max}$,
Lemma 1 and Lemma 2 are equivalent via Theorem 1 at $L = 1$. -/
theorem lemma1_iff_lemma2_of_eq
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} (hτ : τ_min = τ_max) :
    Lemma1Condition A τ_min τ_max ↔ Lemma2Condition A τ_min τ_max :=
  (lemma1_iff_conditionA_one_of_eq hτ).trans
    ((conditionA_iff_conditionB A 1 τ_min τ_max).trans
      (lemma2_iff_conditionB_one_of_eq hτ).symm)

end Lemma1AndLemma2

end Papers.arxiv_2105_14113

end
