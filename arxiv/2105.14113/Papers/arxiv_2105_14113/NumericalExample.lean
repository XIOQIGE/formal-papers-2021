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

public import Papers.arxiv_2105_14113.NecessityAndComparison
public import Papers.arxiv_2105_14113.ArbitrarySwitching

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Section IV Numerical Example and Joint Non-Vacuity Witness

Formalizes the $2 \times 2$ discrete-time switched linear system numerical example in Section IV
of Weiming Xiang (`arXiv:2105.14113v1`), together with a non-trivial joint non-vacuity witness
under standard Lean axioms.

## Main declarations

- `exampleA₁`, `exampleA₂`, `exampleSystem`: two-mode $2 \times 2$ switched linear system from
  Section IV.
- `periodicAltSignal`, `periodicAltSignal_mem_rangedDwellSet`,
  `switchedTrajectory_periodicAltSignal_two_mul`: periodic alternating switching signal with
  constant dwell time $\tau$ and its two-stage period transition $(A_2^\tau A_1^\tau)^m$.
- `example_unstable_dwell_trace_det`, `example_not_isUniformlyGUAS_for_unstable_dwells`: spectral
  instability certificates showing that $A_1^\tau A_2^\tau$ has an eigenvalue outside the open
  unit disc for $\tau \in \{6, 7, 8, 14\}$, ruling out uniform GUAS and Conditions (a)–(b) for all
  cycle lengths $L \ge 1$.
- `example_not_lemma2_one`, `example_not_lemma1_one`, `example_conditionB_two_one`,
  `example_isUniformlyGUAS_one`: formalization of the $\tau = 1$ row of Table 2, showing that
  Lemmas 1 and 2 fail at $\tau = 1$ whereas Condition (b) holds at $L = 2$ and certifies uniform
  GUAS on $\mathcal{D}_{[1, 1]}$.
- `stableA₁`, `stableA₂`, `stableSystem`, `stableSystem_witness`: concrete non-degenerate
  $2 \times 2$ system jointly satisfying `Lemma1Condition`, `Lemma2Condition`, `ConditionA`,
  `ConditionB`, `IsUniformlyGUAS`, `ArbitraryMultiStepConditionA`,
  `ArbitraryMultiStepConditionB`, and `SwitchedLyapunovCondition`.

## Source correspondence

- Subsystem matrices $A_1, A_2$ and periodic switching signal: `main.tex` lines 411–425.
- Instability for $\tau \in \{6, 7, 8, 14\}$ and conservatism of Lemmas 1–2 vs. $L = 2$ at
  $\tau = 1$: `main.tex` line 427 and Table 2 (`tab2`, lines 439–464).
-/

public section

namespace Papers.arxiv_2105_14113

open Matrix Filter Topology

section MatrixAndEigenHelpers

private lemma posDef_of_isSymm_dotProduct {nx : ℕ} {M : Matrix (Fin nx) (Fin nx) ℝ}
    (hsymm : M.IsSymm) (hpos : ∀ x : Fin nx → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef := by
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm (fun v hv ↦ by simpa using hpos v hv)

private lemma posDef_fin2_of_entries (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : M 0 1 = M 1 0) (h00 : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    M.PosDef := by
  refine posDef_of_isSymm_dotProduct ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hsymm]
  · have hquad : x ⬝ᵥ (M *ᵥ x) =
        M 0 0 * (x 0) ^ 2 + 2 * M 0 1 * (x 0) * (x 1) + M 1 1 * (x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsymm]; ring
    have hmul_id : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 := by
      rw [hquad, hsymm]; ring
    have hprod_pos : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
      rw [hmul_id]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1])
        have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
        have hrem : 0 ≤ (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 :=
          mul_nonneg hdet.le (sq_nonneg _)
        linarith
      · have hsq : 0 ≤ (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := sq_nonneg _
        have hrem : 0 < (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x 1) ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        linarith
    exact pos_of_mul_pos_right hprod_pos h00.le

private lemma posDef_fin2_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  posDef_fin2_of_entries 1 (by simp) (by simp) (by simp)

private lemma posDef_fin2_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  posDef_fin2_of_entries (c • 1) (by simp) (by simp [hc]) (by simp [mul_pos hc hc])

private lemma posDef_sub_conj_trans {nx : ℕ} {Q R P M : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : (Q - Mᵀ * R * M).PosDef) (h2 : (R - P).PosDef) :
    (Q - Mᵀ * P * M).PosDef := by
  have hid : Q - Mᵀ * P * M = (Q - Mᵀ * R * M) + Mᵀ * (R - P) * M := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  refine posDef_of_isSymm_dotProduct ?_ fun x hx ↦ ?_
  · rw [hid]
    have h2_symm : (R - P).IsSymm := h2.isHermitian.isSymm
    refine h1.isHermitian.isSymm.add ?_
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      h2_symm.eq, Matrix.mul_assoc]
  · rw [hid, Matrix.add_mulVec, dotProduct_add]
    have hpos1 : 0 < x ⬝ᵥ ((Q - Mᵀ * R * M) *ᵥ x) := h1.dotProduct_mulVec_pos hx
    have hquad2 : x ⬝ᵥ ((Mᵀ * (R - P) * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ ((R - P) *ᵥ (M *ᵥ x)) := by
      simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.vecMul_vecMul,
        Matrix.mul_assoc]
    have hnonneg2 : 0 ≤ x ⬝ᵥ ((Mᵀ * (R - P) * M) *ᵥ x) := by
      rw [hquad2]; exact h2.posSemidef.dotProduct_mulVec_nonneg (M *ᵥ x)
    linarith

private lemma posDef_sub_mul_conj {nx : ℕ} {Q R P M₁ M₂ : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : (Q - M₁ᵀ * R * M₁).PosDef) (h2 : (R - M₂ᵀ * P * M₂).PosDef) :
    (Q - (M₂ * M₁)ᵀ * P * (M₂ * M₁)).PosDef := by
  have hid : (M₂ * M₁)ᵀ * P * (M₂ * M₁) = M₁ᵀ * (M₂ᵀ * P * M₂) * M₁ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hid]
  exact posDef_sub_conj_trans h1 h2

private lemma matrix_fin2_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    M * N = Matrix.of fun (i j : Fin 2) ↦
      match i.1, j.1 with
      | 0, 0 => M 0 0 * N 0 0 + M 0 1 * N 1 0
      | 0, 1 => M 0 0 * N 0 1 + M 0 1 * N 1 1
      | 1, 0 => M 1 0 * N 0 0 + M 1 1 * N 1 0
      | _, _ => M 1 0 * N 0 1 + M 1 1 * N 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_pow_six (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 6 = (M * M) * (M * M) * (M * M) := by
  have h2 : M ^ 2 = M * M := sq M
  calc M ^ 6 = M ^ 2 * M ^ 2 * M ^ 2 := by rw [← pow_add, ← pow_add]
    _ = (M * M) * (M * M) * (M * M) := by rw [h2]

private lemma matrix_pow_seven (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 7 = ((M * M) * (M * M) * (M * M)) * M := by
  rw [← matrix_pow_six, pow_succ]

private lemma matrix_pow_eight (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 8 = ((M * M) * (M * M)) * ((M * M) * (M * M)) := by
  have h2 : M ^ 2 = M * M := sq M
  calc M ^ 8 = M ^ (2 + 2) * M ^ (2 + 2) := by rw [← pow_add]
    _ = ((M * M) * (M * M)) * ((M * M) * (M * M)) := by rw [pow_add, h2]

private lemma matrix_pow_ten (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 10 = (((M * M) * (M * M)) * ((M * M) * (M * M))) * (M * M) := by
  have h2 : M ^ 2 = M * M := sq M
  rw [← matrix_pow_eight, ← h2, ← pow_add]

private lemma matrix_pow_fourteen (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 14 = (((M * M) * (M * M)) * ((M * M) * (M * M))) * ((M * M) * (M * M) * (M * M)) := by
  rw [← matrix_pow_eight, ← matrix_pow_six, ← pow_add]

private theorem exists_unstable_eigenpair_of_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (htr_sq : M.trace ^ 2 > 4 * M.det) (htr_abs : |M.trace| > 1 + M.det) :
    ∃ (lam : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      1 < |lam| ∧ v ≠ 0 ∧ stepVec M v = lam • v := by
  let a : ℝ := M 0 0; let b : ℝ := M 0 1; let c : ℝ := M 1 0; let d : ℝ := M 1 1
  rw [Matrix.trace_fin_two M, Matrix.det_fin_two M] at htr_sq htr_abs
  let tr : ℝ := a + d; let det : ℝ := a * d - b * c; let Δ : ℝ := tr ^ 2 - 4 * det
  have hΔ : 0 < Δ := by dsimp [Δ, tr, det]; linarith
  let s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  let lam : ℝ := if 0 ≤ tr then (tr + s) / 2 else (tr - s) / 2
  have hchar : lam ^ 2 - tr * lam + det = 0 := by
    dsimp [lam]; split_ifs
    · calc ((tr + s) / 2) ^ 2 - tr * ((tr + s) / 2) + det
          = (s ^ 2 - (tr ^ 2 - 4 * det)) / 4 := by ring
        _ = 0 := by rw [hs_sq]; dsimp [Δ]; ring
    · calc ((tr - s) / 2) ^ 2 - tr * ((tr - s) / 2) + det
          = (s ^ 2 - (tr ^ 2 - 4 * det)) / 4 := by ring
        _ = 0 := by rw [hs_sq]; dsimp [Δ]; ring
  have hlam_abs : |lam| = (|tr| + s) / 2 := by
    dsimp [lam]; split_ifs with htr0
    · rw [abs_of_nonneg htr0, abs_of_pos (by linarith)]
    · push Not at htr0; rw [abs_of_neg htr0, abs_of_neg (by linarith)]; ring
  have hs_gt : 2 - |tr| < s := by
    by_cases htr2 : 2 ≤ |tr|
    · linarith
    · push Not at htr2
      have hsq_lt : (2 - |tr|) ^ 2 < s ^ 2 := by
        have habs_sq : |tr| ^ 2 = tr ^ 2 := sq_abs tr
        rw [hs_sq]; dsimp [Δ]; nlinarith
      nlinarith
  have hlam_gt1 : 1 < |lam| := by rw [hlam_abs]; linarith
  by_cases hb : b = 0
  · have hfac : (lam - a) * (lam - d) = 0 := by
      dsimp [tr, det] at hchar; rw [hb] at hchar; linarith
    rcases mul_eq_zero.mp hfac with hla | hld
    · by_cases had : a = d
      · let v : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then 0 else 1)
        refine ⟨lam, v, hlam_gt1, fun hv0 ↦ by
          have h1 := congrFun (congrArg WithLp.ofLp hv0) 1; simp [v] at h1, ?_⟩
        ext i; fin_cases i
        · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, hb]
        · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, d, sub_eq_zero.mp hla, had]
      · let v : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then a - d else c)
        refine ⟨lam, v, hlam_gt1, fun hv0 ↦ had (sub_eq_zero.mp (by
          have h0 := congrFun (congrArg WithLp.ofLp hv0) 0; simpa [v] using h0)), ?_⟩
        have hlam_a : lam = a := sub_eq_zero.mp hla
        ext i; fin_cases i
        · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, hb, hlam_a]
        · simp only [v, stepVec_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Fin.isValue, Fin.mk_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hlam_a]
          dsimp [c, d]; ring
    · let v : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then 0 else 1)
      refine ⟨lam, v, hlam_gt1, fun hv0 ↦ by
        have h1 := congrFun (congrArg WithLp.ofLp hv0) 1; simp [v] at h1, ?_⟩
      have hlam_d : lam = d := sub_eq_zero.mp hld
      ext i; fin_cases i
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, hb]
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, d, hlam_d]
  · let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then b else lam - a)
    refine ⟨lam, v, hlam_gt1, fun hv0 ↦ hb (by
      have h0 := congrFun (congrArg WithLp.ofLp hv0) 0; simpa [v] using h0), ?_⟩
    ext i; fin_cases i
    · simp only [v, stepVec_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.zero_eta, Fin.isValue, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      dsimp [a, b]; ring
    · simp only [v, stepVec_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Fin.mk_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      dsimp [a, b, c, d, tr, det] at hchar ⊢; linear_combination -hchar

end MatrixAndEigenHelpers

section ExampleSystemAndPeriodicSignal

/-- First subsystem matrix $A_1 = \begin{bmatrix} 1 & 0.1 \\ -0.2 & 0.9 \end{bmatrix}$
from Section IV (`main.tex` lines 414–417). -/
noncomputable def exampleA₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1 / 10
    | 1, 0 => -(1 / 5)
    | _, _ => 9 / 10

/-- Second subsystem matrix $A_2 = \begin{bmatrix} 1 & 0.1 \\ -0.9 & 0.9 \end{bmatrix}$
from Section IV (`main.tex` lines 418–422). -/
noncomputable def exampleA₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1 / 10
    | 1, 0 => -(9 / 10)
    | _, _ => 9 / 10

/-- Two-mode switched linear system from Section IV (`main.tex` lines 412–423). -/
noncomputable def exampleSystem : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => exampleA₁
  | ⟨1, _⟩ => exampleA₂

/-- Periodic alternating switching signal with constant dwell time $\tau$:
mode $0$ on $[2 m \tau, (2 m + 1) \tau)$ and mode $1$ on $[(2 m + 1) \tau, (2 m + 2) \tau)$
(`main.tex` line 424). -/
def periodicAltSignal (τ : ℕ) (t : ℕ) : Fin 2 :=
  ⟨(t / τ) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- For any $\tau \ge 1$, the periodic alternating signal belongs to
$\mathcal{D}_{[\tau, \tau]}$. -/
theorem periodicAltSignal_mem_rangedDwellSet {τ : ℕ} (hτ : 1 ≤ τ) :
    periodicAltSignal τ ∈ rangedDwellSet 2 τ τ := by
  let k : ℕ → ℕ := fun n ↦ n * τ
  let m : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩
  refine mem_rangedDwellSet_iff.mpr (isRangedDwellSignal_iff.mpr
    ⟨hτ, le_rfl, k, m, by simp [k], fun n ↦ ?_, fun n heq ↦ ?_, fun n t hlo hhi ↦ ?_⟩)
  · have hsub : k (n + 1) - k n = τ := by
      dsimp [k]; rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    omega
  · have hval := congrArg Fin.val heq; dsimp [m] at hval; omega
  · dsimp [k] at hlo hhi
    have hdiv : t / τ = n := Nat.div_eq_of_lt_le hlo (Nat.succ_mul n τ ▸ hhi)
    simp [periodicAltSignal, m, hdiv]

/-- Over $m$ full periods of length $2\tau$, `periodicAltSignal τ` evolves the state by
$(A_2^\tau A_1^\tau)^m$. -/
theorem switchedTrajectory_periodicAltSignal_two_mul
    (τ : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    switchedTrajectory exampleSystem (periodicAltSignal τ) x₀ (m * (2 * τ)) =
      stepVec ((exampleA₂ ^ τ * exampleA₁ ^ τ) ^ m) x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hconst0 : ∀ t : ℕ, t < τ →
        periodicAltSignal τ (m * (2 * τ) + t) = ⟨0, by norm_num⟩ := by
      intro t ht
      have hdiv : (m * (2 * τ) + t) / τ = 2 * m :=
        Nat.div_eq_of_lt_le (by linarith) (by linarith)
      ext; simp [periodicAltSignal, hdiv]
    have hconst1 : ∀ t : ℕ, t < τ →
        periodicAltSignal τ (m * (2 * τ) + τ + t) = ⟨1, by norm_num⟩ := by
      intro t ht
      have hdiv : (m * (2 * τ) + τ + t) / τ = 2 * m + 1 :=
        Nat.div_eq_of_lt_le (by linarith) (by linarith)
      ext; simp [periodicAltSignal, hdiv]
    have hmul : (m + 1) * (2 * τ) = (m * (2 * τ) + τ) + τ := by ring
    rw [hmul,
      switchedTrajectory_const_interval exampleSystem (periodicAltSignal τ) x₀
        (m * (2 * τ) + τ) τ ⟨1, by norm_num⟩ hconst1,
      switchedTrajectory_const_interval exampleSystem (periodicAltSignal τ) x₀
        (m * (2 * τ)) τ ⟨0, by norm_num⟩ hconst0,
      ih, ← stepVec_mul, ← stepVec_mul]
    simp only [exampleSystem]; rw [← pow_succ']

end ExampleSystemAndPeriodicSignal

section UnstableDwellTimes

private theorem not_isGUASUnder_periodicAltSignal_of_trace_det {τ : ℕ}
    (htr_sq : (exampleA₁ ^ τ * exampleA₂ ^ τ).trace ^ 2 >
      4 * (exampleA₁ ^ τ * exampleA₂ ^ τ).det)
    (htr_abs : |(exampleA₁ ^ τ * exampleA₂ ^ τ).trace| >
      1 + (exampleA₁ ^ τ * exampleA₂ ^ τ).det) :
    ¬ IsGUASUnder exampleSystem (periodicAltSignal τ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := exampleA₂ ^ τ * exampleA₁ ^ τ
  have hM_tr : M.trace = (exampleA₁ ^ τ * exampleA₂ ^ τ).trace :=
    Matrix.trace_mul_comm (exampleA₂ ^ τ) (exampleA₁ ^ τ)
  have hM_det : M.det = (exampleA₁ ^ τ * exampleA₂ ^ τ).det :=
    Matrix.det_mul_comm (exampleA₂ ^ τ) (exampleA₁ ^ τ)
  obtain ⟨lam, v, hlam1, hv_ne, hv_eig⟩ := exists_unstable_eigenpair_of_trace_det M
    (hM_tr ▸ hM_det ▸ htr_sq) (hM_tr ▸ hM_det ▸ htr_abs)
  intro hguas
  obtain ⟨β, hβKL, hbound⟩ := isGUASUnder_iff.mp hguas
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hpow_eig : ∀ m : ℕ, stepVec (M ^ m) v = (lam ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', stepVec_mul, ih, stepVec_smul, hv_eig, smul_smul]; congr 1
  have hnorm_grow : ∀ m : ℕ, |lam| ^ m * ‖v‖ ≤ β ‖v‖ 0 := by
    intro m
    have hb1 := hbound v (m * (2 * τ))
    rw [switchedTrajectory_periodicAltSignal_two_mul, hpow_eig, norm_smul, norm_pow] at hb1
    have hb2 : β ‖v‖ ((m * (2 * τ) : ℕ) : ℝ) ≤ β ‖v‖ 0 :=
      hβKL.antitoneOn_right (norm_nonneg v) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact hb1.trans hb2
  have htend : Tendsto (fun m : ℕ ↦ |lam| ^ m * ‖v‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hlam1).atTop_mul_const hv_norm_pos
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (β ‖v‖ 0))
  exact not_lt_of_ge (hnorm_grow m) (hm m le_rfl)

/-- Section IV numerical instability certificates (`main.tex` line 427 and Table 2):
for $\tau \in \{6, 7, 8, 14\}$, $A_1^\tau A_2^\tau$ has distinct real eigenvalues with at least
one eigenvalue outside the open unit disc ($\mathrm{tr}^2 > 4\det$ and
$|\mathrm{tr}| > 1 + \det$). -/
theorem example_unstable_dwell_trace_det :
    ∀ τ ∈ ({6, 7, 8, 14} : Finset ℕ),
      (exampleA₁ ^ τ * exampleA₂ ^ τ).trace ^ 2 >
        4 * (exampleA₁ ^ τ * exampleA₂ ^ τ).det ∧
      |(exampleA₁ ^ τ * exampleA₂ ^ τ).trace| >
        1 + (exampleA₁ ^ τ * exampleA₂ ^ τ).det := by
  intro τ hτ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl
  · simp only [matrix_pow_six, matrix_fin2_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, exampleA₁, exampleA₂]; constructor <;> norm_num
  · simp only [matrix_pow_seven, matrix_fin2_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, exampleA₁, exampleA₂]; constructor <;> norm_num
  · simp only [matrix_pow_eight, matrix_fin2_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, exampleA₁, exampleA₂]; constructor <;> norm_num
  · simp only [matrix_pow_fourteen, matrix_fin2_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, exampleA₁, exampleA₂]; constructor <;> norm_num

/-- Section IV conclusion (`main.tex` line 427 and Table 2): for every
$\tau \in \{6, 7, 8, 14\}$, `exampleSystem` is not uniformly GUAS on $\mathcal{D}_{[\tau, \tau]}$,
and therefore neither Condition (a) nor Condition (b) can hold for any $L \ge 1$. -/
theorem example_not_isUniformlyGUAS_for_unstable_dwells :
    ∀ τ ∈ ({6, 7, 8, 14} : Finset ℕ),
      ¬ IsUniformlyGUAS exampleSystem τ τ ∧
      ∀ L ≥ 1, ¬ ConditionA exampleSystem L τ τ ∧ ¬ ConditionB exampleSystem L τ τ := by
  intro τ hτ
  obtain ⟨htr_sq, htr_abs⟩ := example_unstable_dwell_trace_det τ hτ
  have hτ1 : 1 ≤ τ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl <;> omega
  have hnot_guas : ¬ IsUniformlyGUAS exampleSystem τ τ := fun hguas ↦
    not_isGUASUnder_periodicAltSignal_of_trace_det htr_sq htr_abs
      (hguas.isGUASUnder (periodicAltSignal_mem_rangedDwellSet hτ1))
  refine ⟨hnot_guas, fun L _ ↦ ⟨fun hA ↦ hnot_guas (conditionA_imp_isUniformlyGUAS hA),
    fun hB ↦ hnot_guas
      (conditionA_imp_isUniformlyGUAS ((conditionA_iff_conditionB exampleSystem L τ τ).mpr hB))⟩⟩

end UnstableDwellTimes

section UnitDwellComparison

private theorem example_a2_pow_ten_mul_a1_trace_det :
    (exampleA₂ ^ 10 * exampleA₁).trace ^ 2 > 4 * (exampleA₂ ^ 10 * exampleA₁).det ∧
      |(exampleA₂ ^ 10 * exampleA₁).trace| > 1 + (exampleA₂ ^ 10 * exampleA₁).det := by
  simp only [matrix_pow_ten, matrix_fin2_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.of_apply, exampleA₁, exampleA₂]
  constructor <;> norm_num

private lemma lSwitchingCycle_one_transitionMatrix
    (i : Fin 2) (c : LSwitchingCycle 2 1 1 1) (hmode : c.modes 0 = i) :
    c.transitionMatrix exampleSystem = exampleSystem i := by
  have htot : c.totalTime = 1 := by
    rw [c.totalTime_def, Fin.sum_univ_one]
    have hge := c.dwells_ge 0; have hle := c.dwells_le 0; omega
  have hm0 : c.modeAt (by norm_num) 0 = i := by
    let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    rw [← hmode]
    refine c.modeAt_of_mem_stage (by norm_num) z0 (by simp [z0]) ?_
    rw [c.prefixTime_succ z0, c.prefixTime_zero, zero_add]
    have hge := c.dwells_ge z0; omega
  ext r s
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single s 1)
  have htraj1 : switchedTrajectory exampleSystem (c.modeAt (by norm_num)) e 1 =
      stepVec (c.transitionMatrix exampleSystem) e := by
    have h0 := c.trajectory_eq_stepVec_transitionMatrix exampleSystem (by norm_num)
      (c.modeAt (by norm_num)) e 0 (fun _ _ ↦ by simp)
    simpa [htot] using h0
  have htraj2 : switchedTrajectory exampleSystem (c.modeAt (by norm_num)) e 1 =
      stepVec (exampleSystem i) e := by
    rw [switchedTrajectory_succ, switchedTrajectory_zero, hm0]
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp r) (htraj1.symm.trans htraj2)
  simpa [e, mulVec_single] using hcomp

/-- Table 2 row $\tau = 1$ (`main.tex` line 427 and Table 2): Lemma 2 fails for `exampleSystem`
with $\tau_{\min} = \tau_{\max} = 1$, because any feasible pair $(P_0, P_1)$ would force
$(A_2^k A_1)^\top P_1 (A_2^k A_1) \prec P_1$ for all $k \ge 1$, whereas $A_2^{10} A_1$ has a
real eigenvalue outside the unit disc. -/
theorem example_not_lemma2_one :
    ¬ Lemma2Condition exampleSystem 1 1 := by
  intro h2
  have hB1 : ConditionB exampleSystem 1 1 1 := (lemma2_iff_conditionB_one_of_eq rfl).mp h2
  obtain ⟨_, _, _, _, P, hP_pd, hP_step⟩ := (conditionB_iff exampleSystem 1 1 1).mp hB1
  let c0 : LSwitchingCycle 2 1 1 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ hℓ ↦ by omega, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let c1 : LSwitchingCycle 2 1 1 1 :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ hℓ ↦ by omega, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hc0_tr : c0.transitionMatrix exampleSystem = exampleA₁ :=
    lSwitchingCycle_one_transitionMatrix 0 c0 rfl
  have hc1_tr : c1.transitionMatrix exampleSystem = exampleA₂ :=
    lSwitchingCycle_one_transitionMatrix 1 c1 rfl
  have h01 : (P c1 - exampleA₁ᵀ * P c0 * exampleA₁).PosDef := by
    simpa only [hc0_tr] using hP_step c0 c1
  have h10 : (P c0 - exampleA₂ᵀ * P c1 * exampleA₂).PosDef := by
    simpa only [hc1_tr] using hP_step c1 c0
  have h11 : (P c1 - exampleA₂ᵀ * P c1 * exampleA₂).PosDef := by
    simpa only [hc1_tr] using hP_step c1 c1
  have hpow : ∀ k : ℕ, 1 ≤ k →
      (P c1 - (exampleA₂ ^ k * exampleA₁)ᵀ * P c1 * (exampleA₂ ^ k * exampleA₁)).PosDef := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        have hbase : (P c1 - (exampleA₂ * exampleA₁)ᵀ * P c1 * (exampleA₂ * exampleA₁)).PosDef :=
          posDef_sub_mul_conj h01 h10
        simpa only [zero_add, pow_one] using hbase
      · have hprev := ih (by omega)
        have hmul : exampleA₂ ^ (r + 1) * exampleA₁ =
            exampleA₂ * (exampleA₂ ^ r * exampleA₁) := by rw [pow_succ', mul_assoc]
        rw [hmul]; exact posDef_sub_mul_conj hprev h11
  let M : Matrix (Fin 2) (Fin 2) ℝ := exampleA₂ ^ 10 * exampleA₁
  have hM_dec : (P c1 - Mᵀ * P c1 * M).PosDef := hpow 10 (by omega)
  obtain ⟨htr_sq, htr_abs⟩ := example_a2_pow_ten_mul_a1_trace_det
  obtain ⟨lam, v, hlam1, hv_ne, hv_eig⟩ := exists_unstable_eigenpair_of_trace_det M htr_sq htr_abs
  have hv_ofLp_ne : v.ofLp ≠ 0 := fun h0 ↦ hv_ne (by ext i; exact congrFun h0 i)
  have hdec_pos : 0 < v.ofLp ⬝ᵥ ((P c1 - Mᵀ * P c1 * M) *ᵥ v.ofLp) :=
    hM_dec.dotProduct_mulVec_pos hv_ofLp_ne
  have hP1_pos : 0 < v.ofLp ⬝ᵥ (P c1 *ᵥ v.ofLp) :=
    (hP_pd c1).dotProduct_mulVec_pos hv_ofLp_ne
  have hquad_eq : v.ofLp ⬝ᵥ ((P c1 - Mᵀ * P c1 * M) *ᵥ v.ofLp) =
      (1 - lam ^ 2) * (v.ofLp ⬝ᵥ (P c1 *ᵥ v.ofLp)) := by
    have h1 : v.ofLp ⬝ᵥ ((P c1 - Mᵀ * P c1 * M) *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ (P c1 *ᵥ v.ofLp) - (stepVec M v).ofLp ⬝ᵥ (P c1 *ᵥ (stepVec M v).ofLp) := by
      rw [dotProduct_stepVec_mulVec]; simp [Matrix.sub_mulVec, dotProduct_sub]
    have hsmul_quad : (lam • v).ofLp ⬝ᵥ (P c1 *ᵥ (lam • v).ofLp) =
        lam ^ 2 * (v.ofLp ⬝ᵥ (P c1 *ᵥ v.ofLp)) := by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [h1, hv_eig, hsmul_quad]; ring
  have hlam_sq : 1 < lam ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 < |lam| ^ 2 := sq_lt_sq.mpr (by simpa using hlam1)
    rw [sq_abs] at h1; linarith
  have hneg : (1 - lam ^ 2) * (v.ofLp ⬝ᵥ (P c1 *ᵥ v.ofLp)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hP1_pos
  linarith

/-- Table 2 row $\tau = 1$ (`main.tex` line 427 and Table 2): Lemma 1 also fails for
`exampleSystem` with $\tau_{\min} = \tau_{\max} = 1$, by equivalence with Lemma 2 at
$\tau_{\min} = \tau_{\max}$. -/
theorem example_not_lemma1_one :
    ¬ Lemma1Condition exampleSystem 1 1 :=
  fun h1 ↦ example_not_lemma2_one ((lemma1_iff_lemma2_of_eq rfl).mp h1)

private noncomputable def exampleLyapP₁₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => 10
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 2

private noncomputable def exampleLyapP₂₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => 21 / 2
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 2

private lemma exampleLyapP₁₂_posDef : exampleLyapP₁₂.PosDef := by
  refine posDef_fin2_of_entries exampleLyapP₁₂ ?_ ?_ ?_ <;>
    simp only [exampleLyapP₁₂, Matrix.of_apply] <;> norm_num

private lemma exampleLyapP₂₁_posDef : exampleLyapP₂₁.PosDef := by
  refine posDef_fin2_of_entries exampleLyapP₂₁ ?_ ?_ ?_ <;>
    simp only [exampleLyapP₂₁, Matrix.of_apply] <;> norm_num

private lemma lSwitchingCycle_two_one_transitionMatrix (h : LSwitchingCycle 2 2 1 1) :
    h.transitionMatrix exampleSystem =
      if h.modes 0 = 0 then exampleA₂ * exampleA₁ else exampleA₁ * exampleA₂ := by
  let idx0 : Fin 2 := ⟨0, by omega⟩; let idx1 : Fin 2 := ⟨1, by omega⟩
  have hd0 : h.dwells idx0 = 1 := by
    have hge := h.dwells_ge idx0; have hle := h.dwells_le idx0; omega
  have hd1 : h.dwells idx1 = 1 := by
    have hge := h.dwells_ge idx1; have hle := h.dwells_le idx1; omega
  have htot : h.totalTime = 2 := by
    rw [h.totalTime_def, Fin.sum_univ_two]; exact congrArg₂ (· + ·) hd0 hd1
  have hm0 : h.modeAt (by norm_num) 0 = h.modes 0 := by
    refine h.modeAt_of_mem_stage (by norm_num) idx0 (by simp [idx0]) ?_
    rw [h.prefixTime_succ idx0, h.prefixTime_zero, zero_add, hd0]; omega
  have hm1 : h.modeAt (by norm_num) 1 = h.modes 1 := by
    refine h.modeAt_of_mem_stage (by norm_num) idx1 ?_ ?_
    · rw [h.prefixTime_succ idx0, h.prefixTime_zero, zero_add, hd0]
    · rw [h.prefixTime_succ idx1, h.prefixTime_succ idx0, h.prefixTime_zero, zero_add, hd0, hd1]
      omega
  have htr_unfold : h.transitionMatrix exampleSystem =
      exampleSystem (h.modes 1) * exampleSystem (h.modes 0) := by
    ext i j
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j 1)
    have htraj1 : switchedTrajectory exampleSystem (h.modeAt (by norm_num)) e 2 =
        stepVec (h.transitionMatrix exampleSystem) e := by
      have h0 := h.trajectory_eq_stepVec_transitionMatrix exampleSystem (by norm_num)
        (h.modeAt (by norm_num)) e 0 (fun _ _ ↦ by simp)
      simpa [htot] using h0
    have htraj2 : switchedTrajectory exampleSystem (h.modeAt (by norm_num)) e 2 =
        stepVec (exampleSystem (h.modes 1) * exampleSystem (h.modes 0)) e := by
      rw [switchedTrajectory_succ, switchedTrajectory_succ, switchedTrajectory_zero,
        hm0, hm1, stepVec_mul]
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) (htraj1.symm.trans htraj2)
    simpa [e, mulVec_single] using hcomp
  have hadj : h.modes 0 ≠ h.modes 1 := h.modes_adj_ne 0 (by omega)
  have hm0_cases : h.modes 0 = 0 ∨ h.modes 0 = 1 := by
    rcases h.modes 0 with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hm1_cases : h.modes 1 = 0 ∨ h.modes 1 = 1 := by
    rcases h.modes 1 with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rw [htr_unfold]
  rcases hm0_cases with h0 | h0 <;> rcases hm1_cases with h1 | h1
  · exfalso; exact hadj (h0.trans h1.symm)
  · simp [h0, h1, exampleSystem]
  · simp [h0, h1, exampleSystem]
  · exfalso; exact hadj (h0.trans h1.symm)

private lemma exampleLyap_lmi_00 :
    (exampleLyapP₁₂ -
      (exampleA₂ * exampleA₁)ᵀ * exampleLyapP₁₂ * (exampleA₂ * exampleA₁)).PosDef := by
  refine posDef_fin2_of_entries _ ?_ ?_ ?_ <;>
    simp only [matrix_fin2_mul, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      exampleLyapP₁₂, exampleA₁, exampleA₂] <;> norm_num

private lemma exampleLyap_lmi_01 :
    (exampleLyapP₂₁ -
      (exampleA₂ * exampleA₁)ᵀ * exampleLyapP₁₂ * (exampleA₂ * exampleA₁)).PosDef := by
  refine posDef_fin2_of_entries _ ?_ ?_ ?_ <;>
    simp only [matrix_fin2_mul, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      exampleLyapP₁₂, exampleLyapP₂₁, exampleA₁, exampleA₂] <;> norm_num

private lemma exampleLyap_lmi_10 :
    (exampleLyapP₁₂ -
      (exampleA₁ * exampleA₂)ᵀ * exampleLyapP₂₁ * (exampleA₁ * exampleA₂)).PosDef := by
  refine posDef_fin2_of_entries _ ?_ ?_ ?_ <;>
    simp only [matrix_fin2_mul, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      exampleLyapP₁₂, exampleLyapP₂₁, exampleA₁, exampleA₂] <;> norm_num

private lemma exampleLyap_lmi_11 :
    (exampleLyapP₂₁ -
      (exampleA₁ * exampleA₂)ᵀ * exampleLyapP₂₁ * (exampleA₁ * exampleA₂)).PosDef := by
  refine posDef_fin2_of_entries _ ?_ ?_ ?_ <;>
    simp only [matrix_fin2_mul, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      exampleLyapP₂₁, exampleA₁, exampleA₂] <;> norm_num

/-- Table 2 row $\tau = 1$ (`main.tex` line 427 and Table 2): although Lemmas 1 and 2 fail at
$\tau = 1$, Condition (b) holds for cycle length $L = 2$ via explicit positive definite Lyapunov
matrices for the two $2$-switching-cycle transition products $A_2 A_1$ and $A_1 A_2$. -/
theorem example_conditionB_two_one :
    ConditionB exampleSystem 2 1 1 := by
  refine (conditionB_iff exampleSystem 2 1 1).mpr ⟨by norm_num, by norm_num, le_rfl, le_rfl,
    fun h ↦ if h.modes 0 = 0 then exampleLyapP₁₂ else exampleLyapP₂₁,
    fun h ↦ ?_, fun h q ↦ ?_⟩
  · dsimp only; split_ifs
    · exact exampleLyapP₁₂_posDef
    · exact exampleLyapP₂₁_posDef
  · dsimp only; rw [lSwitchingCycle_two_one_transitionMatrix h]
    split_ifs with q0 h0
    · exact exampleLyap_lmi_00
    · exact exampleLyap_lmi_10
    · exact exampleLyap_lmi_01
    · exact exampleLyap_lmi_11

/-- Table 2 row $\tau = 1$ (`main.tex` line 427 and Table 2): `exampleSystem` is uniformly GUAS
under unit dwell-time switching $\mathcal{D}_{[1, 1]}$, certified by Theorem 1 with $L = 2$. -/
theorem example_isUniformlyGUAS_one :
    IsUniformlyGUAS exampleSystem 1 1 :=
  conditionA_imp_isUniformlyGUAS
    ((conditionA_iff_conditionB exampleSystem 2 1 1).mpr example_conditionB_two_one)

end UnitDwellComparison

section NonVacuityWitness

/-- Concrete $2 \times 2$ stable subsystem $A_1 = \frac{1}{2} I_2$ for non-vacuity
verification. -/
noncomputable def stableA₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1

/-- Concrete $2 \times 2$ stable subsystem $A_2 = \frac{1}{3} I_2$ for non-vacuity
verification. -/
noncomputable def stableA₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • 1

/-- Non-trivial two-mode $2 \times 2$ switched linear system (`stableSystem 0 ≠ stableSystem 1`,
both nonzero). -/
noncomputable def stableSystem : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => stableA₁
  | ⟨1, _⟩ => stableA₂

private lemma stableSystem_conj_eq (i : Fin 2) (c : ℝ) :
    (stableSystem i)ᵀ * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * stableSystem i =
      ((if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rcases i with ⟨_ | _ | n, hi⟩
  · simp only [stableSystem, stableA₁, transpose_smul, transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Fin.zero_eta, ↓reduceIte]
    exact congrArg (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by ring)
  · have hne : (⟨0 + 1, hi⟩ : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by simp)
    rw [ite_eq_right (fun h ↦ absurd h hne)]
    simp only [stableSystem, stableA₂, transpose_smul, transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    exact congrArg (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by ring)
  · omega

private lemma stableSystem_step_posDef (i : Fin 2) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (stableSystem i)ᵀ * 1 * stableSystem i).PosDef := by
  have h1 : (stableSystem i)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * stableSystem i =
      (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa only [one_smul, mul_one] using stableSystem_conj_eq i 1
  have hsub_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (stableSystem i)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * stableSystem i =
      ((1 : ℝ) - (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ))) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [h1, sub_smul, one_smul]
  rw [hsub_eq]; refine posDef_fin2_smul_one ?_; fin_cases i <;> norm_num

/-- Non-vacuity witness: `stableSystem` is non-degenerate and simultaneously satisfies
`Lemma1Condition`, `Lemma2Condition`, `ConditionA`, `ConditionB`, `IsUniformlyGUAS`,
`ArbitraryMultiStepConditionA`, `ArbitraryMultiStepConditionB`, and
`SwitchedLyapunovCondition`. -/
theorem stableSystem_witness :
    stableSystem 0 ≠ stableSystem 1 ∧
    stableSystem 0 ≠ 0 ∧
    stableSystem 1 ≠ 0 ∧
    Lemma1Condition stableSystem 1 2 ∧
    Lemma2Condition stableSystem 1 2 ∧
    ConditionA stableSystem 1 1 2 ∧
    ConditionB stableSystem 1 1 2 ∧
    IsUniformlyGUAS stableSystem 1 2 ∧
    ArbitraryMultiStepConditionA stableSystem 1 ∧
    ArbitraryMultiStepConditionB stableSystem 1 ∧
    SwitchedLyapunovCondition stableSystem := by
  have hne01 : stableSystem 0 ≠ stableSystem 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [stableSystem, stableA₁, stableA₂] at h00
  have hne0 : stableSystem 0 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [stableSystem, stableA₁] at h00
  have hne1 : stableSystem 1 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [stableSystem, stableA₂] at h00
  let P₁ : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ k ↦ (1 + (k.1 : ℝ) / 8) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hP₁_pd : ∀ i k, (P₁ i k).PosDef := fun _ _ ↦ posDef_fin2_smul_one (by positivity)
  have hP₁_step : ∀ i (k : ℕ) (hk : k < 2),
      ((P₁ i ⟨k, by omega⟩) - (stableSystem i)ᵀ * P₁ i ⟨k +
        1, by omega⟩ * stableSystem i).PosDef := by
    intro i k hk
    have hdiff : ((P₁ i ⟨k, by omega⟩) -
        (stableSystem i)ᵀ * P₁ i ⟨k + 1, by omega⟩ * stableSystem i) =
        ((1 + (k : ℝ) / 8) -
          (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) * (1 + ((k + 1 : ℕ) : ℝ) / 8)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [P₁]; rw [stableSystem_conj_eq, ← sub_smul]
    rw [hdiff]; refine posDef_fin2_smul_one ?_
    have hk_le : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    push_cast; fin_cases i <;> simp <;> linarith
  have hP₁_sw : ∀ i j (τ : ℕ) (_ : 1 ≤ τ) (_ : τ ≤ 2),
      ((P₁ j ⟨τ, by omega⟩) - (P₁ i ⟨0, Nat.zero_lt_succ _⟩)).PosDef := by
    intro i j τ hτ1 _
    have hdiff : ((P₁ j ⟨τ, by omega⟩) - (P₁ i ⟨0, Nat.zero_lt_succ _⟩)) =
        ((τ : ℝ) / 8) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [P₁]; rw [← sub_smul]; exact congrArg (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (by simp)
    rw [hdiff]; have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact posDef_fin2_smul_one (by positivity)
  have hP₂_step : ∀ (i j : Fin 2) (τ : ℕ), 1 ≤ τ → τ ≤ 2 →
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((stableSystem i) ^ τ)ᵀ * 1 * ((stableSystem i) ^ τ)).PosDef := by
    intro i _ τ hτ1 _
    have hpow_eq : ((stableSystem i) ^ τ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        ((stableSystem i) ^ τ) =
        ((if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) ^ τ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rcases i with ⟨_ | _ | n, hi⟩
      · simp only [stableSystem, stableA₁, smul_pow, transpose_smul, transpose_one, one_pow,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, Fin.zero_eta, ↓reduceIte]
        exact congrArg (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (by rw [← mul_pow]; norm_num)
      · have hne : (⟨0 + 1, hi⟩ : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by simp)
        rw [ite_eq_right (fun h ↦ absurd h hne)]
        simp only [stableSystem, stableA₂, smul_pow, transpose_smul, transpose_one, one_pow,
          Matrix.mul_smul, Matrix.mul_one, smul_smul]
        exact congrArg (fun r : ℝ ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (by rw [← mul_pow]; norm_num)
      · omega
    have hsub_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((stableSystem i) ^ τ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((stableSystem i) ^ τ) =
        ((1 : ℝ) - (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) ^ τ) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hpow_eq, sub_smul, one_smul]
    rw [hsub_eq]; refine posDef_fin2_smul_one ?_
    have hbase_lt : (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) < 1 := by fin_cases i <;> norm_num
    have hbase_nn : 0 ≤ (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) := by fin_cases i <;> simp
    have hpow_lt : (if i = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ)) ^ τ < 1 :=
      pow_lt_one₀ hbase_nn hbase_lt (by omega)
    linarith
  have hlem1 : Lemma1Condition stableSystem 1 2 :=
    lemma1Condition_iff.mpr ⟨by norm_num, le_rfl, by norm_num, P₁, hP₁_pd, hP₁_step, hP₁_sw⟩
  have hlem2 : Lemma2Condition stableSystem 1 2 :=
    lemma2Condition_iff.mpr
      ⟨by norm_num, le_rfl, by norm_num, fun _ ↦ 1, fun _ ↦ posDef_fin2_one, hP₂_step⟩
  have hsw : SwitchedLyapunovCondition stableSystem :=
    switchedLyapunovCondition_iff.mpr
      ⟨by norm_num, fun _ ↦ 1, fun _ ↦ posDef_fin2_one, fun i _ ↦ stableSystem_step_posDef i⟩
  have harbB : ArbitraryMultiStepConditionB stableSystem 1 :=
    switchedLyapunovCondition_iff_arbitraryMultiStepConditionB_one.mp hsw
  have harbA : ArbitraryMultiStepConditionA stableSystem 1 :=
    arbitraryMultiStepConditionA_iff_B.mpr harbB
  exact ⟨hne01, hne0, hne1, hlem1, hlem2,
    lemma1_imp_conditionA_one hlem1, lemma2_imp_conditionB_one hlem2, lemma1 hlem1,
    harbA, harbB, hsw⟩

end NonVacuityWitness

end Papers.arxiv_2105_14113

end
