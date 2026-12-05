module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.MatrixForm

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Consistency Error, Discrete Gronwall Recursion, and Second-Order Convergence

Exact stage vectors `W^n`, local consistency error `E^n`, discrete error recurrences `\eqref{eq:zn}`
and `\eqref{eq:znexact}`, blockwise consistency bound `O(Δt^{\min(2 + k, q) + 1})`
(``), analytical linear recursion formula `\eqref{eq:analytics}`
(``), discrete Gronwall bound `gronwall_sum_bound`, and global second-order
convergence (``) from Schütz–Seal–Zeifang (*Parallel-in-time high-order
multiderivative IMEX solvers*, `arXiv:2101.07846v1`).

## Main declarations

- `solVec`, `exactVec`, `localError`, `solVec_succ_eq_of_isHBPCTrajectory`, `error_step_eq`,
  `error_eq_sum`: `Y^n`, `W^n`, `E^n`, `\eqref{eq:zn}`, and `\eqref{eq:znexact}`.
- `linear_recursion_formula`, `gronwall_sum_bound`, `sum_range_eq_add_Ico`, `sum_Ico_reflect_sub`,
  `sum_Ico_eq_sum_range_of_zero`: Lemma `` and discrete Gronwall inequality.
- `exists_localError_block_bound`: Lemma `` (`O(Δt^{\min(2 + k, 2(M + 1)) + 1})`).
- `exists_global_error_second_order`, `abs_hbpcApprox_sub_le_blockError`,
  `hbpcApprox_second_order`: Theorem `` (`O(Δt^2)` global convergence).

## Source correspondence

- `sec_convergence_analysis.tex`: `L83-111` (`solVec`, `exactVec`,
  `localError`, `error_step_eq`), `L115-125` (`exists_localError_block_bound`), `L127-144`
  (`error_eq_sum`), `L147-183` (`linear_recursion_formula`, `gronwall_sum_bound`), `L187-225`
  (`exists_global_error_second_order`, `hbpcApprox_second_order`).

## Formalization Notes

None.
-/

public section

open scoped NNReal ContDiff Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Trajectory Vectors, Exact Stage Vectors, and Error Recurrence -/

section ErrorRecurrence

/-- Trajectory vector `Y^n := stateVec (sol n)` in `sec_convergence_analysis.tex:6-27`. -/
def solVec {kmax M : ℕ} (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ) :
    Fin (kmax + 1) × Fin (M + 1) → ℝ := stateVec (sol n)

/-- Definitional unfolding of `solVec`. -/
lemma solVec_def {kmax M : ℕ} (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ) (n : ℕ) :
    solVec sol n = stateVec (sol n) := by rfl

@[simp, grind =] lemma solVec_apply {kmax M : ℕ} (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ)
    (n : ℕ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    solVec sol n (k, l) = sol n k l := by rw [solVec_def, stateVec_apply]

/-- Exact stage-value vector `W^n` (`W^0 = const w₀`, `W^{n+1}_{(k, l)} = w (t^n + c_l Δt)`) from
`sec_convergence_analysis.tex:83-94`. -/
def exactVec {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (dt w₀ : ℝ) (w : ℝ → ℝ) : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ
  | 0 => fun _ ↦ w₀
  | n + 1 => fun (_, l) ↦ w (timeNode dt n + T.nodes l * dt)

@[simp, grind =] lemma exactVec_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt w₀ : ℝ) (w : ℝ → ℝ) (p : Fin (kmax + 1) × Fin (M + 1)) :
    exactVec T kmax dt w₀ w 0 p = w₀ := by rfl

@[simp, grind =] lemma exactVec_succ {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt w₀ : ℝ) (w : ℝ → ℝ) (n : ℕ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    exactVec T kmax dt w₀ w (n + 1) (k, l) = w (timeNode dt n + T.nodes l * dt) := by rfl

/-- Local consistency error `E^n` (`E^0 = 0`, and `E^{n+1}` as in
`sec_convergence_analysis.tex:109-111`). -/
noncomputable def localError {M : ℕ} (ode : SplitODE ℝ)
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) (dt : ℝ)
    (W : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ
  | 0 => 0
  | n + 1 =>
    matA kmax M *ᵥ W n +
      dt • (matBE T kmax *ᵥ (ode.phiE ∘ W (n + 1)) + matBI T kmax *ᵥ (ode.phiI ∘ W (n + 1))) +
      (dt ^ 2 / 2) • (matTildeBE T kmax *ᵥ (ode.dPhie ∘ W (n + 1)) +
        matTildeBI T kmax *ᵥ (ode.dPhii ∘ W (n + 1))) - W (n + 1)

@[simp, grind =] lemma localError_zero {M : ℕ} (ode : SplitODE ℝ)
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) (dt : ℝ)
    (W : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) : localError ode T kmax dt W 0 = 0 := by rfl

lemma localError_succ {M : ℕ} (ode : SplitODE ℝ) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (W : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) (n : ℕ) :
    localError ode T kmax dt W (n + 1) =
      matA kmax M *ᵥ W n +
        dt • (matBE T kmax *ᵥ (ode.phiE ∘ W (n + 1)) + matBI T kmax *ᵥ (ode.phiI ∘ W (n + 1))) +
        (dt ^ 2 / 2) • (matTildeBE T kmax *ᵥ (ode.dPhie ∘ W (n + 1)) +
          matTildeBI T kmax *ᵥ (ode.dPhii ∘ W (n + 1))) - W (n + 1) := by rfl

/-- Any `IsHBPCTrajectory` satisfies the matrix recursion `Y^{n+1} = A Y^n + ...` when
`T.nodes 0 = 0`. -/
theorem solVec_succ_eq_of_isHBPCTrajectory {M : ℕ} {ode : SplitODE ℝ}
    {T : TwoDerivativeButcherTableau (M + 1)} (hc0 : T.nodes 0 = 0) {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ}
    (hsol : IsHBPCTrajectory ode T kmax dt sol) (n : ℕ) :
    solVec sol (n + 1) =
      matA kmax M *ᵥ solVec sol n +
        dt • (matBE T kmax *ᵥ (ode.phiE ∘ solVec sol (n + 1)) +
          matBI T kmax *ᵥ (ode.phiI ∘ solVec sol (n + 1))) +
        (dt ^ 2 / 2) • (matTildeBE T kmax *ᵥ (ode.dPhie ∘ solVec sol (n + 1)) +
          matTildeBI T kmax *ᵥ (ode.dPhii ∘ solVec sol (n + 1))) := by
  rw [isHBPCTrajectory_iff] at hsol
  have hstep := (isHBPCStep_iff_matrix_eq hc0).1 (hsol.2 n)
  have hA : matA kmax M *ᵥ stateVec (fun k _ ↦ sol n k (Fin.last M)) =
      matA kmax M *ᵥ solVec sol n := by ext ⟨k, l⟩; simp [solVec_apply]
  rwa [hA] at hstep

/-- Discrete error recurrence `\eqref{eq:zn}` (`Z^{n+1} = A Z^n + ... + E^{n+1}`). -/
theorem error_step_eq {M : ℕ} {ode : SplitODE ℝ}
    {T : TwoDerivativeButcherTableau (M + 1)} (hc0 : T.nodes 0 = 0) {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ}
    (hsol : IsHBPCTrajectory ode T kmax dt sol) (w : ℝ → ℝ) (n : ℕ) :
    let Y := solVec sol
    let W := exactVec T kmax dt ode.w0 w
    let Z := fun m ↦ Y m - W m
    Z (n + 1) =
      matA kmax M *ᵥ Z n +
        dt • matBE T kmax *ᵥ (ode.phiE ∘ Y (n + 1) - ode.phiE ∘ W (n + 1)) +
        dt • matBI T kmax *ᵥ (ode.phiI ∘ Y (n + 1) - ode.phiI ∘ W (n + 1)) +
        (dt ^ 2 / 2) • matTildeBE T kmax *ᵥ (ode.dPhie ∘ Y (n + 1) - ode.dPhie ∘ W (n + 1)) +
        (dt ^ 2 / 2) • matTildeBI T kmax *ᵥ (ode.dPhii ∘ Y (n + 1) - ode.dPhii ∘ W (n + 1)) +
        localError ode T kmax dt W (n + 1) := by
  intro Y W Z
  have hY := solVec_succ_eq_of_isHBPCTrajectory hc0 hsol n
  change Y (n + 1) = _ at hY; change Y (n + 1) - W (n + 1) = _
  rw [localError_succ]; conv_lhs => rw [hY]
  simp only [Z, Matrix.mulVec_sub, smul_add, smul_sub]; abel

/-- Unrolled explicit formula `\eqref{eq:znexact}` (`sec_convergence_analysis.tex:128-144`). -/
theorem error_eq_sum {M : ℕ} {ode : SplitODE ℝ}
    {T : TwoDerivativeButcherTableau (M + 1)} (hc0 : T.nodes 0 = 0) {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ}
    (hsol : IsHBPCTrajectory ode T kmax dt sol) (w : ℝ → ℝ) (n : ℕ) :
    let Y := solVec sol
    let W := exactVec T kmax dt ode.w0 w
    let Z := fun m ↦ Y m - W m
    Z n =
      dt • (∑ j ∈ Finset.range n,
          (matA kmax M ^ j * matBE T kmax) *ᵥ (ode.phiE ∘ Y (n - j) - ode.phiE ∘ W (n - j))) +
        dt • (∑ j ∈ Finset.range n,
          (matA kmax M ^ j * matBI T kmax) *ᵥ (ode.phiI ∘ Y (n - j) - ode.phiI ∘ W (n - j))) +
        (dt ^ 2 / 2) • (∑ j ∈ Finset.range n,
          (matA kmax M ^ j * matTildeBE T kmax) *ᵥ
            (ode.dPhie ∘ Y (n - j) - ode.dPhie ∘ W (n - j))) +
        (dt ^ 2 / 2) • (∑ j ∈ Finset.range n,
          (matA kmax M ^ j * matTildeBI T kmax) *ᵥ
            (ode.dPhii ∘ Y (n - j) - ode.dPhii ∘ W (n - j))) +
        ∑ j ∈ Finset.range n, matA kmax M ^ j *ᵥ localError ode T kmax dt W (n - j) := by
  intro Y W Z
  induction n with
  | zero =>
    ext ⟨k, l⟩; rw [isHBPCTrajectory_iff] at hsol; simp [Z, Y, W, solVec_apply, hsol.1]
  | succ n ih =>
    have hstep : Z (n + 1) = matA kmax M *ᵥ Z n +
        dt • matBE T kmax *ᵥ (ode.phiE ∘ Y (n + 1) - ode.phiE ∘ W (n + 1)) +
        dt • matBI T kmax *ᵥ (ode.phiI ∘ Y (n + 1) - ode.phiI ∘ W (n + 1)) +
        (dt ^ 2 / 2) • matTildeBE T kmax *ᵥ (ode.dPhie ∘ Y (n + 1) - ode.dPhie ∘ W (n + 1)) +
        (dt ^ 2 / 2) • matTildeBI T kmax *ᵥ (ode.dPhii ∘ Y (n + 1) - ode.dPhii ∘ W (n + 1)) +
        localError ode T kmax dt W (n + 1) := error_step_eq hc0 hsol w n
    rw [hstep, ih]
    have hmul (B : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ)
        (g : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) :
        matA kmax M *ᵥ (∑ j ∈ Finset.range n, (matA kmax M ^ j * B) *ᵥ g (n - j)) =
          ∑ j ∈ Finset.range n, (matA kmax M ^ (j + 1) * B) *ᵥ g ((n + 1) - (j + 1)) := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', ← Nat.succ_sub_succ]
    have hsp (B : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ)
        (g : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) :
        ∑ j ∈ Finset.range (n + 1), (matA kmax M ^ j * B) *ᵥ g (n + 1 - j) =
          B *ᵥ g (n + 1) +
            ∑ j ∈ Finset.range n, (matA kmax M ^ (j + 1) * B) *ᵥ g (n + 1 - (j + 1)) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hAE : matA kmax M *ᵥ
          (∑ j ∈ Finset.range n, matA kmax M ^ j *ᵥ localError ode T kmax dt W (n - j)) =
        ∑ j ∈ Finset.range n,
          matA kmax M ^ (j + 1) *ᵥ localError ode T kmax dt W (n + 1 - (j + 1)) := by
      simpa only [Matrix.mul_one] using hmul 1 (localError ode T kmax dt W)
    have hspE : ∑ j ∈ Finset.range (n + 1),
          matA kmax M ^ j *ᵥ localError ode T kmax dt W (n + 1 - j) =
        localError ode T kmax dt W (n + 1) + ∑ j ∈ Finset.range n,
          matA kmax M ^ (j + 1) *ᵥ localError ode T kmax dt W (n + 1 - (j + 1)) := by
      simpa only [Matrix.mul_one, Matrix.one_mulVec] using hsp 1 (localError ode T kmax dt W)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    simp_rw [Matrix.mulVec_smul]
    rw [hmul (matBE T kmax) (fun m ↦ ode.phiE ∘ Y m - ode.phiE ∘ W m),
      hmul (matBI T kmax) (fun m ↦ ode.phiI ∘ Y m - ode.phiI ∘ W m),
      hmul (matTildeBE T kmax) (fun m ↦ ode.dPhie ∘ Y m - ode.dPhie ∘ W m),
      hmul (matTildeBI T kmax) (fun m ↦ ode.dPhii ∘ Y m - ode.dPhii ∘ W m), hAE,
      hsp (matBE T kmax) (fun m ↦ ode.phiE ∘ Y m - ode.phiE ∘ W m),
      hsp (matBI T kmax) (fun m ↦ ode.phiI ∘ Y m - ode.phiI ∘ W m),
      hsp (matTildeBE T kmax) (fun m ↦ ode.dPhie ∘ Y m - ode.dPhie ∘ W m),
      hsp (matTildeBI T kmax) (fun m ↦ ode.dPhii ∘ Y m - ode.dPhii ∘ W m), hspE,
      smul_add, smul_add, smul_add, smul_add]
    abel

end ErrorRecurrence

/-! ### Linear Recursion Lemma (``) and Discrete Gronwall Inequality -/

section LinearRecursion

/-- Split `∑ j ∈ Finset.range n, g j` at `j = 0` when `1 ≤ n`. -/
theorem sum_range_eq_add_Ico {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n) (g : ℕ → M) :
    ∑ j ∈ Finset.range n, g j = g 0 + ∑ j ∈ Finset.Ico 1 n, g j := by
  rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]

/-- Index reflection `j ↦ n - j` on `Finset.Ico 1 n`. -/
theorem sum_Ico_reflect_sub {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Ico 1 n, f (n - j) = ∑ i ∈ Finset.Ico 1 n, f i := by
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    exact ⟨n - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

/-- When `f 0 = 0`, summing over `Finset.Ico 1 n` equals summing over `Finset.range n`. -/
theorem sum_Ico_eq_sum_range_of_zero {M : Type*} [AddCommMonoid M] {f : ℕ → M} (hf0 : f 0 = 0)
    (n : ℕ) : ∑ i ∈ Finset.Ico 1 n, f i = ∑ i ∈ Finset.range n, f i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sum_range_eq_add_Ico hn, hf0, zero_add]

/-- Analytical solution formula (`\eqref{eq:analytics}`) to the linear recursion
`x n = α * ∑ i < n, x i + β n` (``), valid for all `α : ℝ` including `α = 0`. -/
theorem linear_recursion_formula {α : ℝ} {x β : ℕ → ℝ}
    (hx : ∀ n : ℕ, 1 ≤ n → x n = α * (∑ i ∈ Finset.range n, x i) + β n) :
    ∀ n : ℕ, 1 ≤ n →
      x n = α * (α + 1) ^ (n - 1) * x 0 +
        (∑ j ∈ Finset.Ico 1 n, β j * α * (1 + α) ^ (n - j - 1)) + β n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [hx 1 le_rfl]
  | succ k hk ih =>
    have hsum : x (k + 1) = (1 + α) * x k - β k + β (k + 1) := by
      have hk1 := hx (k + 1) (Nat.le_succ_of_le hk)
      rw [Finset.sum_range_succ, mul_add] at hk1; linarith [hx k hk]
    rw [hsum, ih, Finset.sum_Ico_succ_top hk]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one]
    have hmul_sum :
        (1 + α) * ∑ j ∈ Finset.Ico 1 k, β j * α * (1 + α) ^ (k - j - 1) =
          ∑ j ∈ Finset.Ico 1 k, β j * α * (1 + α) ^ (k + 1 - j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hexp : k + 1 - j - 1 = (k - j - 1) + 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      rw [hexp, pow_succ]; ring
    have hksub : (k + 1 - 1 : ℕ) = (k - 1) + 1 := by omega
    rw [hksub, pow_succ]; linear_combination hmul_sum

private def gronwallMajorant (α B : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => B
  | k + 2 => (1 + α) * gronwallMajorant α B (k + 1)

private lemma gronwallMajorant_rec (α B : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      gronwallMajorant α B n = α * (∑ i ∈ Finset.range n, gronwallMajorant α B i) + B := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [gronwallMajorant]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Finset.sum_range_succ, mul_add]
    have hstep : gronwallMajorant α B (m + 2) = (1 + α) * gronwallMajorant α B (m + 1) := rfl
    linarith [ih, hstep]

private lemma sum_const_mul_pow_Ico (α B : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      (∑ j ∈ Finset.Ico 1 n, B * α * (1 + α) ^ (n - j - 1)) + B = B * (1 + α) ^ (n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hcongr : ∑ j ∈ Finset.Ico 1 k, (1 + α) * (B * α * (1 + α) ^ (k - j - 1)) =
        ∑ j ∈ Finset.Ico 1 k, B * α * (1 + α) ^ (k + 1 - j - 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hexp : k + 1 - j - 1 = (k - j - 1) + 1 := by have := (Finset.mem_Ico.mp hj).2; omega
        rw [hexp, pow_succ]; ring
    have hksub : (k + 1 - 1 : ℕ) = (k - 1) + 1 := by omega
    rw [Finset.sum_Ico_succ_top hk, ← hcongr, ← Finset.mul_sum, hksub, pow_succ]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero]
    linear_combination (1 + α) * ih

/-- Discrete Gronwall inequality derived from `linear_recursion_formula`: if `x 0 ≤ 0`, `0 ≤ α`,
`0 ≤ B`, and `x n ≤ α * (∑ i < n, x i) + B` for `1 ≤ n ≤ N`, then `x n ≤ B * (1 + α) ^ (n - 1)`
for `1 ≤ n ≤ N` and `x n ≤ B * exp(N * α)` for all `n ≤ N`. -/
theorem gronwall_sum_bound {x : ℕ → ℝ} {α B : ℝ} {N : ℕ}
    (hx0 : x 0 ≤ 0) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hstep : ∀ n : ℕ, 1 ≤ n → n ≤ N → x n ≤ α * (∑ i ∈ Finset.range n, x i) + B) :
    (∀ n : ℕ, 1 ≤ n → n ≤ N → x n ≤ B * (1 + α) ^ (n - 1)) ∧
      ∀ n : ℕ, n ≤ N → x n ≤ B * Real.exp ((N : ℝ) * α) := by
  let y := gronwallMajorant α B
  have hle : ∀ n : ℕ, n ≤ N → x n ≤ y n := fun n hn ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simpa [y, gronwallMajorant] using hx0
      · exact (hstep n hn_pos hn).trans ((add_le_add (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ ih i (Finset.mem_range.mp hi)
            ((Finset.mem_range.mp hi).le.trans hn)) hα) le_rfl).trans_eq
          (gronwallMajorant_rec α B n hn_pos).symm)
  have hpow : ∀ n : ℕ, 1 ≤ n → n ≤ N → x n ≤ B * (1 + α) ^ (n - 1) := fun n hn1 hnN ↦ by
    have hlin := linear_recursion_formula (β := fun _ ↦ B) (gronwallMajorant_rec α B) n hn1
    simp only [gronwallMajorant, mul_zero, zero_add] at hlin
    exact (hle n hnN).trans_eq (hlin.trans (sum_const_mul_pow_Ico α B n hn1))
  refine ⟨hpow, fun n hnN ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact hx0.trans (mul_nonneg hB (Real.exp_nonneg _))
  · refine (hpow n hn_pos hnN).trans (mul_le_mul_of_nonneg_left ?_ hB)
    calc (1 + α) ^ (n - 1)
        ≤ (Real.exp α) ^ (n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * α) := (Real.exp_nat_mul α (n - 1)).symm
      _ ≤ Real.exp ((N : ℝ) * α) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) hα)

end LinearRecursion

/-! ### Blockwise Local Consistency Error (``) -/

section LocalConsistencyError

private lemma mvt_zero_bound {g g' : ℝ → ℝ} {τ K : ℝ} (hτ : 0 ≤ τ) (hg0 : g 0 = 0)
    (hderiv : ∀ s ∈ Set.Icc 0 τ, HasDerivAt g (g' s) s)
    (hbnd : ∀ s ∈ Set.Icc 0 τ, |g' s| ≤ K) : |g τ| ≤ K * τ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc 0 τ) (f := g) (f' := g') (C := K)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hbnd s hs)
    (convex_Icc 0 τ) ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩
  simpa only [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hτ] using h

private lemma hasDerivAt_lin_sub {f : ℝ → ℝ} {f' a b s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u ↦ f u - a - u * b) (f' - b) s := by
  have h := (hf.sub_const a).sub ((hasDerivAt_id s).mul_const b)
  rw [one_mul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_quad_sub {f : ℝ → ℝ} {f' a b c s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u ↦ f u - a - u * b - u ^ 2 / 2 * c) (f' - b - s * c) s := by
  have h := (hasDerivAt_lin_sub (a := a) (b := b) hf).sub
    (((hasDerivAt_pow 2 s).div_const 2).mul_const c)
  have heq : f' - b - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 * c = f' - b - s * c := by push_cast; ring
  rw [heq] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma predictor_taylor_bound {ode : SplitODE ℝ} {L_I L_E L_dI L_dE : ℝ≥0}
    (hI_cd : ContDiff ℝ ∞ ode.phiI) (hE_cd : ContDiff ℝ ∞ ode.phiE)
    (hdI_lip : LipschitzWith L_dI ode.dPhii) (hdE_lip : LipschitzWith L_dE ode.dPhie)
    (hΦ : LipschitzWith (L_I + L_E) ode.phi) {M₁ t₀ τ : ℝ} (hM₁ : 0 ≤ M₁) (hτ : 0 ≤ τ)
    (hphi_le : ∀ s ∈ Set.Icc 0 τ, |ode.phi (ode.exactSol hΦ (t₀ + s))| ≤ M₁) :
    let wStar := ode.exactSol hΦ
    |(wStar t₀ + τ * (ode.phiE (wStar t₀) + ode.phiI (wStar (t₀ + τ))) +
        (τ ^ 2 / 2) * (ode.dPhie (wStar t₀) - ode.dPhii (wStar (t₀ + τ))) - wStar (t₀ + τ))| ≤
      ((5 / 2 * (L_dI : ℝ) + (L_dE : ℝ)) * M₁) * τ ^ 3 := by
  intro wStar
  let wShift : ℝ → ℝ := fun r ↦ wStar (t₀ + r)
  have hdiffI : Differentiable ℝ ode.phiI := hI_cd.differentiable (by simp)
  have hdiffE : Differentiable ℝ ode.phiE := hE_cd.differentiable (by simp)
  have hdot_lip : LipschitzWith (L_dI + L_dE) ode.dotPhi := lipschitzWith_dotPhi hdI_lip hdE_lip
  have hderiv_w (s : ℝ) : HasDerivAt wShift (ode.phi (wShift s)) s := by
    have h1 := (hasDerivAt_exactSol ode hΦ (t₀ + s)).comp s ((hasDerivAt_id s).const_add t₀)
    change HasDerivAt (wStar ∘ HAdd.hAdd t₀) (ode.phi (ode.exactSol hΦ (t₀ + s)) * 1) s at h1
    rwa [(rfl : wStar ∘ HAdd.hAdd t₀ = wShift), mul_one] at h1
  have hderiv_phiI (s : ℝ) :
      HasDerivAt (fun r ↦ ode.phiI (wShift r)) (ode.dPhii (wShift s)) s :=
    hasDerivWithinAt_univ.mp
      (hasDerivWithinAt_comp_phiI ode (hdiffI _) (hasDerivWithinAt_univ.mpr (hderiv_w s)))
  have hderiv_phi (s : ℝ) :
      HasDerivAt (fun r ↦ ode.phi (wShift r)) (ode.dotPhi (wShift s)) s := by
    have hE' := hasDerivWithinAt_univ.mp
      (hasDerivWithinAt_comp_phiE ode (hdiffE _) (hasDerivWithinAt_univ.mpr (hderiv_w s)))
    have hadd := (hderiv_phiI s).add hE'
    rw [(ode.dotPhi_apply (wShift s)).symm] at hadd
    exact hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp only [Pi.add_apply, SplitODE.phi_apply])
  have hw_lip : ∀ s ∈ Set.Icc 0 τ, |wStar (t₀ + s) - wStar t₀| ≤ M₁ * s := fun s hs ↦ by
    simpa only [wShift, add_zero] using mvt_zero_bound hs.1 (by simp)
      (fun r _ ↦ (hderiv_w r).sub_const (wShift 0))
      (fun r hr ↦ hphi_le r ⟨hr.1, hr.2.trans hs.2⟩)
  have hdI_diff : ∀ s ∈ Set.Icc 0 τ,
      |ode.dPhii (wStar (t₀ + s)) - ode.dPhii (wStar t₀)| ≤ (L_dI : ℝ) * M₁ * s := fun s hs ↦
    ((by simpa [Real.dist_eq] using hdI_lip.dist_le_mul (wStar (t₀ + s)) (wStar t₀) :
        |ode.dPhii (wStar (t₀ + s)) - ode.dPhii (wStar t₀)| ≤ _).trans
      (mul_le_mul_of_nonneg_left (hw_lip s hs) L_dI.coe_nonneg)).trans_eq (by ring)
  have hdot_diff : ∀ s ∈ Set.Icc 0 τ,
      |ode.dotPhi (wStar (t₀ + s)) - ode.dotPhi (wStar t₀)| ≤
        ((L_dI : ℝ) + (L_dE : ℝ)) * M₁ * s := fun s hs ↦
    ((by simpa [Real.dist_eq, NNReal.coe_add] using
          hdot_lip.dist_le_mul (wStar (t₀ + s)) (wStar t₀) :
        |ode.dotPhi (wStar (t₀ + s)) - ode.dotPhi (wStar t₀)| ≤ _).trans
      (mul_le_mul_of_nonneg_left (hw_lip s hs) (by positivity))).trans_eq (by ring)
  let g₁ : ℝ → ℝ := fun s ↦ ode.phi (wShift s) - ode.phi (wShift 0) - s * ode.dotPhi (wShift 0)
  have hg₁_bnd : ∀ s ∈ Set.Icc 0 τ, |g₁ s| ≤ ((L_dI : ℝ) + (L_dE : ℝ)) * M₁ * s ^ 2 := fun s hs ↦
    (mvt_zero_bound hs.1 (by simp) (fun r _ ↦ hasDerivAt_lin_sub (hderiv_phi r))
      (fun r hr ↦ by
        simpa only [wShift, add_zero] using (hdot_diff r ⟨hr.1, hr.2.trans hs.2⟩).trans
          (mul_le_mul_of_nonneg_left hr.2 (by positivity)))).trans_eq (by ring)
  let g : ℝ → ℝ := fun s ↦
    wShift s - wShift 0 - s * ode.phi (wShift 0) - s ^ 2 / 2 * ode.dotPhi (wShift 0)
  have hg_bnd : |g τ| ≤ ((L_dI : ℝ) + (L_dE : ℝ)) * M₁ * τ ^ 3 :=
    (mvt_zero_bound hτ (by simp) (fun s _ ↦ hasDerivAt_quad_sub (hderiv_w s))
      (fun s hs ↦ (hg₁_bnd s hs).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2)
          (by positivity)))).trans_eq (by ring)
  let h : ℝ → ℝ := fun s ↦ ode.phiI (wShift s) - ode.phiI (wShift 0) - s * ode.dPhii (wShift 0)
  have hh_bnd : |h τ| ≤ (L_dI : ℝ) * M₁ * τ ^ 2 :=
    (mvt_zero_bound hτ (by simp) (fun s _ ↦ hasDerivAt_lin_sub (hderiv_phiI s))
      (fun s hs ↦ by
        simpa only [wShift, add_zero] using (hdI_diff s hs).trans
          (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg L_dI.coe_nonneg hM₁)))).trans_eq (by ring)
  have halg :
      wStar t₀ + τ * (ode.phiE (wStar t₀) + ode.phiI (wStar (t₀ + τ))) +
          (τ ^ 2 / 2) * (ode.dPhie (wStar t₀) - ode.dPhii (wStar (t₀ + τ))) - wStar (t₀ + τ) =
        -g τ + τ * h τ - (τ ^ 2 / 2) * (ode.dPhii (wStar (t₀ + τ)) - ode.dPhii (wStar t₀)) := by
    dsimp only [g, h, wShift]; simp only [add_zero, SplitODE.phi_apply, SplitODE.dotPhi_apply]; ring
  rw [halg]
  have htri1 :
      |-g τ + τ * h τ - (τ ^ 2 / 2) * (ode.dPhii (wStar (t₀ + τ)) - ode.dPhii (wStar t₀))| ≤
        |g τ| + |τ * h τ| +
          |(τ ^ 2 / 2) * (ode.dPhii (wStar (t₀ + τ)) - ode.dPhii (wStar t₀))| :=
    (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using abs_add_le (-g τ) (τ * h τ))
      le_rfl)
  have h2 : |τ * h τ| ≤ (L_dI : ℝ) * M₁ * τ ^ 3 := by
    rw [abs_mul, abs_of_nonneg hτ]; exact (mul_le_mul_of_nonneg_left hh_bnd hτ).trans_eq (by ring)
  have h3 : |(τ ^ 2 / 2) * (ode.dPhii (wStar (t₀ + τ)) - ode.dPhii (wStar t₀))| ≤
      ((L_dI : ℝ) * M₁ / 2) * τ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 / 2)]
    exact (mul_le_mul_of_nonneg_left (hdI_diff τ ⟨hτ, le_rfl⟩) (by positivity)).trans_eq (by ring)
  linarith

/-- Lemma `` (`sec_convergence_analysis.tex:115-125`): for the `(M + 1)`-stage
equidistant Hermite–Birkhoff collocation tableau (`q = 2 * (M + 1)`, `M ≥ 1`), block `k` of the
local consistency error `E^{n+1}` satisfies `E^{n+1, [k]} = O(Δt^{\min(2 + k, q) + 1})` uniformly
over `0 < N` and `n + 1 ≤ N`. -/
theorem exists_localError_block_bound (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M : ℕ} (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C : ℝ, 0 < C ∧ ∀ {N n : ℕ}, 0 < N → n + 1 ≤ N →
      ∀ k : Fin (kmax + 1),
        blockError (localError ode T kmax (stepSize ode.tend N)
          (exactVec T kmax (stepSize ode.tend N) ode.w0 w) (n + 1)) k ≤
          C * (stepSize ode.tend N) ^ (min (2 + k.1) (2 * (M + 1)) + 1) := by
  intro T
  rcases isSmoothLipschitz_iff.mp hreg with ⟨hI_cd, hE_cd, hI_lip, hE_lip, hdI_lip, hdE_lip⟩
  let hΦ := lipschitzWith_phi hI_lip hE_lip
  let wStar := ode.exactSol hΦ
  have hwStar_cd : ContDiff ℝ ∞ wStar := contDiff_exactSol ode hΦ hI_cd hE_cd
  have hw_eq : ∀ t ∈ Set.Icc 0 ode.tend, w t = wStar t := eq_exactSol_on_Icc ode hΦ hw htend.le
  have hprops := equidistant_hermiteBirkhoff_properties hM
  have hc0 : T.nodes 0 = 0 := hprops.2.2.2.1.1
  have hunit : T.IsInUnitInterval := hprops.2.2.2.2
  have hlast : T.nodes (Fin.last M) = 1 :=
    (TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply _ _).trans
      (Quadrature.equidistantUnitNodes_last (by omega))
  let fStar : ℝ → ℝ := fun τ ↦ ode.phi (wStar τ)
  have hfStar_cd : ContDiff ℝ ∞ fStar := (contDiff_phi hI_cd hE_cd).comp hwStar_cd
  obtain ⟨M₁', hM₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 ode.tend) hfStar_cd.continuous.continuousOn
  let M₁ : ℝ := max M₁' 0
  have hM₁ : ∀ t ∈ Set.Icc 0 ode.tend, |fStar t| ≤ M₁ := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using (hM₁' t ht).trans (le_max_left _ _)
  let q := 2 * (M + 1)
  obtain ⟨Bq', hBq'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 ode.tend) (hfStar_cd.continuous_iteratedDeriv q (by simp)).continuousOn
  let Bq : ℝ := max Bq' 0
  have hBq : ∀ t ∈ Set.Icc 0 ode.tend, ‖iteratedDeriv q fStar t‖ ≤ Bq := fun t ht ↦
    (hBq' t ht).trans (le_max_left _ _)
  let C₀ : ℝ := (5 / 2 * (L_dI : ℝ) + (L_dE : ℝ)) * M₁
  let CQ : ℝ := (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
    ((q.factorial : ℕ) : ℝ) * Bq
  let C : ℝ := max C₀ (CQ * max 1 ode.tend ^ q) + 1
  have hC₀_nonneg : 0 ≤ C₀ := by have : 0 ≤ M₁ := le_max_right _ _; positivity
  have hCQ_nonneg : 0 ≤ CQ := by
    have hr1 :=
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix1_le_rowSumNorm1 0)
    have hr2 :=
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix2_le_rowSumNorm2 0)
    have : 0 ≤ Bq := le_max_right _ _; positivity
  refine ⟨C, by positivity, fun {N n} hN hn k ↦ ?_⟩
  let dt := stepSize ode.tend N
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_tend : dt ≤ max 1 ode.tend := by
    dsimp only [dt]; rw [stepSize_apply]
    exact (div_le_self htend.le (Nat.one_le_cast.mpr hN)).trans (le_max_right _ _)
  have hW_eq : ∀ m : ℕ, m ≤ N →
      exactVec T kmax dt ode.w0 w m = exactVec T kmax dt ode.w0 wStar m := fun m hm ↦ by
    rcases m with _ | r
    · rfl
    · ext ⟨k', l⟩; simp only [exactVec_succ]
      exact hw_eq _ (step_Icc_subset_Icc htend.le hN hm
        ⟨by nlinarith [(hunit l).1], by nlinarith [(hunit l).2]⟩)
  rw [localError_succ, hW_eq n (Nat.le_of_succ_le hn), hW_eq (n + 1) hn, ← localError_succ]
  let WStar := exactVec T kmax dt ode.w0 wStar
  have hAW : ∀ (k' : Fin (kmax + 1)) (l : Fin (M + 1)),
      (matA kmax M *ᵥ WStar n) (k', l) = wStar (timeNode dt n) := fun k' l ↦ by
    rw [matA_mulVec_apply]
    rcases n with _ | r
    · simp [WStar, wStar, timeNode_apply]
    · simp [WStar, exactVec_succ, hlast, timeNode_apply, add_mul]
  rw [blockError_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  rw [Real.norm_eq_abs]
  let t₀ := timeNode dt n
  have hsub_Icc : Set.Icc t₀ (t₀ + dt) ⊆ Set.Icc 0 ode.tend :=
    step_Icc_subset_Icc htend.le hN hn
  induction k using Fin.cases with
  | zero =>
    have hr3 : min (2 + (0 : Fin (kmax + 1)).1) q + 1 = 3 := by
      change min 2 (2 * (M + 1)) + 1 = 3; omega
    rw [hr3]
    let τ := T.nodes l * dt
    have hτ0 : 0 ≤ τ := mul_nonneg (hunit l).1 hdt_pos.le
    have hW00 : WStar (n + 1) (0, 0) = wStar t₀ := by simp [WStar, t₀, hc0]
    have hexpand : localError ode T kmax dt WStar (n + 1) (0, l) =
        wStar t₀ + τ * (ode.phiE (wStar t₀) + ode.phiI (wStar (t₀ + τ))) +
          (τ ^ 2 / 2) * (ode.dPhie (wStar t₀) - ode.dPhii (wStar (t₀ + τ))) - wStar (t₀ + τ) := by
      rw [localError_succ]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAW,
        matBE_mulVec_zero, matBI_mulVec_zero, matTildeBE_mulVec_zero, matTildeBI_mulVec_zero,
        Function.comp_apply, hW00, WStar, exactVec_succ, t₀, τ]
      ring
    rw [hexpand]
    have htaylor := predictor_taylor_bound hI_cd hE_cd hdI_lip hdE_lip hΦ (le_max_right _ _) hτ0
      (fun s hs ↦ hM₁ (t₀ + s) (hsub_Icc ⟨by linarith [hs.1], by nlinarith [hs.2, (hunit l).2]⟩))
    have hC₀_le : C₀ ≤ C := (le_max_left _ _).trans (by linarith)
    exact htaylor.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hτ0 (by nlinarith [(hunit l).2]) 3) hC₀_nonneg).trans
      (mul_le_mul_of_nonneg_right hC₀_le (by positivity)))
  | succ m =>
    by_cases hl : l = 0
    · subst hl
      have hzero : localError ode T kmax dt WStar (n + 1) (m.succ, 0) = 0 := by
        rw [localError_succ]; simp [hAW, WStar, hc0]
      rw [hzero, abs_zero]; positivity
    · have hexpand : localError ode T kmax dt WStar (n + 1) (m.succ, l) =
          rkQuad T dt (fun j ↦ ode.phi (wStar (t₀ + dt * T.nodes j)))
            (fun j ↦ ode.dotPhi (wStar (t₀ + dt * T.nodes j))) l -
          (∫ t in t₀..(t₀ + dt * T.nodes l), ode.phi (wStar t)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ hasDerivAt_exactSol ode hΦ x)
            (hfStar_cd.continuous.intervalIntegrable _ _), localError_succ]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAW,
          matBE_mulVec_succ_ne_zero _ _ _ _ hl, matBI_mulVec_succ_ne_zero _ _ _ _ hl,
          matTildeBE_mulVec_succ_ne_zero _ _ _ _ hl, matTildeBI_mulVec_succ_ne_zero _ _ _ _ hl,
          Function.comp_apply, rkQuad_apply, WStar, exactVec_succ, t₀, SplitODE.phi_apply,
          SplitODE.dotPhi_apply, mul_comm (T.nodes _) dt, mul_add, Finset.sum_add_distrib]
        ring
      rw [hexpand, ← Real.norm_eq_abs, norm_sub_rev]
      have hq_le : ((2 * (M + 1) : ℕ) : ℕ∞ω) ≤ ∞ :=
        WithTop.coe_le_coe.mpr (le_top : ((2 * (M + 1) : ℕ) : ℕ∞) ≤ ⊤)
      have hquad := norm_integral_sub_rkQuad_hermiteBirkhoff ode M (t₀ := t₀) (dt := dt) (B := Bq)
        hdt_pos hI_cd hE_cd (w := wStar) ((hwStar_cd.of_le hq_le).contDiffOn)
        (fun t _ ↦ (hasDerivAt_exactSol ode hΦ t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
            (hfStar_cd.contDiffAt.of_le hq_le) ht]
          exact hBq t (hsub_Icc ht)) l
      dsimp only at hquad
      let r' := min (2 + (m.succ).1) q
      have hexp : q + 1 = (q - r') + (r' + 1) := by have : r' ≤ q := min_le_right _ _; omega
      have hpow_le : dt ^ (q - r') ≤ max 1 ode.tend ^ q :=
        (pow_le_pow_left₀ hdt_pos.le hdt_le_tend _).trans
          (pow_le_pow_right₀ (le_max_left 1 ode.tend) (by omega))
      have hCQ_le : CQ * max 1 ode.tend ^ q ≤ C := (le_max_right _ _).trans (by linarith)
      refine hquad.trans ?_
      change CQ * dt ^ (q + 1) ≤ C * dt ^ (r' + 1)
      rw [hexp, pow_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCQ_nonneg)
        (by positivity)).trans (mul_le_mul_of_nonneg_right hCQ_le (by positivity))

end LocalConsistencyError

/-! ### Global Second-Order Convergence (``) -/

section SecondOrderConvergence

private lemma norm_comp_sub_le {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (u v : ι → ℝ) :
    ‖f ∘ u - f ∘ v‖ ≤ (L : ℝ) * ‖u - v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _))).2 fun i ↦ ?_
  have hi : ‖f (u i) - f (v i)‖ ≤ (L : ℝ) * ‖u i - v i‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (u i) (v i)
  exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) i) L.coe_nonneg)

private lemma norm_add5_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- Theorem `` (`sec_convergence_analysis.tex:187-225`): for `Δt`
sufficiently small and Assumption `` (`IsSmoothLipschitz`), Algorithm 1
with the `(M + 1)`-stage equidistant Hermite–Birkhoff collocation tableau (`M ≥ 1`) satisfies
`‖Y^n - W^n‖ ≤ C * Δt^2` uniformly for all `n ≤ N`. -/
theorem exists_global_error_second_order (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M : ℕ} (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsHBPCTrajectory ode T kmax (stepSize ode.tend N) sol →
        ∀ n : ℕ, n ≤ N →
          ‖solVec sol n - exactVec T kmax (stepSize ode.tend N) ode.w0 w n‖ ≤
            C * (stepSize ode.tend N) ^ 2 := by
  intro T
  rcases isSmoothLipschitz_iff.mp hreg with ⟨_, _, hI_lip, hE_lip, hdI_lip, hdE_lip⟩
  have hc0 : T.nodes 0 = 0 := (equidistant_hermiteBirkhoff_properties hM).2.2.2.1.1
  obtain ⟨CB', hCB'⟩ := exists_norm_matA_pow_mul_matB_le T kmax
  let CB : ℝ := max CB' 0
  have hCB_nonneg : 0 ≤ CB := le_max_right _ _
  obtain ⟨CE, hCE_pos, hCE⟩ := exists_localError_block_bound ode htend hreg hM kmax hw
  let C₁ : ℝ := CB * ((L_E : ℝ) + (L_I : ℝ) + (L_dE : ℝ) + (L_dI : ℝ)) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let dt₀ : ℝ := min 1 (1 / (2 * C₁))
  let C : ℝ := 2 * CE * ode.tend * Real.exp (2 * C₁ * ode.tend)
  refine ⟨C, dt₀, by positivity, lt_min zero_lt_one (by positivity),
    fun {N sol} hN hdt_le hsol ↦ ?_⟩
  let dt := stepSize ode.tend N
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hC₁_dt : C₁ * dt ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hdt_le.trans (min_le_right _ _))
      hC₁_pos.le).trans_eq (by field_simp)
  have hNdt : (N : ℝ) * dt = ode.tend := by
    dsimp only [dt]; rw [stepSize_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  let Y := solVec sol
  let W := exactVec T kmax dt ode.w0 w
  let Z := fun m ↦ Y m - W m
  have hZ0 : ‖Z 0‖ = 0 := by
    have h0 : Z 0 = 0 := by
      ext ⟨k, l⟩; rw [isHBPCTrajectory_iff] at hsol; simp [Z, Y, W, solVec_apply, hsol.1]
    rw [h0, norm_zero]
  have hloc_norm : ∀ m : ℕ, 1 ≤ m → m ≤ N → ‖localError ode T kmax dt W m‖ ≤ CE * dt ^ 3 := by
    intro m hm1 hmN
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact norm_le_of_forall_blockError_le _ (by positivity) fun k ↦
      (hCE hN hmN k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)) hCE_pos.le)
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ‖Z m‖ ≤ (2 * C₁ * dt) * (∑ i ∈ Finset.range m, ‖Z i‖) + (2 * CE * ode.tend) * dt ^ 2 := by
    intro m hm1 hmN
    let S := ∑ j ∈ Finset.range m, ‖Z (m - j)‖
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hmat_term (B : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ)
        (hB : ∀ j, ‖matA kmax M ^ j * B‖ ≤ CB) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
        ‖∑ j ∈ Finset.range m, (matA kmax M ^ j * B) *ᵥ (f ∘ Y (m - j) - f ∘ W (m - j))‖ ≤
          CB * (L : ℝ) * S := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul (hB j) (norm_comp_sub_le hf (Y (m - j)) (W (m - j)))
            (norm_nonneg _) hCB_nonneg))).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    have hBE := mul_le_mul_of_nonneg_left
      (hmat_term (matBE T kmax) (fun j ↦ (hCB' j).1.trans (le_max_left _ _)) hE_lip) hdt_pos.le
    have hBI := mul_le_mul_of_nonneg_left
      (hmat_term (matBI T kmax) (fun j ↦ (hCB' j).2.1.trans (le_max_left _ _)) hI_lip) hdt_pos.le
    have hdt2 : dt ^ 2 / 2 ≤ dt := by nlinarith
    have htBE := (mul_le_mul_of_nonneg_left
      (hmat_term (matTildeBE T kmax) (fun j ↦ (hCB' j).2.2.1.trans (le_max_left _ _)) hdE_lip)
      (by positivity : 0 ≤ dt ^ 2 / 2)).trans (mul_le_mul_of_nonneg_right hdt2 (by positivity))
    have htBI := (mul_le_mul_of_nonneg_left
      (hmat_term (matTildeBI T kmax) (fun j ↦ (hCB' j).2.2.2.trans (le_max_left _ _)) hdI_lip)
      (by positivity : 0 ≤ dt ^ 2 / 2)).trans (mul_le_mul_of_nonneg_right hdt2 (by positivity))
    have hE_sum : ‖∑ j ∈ Finset.range m, matA kmax M ^ j *ᵥ localError ode T kmax dt W (m - j)‖ ≤
        (CE * ode.tend) * dt ^ 2 := by
      calc ‖∑ j ∈ Finset.range m, matA kmax M ^ j *ᵥ localError ode T kmax dt W (m - j)‖
          ≤ ∑ _j ∈ Finset.range m, CE * dt ^ 3 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
              (norm_matA_pow_mulVec_le kmax M j _).trans
                (hloc_norm (m - j) (by have := Finset.mem_range.mp hj; omega) (by omega)))
        _ ≤ (N : ℝ) * (CE * dt ^ 3) := by
            simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmN)
              (by positivity : 0 ≤ CE * dt ^ 3)
        _ = (CE * ode.tend) * dt ^ 2 := by rw [← hNdt]; ring
    have hraw : ‖Z m‖ ≤ C₁ * dt * S + (CE * ode.tend) * dt ^ 2 := by
      have heq := error_eq_sum hc0 hsol w m
      dsimp only at heq; change Z m = _ at heq; rw [heq]
      refine (norm_add5_le _ _ _ _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hdt_pos, abs_of_pos (by positivity : 0 < dt ^ 2 / 2)]
      have hsum4 : dt * (CB * (L_E : ℝ) * S) + dt * (CB * (L_I : ℝ) * S) +
          dt * (CB * (L_dE : ℝ) * S) + dt * (CB * (L_dI : ℝ) * S) ≤ C₁ * dt * S := by
        dsimp only [C₁]
        have : dt * (CB * (L_E : ℝ) * S) + dt * (CB * (L_I : ℝ) * S) +
            dt * (CB * (L_dE : ℝ) * S) + dt * (CB * (L_dI : ℝ) * S) =
            (CB * ((L_E : ℝ) + (L_I : ℝ) + (L_dE : ℝ) + (L_dI : ℝ))) * (dt * S) := by ring
        rw [this]; nlinarith [mul_nonneg hdt_pos.le hS_nn]
      linarith
    have hsplit : S = ‖Z m‖ + ∑ i ∈ Finset.range m, ‖Z i‖ := by
      dsimp only [S]
      rw [sum_range_eq_add_Ico hm1, Nat.sub_zero, sum_Ico_reflect_sub m (fun i ↦ ‖Z i‖),
        sum_Ico_eq_sum_range_of_zero hZ0]
    rw [hsplit] at hraw
    nlinarith [mul_le_mul_of_nonneg_right hC₁_dt (norm_nonneg (Z m)),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦ norm_nonneg (Z i)]
  have hgron := (gronwall_sum_bound (x := fun m ↦ ‖Z m‖) hZ0.le (by positivity) (by positivity)
    hrec).2
  intro n hn
  refine (hgron n hn).trans_eq ?_
  have hexp_eq : (N : ℝ) * (2 * C₁ * dt) = 2 * C₁ * ode.tend := by rw [← hNdt]; ring
  rw [hexp_eq]; dsimp only [C]; ring

/-- Endpoint error reduction: for `0 < N` and `(M + 1)`-stage equidistant Hermite–Birkhoff
collocation (`M ≥ 1`), `|hbpcApprox ... kmax N - w ode.tend|` is bounded by the final-sweep block
error `blockError (solVec (hbpcTraj ...) N - exactVec ... N) (Fin.last kmax)`. -/
theorem abs_hbpcApprox_sub_le_blockError (ode : SplitODE ℝ) {M : ℕ} (hM : 1 ≤ M)
    {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : (TwoDerivativeButcherTableau.hermiteBirkhoff
      (Quadrature.equidistantUnitNodes M)).IsInUnitInterval)
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (w : ℝ → ℝ) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    let dt := stepSize ode.tend N
    |hbpcApprox ode T dt hI hdI hT hθ hdt kmax N - w ode.tend| ≤
      blockError (solVec (hbpcTraj ode T dt hI hdI hT hθ hdt kmax) N -
        exactVec T kmax dt ode.w0 w N) (Fin.last kmax) := by
  intro T dt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hlast : T.nodes (Fin.last M) = 1 :=
    (TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply _ _).trans
      (Quadrature.equidistantUnitNodes_last (by omega))
  have htime : timeNode dt m + T.nodes (Fin.last M) * dt = ode.tend := by
    rw [hlast, one_mul, timeNode_apply]; dsimp only [dt]; rw [stepSize_apply]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (m : ℝ) * (ode.tend / ((m + 1 : ℕ) : ℝ)) + ode.tend / ((m + 1 : ℕ) : ℝ)
        = ((m + 1 : ℕ) : ℝ) * (ode.tend / ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
      _ = ode.tend := mul_div_cancel₀ _ hne
  have hsol_entry :
      (solVec (hbpcTraj ode T dt hI hdI hT hθ hdt kmax) (m + 1) -
          exactVec T kmax dt ode.w0 w (m + 1)) (Fin.last kmax, Fin.last M) =
        hbpcApprox ode T dt hI hdI hT hθ hdt kmax (m + 1) - w ode.tend := by
    rw [Pi.sub_apply, solVec_apply, hbpcApprox_def, exactVec_succ, htime]
  rw [← hsol_entry]
  exact abs_le_blockError _ (Fin.last kmax) (Fin.last M)

/-- Endpoint specialization of Theorem ``: `|hbpcApprox ... kmax N - w T_end|
≤ C * Δt^2` at final step `N`. -/
theorem hbpcApprox_second_order (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M : ℕ} (hM : 1 ≤ M) (kmax : ℕ) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ),
          |hbpcApprox ode T (stepSize ode.tend N) hI hdI hT hθ hdt kmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ 2 := by
  intro T
  obtain ⟨C, dt₀, hC, hdt₀, hconv⟩ := exists_global_error_second_order ode htend hreg hM kmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI hT {θ} hθ hdt ↦ ?_⟩
  have htraj := isHBPCTrajectory_hbpcTraj ode T (stepSize ode.tend N) hI hdI hT hθ hdt kmax
  exact (abs_hbpcApprox_sub_le_blockError ode hM hI hdI hT hN hθ hdt kmax w).trans
    ((blockError_le_norm _ _).trans (hconv hN hle htraj N le_rfl))

end SecondOrderConvergence

end Papers.arxiv_2101_07846
