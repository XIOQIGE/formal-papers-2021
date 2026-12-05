module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie,
   "Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training",
   arXiv:2111.13209, https://arxiv.org/abs/2111.13209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13209.TruncatedCost
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Singularity of `C_2`, Optimization of `C_1`, and Solution Space Dimension

This module formalizes Section 3.3 (`main.tex`, lines 409–450) and
Appendix C (`main.tex:780-836`) of *Mitigating Noise-Induced Gradient Vanishing in Variational
Quantum Algorithm Training* (`arXiv:2111.13209`):

* **Proposition 3.5 (`prop:cost2_singular`, `main.tex:415-416`, `787-806`)**: two-stage constrained
  minimization `cost2ConstrainedMin` (`g_c(m)`), showing that whenever `0 < |S| < 2^n` and the
  eigenvalues on `S` are non-constant (`∃ j ∈ S, λ_min < λ_j`, equivalently `λ_min < k_1 / k_2`),
  (a) `C_2` is unbounded below (`→ -∞` as `m → k_2^+`) and (b) its derivative along `m` diverges to
  `+∞` as `m → k_2^+` (`cost2_singularity_pureState_path`).
* **Theorem 3.2 (`theo:optimization_scheme`, `main.tex:424-429`, `812-821`)**:
  - `optimization_scheme_unregularized_counterexample`: concrete 2-qubit noiseless `NoisyVQC`
    showing that an iterative parameter sequence converging to a singularity point can drive
    unregularized `C_2(θ_k) → -∞` strictly monotonically while `C_1(θ_k) = 1/2` remains bounded
    away from `C_1^* = 0`.
  - `NoisyVQC.optimizing_cost1_from_stage1_minimizer` and
    `NoisyVQC.optimizing_cost1_of_cost2_constrainedMin`: faithful convergence of `C_1(θ_k) → C_1^*`
    when `θ_k → θ^*` with `θ^*` achieving the Stage-1 constrained minimum (`main.tex:816-821`).
  - `NoisyVQC.optimizing_cost1_with_cost2Reg`: global convergence `C_1(θ_k) → C_1^*` for the
    regularized cost function `C_{2,α}` (`main.tex:444`) under `α > 0`, `(k_2 - α) λ_min ≤ k_1`,
    and `Tr(ρ_k O_2) ≥ k_2`, without assuming parameter-space convergence.
* **Proposition 3.6 (`prop:cost1_soldim`, `main.tex:435-437`, `825-836`)**: characterization of the
  pure-state minimizer subspace `cost1SolutionSubspace` and its complex dimension
  `2^n - |S| + |S_min|` (`finrank_cost1SolutionSubspace`), specializing to `2^n - |S| + 1` when the
  minimum eigenvalue on `S` is unique (`finrank_cost1SolutionSubspace_unique_min`).
* Non-degenerate joint-hypothesis witness `optimization_results_witness`.
-/

namespace Papers.arxiv_2111_13209

open Cslib.Quantum
open scoped ComplexOrder Matrix

public section

/-! ### Pure-state measurement probabilities and minimum subspace eigenvalue -/

/-- For a pure state `|ψ⟩⟨ψ|`, the measurement probability of eigenstate `|i⟩` is
`‖⟨i | ψ⟩‖^2`. -/
theorem measProb_pureState {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (ψ : EuclideanSpace ℂ (QubitBasis n)) (i : QubitBasis n) :
    measProb hO (pureState ψ) i = ‖inner ℂ (hO.eigenvectorBasis i) ψ‖ ^ 2 := by
  rw [measProb_eq, trace_mul_pureState_re]
  set v := hO.eigenvectorBasis i
  have hdot : star v.ofLp ⬝ᵥ (pureState ψ).mulVec v.ofLp =
      inner ℂ v ψ * star (inner ℂ v ψ) := by
    simp only [dotProduct, Matrix.mulVec, pureState_apply, Pi.star_apply,
      PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hdot, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Conjugating a pure state `|ψ⟩⟨ψ|` by a matrix `U` produces the pure state `|U ψ⟩⟨U ψ|`. -/
theorem matrix_conj_pureState {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    U * pureState ψ * Uᴴ = pureState (WithLp.toLp 2 (U.mulVec ψ.ofLp)) := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul']
  have hlhs : ∑ a : ι, (∑ b : ι, U y b * (ψ.ofLp b * star (ψ.ofLp a))) * star (U z a) =
      ∑ a : ι, ∑ b : ι, U y b * ψ.ofLp b * star (ψ.ofLp a) * star (U z a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hrhs : (∑ b : ι, U y b * ψ.ofLp b) * (∑ a : ι, star (U z a) * star (ψ.ofLp a)) =
      ∑ a : ι, ∑ b : ι, U y b * ψ.ofLp b * star (ψ.ofLp a) * star (U z a) := by
    rw [Finset.sum_mul]
    calc
      ∑ b : ι, U y b * ψ.ofLp b * ∑ a : ι, star (U z a) * star (ψ.ofLp a)
        = ∑ b : ι, ∑ a : ι, U y b * ψ.ofLp b * star (ψ.ofLp a) * star (U z a) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : ι, ∑ b : ι, U y b * ψ.ofLp b * star (ψ.ofLp a) * star (U z a) :=
          Finset.sum_comm
  rw [hlhs, hrhs]

/-- Minimum eigenvalue `λ_min^S = min_{i ∈ S} λ_i` of Hermitian observable `O` on a nonempty
subspace `S` (`main.tex:829`). -/
noncomputable def minSubspaceEig {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS hO.eigenvalues

/-- Formula for `minSubspaceEig`. -/
theorem minSubspaceEig_eq_inf' {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) :
    minSubspaceEig hO S hS = S.inf' hS hO.eigenvalues := by
  unfold minSubspaceEig; rfl

/-- Every eigenvalue on `S` is at least `minSubspaceEig hO S hS`. -/
theorem minSubspaceEig_le {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    {i : QubitBasis n} (hi : i ∈ S) :
    minSubspaceEig hO S hS ≤ hO.eigenvalues i :=
  Finset.inf'_le _ hi

/-- There exists an eigenstate in `S` attaining `minSubspaceEig hO S hS`. -/
theorem exists_mem_eigenvalues_eq_minSubspaceEig {n : ℕ}
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty) :
    ∃ i ∈ S, hO.eigenvalues i = minSubspaceEig hO S hS := by
  rcases Finset.exists_mem_eq_inf' hS hO.eigenvalues with ⟨i, hi, heq⟩
  exact ⟨i, hi, heq.symm⟩

/-- The trace averages `k_1 = Tr(O_1)/2^n` and `k_2 = Tr(O_2)/2^n` always satisfy
`k_2 * λ_min ≤ k_1`. -/
theorem k2_mul_minSubspaceEig_le_k1 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty) :
    (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS ≤
      (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ) := by
  rw [trace_subspaceObs1_re, trace_subspaceObs2_re, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    (S.card : ℝ) * minSubspaceEig hO S hS
      = ∑ _i ∈ S, minSubspaceEig hO S hS := by simp
    _ ≤ ∑ i ∈ S, hO.eigenvalues i :=
        Finset.sum_le_sum fun i hi ↦ minSubspaceEig_le hO hS hi

/-- Strict inequality `k_2 * λ_min < k_1` (the condition `λ_min < 1 / k_{21}` of
`main.tex:802`) holds if and only if the eigenvalues of `O` on `S` are not all equal. -/
theorem k2_mul_minSubspaceEig_lt_k1_iff {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty) :
    (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS <
        (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ) ↔
      ∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j := by
  rw [trace_subspaceObs1_re, trace_subspaceObs2_re, div_mul_eq_mul_div]
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [div_lt_div_iff_of_pos_right h2pos]
  have hcard : (S.card : ℝ) * minSubspaceEig hO S hS = ∑ _i ∈ S, minSubspaceEig hO S hS := by simp
  rw [hcard]
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ S, hO.eigenvalues i ≤ ∑ _i ∈ S, minSubspaceEig hO S hS :=
      Finset.sum_le_sum fun i hi ↦ hall i hi
    linarith
  · rintro ⟨j, hj, hlt⟩
    exact Finset.sum_lt_sum (fun i hi ↦ minSubspaceEig_le hO hS hi) ⟨j, hj, hlt⟩

/-- Lower bound `C_1(ρ) ≥ λ_min^S` (`main.tex:831`) for every density matrix `ρ` with positive
measurement probability in `S`. -/
theorem cost1Eig_ge_minSubspaceEig {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hpos : 0 < ∑ i ∈ S, measProb hO ρ i) :
    minSubspaceEig hO S hS ≤ cost1Eig hO S ρ := by
  rw [cost1Eig_eq_div, le_div_iff₀ hpos, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_right (minSubspaceEig_le hO hS hi) (measProb_nonneg hO hρ i)

/-- Exact characterization of `C_1(ρ) = λ_min^S`: equality holds iff `p_i = 0` for every
`i ∈ S` with `λ_i ≠ λ_min^S` (`main.tex:833`). -/
theorem cost1Eig_eq_minSubspaceEig_iff {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hpos : 0 < ∑ i ∈ S, measProb hO ρ i) :
    cost1Eig hO S ρ = minSubspaceEig hO S hS ↔
      ∀ i ∈ S, hO.eigenvalues i ≠ minSubspaceEig hO S hS → measProb hO ρ i = 0 := by
  have hsum_diff :
      ∑ i ∈ S, (hO.eigenvalues i - minSubspaceEig hO S hS) * measProb hO ρ i =
        (∑ i ∈ S, hO.eigenvalues i * measProb hO ρ i) -
          minSubspaceEig hO S hS * ∑ i ∈ S, measProb hO ρ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : ∀ i ∈ S,
      0 ≤ (hO.eigenvalues i - minSubspaceEig hO S hS) * measProb hO ρ i := fun i hi ↦
    mul_nonneg (sub_nonneg.mpr (minSubspaceEig_le hO hS hi)) (measProb_nonneg hO hρ i)
  rw [cost1Eig_eq_div, div_eq_iff (ne_of_gt hpos), ← sub_eq_zero, ← hsum_diff,
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h i hi hne
    rcases mul_eq_zero.mp (h i hi) with hsub | hp
    · exact False.elim (hne (sub_eq_zero.mp hsub))
    · exact hp
  · intro h i hi
    by_cases heq : hO.eigenvalues i = minSubspaceEig hO S hS
    · simp [heq]
    · simp [h i hi heq]

/-! ### Proposition 3.5: Singularity of `C_2` (`main.tex:415-416`, `787-806`) -/

/-- Stage-1 constrained minimum `g_c(m) = (m λ_min - k_1) / (m - k_2)` of `C_2(ρ)` over density
matrices satisfying `Tr(ρ O_2) = m` (`main.tex:798-801`). -/
noncomputable def cost2ConstrainedMin {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) (m : ℝ) : ℝ :=
  (m * minSubspaceEig hO S hS - (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)) /
    (m - (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ))

/-- Ratio formula for `cost2ConstrainedMin`. -/
theorem cost2ConstrainedMin_eq_div {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) (m : ℝ) :
    cost2ConstrainedMin hO S hS m =
      (m * minSubspaceEig hO S hS - (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)) /
        (m - (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)) := by
  unfold cost2ConstrainedMin; rfl

/-- Partial-fraction identity for `g_c(m)` (`main.tex:801`):
`g_c(m) = λ_min + (k_2 λ_min - k_1) / (m - k_2)` whenever `m ≠ k_2`. -/
theorem cost2ConstrainedMin_eq_add {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) {m : ℝ}
    (hm : m ≠ (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)) :
    cost2ConstrainedMin hO S hS m =
      minSubspaceEig hO S hS +
        ((subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS -
          (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)) /
          (m - (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)) := by
  rw [cost2ConstrainedMin_eq_div]
  set k₁ := (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)
  set k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
  have hsub : m - k₂ ≠ 0 := sub_ne_zero.mpr hm
  field_simp [hsub]
  ring

/-- Stage-1 lower bound (`main.tex:798-801`): for any density matrix `ρ` with
`m := Tr(ρ O_2) > k_2`, we have `g_c(m) ≤ C_2(ρ)`. -/
theorem cost2State_ge_constrainedMin {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hm : (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) < (ρ * subspaceObs2 hO S).trace.re) :
    cost2ConstrainedMin hO S hS ((ρ * subspaceObs2 hO S).trace.re) ≤
      cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) ρ := by
  rw [cost2ConstrainedMin_eq_div, cost2State_eq_div,
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S) hρ,
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S) hρ]
  have hden_pos : 0 < (ρ * subspaceObs2 hO S).trace.re -
      (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) := sub_pos.mpr hm
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
  refine sub_le_sub_right ?_ _
  rw [trace_mul_subspaceObs1_re hO hρ.posSemidef.isHermitian S,
    trace_mul_subspaceObs2_re hO ρ S, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [mul_comm (hO.eigenvalues i)]
  exact mul_le_mul_of_nonneg_left (minSubspaceEig_le hO hS hi) (measProb_nonneg hO hρ i)

/-- Exact equality characterization for the Stage-1 constrained minimum of `C_2`
(`main.tex:800`): for `Tr(ρ O_2) > k_2`, `C_2(ρ) = g_c(Tr(ρ O_2))` iff `p_j = 0` for all
`j ∈ S` with `λ_j ≠ λ_min^S`. -/
theorem cost2State_eq_constrainedMin_iff {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hm : (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) < (ρ * subspaceObs2 hO S).trace.re) :
    cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) ρ =
        cost2ConstrainedMin hO S hS ((ρ * subspaceObs2 hO S).trace.re) ↔
      ∀ j ∈ S, hO.eigenvalues j ≠ minSubspaceEig hO S hS → measProb hO ρ j = 0 := by
  have hk2_pos : 0 < (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) := by
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hm_pos : 0 < ∑ i ∈ S, measProb hO ρ i := by
    rw [← trace_mul_subspaceObs2_re hO ρ S]
    linarith
  rw [← cost1Eig_eq_minSubspaceEig_iff hO hρ hS hm_pos, cost1Eig_eq_div,
    cost2State_eq_div, cost2ConstrainedMin_eq_div,
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S) hρ,
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S) hρ]
  have hden_ne : (ρ * subspaceObs2 hO S).trace.re -
      (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  rw [div_left_inj₀ hden_ne, sub_left_inj,
    trace_mul_subspaceObs1_re hO hρ.posSemidef.isHermitian S,
    trace_mul_subspaceObs2_re hO ρ S, div_eq_iff (ne_of_gt hm_pos), mul_comm]

/-- **Proposition 3.5(a) (`prop:cost2_singular`, `main.tex:415, 801-803`)**: when the eigenvalues of
`O` on `S` are not all equal (`λ_min < k_1 / k_2`), `g_c(m) → -∞` as `m → k_2^+`. -/
theorem tendsto_cost2ConstrainedMin_atBot {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hlt : ∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j) :
    let k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
    Filter.Tendsto (cost2ConstrainedMin hO S hS) (nhdsWithin k₂ (Set.Ioi k₂)) Filter.atBot := by
  intro k₂
  set c : ℝ := k₂ * minSubspaceEig hO S hS - (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)
  have hc_neg : c < 0 := sub_neg.mpr ((k2_mul_minSubspaceEig_lt_k1_iff hO hS).mpr hlt)
  have hsub : Filter.Tendsto (fun m : ℝ ↦ m - k₂) (nhdsWithin k₂ (Set.Ioi k₂))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun m : ℝ ↦ m - k₂ := continuous_id.sub continuous_const
      simpa using (hcont.tendsto k₂).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact sub_pos.mpr hm
  have hinv : Filter.Tendsto (fun m : ℝ ↦ (m - k₂)⁻¹) (nhdsWithin k₂ (Set.Ioi k₂))
      Filter.atTop := tendsto_inv_nhdsGT_zero.comp hsub
  have hmul : Filter.Tendsto (fun m : ℝ ↦ c * (m - k₂)⁻¹) (nhdsWithin k₂ (Set.Ioi k₂))
      Filter.atBot := Filter.Tendsto.const_mul_atTop_of_neg hc_neg hinv
  have hadd : Filter.Tendsto (fun m : ℝ ↦ minSubspaceEig hO S hS + c * (m - k₂)⁻¹)
      (nhdsWithin k₂ (Set.Ioi k₂)) Filter.atBot := by
    rw [Filter.tendsto_atBot] at hmul ⊢
    intro b
    filter_upwards [hmul (b - minSubspaceEig hO S hS)] with m hm
    linarith
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [cost2ConstrainedMin_eq_add hO S hS (ne_of_gt hm), div_eq_mul_inv]

/-- Derivative of `g_c(m)` (`main.tex:803`): for `m ≠ k_2`,
`g_c'(m) = (k_1 - k_2 λ_min) / (m - k_2)^2`. -/
theorem hasDerivAt_cost2ConstrainedMin {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) {m : ℝ}
    (hm : m ≠ (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)) :
    HasDerivAt (cost2ConstrainedMin hO S hS)
      (((subspaceObs1 hO S).trace.re / (2 ^ n : ℝ) -
          (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS) /
        (m - (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)) ^ 2) m := by
  set k₁ := (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)
  set k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
  set lamMin := minSubspaceEig hO S hS
  have hnum : HasDerivAt (fun x : ℝ ↦ x * lamMin - k₁) lamMin m := by
    simpa using ((hasDerivAt_id m).mul_const lamMin).sub_const k₁
  have hden : HasDerivAt (fun x : ℝ ↦ x - k₂) 1 m := (hasDerivAt_id m).sub_const k₂
  have hdiv := hnum.fun_div hden (sub_ne_zero.mpr hm)
  have hval : (lamMin * (m - k₂) - (m * lamMin - k₁) * 1) / (m - k₂) ^ 2 =
      (k₁ - k₂ * lamMin) / (m - k₂) ^ 2 := by ring
  rw [hval] at hdiv
  exact hdiv

/-- **Proposition 3.5(b) (`prop:cost2_singular`, `main.tex:416, 803`)**: when the eigenvalues of
`O` on `S` are not all equal (`λ_min < k_1 / k_2`), `deriv g_c(m) → +∞` as `m → k_2^+`. -/
theorem tendsto_deriv_cost2ConstrainedMin_atTop {n : ℕ}
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hlt : ∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j) :
    let k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
    Filter.Tendsto (deriv (cost2ConstrainedMin hO S hS))
      (nhdsWithin k₂ (Set.Ioi k₂)) Filter.atTop := by
  intro k₂
  set c : ℝ := (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ) - k₂ * minSubspaceEig hO S hS
  have hc_pos : 0 < c := sub_pos.mpr ((k2_mul_minSubspaceEig_lt_k1_iff hO hS).mpr hlt)
  have hsub : Filter.Tendsto (fun m : ℝ ↦ m - k₂) (nhdsWithin k₂ (Set.Ioi k₂))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun m : ℝ ↦ m - k₂ := continuous_id.sub continuous_const
      simpa using (hcont.tendsto k₂).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact sub_pos.mpr hm
  have hinv : Filter.Tendsto (fun m : ℝ ↦ (m - k₂)⁻¹) (nhdsWithin k₂ (Set.Ioi k₂))
      Filter.atTop := tendsto_inv_nhdsGT_zero.comp hsub
  have hsq : Filter.Tendsto (fun m : ℝ ↦ ((m - k₂)⁻¹) ^ 2) (nhdsWithin k₂ (Set.Ioi k₂))
      Filter.atTop := by
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x * x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
    simpa [sq, Function.comp_def] using hpow.comp hinv
  have hmul : Filter.Tendsto (fun m : ℝ ↦ c * ((m - k₂)⁻¹) ^ 2) (nhdsWithin k₂ (Set.Ioi k₂))
      Filter.atTop := Filter.Tendsto.const_mul_atTop hc_pos hsq
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [(hasDerivAt_cost2ConstrainedMin hO S hS (ne_of_gt hm)).deriv, div_eq_mul_inv, inv_pow]

/-- **Proposition 3.5 (`prop:cost2_singular`, `main.tex:415-416`, `787-806`)** realized on an
explicit smooth 1-parameter family of pure quantum states `|ψ(m)⟩ = √m |i*⟩ + √(1-m) |j_out⟩`:
assuming `0 < |S| < 2^n` (so `0 < k_2 < 1`) and non-constant eigenvalues on `S`, every
`m ∈ (k_2, 1)` gives a normalized pure state with `Tr(|ψ(m)⟩⟨ψ(m)| O_2) = m > k_2` achieving the
Stage-1 minimum `C_2(|ψ(m)⟩⟨ψ(m)|) = g_c(m)`, such that as `m → k_2^+`:
(a) `C_2(|ψ(m)⟩⟨ψ(m)|) → -∞` (so the global infimum of `C_2` is `-∞`), and
(b) `d/dm C_2(|ψ(m)⟩⟨ψ(m)|) → +∞`. -/
theorem cost2_singularity_pureState_path {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hS_lt : S.card < 2 ^ n)
    (hlt : ∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j) :
    let k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
    ∃ ψ : ℝ → EuclideanSpace ℂ (QubitBasis n),
      (∀ m ∈ Set.Ioo k₂ 1,
        ‖ψ m‖ = 1 ∧
        (pureState (ψ m) * subspaceObs2 hO S).trace.re = m ∧
        cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)) =
          cost2ConstrainedMin hO S hS m) ∧
      Filter.Tendsto
        (fun m ↦ cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)))
        (nhdsWithin k₂ (Set.Ioi k₂)) Filter.atBot ∧
      Filter.Tendsto
        (deriv (fun m ↦ cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m))))
        (nhdsWithin k₂ (Set.Ioi k₂)) Filter.atTop := by
  intro k₂
  rcases exists_mem_eigenvalues_eq_minSubspaceEig hO hS with ⟨i₀, hi₀S, hi₀_val⟩
  have hcompl_nonempty : Sᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, card_qubitBasis]
    omega
  rcases hcompl_nonempty with ⟨j₀, hj₀_compl⟩
  have hj₀S : j₀ ∉ S := Finset.mem_compl.mp hj₀_compl
  have hij : i₀ ≠ j₀ := fun h ↦ hj₀S (h ▸ hi₀S)
  let ψ : ℝ → EuclideanSpace ℂ (QubitBasis n) := fun m ↦
    (Real.sqrt m : ℂ) • hO.eigenvectorBasis i₀ +
      (Real.sqrt (1 - m) : ℂ) • hO.eigenvectorBasis j₀
  have hk2_pos : 0 < k₂ := by
    dsimp only [k₂]
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hk2_lt_one : k₂ < 1 := by
    dsimp only [k₂]
    rw [trace_subspaceObs2_re, div_lt_one (by positivity)]
    exact_mod_cast hS_lt
  have hinner : ∀ (m : ℝ) (k : QubitBasis n),
      inner ℂ (hO.eigenvectorBasis k) (ψ m) =
        (if k = i₀ then (Real.sqrt m : ℂ) else 0) +
          (if k = j₀ then (Real.sqrt (1 - m) : ℂ) else 0) := by
    intro m k
    have horth := orthonormal_iff_ite.mp hO.eigenvectorBasis.orthonormal
    dsimp only [ψ]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth k i₀, horth k j₀]
    split_ifs <;> simp
  have hprob : ∀ (m : ℝ), 0 ≤ m → m ≤ 1 → ∀ k : QubitBasis n,
      measProb hO (pureState (ψ m)) k =
        (if k = i₀ then m else 0) + (if k = j₀ then 1 - m else 0) := by
    intro m hm0 hm1 k
    rw [measProb_pureState, hinner]
    by_cases hki : k = i₀
    · subst hki
      simp only [↓reduceIte, hij, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hm0]
    · by_cases hkj : k = j₀
      · subst hkj
        simp only [hki, ↓reduceIte, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (sub_nonneg.mpr hm1)]
      · simp [hki, hkj]
  have hprop : ∀ m ∈ Set.Ioo k₂ 1,
      ‖ψ m‖ = 1 ∧
      (pureState (ψ m) * subspaceObs2 hO S).trace.re = m ∧
      cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)) =
        cost2ConstrainedMin hO S hS m := by
    intro m hm
    have hm0 : 0 ≤ m := le_of_lt (lt_trans hk2_pos hm.1)
    have hm1 : m ≤ 1 := le_of_lt hm.2
    have hnorm_sq : ‖ψ m‖ ^ 2 = 1 := by
      have horth : inner ℂ ((Real.sqrt m : ℂ) • hO.eigenvectorBasis i₀)
          ((Real.sqrt (1 - m) : ℂ) • hO.eigenvectorBasis j₀) = 0 := by
        rw [inner_smul_left, inner_smul_right,
          hO.eigenvectorBasis.orthonormal.2 hij, mul_zero, mul_zero]
      dsimp only [ψ]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, norm_smul, hO.eigenvectorBasis.orthonormal.1 i₀,
        hO.eigenvectorBasis.orthonormal.1 j₀, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, Real.sq_sqrt hm0, Real.sq_sqrt (sub_nonneg.mpr hm1)]
      ring
    have hnorm : ‖ψ m‖ = 1 := by
      nlinarith [norm_nonneg (ψ m)]
    have hρm : IsDensityMatrix (pureState (ψ m)) := isDensityMatrix_pureState hnorm
    have htr2 : (pureState (ψ m) * subspaceObs2 hO S).trace.re = m := by
      rw [trace_mul_subspaceObs2_re]
      calc
        ∑ k ∈ S, measProb hO (pureState (ψ m)) k
          = ∑ k ∈ S, ((if k = i₀ then m else 0) + (if k = j₀ then 1 - m else 0)) :=
            Finset.sum_congr rfl fun k _ ↦ hprob m hm0 hm1 k
        _ = (∑ k ∈ S, if k = i₀ then m else 0) + (∑ k ∈ S, if k = j₀ then 1 - m else 0) :=
            Finset.sum_add_distrib
        _ = m + 0 := by
            rw [Finset.sum_ite_eq' S i₀, Finset.sum_ite_eq' S j₀]
            simp [hi₀S, hj₀S]
        _ = m := add_zero m
    have htr1 : (pureState (ψ m) * subspaceObs1 hO S).trace.re = m * minSubspaceEig hO S hS := by
      rw [trace_mul_subspaceObs1_re hO hρm.posSemidef.isHermitian S]
      calc
        ∑ k ∈ S, hO.eigenvalues k * measProb hO (pureState (ψ m)) k
          = ∑ k ∈ S, hO.eigenvalues k *
              ((if k = i₀ then m else 0) + (if k = j₀ then 1 - m else 0)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hprob m hm0 hm1 k]
        _ = ∑ k ∈ S, ((if k = i₀ then hO.eigenvalues k * m else 0) +
              (if k = j₀ then hO.eigenvalues k * (1 - m) else 0)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
        _ = (∑ k ∈ S, if k = i₀ then hO.eigenvalues k * m else 0) +
              (∑ k ∈ S, if k = j₀ then hO.eigenvalues k * (1 - m) else 0) :=
            Finset.sum_add_distrib
        _ = hO.eigenvalues i₀ * m + 0 := by
            rw [Finset.sum_ite_eq' S i₀, Finset.sum_ite_eq' S j₀]
            simp [hi₀S, hj₀S]
        _ = m * minSubspaceEig hO S hS := by rw [hi₀_val]; ring
    have hC2 : cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)) =
        cost2ConstrainedMin hO S hS m := by
      rw [cost2State_eq_div, cost2ConstrainedMin_eq_div,
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S) hρm,
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S) hρm,
        htr1, htr2]
    exact ⟨hnorm, htr2, hC2⟩
  have hIoo_mem : Set.Ioo k₂ 1 ∈ nhdsWithin k₂ (Set.Ioi k₂) :=
    Ioo_mem_nhdsGT hk2_lt_one
  refine ⟨ψ, hprop, ?_, ?_⟩
  · refine (tendsto_cost2ConstrainedMin_atBot hO hS hlt).congr' ?_
    filter_upwards [hIoo_mem] with m hm
    exact (hprop m hm).2.2.symm
  · refine (tendsto_deriv_cost2ConstrainedMin_atTop hO hS hlt).congr' ?_
    filter_upwards [hIoo_mem] with m hm
    have hev : (fun x ↦ cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ x))) =ᶠ[
        nhds m] cost2ConstrainedMin hO S hS := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
      exact (hprop x hx).2.2
    exact hev.deriv_eq.symm

/-- Global unboundedness below of `C_2` (`prop:cost2_singular`(a), `main.tex:415`): for every
threshold `M : ℝ`, there exists a normalized pure state `ψ` with `Tr(|ψ⟩⟨ψ| O_2) > k_2` and
`C_2(|ψ⟩⟨ψ|) < M`. -/
theorem cost2_unbounded_below {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hS_lt : S.card < 2 ^ n)
    (hlt : ∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j) :
    ∀ M : ℝ, ∃ ψ : EuclideanSpace ℂ (QubitBasis n),
      ‖ψ‖ = 1 ∧
      (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) < (pureState ψ * subspaceObs2 hO S).trace.re ∧
      cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState ψ) < M := by
  intro M
  set k₂ := (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)
  have hk2_lt_one : k₂ < 1 := by
    dsimp only [k₂]
    rw [trace_subspaceObs2_re, div_lt_one (by positivity)]
    exact_mod_cast hS_lt
  rcases cost2_singularity_pureState_path hO hS hS_lt hlt with ⟨ψ, hprop, hbot, _⟩
  have hltM : ∀ᶠ m in nhdsWithin k₂ (Set.Ioi k₂),
      cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)) < M :=
    hbot.eventually (Filter.eventually_lt_atBot M)
  have hev : ∀ᶠ m in nhdsWithin k₂ (Set.Ioi k₂),
      m ∈ Set.Ioo k₂ 1 ∧
        cost2State (subspaceObs1 hO S) (subspaceObs2 hO S) (pureState (ψ m)) < M :=
    Filter.inter_mem (Ioo_mem_nhdsGT hk2_lt_one) hltM
  rcases hev.exists with ⟨m, hm_Ioo, hm_lt⟩
  rcases hprop m hm_Ioo with ⟨hnorm, htr2, _⟩
  exact ⟨ψ m, hnorm, by rw [htr2]; exact hm_Ioo.1, hm_lt⟩

/-! ### Continuity of noisy VQC states and `C_1`, and Theorem 3.2 -/

/-- The real expectation value `θ ↦ Tr(ρ_L(θ) O).re` is continuous on the parameter space
`Fin L → Fin m → ℝ`. -/
theorem NoisyVQC.continuous_trace_outputState_mul_re {n L m : ℕ} (c : NoisyVQC n L m)
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Continuous (fun θ : Fin L → Fin m → ℝ ↦ (c.outputState θ * O).trace.re) := by
  open scoped Matrix.Norms.Operator in
  let _ : CompleteSpace (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpCompleteSpace
  let conjLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by
        change (r • M)ᴴ = r • Mᴴ
        rw [← Complex.coe_smul r M, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Complex.coe_smul] }
  let chLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    { toFun := localPauliChannel n c.noise
      map_add' := localPauliChannel_add n c.noise
      map_smul' := localPauliChannel_smul n c.noise }
  let obsLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M * O).trace.re
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r M ↦ by
        change ((r • M) * O).trace.re = r * (M * O).trace.re
        rw [← Complex.coe_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  have hconj_cont : Continuous (Matrix.conjTranspose :
      Matrix (QubitBasis n) (QubitBasis n) ℂ → Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
    conjLM.continuous_of_finiteDimensional
  have hch_cont : Continuous (localPauliChannel n c.noise) :=
    chLM.continuous_of_finiteDimensional
  have hobs_cont : Continuous (fun M : Matrix (QubitBasis n) (QubitBasis n) ℂ ↦ (M * O).trace.re) :=
    obsLM.continuous_of_finiteDimensional
  have hlayer_unit : ∀ l : Fin L,
      Continuous (fun θ : Fin L → Fin m → ℝ ↦ (c.layers l).unitary (θ l)) := by
    intro l
    have hgen : Continuous (fun θ : Fin L → Fin m → ℝ ↦ (c.layers l).generator (θ l)) := by
      have heq : (fun θ : Fin L → Fin m → ℝ ↦ (c.layers l).generator (θ l)) =
          fun θ ↦ ∑ j : Fin m, (((θ l j : ℂ) • (c.layers l).H j) + (c.layers l).R j) := by
        ext θ y z; simp [VQCLayer.generator_eq_sum]
      rw [heq]
      have hsum : ∀ s : Finset (Fin m),
          Continuous (fun θ : Fin L → Fin m → ℝ ↦
            ∑ j ∈ s, (((θ l j : ℂ) • (c.layers l).H j) + (c.layers l).R j)) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simpa using (continuous_const : Continuous (fun _ : Fin L → Fin m → ℝ ↦
            (0 : Matrix (QubitBasis n) (QubitBasis n) ℂ)))
        · intro a s ha ih
          have hstep :
              (fun θ : Fin L → Fin m → ℝ ↦
                ∑ j ∈ insert a s, (((θ l j : ℂ) • (c.layers l).H j) + (c.layers l).R j)) =
              fun θ ↦ ((((θ l a : ℂ) • (c.layers l).H a) + (c.layers l).R a) +
                ∑ j ∈ s, (((θ l j : ℂ) • (c.layers l).H j) + (c.layers l).R j)) := by
            funext θ; exact Finset.sum_insert ha
          rw [hstep]
          have hcoord : Continuous (fun θ : Fin L → Fin m → ℝ ↦ (θ l a : ℂ)) :=
            Complex.continuous_ofReal.comp ((continuous_apply a).comp (continuous_apply l))
          exact ((hcoord.smul continuous_const).add continuous_const).add ih
      exact hsum Finset.univ
    have hexp : (fun θ : Fin L → Fin m → ℝ ↦ (c.layers l).unitary (θ l)) =
        fun θ ↦ NormedSpace.exp ((-Complex.I) • (c.layers l).generator (θ l)) := by
      ext θ y z; simp [VQCLayer.unitary_eq_exp]
    rw [hexp]
    exact NormedSpace.exp_continuous.comp (hgen.const_smul (-Complex.I))
  have hstate : ∀ (k : ℕ) (hk : k ≤ L),
      Continuous (fun θ : Fin L → Fin m → ℝ ↦ c.stateAt θ k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (fun θ : Fin L → Fin m → ℝ ↦ c.stateAt θ 0 hk) = fun _ ↦ c.initState := by
        ext θ y z; rw [c.stateAt_zero]
      rw [heq]
      exact continuous_const
    | succ k ih =>
      intro hk
      have heq : (fun θ : Fin L → Fin m → ℝ ↦ c.stateAt θ (k + 1) hk) =
          fun θ ↦ localPauliChannel n c.noise
            ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩) * c.stateAt θ k (Nat.le_of_lt hk) *
              ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩))ᴴ) := by
        ext θ y z
        rw [c.stateAt_succ, c.noisyLayer_eq_channel, VQCLayer.apply_eq_conj]
      rw [heq]
      have hU := hlayer_unit ⟨k, hk⟩
      exact hch_cont.comp ((hU.mul (ih (Nat.le_of_lt hk))).mul (hconj_cont.comp hU))
  have hout : (fun θ : Fin L → Fin m → ℝ ↦ (c.outputState θ * O).trace.re) =
      fun θ ↦ (c.stateAt θ L le_rfl * O).trace.re :=
    funext fun θ ↦ by rw [c.outputState_eq_stateAt]
  rw [hout]
  exact hobs_cont.comp (hstate L le_rfl)

/-- Continuity of `θ ↦ c.cost1 O_1 O_2 θ` at every parameter point where `Tr(ρ_L(θ) O_2) ≠ 0`
(`main.tex:819`). -/
theorem NoisyVQC.continuousAt_cost1 {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ₀ : Fin L → Fin m → ℝ)
    (hden : (c.outputState θ₀ * O₂).trace.re ≠ 0) :
    ContinuousAt (c.cost1 O₁ O₂) θ₀ := by
  have heq : c.cost1 O₁ O₂ =
      fun θ ↦ (c.outputState θ * O₁).trace.re / (c.outputState θ * O₂).trace.re := by
    ext θ; rw [c.cost1_eq_cost1State, cost1State_eq_div]
  rw [heq]
  exact ((c.continuous_trace_outputState_mul_re O₁).continuousAt).div
    ((c.continuous_trace_outputState_mul_re O₂).continuousAt) hden

/-- **Theorem 3.2 (`theo:optimization_scheme`, `main.tex:424-429`, `812-821`) — Stage-1 convergence
form**: if an iterative parameter sequence `θ_k` converges to a point `θ^*` with
`Tr(ρ_L(θ^*) O_2) > 0` achieving the Stage-1 optimality condition `p_j(θ^*) = 0` for all
`j ∈ S` with `λ_j ≠ λ_min^S`, then `C_1(θ_k) → C_1^* = λ_min^S`. -/
theorem NoisyVQC.optimizing_cost1_from_stage1_minimizer {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (θ_seq : ℕ → Fin L → Fin m → ℝ) (θ_star : Fin L → Fin m → ℝ)
    (hconv : Filter.Tendsto θ_seq Filter.atTop (nhds θ_star))
    (hm_pos : 0 < (c.outputState θ_star * subspaceObs2 hO S).trace.re)
    (hmin : ∀ j ∈ S, hO.eigenvalues j ≠ minSubspaceEig hO S hS →
      measProb hO (c.outputState θ_star) j = 0) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ k > n₀,
      |c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) -
        minSubspaceEig hO S hS| < ε := by
  have hsum_pos : 0 < ∑ i ∈ S, measProb hO (c.outputState θ_star) i := by
    rwa [← trace_mul_subspaceObs2_re hO (c.outputState θ_star) S]
  have hC1_star : c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) θ_star =
      minSubspaceEig hO S hS := by
    rw [c.cost1_eq_cost1Eig hO S θ_star]
    exact (cost1Eig_eq_minSubspaceEig_iff hO (c.isDensityMatrix_outputState θ_star) hS
      hsum_pos).mpr hmin
  have hcont := c.continuousAt_cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) θ_star
    (ne_of_gt hm_pos)
  have htend : Filter.Tendsto
      (fun k ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k))
      Filter.atTop (nhds (minSubspaceEig hO S hS)) := by
    rw [← hC1_star]
    exact hcont.tendsto.comp hconv
  intro ε hε
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  simpa [Real.dist_eq] using hN k (le_of_lt hk)

/-- **Theorem 3.2 (`theo:optimization_scheme`, `main.tex:816-821`) — `C_2` Stage-1 minimizer
corollary**: if `θ_k → θ^*` with `Tr(ρ_L(θ^*) O_2) > k_2` and `C_2(θ^*) = g_c(Tr(ρ_L(θ^*) O_2))`,
then `C_1(θ_k) → C_1^*`. -/
theorem NoisyVQC.optimizing_cost1_of_cost2_constrainedMin {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (θ_seq : ℕ → Fin L → Fin m → ℝ) (θ_star : Fin L → Fin m → ℝ)
    (hconv : Filter.Tendsto θ_seq Filter.atTop (nhds θ_star))
    (hm_gt : (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) <
      (c.outputState θ_star * subspaceObs2 hO S).trace.re)
    (hmin : c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S) θ_star =
      cost2ConstrainedMin hO S hS ((c.outputState θ_star * subspaceObs2 hO S).trace.re)) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ k > n₀,
      |c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) -
        minSubspaceEig hO S hS| < ε := by
  have hk2_pos : 0 < (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) := by
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hstage1 := (cost2State_eq_constrainedMin_iff hO (c.isDensityMatrix_outputState θ_star)
    hS hm_gt).mp (by rwa [← c.cost2_eq_cost2State])
  exact c.optimizing_cost1_from_stage1_minimizer hO hS θ_seq θ_star hconv
    (lt_trans hk2_pos hm_gt) hstage1

/-! ### Global convergence for regularized `C_{2,α}` (`main.tex:444`) -/

/-- Minimum value `C_{2,α}^* = (k_2 λ_min - k_1) / α` of the regularized surrogate `C_{2,α}`
(`main.tex:444`) over `{ρ : Tr(ρ O_2) ≥ k_2}` when `(k_2 - α) λ_min ≤ k_1`. -/
noncomputable def cost2RegMin {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) (α : ℝ) : ℝ :=
  ((subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS -
    (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)) / α

/-- Formula for `cost2RegMin`. -/
theorem cost2RegMin_eq_div {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) (α : ℝ) :
    cost2RegMin hO S hS α =
      ((subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) * minSubspaceEig hO S hS -
        (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ)) / α := by
  unfold cost2RegMin; rfl

/-- Exact algebraic decomposition of `C_{2,α}(ρ) - C_{2,α}^*` into nonnegative `C_1`-suboptimality
and `m - k_2` terms. -/
theorem cost2RegState_sub_min_eq {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty) {α : ℝ} (hα : 0 < α)
    (hm : (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) ≤ (ρ * subspaceObs2 hO S).trace.re) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₁ := O₁.trace.re / (2 ^ n : ℝ)
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let m := (ρ * O₂).trace.re
    let lamMin := minSubspaceEig hO S hS
    cost2RegState O₁ O₂ ρ α - cost2RegMin hO S hS α =
      m * (cost1State O₁ O₂ ρ - lamMin) / (m - k₂ + α) +
        (k₁ - (k₂ - α) * lamMin) * (m - k₂) / (α * (m - k₂ + α)) := by
  intro O₁ O₂ k₁ k₂ m lamMin
  have hk2_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hm_pos : 0 < m := lt_of_lt_of_le hk2_pos hm
  have hden_pos : 0 < m - k₂ + α := by linarith
  have htr1 : (ρ * tracelessObs O₁).trace.re = (ρ * O₁).trace.re - k₁ :=
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S) hρ
  have htr2 : (ρ * tracelessObs O₂).trace.re = m - k₂ :=
    trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S) hρ
  rw [cost2RegState_eq_div, cost2RegMin_eq_div, cost1State_eq_div, htr1, htr2]
  change ((ρ * O₁).trace.re - k₁) / (m - k₂ + α) - (k₂ * lamMin - k₁) / α =
    m * ((ρ * O₁).trace.re / m - lamMin) / (m - k₂ + α) +
      (k₁ - (k₂ - α) * lamMin) * (m - k₂) / (α * (m - k₂ + α))
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hden_ne : m - k₂ + α ≠ 0 := ne_of_gt hden_pos
  field_simp [hm_ne, hα_ne, hden_ne]
  ring

/-- Quantitative comparison between `C_1(ρ) - C_1^*` and `C_{2,α}(ρ) - C_{2,α}^*` on
`{ρ : Tr(ρ O_2) ≥ k_2}` under `α > 0` and `(k_2 - α) λ_min ≤ k_1`. -/
theorem cost1State_sub_min_le_cost2RegState {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty) {α : ℝ} (hα : 0 < α)
    (hcond : ((subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) - α) * minSubspaceEig hO S hS ≤
      (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ))
    (hm : (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) ≤ (ρ * subspaceObs2 hO S).trace.re) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    0 ≤ cost1State O₁ O₂ ρ - minSubspaceEig hO S hS ∧
    cost1State O₁ O₂ ρ - minSubspaceEig hO S hS ≤
      ((1 - k₂ + α) / k₂) * (cost2RegState O₁ O₂ ρ α - cost2RegMin hO S hS α) := by
  intro O₁ O₂ k₂
  set k₁ := O₁.trace.re / (2 ^ n : ℝ)
  set m := (ρ * O₂).trace.re
  set lamMin := minSubspaceEig hO S hS
  have hk2_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hm_pos : 0 < m := lt_of_lt_of_le hk2_pos hm
  have hm_le_one : m ≤ 1 := trace_mul_subspaceObs2_re_le_one hO hρ S
  have hden_pos : 0 < m - k₂ + α := by linarith
  have hC1_ge : 0 ≤ cost1State O₁ O₂ ρ - lamMin := by
    rw [← cost1_eq_trace_ratio hO hρ.posSemidef.isHermitian S, sub_nonneg]
    exact cost1Eig_ge_minSubspaceEig hO hρ hS
      (by rwa [← trace_mul_subspaceObs2_re hO ρ S])
  refine ⟨hC1_ge, ?_⟩
  have hdecomp := cost2RegState_sub_min_eq hO hρ hS hα hm
  have hterm2_nonneg : 0 ≤ (k₁ - (k₂ - α) * lamMin) * (m - k₂) / (α * (m - k₂ + α)) := by
    have h1 : 0 ≤ k₁ - (k₂ - α) * lamMin := sub_nonneg.mpr hcond
    have h2 : 0 ≤ m - k₂ := sub_nonneg.mpr hm
    positivity
  have hreg_ge : m * (cost1State O₁ O₂ ρ - lamMin) / (m - k₂ + α) ≤
      cost2RegState O₁ O₂ ρ α - cost2RegMin hO S hS α := by
    linarith [hdecomp]
  have hratio_le : (m - k₂ + α) / m ≤ (1 - k₂ + α) / k₂ := by
    rw [div_le_div_iff₀ hm_pos hk2_pos]
    nlinarith [hm, hm_le_one, hk2_pos, hα]
  calc
    cost1State O₁ O₂ ρ - lamMin
      = ((m - k₂ + α) / m) * (m * (cost1State O₁ O₂ ρ - lamMin) / (m - k₂ + α)) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hden_pos]
    _ ≤ ((1 - k₂ + α) / k₂) * (m * (cost1State O₁ O₂ ρ - lamMin) / (m - k₂ + α)) := by
        refine mul_le_mul_of_nonneg_right hratio_le ?_
        positivity
    _ ≤ ((1 - k₂ + α) / k₂) * (cost2RegState O₁ O₂ ρ α - cost2RegMin hO S hS α) := by
        refine mul_le_mul_of_nonneg_left hreg_ge ?_
        have h1k2 : 0 ≤ 1 - k₂ + α := by linarith
        positivity

/-- **Theorem 3.2 (`theo:optimization_scheme`, `main.tex:424-429`) — Global convergence for
regularized `C_{2,α}` (`main.tex:444`)**: for any iterative parameter sequence `θ_k` staying in
the non-degenerate half-space `Tr(ρ_L(θ_k) O_2) ≥ k_2` whose regularized objective satisfies
`C_{2,α}(θ_k) → C_{2,α}^*`, we have `C_1(θ_k) → C_1^* = λ_min^S` without assuming convergence of
`θ_k` in parameter space. -/
theorem NoisyVQC.optimizing_cost1_with_cost2Reg {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty) {α : ℝ} (hα : 0 < α)
    (hcond : ((subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) - α) * minSubspaceEig hO S hS ≤
      (subspaceObs1 hO S).trace.re / (2 ^ n : ℝ))
    (θ_seq : ℕ → Fin L → Fin m → ℝ)
    (hm : ∀ k, (subspaceObs2 hO S).trace.re / (2 ^ n : ℝ) ≤
      (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re)
    (hopt : Filter.Tendsto
      (fun k ↦ c.cost2Reg (subspaceObs1 hO S) (subspaceObs2 hO S) α (θ_seq k))
      Filter.atTop (nhds (cost2RegMin hO S hS α))) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ k > n₀,
      |c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) -
        minSubspaceEig hO S hS| < ε := by
  set O₁ := subspaceObs1 hO S
  set O₂ := subspaceObs2 hO S
  set k₂ := O₂.trace.re / (2 ^ n : ℝ)
  set lamMin := minSubspaceEig hO S hS
  have hk2_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    positivity
  have hupper_pos : 0 < (1 - k₂ + α) / k₂ := by
    have hk2_le_one : k₂ ≤ 1 := by
      dsimp only [k₂, O₂]
      rw [trace_subspaceObs2_re, div_le_one (by positivity)]
      have hcard : S.card ≤ Fintype.card (QubitBasis n) := Finset.card_le_univ S
      rw [card_qubitBasis] at hcard
      exact_mod_cast hcard
    have hnum : 0 < 1 - k₂ + α := by linarith
    positivity
  intro ε hε
  set δ := ε / ((1 - k₂ + α) / k₂)
  have hδ : 0 < δ := div_pos hε hupper_pos
  rw [Metric.tendsto_atTop] at hopt
  rcases hopt δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist : |c.cost2Reg O₁ O₂ α (θ_seq k) - cost2RegMin hO S hS α| < δ := by
    simpa [Real.dist_eq] using hN k (le_of_lt hk)
  have hbound := cost1State_sub_min_le_cost2RegState hO
    (c.isDensityMatrix_outputState (θ_seq k)) hS hα hcond (hm k)
  rw [c.cost1_eq_cost1State, abs_of_nonneg hbound.1]
  have hreg_lt : cost2RegState O₁ O₂ (c.outputState (θ_seq k)) α - cost2RegMin hO S hS α < δ := by
    rw [← c.cost2Reg_eq_cost2RegState]
    exact lt_of_le_of_lt (le_abs_self _) hdist
  calc
    cost1State O₁ O₂ (c.outputState (θ_seq k)) - lamMin
      ≤ ((1 - k₂ + α) / k₂) *
          (cost2RegState O₁ O₂ (c.outputState (θ_seq k)) α - cost2RegMin hO S hS α) := hbound.2
    _ < ((1 - k₂ + α) / k₂) * δ :=
        mul_lt_mul_of_pos_left hreg_lt hupper_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hupper_pos)

/-! ### Proposition 3.6: Dimension of the solution space of `C_1` (`main.tex:435-437`, `825-836`) -/

/-- Set of eigenstates in `S` attaining the minimum eigenvalue `λ_min^S`. -/
noncomputable def minSubspaceSet {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) :
    Finset (QubitBasis n) :=
  S.filter (fun i ↦ hO.eigenvalues i = minSubspaceEig hO S hS)

/-- The linear subspace spanned by eigenstates outside `S` together with minimum-eigenvalue
eigenstates inside `S` (`main.tex:834`):
`span_ℂ { |i⟩ : i ∈ Sᶜ ∪ S_min }`. -/
noncomputable def cost1SolutionSubspace {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) (hS : S.Nonempty) :
    Submodule ℂ (EuclideanSpace ℂ (QubitBasis n)) :=
  Submodule.span ℂ
    ((fun i ↦ hO.eigenvectorBasis i) ''
      ((Sᶜ ∪ minSubspaceSet hO S hS : Finset (QubitBasis n)) : Set (QubitBasis n)))

/-- Membership characterization of `cost1SolutionSubspace`: a state `ψ` lies in
`cost1SolutionSubspace hO S hS` iff `⟨j | ψ⟩ = 0` for every non-minimal eigenstate `j ∈ S`
(`main.tex:833-834`). -/
theorem mem_cost1SolutionSubspace_iff {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (ψ : EuclideanSpace ℂ (QubitBasis n)) :
    ψ ∈ cost1SolutionSubspace hO S hS ↔
      ∀ j ∈ S, hO.eigenvalues j ≠ minSubspaceEig hO S hS →
        inner ℂ (hO.eigenvectorBasis j) ψ = 0 := by
  constructor
  · intro hψ j hjS hjne
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hψ
    rintro _ ⟨i, hi, rfl⟩
    have hij : j ≠ i := by
      rintro rfl
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_compl, minSubspaceSet,
        Finset.mem_filter] at hi
      rcases hi with hnot | ⟨_, heq⟩
      · exact hnot hjS
      · exact hjne heq
    exact hO.eigenvectorBasis.orthonormal.2 hij
  · intro horth
    have hrepr := (hO.eigenvectorBasis.sum_repr' ψ).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ Sᶜ ∪ minSubspaceSet hO S hS
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    · have hiS : i ∈ S := by
        by_contra hnot
        exact hi (Finset.mem_union_left _ (Finset.mem_compl.mpr hnot))
      have hine : hO.eigenvalues i ≠ minSubspaceEig hO S hS := fun heq ↦
        hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, heq⟩))
      rw [horth i hiS hine, zero_smul]
      exact Submodule.zero_mem _

/-- Exact pure-state characterization of the minimizers of `C_1` (`main.tex:833-834`): for any
unit state `|ψ⟩` with positive support in `S`, `C_1(|ψ⟩⟨ψ|) = λ_min^S` iff
`|ψ⟩ ∈ cost1SolutionSubspace hO S hS`. -/
theorem cost1Eig_pureState_eq_min_iff {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    {ψ : EuclideanSpace ℂ (QubitBasis n)} (hψ : ‖ψ‖ = 1)
    (hpos : 0 < ∑ i ∈ S, measProb hO (pureState ψ) i) :
    cost1Eig hO S (pureState ψ) = minSubspaceEig hO S hS ↔
      ψ ∈ cost1SolutionSubspace hO S hS := by
  rw [cost1Eig_eq_minSubspaceEig_iff hO (isDensityMatrix_pureState hψ) hS hpos,
    mem_cost1SolutionSubspace_iff hO hS ψ]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [measProb_pureState, sq_eq_zero_iff, norm_eq_zero]

/-- **Proposition 3.6 (`prop:cost1_soldim`, `main.tex:435-437`, `825-836`)** in full generality
(allowing a possibly degenerate minimum eigenvalue on `S`):
`dim_ℂ (cost1SolutionSubspace hO S hS) = 2^n - |S| + |S_min|`. -/
theorem finrank_cost1SolutionSubspace {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty) :
    Module.finrank ℂ (cost1SolutionSubspace hO S hS) =
      2 ^ n - S.card + (minSubspaceSet hO S hS).card := by
  set T : Finset (QubitBasis n) := Sᶜ ∪ minSubspaceSet hO S hS
  have hli : LinearIndependent ℂ (fun i : T ↦ hO.eigenvectorBasis i.1) :=
    hO.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : T ↦ hO.eigenvectorBasis i.1) =
      (fun i ↦ hO.eigenvectorBasis i) '' (T : Set (QubitBasis n)) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop]
  have hfin : Module.finrank ℂ (cost1SolutionSubspace hO S hS) = Fintype.card T := by
    unfold cost1SolutionSubspace
    rw [← hrange]
    exact finrank_span_eq_card hli
  rw [hfin, Fintype.card_coe]
  have hdisj : Disjoint Sᶜ (minSubspaceSet hO S hS) :=
    Disjoint.mono_right (Finset.filter_subset _ _) disjoint_compl_left
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, card_qubitBasis]

/-- **Proposition 3.6 (`prop:cost1_soldim`, `main.tex:436`)** when the minimum eigenvalue in `S` is
unique (`|S_min| = 1`, matching `main.tex:833`):
`dim_ℂ (cost1SolutionSubspace hO S hS) = 2^n - |S| + 1`. -/
theorem finrank_cost1SolutionSubspace_unique_min {n : ℕ}
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (huniq : (minSubspaceSet hO S hS).card = 1) :
    Module.finrank ℂ (cost1SolutionSubspace hO S hS) = 2 ^ n - S.card + 1 := by
  rw [finrank_cost1SolutionSubspace hO hS, huniq]

/-! ### Private helpers for the Section 3.3 counterexample and witness -/

private theorem trace_mul_pureState_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (x : ι) :
    (pureState v * pureState (EuclideanSpace.single x (1 : ℂ))).trace.re = ‖v.ofLp x‖ ^ 2 := by
  rw [pureState_euclideanSingle, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, pureState_apply]
  have h1 : ∀ y : ι,
      ∑ z : ι, v.ofLp y * star (v.ofLp z) * (if x = z ∧ x = y then (1 : ℂ) else 0) =
        if y = x then v.ofLp x * star (v.ofLp x) else 0 := fun y ↦ by
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte]
      calc
        _ = ∑ z : ι, if z = y then v.ofLp y * star (v.ofLp z) else 0 :=
            Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z = y <;> simp [hz, Ne.symm]
        _ = v.ofLp y * star (v.ofLp y) := by rw [Finset.sum_ite_eq' Finset.univ y]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      exact Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hy]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h),
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private def zeroNoise : LocalPauliParams :=
  { qX := 0, qY := 0, qZ := 0, qX_nonneg := le_rfl, qY_nonneg := le_rfl, qZ_nonneg := le_rfl,
    sum_le_one := by norm_num }

private theorem zeroNoise_isPhysical : zeroNoise.IsPhysical := by
  rw [LocalPauliParams.isPhysical_iff]; simp [zeroNoise]

private theorem zeroNoise_channel {n : ℕ} {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hM : M.IsHermitian) : localPauliChannel n zeroNoise M = M := by
  calc
    localPauliChannel n zeroNoise M
      = ((localPauliChannel n zeroNoise M).trace / (2 ^ n : ℂ)) • 1 +
          ∑ s : NonIdPauli n,
            (pauliWeight (localPauliChannel n zeroNoise M) s : ℂ) • hermPauliString n s.1 :=
        pauli_representation (localPauliChannel_isHermitian n zeroNoise hM)
    _ = (M.trace / (2 ^ n : ℂ)) • 1 +
          ∑ s : NonIdPauli n, (pauliWeight M s : ℂ) • hermPauliString n s.1 := by
        rw [trace_localPauliChannel]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pauliWeight_apply, pauliWeight_apply, pauliCoeff_localPauliChannel n zeroNoise hM s]
        have hprod : (∏ k : Fin n, zeroNoise.eigenval (s.1.1 k) (s.1.2 k)) = 1 :=
          Finset.prod_eq_one fun k _ ↦ by cases s.1.1 k <;> cases s.1.2 k <;> simp [zeroNoise]
        rw [hprod, one_mul]
    _ = M := (pauli_representation hM).symm

private abbrev optPIX : PauliIndex 2 := (![false, true], ![false, false])

private noncomputable def optLayerIX : VQCLayer 2 1 :=
  { H := fun _ ↦ hermPauliString 2 optPIX, R := fun _ ↦ 0,
    isHermitian_H := fun _ ↦ hermPauliString_isHermitian 2 optPIX,
    isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }

private noncomputable def optCircuitIX (ψ : EuclideanSpace ℂ (QubitBasis 2)) (hψ : ‖ψ‖ = 1) :
    NoisyVQC 2 1 1 :=
  { layers := fun _ ↦ optLayerIX, noise := zeroNoise, initState := pureState ψ,
    isDensityMatrix_initState := isDensityMatrix_pureState hψ }

section OptInvolutiveExp

open scoped Matrix.Norms.Operator

private theorem opt_exp_neg_I_smul_involutive {n : ℕ}
    {P : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hP2 : P * P = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) =
      (Real.cos t : ℂ) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) -
        (Complex.I * Real.sin t) • P := by
  let _ : CompleteSpace (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpCompleteSpace
  let F : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun u ↦
    (Real.cos u : ℂ) • 1 - (Complex.I * Real.sin u) • P
  let H : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun u ↦
    NormedSpace.exp (u • (Complex.I • P)) * F u
  have hH0 : H 0 = 1 := by simp [H, F]
  have hderiv : ∀ u : ℝ, HasDerivAt H 0 u := fun u ↦ by
    have hE : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (Complex.I • P)))
        (NormedSpace.exp (u • (Complex.I • P)) * (Complex.I • P)) u :=
      hasDerivAt_exp_smul_const (Complex.I • P) u
    have hc : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ)) (-(Real.sin u : ℂ)) u := by
      simpa using (Real.hasDerivAt_cos u).ofReal_comp
    have hs : HasDerivAt (fun v : ℝ ↦ Complex.I * (Real.sin v : ℂ))
        (Complex.I * (Real.cos u : ℂ)) u := by
      simpa using ((Real.hasDerivAt_sin u).ofReal_comp).const_mul Complex.I
    have hF : HasDerivAt F ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) u :=
      (hc.smul_const (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ)).sub (hs.smul_const P)
    have hmul := hE.mul hF
    have hcalc : (Complex.I • P) * F u +
        ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) = 0 := by
      simp only [F, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hP2,
        smul_smul]
      ext y z
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      linear_combination -(Real.sin u : ℂ) *
        (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) y z * Complex.I_mul_I
    have hzero : NormedSpace.exp (u • (Complex.I • P)) * (Complex.I • P) * F u +
        NormedSpace.exp (u • (Complex.I • P)) *
          ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add, hcalc, Matrix.mul_zero]
    rwa [hzero] at hmul
  have hHt : H t = 1 := by
    rw [is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0, hH0]
  have hinv : NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) *
      NormedSpace.exp (t • (Complex.I • P)) = 1 := by
    rw [show (-Complex.I) • ((t : ℂ) • P) = -(t • (Complex.I • P)) by
      rw [← Complex.coe_smul, neg_smul, smul_comm]]
    exact Matrix.exp_neg_mul_exp _
  calc
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P))
      = NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) * H t := by rw [hHt, Matrix.mul_one]
    _ = (NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) *
          NormedSpace.exp (t • (Complex.I • P))) * F t := by simp only [H, Matrix.mul_assoc]
    _ = F t := by rw [hinv, Matrix.one_mul]

end OptInvolutiveExp

private theorem optCircuitIX_outputState (ψ : EuclideanSpace ℂ (QubitBasis 2)) (hψ : ‖ψ‖ = 1)
    (t : ℝ) :
    (optCircuitIX ψ hψ).outputState (fun _ _ ↦ t) =
      pureState (WithLp.toLp 2
        ((((Real.cos t : ℂ) • (1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) -
            (Complex.I * Real.sin t) • hermPauliString 2 optPIX)).mulVec ψ.ofLp)) := by
  have hgen : optLayerIX.generator (fun _ ↦ t) = (t : ℂ) • hermPauliString 2 optPIX := by
    rw [VQCLayer.generator_eq_sum]; simp [optLayerIX]
  have hU : optLayerIX.unitary (fun _ ↦ t) =
      (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • hermPauliString 2 optPIX := by
    rw [VQCLayer.unitary_eq_exp, hgen]
    exact opt_exp_neg_I_smul_involutive (hermPauliString_mul_self 2 optPIX) t
  have hconj_herm : (optLayerIX.apply (fun _ ↦ t) (pureState ψ)).IsHermitian := by
    rw [VQCLayer.apply_eq_conj]
    exact ((isDensityMatrix_pureState hψ).conj_unitary
      (optLayerIX.unitary_mem_unitaryGroup (fun _ ↦ t))).posSemidef.isHermitian
  rw [(optCircuitIX ψ hψ).outputState_eq_stateAt, (optCircuitIX ψ hψ).stateAt_succ,
    (optCircuitIX ψ hψ).stateAt_zero, (optCircuitIX ψ hψ).noisyLayer_eq_channel]
  change localPauliChannel 2 zeroNoise (optLayerIX.apply (fun _ ↦ t) (pureState ψ)) = _
  rw [zeroNoise_channel hconj_herm, VQCLayer.apply_eq_conj, hU]
  exact matrix_conj_pureState _ _

private theorem optCircuitIX_measProb_of_support {O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ}
    (hO : O.IsHermitian) {ψ : EuclideanSpace ℂ (QubitBasis 2)} (hψ : ‖ψ‖ = 1)
    (hsupp : ∀ w : QubitBasis 2, w 1 = true → ψ.ofLp w = 0)
    {i b : QubitBasis 2} (hb : b 1 = false)
    (hpure : pureState (hO.eigenvectorBasis i) = pureState (EuclideanSpace.single b 1)) (t : ℝ) :
    measProb hO ((optCircuitIX ψ hψ).outputState (fun _ _ ↦ t)) i =
      ‖ψ.ofLp b‖ ^ 2 * Real.cos t ^ 2 := by
  have hIX : (hermPauliString 2 optPIX).mulVec ψ.ofLp b = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    cases hw1 : w 1
    · simp [optPIX, hermPauliString_apply, Fin.prod_univ_two, singlePauli_ff, singlePauli_tf,
        pauliX_apply, hb, hw1]
    · rw [hsupp w hw1, mul_zero]
  rw [measProb_eq, optCircuitIX_outputState, hpure, trace_mul_pureState_single]
  change ‖((((Real.cos t : ℂ) • (1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) -
      (Complex.I * Real.sin t) • hermPauliString 2 optPIX)).mulVec ψ.ofLp) b‖ ^ 2 = _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hIX, mul_zero, sub_zero, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem cos_sq_arccos_seq (k : ℕ) :
    Real.cos (Real.arccos (Real.sqrt (1 / 2 + 1 / ((k : ℝ) + 4)))) ^ 2 =
      1 / 2 + 1 / ((k : ℝ) + 4) := by
  have hpos : (0 : ℝ) ≤ 1 / 2 + 1 / ((k : ℝ) + 4) := by positivity
  have hle1 : 1 / 2 + 1 / ((k : ℝ) + 4) ≤ 1 := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith
    have hdiv : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  rw [Real.cos_arccos (le_trans (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_le_one.mpr hle1),
    Real.sq_sqrt hpos]

private theorem tendsto_inv_add_four :
    Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) Filter.atTop (nhds 0) := by
  have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 4) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd

/-- Shared 2-qubit diagonal observable `O = diag(0, 2, 3, 4)` and subspace `S = {|00⟩, |10⟩}`
used by both the Theorem 3.2 counterexample and the Section 3.3 joint-hypothesis witness. -/
private theorem twoQubitOptObs :
    ∃ (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) (hO : O.IsHermitian)
      (S : Finset (QubitBasis 2)) (hS : S.Nonempty) (i00 i10 : QubitBasis 2),
      i00 ≠ i10 ∧ S = {i00, i10} ∧
      hO.eigenvalues i00 = 0 ∧ hO.eigenvalues i10 = 2 ∧
      pureState (hO.eigenvectorBasis i00) =
        pureState (EuclideanSpace.single (![false, false] : QubitBasis 2) 1) ∧
      pureState (hO.eigenvectorBasis i10) =
        pureState (EuclideanSpace.single (![true, false] : QubitBasis 2) 1) ∧
      minSubspaceEig hO S hS = 0 ∧
      (subspaceObs1 hO S).trace.re = 2 ∧
      (subspaceObs2 hO S).trace.re = 2 := by
  let b00 : QubitBasis 2 := ![false, false]
  let b10 : QubitBasis 2 := ![true, false]
  let d : QubitBasis 2 → ℝ := fun x ↦
    if x 0 = false ∧ x 1 = false then 0
    else if x 0 = true ∧ x 1 = false then 2
    else if x 0 = false ∧ x 1 = true then 3
    else 4
  have hd : Function.Injective d := by
    intro x y hxy
    ext k; fin_cases k
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
        simp [d, hx0, hx1, hy0, hy1] at hxy ⊢
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
        simp [d, hx0, hx1, hy0, hy1] at hxy ⊢
  let O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
  have hO : O.IsHermitian := by
    dsimp only [O]
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext x y; by_cases h : x = y <;> simp [h]
  rcases diagonal_injective_eigensystem d hd with ⟨σ, hσ_val, hσ_pure⟩
  let i00 := σ.symm b00
  let i10 := σ.symm b10
  have hi_ne : i00 ≠ i10 := fun h ↦ by
    have := congrArg σ h
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
    exact Bool.false_ne_true (congrFun this 0)
  let S : Finset (QubitBasis 2) := {i00, i10}
  have hS : S.Nonempty := ⟨i00, Finset.mem_insert_self _ _⟩
  have hlam00 : hO.eigenvalues i00 = 0 := by
    rw [hσ_val i00, σ.apply_symm_apply]; simp [d, b00]
  have hlam10 : hO.eigenvalues i10 = 2 := by
    rw [hσ_val i10, σ.apply_symm_apply]; simp [d, b10]
  have hmin : minSubspaceEig hO S hS = 0 := by
    rw [minSubspaceEig_eq_inf']
    simp [S, Finset.inf'_insert, hlam00, hlam10]
  have htr1 : (subspaceObs1 hO S).trace.re = 2 := by
    rw [trace_subspaceObs1_re, Finset.sum_pair hi_ne, hlam00, hlam10]; norm_num
  have htr2 : (subspaceObs2 hO S).trace.re = 2 := by
    rw [trace_subspaceObs2_re, Finset.card_pair hi_ne]; norm_num
  exact ⟨O, hO, S, hS, i00, i10, hi_ne, rfl, hlam00, hlam10,
    by rw [hσ_pure i00, σ.apply_symm_apply],
    by rw [hσ_pure i10, σ.apply_symm_apply], hmin, htr1, htr2⟩

/-! ### Counterexample to literal unregularized Theorem 3.2 (`main.tex:424-429`) -/

/-- **Counterexample to the literal unregularized Theorem 3.2 (`theo:optimization_scheme`,
`main.tex:424-429`)**: on a concrete 2-qubit noiseless `NoisyVQC` with `O = diag(0, 2, 3, 4)` and
`S = {|00⟩, |10⟩}` (`C_1^* = 0`, `k_1 = k_2 = 1/2`), there exists a convergent parameter sequence
`θ_k → θ^*` with `Tr(ρ_L(θ_k) O_2) > k_2` for all `k` whose unregularized `C_2(θ_k)` is strictly
decreasing and diverges to `-∞` (the global infimum of `C_2`), while `C_1(θ_k) = 1/2` identically,
staying at distance `1/2` from `C_1^* = 0`. -/
theorem optimization_scheme_unregularized_counterexample :
    ∃ (c : NoisyVQC 2 1 1) (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 2)) (hS : S.Nonempty)
      (θ_seq : ℕ → Fin 1 → Fin 1 → ℝ) (θ_star : Fin 1 → Fin 1 → ℝ),
      c.noise.IsPhysical ∧
      Filter.Tendsto θ_seq Filter.atTop (nhds θ_star) ∧
      (∀ k, (subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ) <
        (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re) ∧
      StrictAnti (fun k ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k)) ∧
      Filter.Tendsto (fun k ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k))
        Filter.atTop Filter.atBot ∧
      minSubspaceEig hO S hS = 0 ∧
      (∀ k, c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) = 1 / 2) ∧
      ¬(∀ ε > 0, ∃ n₀ : ℕ, ∀ k > n₀,
        |c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) -
          minSubspaceEig hO S hS| < ε) := by
  rcases twoQubitOptObs with
    ⟨O, hO, S, hS, i00, i10, hi_ne, hS_eq, hlam00, hlam10, hpure00, hpure10, hmin, htr1, htr2⟩
  let b00 : QubitBasis 2 := ![false, false]
  let b10 : QubitBasis 2 := ![true, false]
  let ψ₀ : EuclideanSpace ℂ (QubitBasis 2) :=
    (Real.sqrt (3 / 4) : ℂ) • EuclideanSpace.single b00 1 +
      (Real.sqrt (1 / 4) : ℂ) • EuclideanSpace.single b10 1
  have hb_ne : b00 ≠ b10 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have horth : inner ℂ ((Real.sqrt (3 / 4) : ℂ) • EuclideanSpace.single b00 (1 : ℂ))
        ((Real.sqrt (1 / 4) : ℂ) • EuclideanSpace.single b10 (1 : ℂ)) = 0 := by
      rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
      simp [hb_ne]
    have hnb00 : ‖EuclideanSpace.single b00 (1 : ℂ)‖ = 1 := by simp
    have hnb10 : ‖EuclideanSpace.single b10 (1 : ℂ)‖ = 1 := by simp
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      dsimp only [ψ₀]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
        norm_smul, norm_smul, hnb00, hnb10, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  let c : NoisyVQC 2 1 1 := optCircuitIX ψ₀ hψ₀_norm
  have hsupp : ∀ w : QubitBasis 2, w 1 = true → ψ₀.ofLp w = 0 := fun w hw1 ↦ by
    have hw00 : w ≠ b00 := fun h ↦ by have := congrFun h 1; simp [b00, hw1] at this
    have hw10 : w ≠ b10 := fun h ↦ by have := congrFun h 1; simp [b10, hw1] at this
    simp [ψ₀, hw00, hw10]
  have hprob_t : ∀ t : ℝ,
      measProb hO (c.outputState (fun _ _ ↦ t)) i00 = (3 / 4 : ℝ) * Real.cos t ^ 2 ∧
      measProb hO (c.outputState (fun _ _ ↦ t)) i10 = (1 / 4 : ℝ) * Real.cos t ^ 2 := fun t ↦ by
    have hψ00 : ψ₀.ofLp b00 = (Real.sqrt (3 / 4) : ℂ) := by simp [ψ₀, hb_ne]
    have hψ10 : ψ₀.ofLp b10 = (Real.sqrt (1 / 4) : ℂ) := by simp [ψ₀, Ne.symm hb_ne]
    constructor
    · rw [optCircuitIX_measProb_of_support hO hψ₀_norm hsupp (b := b00) rfl hpure00 t, hψ00,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    · rw [optCircuitIX_measProb_of_support hO hψ₀_norm hsupp (b := b10) rfl hpure10 t, hψ10,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  let t_seq : ℕ → ℝ := fun k ↦ Real.arccos (Real.sqrt (1 / 2 + 1 / ((k : ℝ) + 4)))
  let t_star : ℝ := Real.arccos (Real.sqrt (1 / 2))
  let θ_seq : ℕ → Fin 1 → Fin 1 → ℝ := fun k _ _ ↦ t_seq k
  let θ_star : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ t_star
  have htr_seq : ∀ k : ℕ,
      (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re = 1 / 2 + 1 / ((k : ℝ) + 4) ∧
      (c.outputState (θ_seq k) * subspaceObs1 hO S).trace.re =
        (1 / 2) * (1 / 2 + 1 / ((k : ℝ) + 4)) := by
    intro k
    rcases hprob_t (t_seq k) with ⟨hp00, hp10⟩
    constructor
    · rw [trace_mul_subspaceObs2_re, hS_eq, Finset.sum_pair hi_ne]
      change measProb hO (c.outputState (fun _ _ ↦ t_seq k)) i00 +
        measProb hO (c.outputState (fun _ _ ↦ t_seq k)) i10 = _
      rw [hp00, hp10, ← add_mul, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, one_mul,
        cos_sq_arccos_seq k]
    · rw [trace_mul_subspaceObs1_re hO
        (c.isDensityMatrix_outputState (θ_seq k)).posSemidef.isHermitian S,
        hS_eq, Finset.sum_pair hi_ne, hlam00, hlam10]
      change 0 * measProb hO (c.outputState (fun _ _ ↦ t_seq k)) i00 +
        2 * measProb hO (c.outputState (fun _ _ ↦ t_seq k)) i10 = _
      rw [hp10, cos_sq_arccos_seq k]; ring
  have hC1_seq : ∀ k : ℕ, c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) = 1 / 2 := by
    intro k
    rcases htr_seq k with ⟨h2, h1⟩
    rw [c.cost1_eq_cost1State, cost1State_eq_div, h1, h2]
    have hpos : (0 : ℝ) < 1 / 2 + 1 / ((k : ℝ) + 4) := by positivity
    field_simp [ne_of_gt hpos]
  have hC2_seq : ∀ k : ℕ,
      c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k) = 1 / 2 - ((k : ℝ) + 4) / 4 := by
    intro k
    rcases htr_seq k with ⟨h2, h1⟩
    rw [c.cost2_eq_cost2State, cost2State_eq_div,
      trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S)
        (c.isDensityMatrix_outputState (θ_seq k)),
      trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S)
        (c.isDensityMatrix_outputState (θ_seq k)),
      h1, h2, htr1, htr2]
    have hne : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hne]
    ring
  refine ⟨c, O, hO, S, hS, θ_seq, θ_star, zeroNoise_isPhysical, ?_, ?_, ?_, ?_, hmin, hC1_seq,
    ?_⟩
  · rw [tendsto_pi_nhds]
    intro _
    rw [tendsto_pi_nhds]
    intro _
    have harg : Filter.Tendsto (fun k : ℕ ↦ 1 / 2 + 1 / ((k : ℝ) + 4))
        Filter.atTop (nhds (1 / 2)) := by
      simpa using tendsto_const_nhds.add tendsto_inv_add_four
    exact (Real.continuous_arccos.comp Real.continuous_sqrt).continuousAt.tendsto.comp harg
  · intro k
    rw [htr2, (htr_seq k).1]
    have hk4 : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
    linarith
  · intro a b hab
    dsimp only
    rw [hC2_seq a, hC2_seq b]
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  · have hlin : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) - ((k : ℝ) + 4) / 4)
        Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt (2 - 4 * M)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    exact hlin.congr (fun k ↦ (hC2_seq k).symm)
  · intro hall
    rcases hall (1 / 4) (by norm_num) with ⟨n₀, hn₀⟩
    have h := hn₀ (n₀ + 1) (Nat.lt_succ_self n₀)
    rw [hC1_seq (n₀ + 1), hmin] at h
    norm_num at h

/-! ### Non-degenerate joint-hypothesis witness for Section 3.3 -/

/-- **Non-degenerate joint-hypothesis witness for Section 3.3**: exhibits a concrete 2-qubit
observable `O = diag(0, 2, 3, 4)`, proper subspace `S = {|00⟩, |10⟩}` (`|S| = 2 < 4`), and
regularization `α = 1/4 > 0` simultaneously inhabiting Proposition 3.5 (`0 < |S| < 2^2` and
non-constant eigenvalues), Proposition 3.6 (`dim = 2^2 - 2 + 1 = 3`), and regularized Theorem 3.2
(with a concrete sequence achieving `C_{2,α}(ρ_k) → C_{2,α}^* = -2` and `C_1(ρ_k) → 0`). -/
theorem optimization_results_witness :
    ∃ (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) (hO : O.IsHermitian)
      (S : Finset (QubitBasis 2)) (hS : S.Nonempty) (α : ℝ),
      S.card < 2 ^ 2 ∧
      (∃ j ∈ S, minSubspaceEig hO S hS < hO.eigenvalues j) ∧
      (minSubspaceSet hO S hS).card = 1 ∧
      Module.finrank ℂ (cost1SolutionSubspace hO S hS) = 3 ∧
      0 < α ∧
      ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ) - α) * minSubspaceEig hO S hS ≤
        (subspaceObs1 hO S).trace.re / (2 ^ 2 : ℝ) ∧
      (∃ (c : NoisyVQC 2 1 1) (θ_seq : ℕ → Fin 1 → Fin 1 → ℝ),
        (∀ k, (subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ) ≤
          (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re) ∧
        Filter.Tendsto
          (fun k ↦ c.cost2Reg (subspaceObs1 hO S) (subspaceObs2 hO S) α (θ_seq k))
          Filter.atTop (nhds (cost2RegMin hO S hS α)) ∧
        Filter.Tendsto
          (fun k ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k))
          Filter.atTop (nhds (minSubspaceEig hO S hS))) := by
  rcases twoQubitOptObs with
    ⟨O, hO, S, hS, i00, i10, hi_ne, hS_eq, hlam00, hlam10, hpure00, hpure10, hmin, htr1, htr2⟩
  let b00 : QubitBasis 2 := ![false, false]
  let b10 : QubitBasis 2 := ![true, false]
  have hS_card : S.card = 2 := by rw [hS_eq, Finset.card_pair hi_ne]
  have hmin_set : minSubspaceSet hO S hS = {i00} := by
    ext x
    simp only [minSubspaceSet, Finset.mem_filter, Finset.mem_singleton]
    rw [hmin, hS_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · linarith [hlam10]
    · rintro rfl
      exact ⟨Or.inl rfl, hlam00⟩
  have huniq : (minSubspaceSet hO S hS).card = 1 := by rw [hmin_set]; simp
  have hfin : Module.finrank ℂ (cost1SolutionSubspace hO S hS) = 3 := by
    rw [finrank_cost1SolutionSubspace_unique_min hO hS huniq, hS_card]; norm_num
  have hcond : ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ) - (1 / 4 : ℝ)) *
      minSubspaceEig hO S hS ≤ (subspaceObs1 hO S).trace.re / (2 ^ 2 : ℝ) := by
    rw [hmin, mul_zero, htr1]; norm_num
  have hnb00 : ‖EuclideanSpace.single b00 (1 : ℂ)‖ = 1 := by simp
  let c : NoisyVQC 2 1 1 := optCircuitIX (EuclideanSpace.single b00 1) hnb00
  let t_seq : ℕ → ℝ := fun k ↦ Real.arccos (Real.sqrt (1 / 2 + 1 / ((k : ℝ) + 4)))
  let θ_seq : ℕ → Fin 1 → Fin 1 → ℝ := fun k _ _ ↦ t_seq k
  have hsupp : ∀ w : QubitBasis 2, w 1 = true →
      (EuclideanSpace.single b00 (1 : ℂ)).ofLp w = 0 := fun w hw1 ↦ by
    have hw00 : w ≠ b00 := fun h ↦ by have := congrFun h 1; simp [b00, hw1] at this
    simp [hw00]
  have htr_seq : ∀ k : ℕ,
      (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re = 1 / 2 + 1 / ((k : ℝ) + 4) ∧
      (c.outputState (θ_seq k) * subspaceObs1 hO S).trace.re = 0 := by
    intro k
    have hp00 : measProb hO (c.outputState (θ_seq k)) i00 = 1 / 2 + 1 / ((k : ℝ) + 4) := by
      have h1 : (EuclideanSpace.single b00 (1 : ℂ)).ofLp b00 = 1 := by simp
      rw [optCircuitIX_measProb_of_support hO hnb00 hsupp (b := b00) rfl hpure00 (t_seq k), h1]
      simpa [t_seq] using cos_sq_arccos_seq k
    have hp10 : measProb hO (c.outputState (θ_seq k)) i10 = 0 := by
      have hne00 : b10 ≠ b00 := fun h ↦ Bool.false_ne_true (congrFun h 0).symm
      have h0 : (EuclideanSpace.single b00 (1 : ℂ)).ofLp b10 = 0 := by simp [hne00]
      rw [optCircuitIX_measProb_of_support hO hnb00 hsupp (b := b10) rfl hpure10 (t_seq k), h0]
      simp
    constructor
    · rw [trace_mul_subspaceObs2_re, hS_eq, Finset.sum_pair hi_ne, hp00, hp10, add_zero]
    · rw [trace_mul_subspaceObs1_re hO
        (c.isDensityMatrix_outputState (θ_seq k)).posSemidef.isHermitian S,
        hS_eq, Finset.sum_pair hi_ne, hlam00, hlam10, hp10]; ring
  have hopt_reg : Filter.Tendsto
      (fun k ↦ c.cost2Reg (subspaceObs1 hO S) (subspaceObs2 hO S) (1 / 4) (θ_seq k))
      Filter.atTop (nhds (cost2RegMin hO S hS (1 / 4))) := by
    have hmin_reg : cost2RegMin hO S hS (1 / 4) = -2 := by
      rw [cost2RegMin_eq_div, hmin, htr1]; norm_num
    rw [hmin_reg]
    have hval : ∀ k : ℕ,
        c.cost2Reg (subspaceObs1 hO S) (subspaceObs2 hO S) (1 / 4) (θ_seq k) =
          -(1 / 2) / (1 / ((k : ℝ) + 4) + 1 / 4) := by
      intro k
      rcases htr_seq k with ⟨h2, h1⟩
      rw [c.cost2Reg_eq_cost2RegState, cost2RegState_eq_div,
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S)
          (c.isDensityMatrix_outputState (θ_seq k)),
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S)
          (c.isDensityMatrix_outputState (θ_seq k)),
        h1, h2, htr1, htr2]
      ring
    have hden : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4) + 1 / 4)
        Filter.atTop (nhds (1 / 4)) := by
      simpa using tendsto_inv_add_four.add tendsto_const_nhds
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ -(1 / 2 : ℝ) / (1 / ((k : ℝ) + 4) + 1 / 4))
        Filter.atTop (nhds (-(1 / 2 : ℝ) / (1 / 4))) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [show -(1 / 2 : ℝ) / (1 / 4) = -2 by norm_num] at hdiv
    exact hdiv.congr (fun k ↦ (hval k).symm)
  have hm_ge : ∀ k : ℕ, (subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ) ≤
      (c.outputState (θ_seq k) * subspaceObs2 hO S).trace.re := by
    intro k
    rw [htr2, (htr_seq k).1]
    have hk4 : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
    linarith
  have hC1_tend : Filter.Tendsto
      (fun k ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (θ_seq k))
      Filter.atTop (nhds (minSubspaceEig hO S hS)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases c.optimizing_cost1_with_cost2Reg hO hS (by norm_num : (0 : ℝ) < 1 / 4) hcond θ_seq
      hm_ge hopt_reg ε hε with ⟨N, hN⟩
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq] using hN k (by omega)
  exact ⟨O, hO, S, hS, 1 / 4, by omega, ⟨i10, by simp [hS_eq], by linarith [hmin, hlam10]⟩, huniq,
    hfin, by norm_num, hcond, c, θ_seq, hm_ge, hopt_reg, hC1_tend⟩

end

end Papers.arxiv_2111_13209
