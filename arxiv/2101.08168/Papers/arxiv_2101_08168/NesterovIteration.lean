module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2101_08168.ResidualPolynomials
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Linear Nesterov Iteration in Hilbert Spaces and A Priori Regularization Convergence

Formalizes the linear Nesterov accelerated Landweber iteration in general (possibly
infinite-dimensional) Hilbert spaces over `RCLike 𝕜`, its spectral filter and residual polynomial
representations, Remark 1 parameter-boundary continuity ($\beta \to -1^+$), Proposition 1
($O(k \delta)$ stability), and Theorem 3 (strong convergence without source conditions under an
a priori stopping rule) from Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration
for linear ill-posed problems* (`arXiv:2101.08168v1`,
`mainnest.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Minimum-norm solutions**: `IsMinNormSolution`, `isMinNormSolution_def`,
  `isMinNormSolution_iff`, `isMinNormSolution_iff_mem_orthogonal_ker`,
  `IsMinNormSolution.unique`, `isMinNormSolution_starProjection_orthogonal_ker`.
* **Nesterov iteration and auxiliary extrapolation**: `nesterovIterate`,
  `nesterovIterate_def`, `nesterovIterate_zero`, `nesterovIterate_one`,
  `nesterovIterate_add_two`, `nesterovIterate_succ_of_pos`, `nesterovExtrapolate`,
  `nesterovExtrapolate_def`, `nesterovExtrapolate_zero`, `nesterovExtrapolate_succ`,
  `nesterovIterate_succ_eq_extrapolate`, `nesterovIterate_zero_right`, `nesterovIterate_add`,
  `nesterovIterate_smul`, `nesterovIterate_sub`, `nesterovIterate_mem_orthogonal_ker`,
  `nesterovIterate_const_zero_succ`, `tendsto_nesterovIterate_neg_one`.
* **Operator residual and spectral filter representations**:
  `sub_apply_nesterovIterate_eq_aeval`, `nesterovIterate_eq_aeval_filter`,
  `nesterovIterate_apply_sub_eq_neg_aeval`,
  `sub_apply_nesterovIterate_eq_cfc_restrictScalars`,
  `nesterovIterate_eq_cfc_filter_restrictScalars`,
  `nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars`.
* **Data-error stability (Proposition 1)**:
  `norm_sub_nesterovIterate_le_tight`, `norm_sub_nesterovIterate_le`,
  `norm_sub_nesterovIterate_chain`, `not_norm_sub_nesterovIterate_chain_zero`.
* **Strong convergence without source conditions (Theorem 3)**:
  `norm_nesterovIterate_sub_le_tight`, `norm_nesterovIterate_sub_le`,
  `tendsto_nesterovIterate_exact`, `tendsto_nesterovIterate_exact_of_apply_eq`,
  `tendsto_nesterovIterate_of_apriori`.
* **Infinite-dimensional non-vacuity witness**:
  `exists_nesterovIterate_apriori_witness_l2`.

## Source correspondence

* Section 1 (`\label{Nfirst}`, `\label{achoice}`, lines 53–66):
  `nesterovIterate`, `nesterovExtrapolate`, `IsMinNormSolution`.
* Section 2 (lines 152–180): `sub_apply_nesterovIterate_eq_aeval`,
  `nesterovIterate_eq_aeval_filter`, `nesterovIterate_apply_sub_eq_neg_aeval`,
  `nesterovIterate_const_zero_succ`.
* Section 2, Remark 1 (lines 284–293): `tendsto_nesterovIterate_neg_one`.
* Section 3.2, Proposition 1 (`\label{estdata}`, lines 497–507):
  `norm_sub_nesterovIterate_le_tight`, `norm_sub_nesterovIterate_le`,
  `norm_sub_nesterovIterate_chain`, `not_norm_sub_nesterovIterate_chain_zero`.
* Section 3.2, Theorem 3 (`\label{th:conv}`, lines 541–558):
  `tendsto_nesterovIterate_exact`, `tendsto_nesterovIterate_of_apriori`.

## Boundary and domain notes

* Domain note: in Section 3.2, Proposition 1 (`\label{estdata}`, Eq. (16)), the middle-to-right
  comparison `√2 * √((k - 1)² + (k + 1) / 2) * δ ≤ √2 * k * δ` holds on the positive iteration
  domain `1 ≤ k` (sharpness at `k = 0` is recorded in `not_norm_sub_nesterovIterate_chain_zero`),
  while both individual stability bounds
  `‖x_k^δ - x_k‖ ≤ √2 * √((k - 1)² + (k + 1) / 2) * δ` and `‖x_k^δ - x_k‖ ≤ √2 * k * δ`
  hold for all `k : ℕ` because `x_0^δ = x_0 = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08168

open Filter Topology ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Polynomial

/-! ### 1. Minimum-Norm Solutions -/

section MinNormSolution

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A vector `x : X` is a **minimum-norm solution** of `A x = y` if `A x = y` and `‖x‖ ≤ ‖z‖`
for every `z : X` with `A z = y`. -/
def IsMinNormSolution (A : X →L[𝕜] Y) (y : Y) (x : X) : Prop :=
  A x = y ∧ ∀ z : X, A z = y → ‖x‖ ≤ ‖z‖

/-- Definitional expansion of `IsMinNormSolution`. -/
theorem isMinNormSolution_def (A : X →L[𝕜] Y) (y : Y) (x : X) :
    IsMinNormSolution A y x = (A x = y ∧ ∀ z : X, A z = y → ‖x‖ ≤ ‖z‖) :=
  rfl

@[simp, grind =]
theorem isMinNormSolution_iff (A : X →L[𝕜] Y) (y : Y) (x : X) :
    IsMinNormSolution A y x ↔ A x = y ∧ ∀ z : X, A z = y → ‖x‖ ≤ ‖z‖ :=
  Iff.rfl

end MinNormSolution

section MinNormInner

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A vector `x` is a minimum-norm solution of `A x = y` if and only if `A x = y` and
`x ∈ A.kerᗮ`. -/
theorem isMinNormSolution_iff_mem_orthogonal_ker (A : X →L[𝕜] Y) (y : Y) (x : X) :
    IsMinNormSolution A y x ↔ A x = y ∧ x ∈ A.kerᗮ := by
  rw [isMinNormSolution_iff, and_congr_right_iff]
  intro hAx
  constructor
  · intro hmin
    rw [Submodule.mem_orthogonal']
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      let c : 𝕜 := ⟪v, x⟫_𝕜 / ((‖v‖ ^ 2 : ℝ) : 𝕜)
      have hAz : A (x - c • v) = y := by
        have hvker : A v = 0 := hv
        rw [map_sub, map_smul, hvker, smul_zero, sub_zero, hAx]
      have hle : ‖x‖ ^ 2 ≤ ‖x - c • v‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin (x - c • v) hAz)
      have hre : RCLike.re ⟪x, c • v⟫_𝕜 = ‖⟪x, v⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 := by
        rw [inner_smul_right]
        have hmul : c * ⟪x, v⟫_𝕜 = ((‖⟪x, v⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : 𝕜) := by
          dsimp [c]
          rw [div_mul_eq_mul_div, ← inner_conj_symm x v, RCLike.mul_conj,
            RCLike.ofReal_div, RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.norm_conj]
        rw [hmul, RCLike.ofReal_re]
      have hnorm_cv : ‖c • v‖ ^ 2 = ‖⟪x, v⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        dsimp [c]
        rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg hv_sq_pos.le, div_pow,
          norm_inner_symm v x, div_mul_eq_mul_div,
          show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 2 * ‖v‖ ^ 2 by ring,
          mul_div_mul_right _ _ hv_sq_pos.ne']
      have hexp : ‖x - c • v‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪x, v⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := 𝕜), hre, hnorm_cv]
        ring
      have hnum_le : ‖⟪x, v⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
      have hsq_le : ‖⟪x, v⟫_𝕜‖ ^ 2 ≤ 0 :=
        ((div_le_iff₀ hv_sq_pos).mp hnum_le).trans_eq (zero_mul _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · intro hx z hz
    have hzx : z - x ∈ A.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, hz, hAx, sub_self]
    have hortho : ⟪x, z - x⟫_𝕜 = 0 := (Submodule.mem_orthogonal' _ _).mp hx _ hzx
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (z - x) hortho
    rw [add_sub_cancel] at hpyth
    have hsq : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      simpa only [sq] using (le_add_of_nonneg_right (mul_self_nonneg ‖z - x‖)).trans_eq hpyth.symm
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniqueness of minimum-norm solutions: any two minimum-norm solutions of `A x = y` agree. -/
theorem IsMinNormSolution.unique {A : X →L[𝕜] Y} {y : Y} {x₁ x₂ : X}
    (h₁ : IsMinNormSolution A y x₁) (h₂ : IsMinNormSolution A y x₂) : x₁ = x₂ := by
  rw [isMinNormSolution_iff_mem_orthogonal_ker] at h₁ h₂
  have hdiff_ker : x₁ - x₂ ∈ A.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, h₁.1, h₂.1, sub_self]
  have hdiff_orth : x₁ - x₂ ∈ A.kerᗮ := Submodule.sub_mem _ h₁.2 h₂.2
  have hbot : x₁ - x₂ ∈ (⊥ : Submodule 𝕜 X) := by
    rw [← A.ker.orthogonal_disjoint.eq_bot]
    exact ⟨hdiff_ker, hdiff_orth⟩
  rw [Submodule.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

/-- Projecting any solution `x_star` of `A x_star = y` orthogonally onto `A.kerᗮ` yields a
minimum-norm solution of `A x = y`. -/
theorem isMinNormSolution_starProjection_orthogonal_ker [CompleteSpace X]
    (A : X →L[𝕜] Y) {y : Y} {x_star : X} (hx : A x_star = y) :
    IsMinNormSolution A y (A.kerᗮ.starProjection x_star) := by
  have hkerClosed : IsClosed (A.ker : Set X) := isClosed_singleton.preimage A.continuous
  have _ : CompleteSpace A.ker := hkerClosed.completeSpace_coe
  rw [isMinNormSolution_iff_mem_orthogonal_ker]
  refine ⟨?_, A.kerᗮ.starProjection_apply_mem x_star⟩
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  have hmem : A (A.ker.starProjection x_star) = 0 := A.ker.starProjection_apply_mem x_star
  rw [hmem, sub_zero, hx]

end MinNormInner

/-! ### 2. Nesterov Iteration, Linearity, Landweber Case, and Boundary Continuity -/

section NesterovDef

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Linear **Nesterov accelerated Landweber iteration** for `A x = y`:
`x_0 = 0`, `x_1 = A† y`, and for `k ≥ 1`,
`z_k = x_k + α_k (x_k - x_{k - 1})`, `x_{k + 1} = z_k + A† (y - A z_k)`. -/
noncomputable def nesterovIterate (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) : ℕ → X
  | 0 => 0
  | 1 => (A†) y
  | k + 2 =>
      let x1 := nesterovIterate α A y (k + 1)
      let x0 := nesterovIterate α A y k
      let z := x1 + (α (k + 1) : 𝕜) • (x1 - x0)
      z + (A†) (y - A z)

/-- Definitional case split of `nesterovIterate`. -/
theorem nesterovIterate_def (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (n : ℕ) :
    nesterovIterate α A y n =
      match n with
      | 0 => 0
      | 1 => (A†) y
      | k + 2 =>
          let x1 := nesterovIterate α A y (k + 1)
          let x0 := nesterovIterate α A y k
          let z := x1 + (α (k + 1) : 𝕜) • (x1 - x0)
          z + (A†) (y - A z) := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem nesterovIterate_zero (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) :
    nesterovIterate α A y 0 = 0 := rfl

@[simp, grind =]
theorem nesterovIterate_one (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) :
    nesterovIterate α A y 1 = (A†) y := rfl

/-- Step recurrence for `nesterovIterate α A y (k + 2)`. -/
theorem nesterovIterate_add_two (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate α A y (k + 2) =
      let x1 := nesterovIterate α A y (k + 1)
      let x0 := nesterovIterate α A y k
      let z := x1 + (α (k + 1) : 𝕜) • (x1 - x0)
      z + (A†) (y - A z) := rfl

/-- Step recurrence for `nesterovIterate α A y (k + 1)` when `1 ≤ k`. -/
theorem nesterovIterate_succ_of_pos (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) {k : ℕ} (hk : 1 ≤ k) :
    nesterovIterate α A y (k + 1) =
      let x1 := nesterovIterate α A y k
      let x0 := nesterovIterate α A y (k - 1)
      let z := x1 + (α k : 𝕜) • (x1 - x0)
      z + (A†) (y - A z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Auxiliary extrapolated iterate `z_k = x_k + α_k (x_k - x_{k - 1})` of Nesterov's method. -/
noncomputable def nesterovExtrapolate (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) : X :=
  nesterovIterate α A y k + (α k : 𝕜) • (nesterovIterate α A y k - nesterovIterate α A y (k - 1))

/-- Definitional formula for `nesterovExtrapolate`. -/
theorem nesterovExtrapolate_def (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovExtrapolate α A y k =
      nesterovIterate α A y k +
        (α k : 𝕜) • (nesterovIterate α A y k - nesterovIterate α A y (k - 1)) := rfl

@[simp, grind =]
theorem nesterovExtrapolate_zero (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) :
    nesterovExtrapolate α A y 0 = 0 := by
  simp [nesterovExtrapolate_def]

/-- Evaluation of `nesterovExtrapolate` at `k + 1`. -/
theorem nesterovExtrapolate_succ (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovExtrapolate α A y (k + 1) =
      nesterovIterate α A y (k + 1) +
        (α (k + 1) : 𝕜) • (nesterovIterate α A y (k + 1) - nesterovIterate α A y k) := rfl

/-- Every iterate `x_{k + 1}` is one Landweber-type gradient step from `z_k`. -/
theorem nesterovIterate_succ_eq_extrapolate (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate α A y (k + 1) =
      nesterovExtrapolate α A y k + (A†) (y - A (nesterovExtrapolate α A y k)) := by
  rcases k with _ | k
  · simp
  · rw [nesterovIterate_add_two, nesterovExtrapolate_succ]

@[simp]
theorem nesterovIterate_zero_right (α : ℕ → ℝ) (A : X →L[𝕜] Y) (k : ℕ) :
    nesterovIterate α A 0 k = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [nesterovIterate_add_two, ih0, ih1]

/-- Additivity of `nesterovIterate` in the right-hand side `y`. -/
theorem nesterovIterate_add (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y₁ y₂ : Y) (k : ℕ) :
    nesterovIterate α A (y₁ + y₂) k =
      nesterovIterate α A y₁ k + nesterovIterate α A y₂ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [map_add]
  | more k ih0 ih1 =>
    simp only [nesterovIterate_add_two, ih0, ih1]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
    abel

/-- Homogeneity of `nesterovIterate` in the right-hand side `y`. -/
theorem nesterovIterate_smul (α : ℕ → ℝ) (A : X →L[𝕜] Y) (c : 𝕜) (y : Y) (k : ℕ) :
    nesterovIterate α A (c • y) k = c • nesterovIterate α A y k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [map_smul]
  | more k ih0 ih1 =>
    simp only [nesterovIterate_add_two, ih0, ih1]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    simp_rw [mul_comm (α (k + 1) : 𝕜) c]

/-- Subtraction linearity of `nesterovIterate` in the right-hand side `y`. -/
theorem nesterovIterate_sub (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y₁ y₂ : Y) (k : ℕ) :
    nesterovIterate α A (y₁ - y₂) k =
      nesterovIterate α A y₁ k - nesterovIterate α A y₂ k := by
  rw [sub_eq_add_neg, nesterovIterate_add, ← neg_one_smul 𝕜 y₂, nesterovIterate_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Every Nesterov iterate lies in `A.kerᗮ`. -/
theorem nesterovIterate_mem_orthogonal_ker (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate α A y k ∈ A.kerᗮ := by
  have hmem : ∀ z : Y, (A†) z ∈ A.kerᗮ := fun z ↦ by
    rw [A.orthogonal_ker]
    exact Submodule.le_topologicalClosure _ ⟨z, rfl⟩
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => exact hmem y
  | more k ih0 ih1 =>
    rw [nesterovIterate_add_two]
    dsimp only
    exact Submodule.add_mem _
      (Submodule.add_mem _ ih1 (Submodule.smul_mem _ _ (Submodule.sub_mem _ ih1 ih0)))
      (hmem _)

/-- Landweber specialization: for zero momentum `α = fun _ ↦ 0`, Nesterov's method reduces to
classical Landweber iteration `x_0 = 0`, `x_{k + 1} = x_k + A† (y - A x_k)`. -/
theorem nesterovIterate_const_zero_succ (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate (fun _ ↦ 0) A y (k + 1) =
      nesterovIterate (fun _ ↦ 0) A y k + (A†) (y - A (nesterovIterate (fun _ ↦ 0) A y k)) := by
  rcases k with _ | k
  · simp
  · simp [nesterovIterate_add_two]

/-- **Boundary continuity at `β → -1⁺`**: for fixed `A`, `y`, and step `k`,
`lim_{β → -1⁺} x_k^{(β)} = x_k^{(-1)}`. -/
theorem tendsto_nesterovIterate_neg_one (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    Tendsto (fun β ↦ nesterovIterate (nesterovAlpha β) A y k)
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhds (nesterovIterate nesterovAlphaNegOne A y k)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [nesterovIterate_zero]
    exact tendsto_const_nhds
  | one =>
    simp only [nesterovIterate_one]
    exact tendsto_const_nhds
  | more k ih0 ih1 =>
    simp only [nesterovIterate_add_two]
    have hα : Tendsto (fun β ↦ (nesterovAlpha β (k + 1) : 𝕜))
        (nhdsWithin (-1) (Set.Ioi (-1)))
        (nhds (nesterovAlphaNegOne (k + 1) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto _).comp
        (tendsto_nesterovAlpha_neg_one (k := k + 1) (by omega))
    have hz : Tendsto (fun β ↦ nesterovIterate (nesterovAlpha β) A y (k + 1) +
        (nesterovAlpha β (k + 1) : 𝕜) •
          (nesterovIterate (nesterovAlpha β) A y (k + 1) -
            nesterovIterate (nesterovAlpha β) A y k))
        (nhdsWithin (-1) (Set.Ioi (-1)))
        (nhds (nesterovIterate nesterovAlphaNegOne A y (k + 1) +
          (nesterovAlphaNegOne (k + 1) : 𝕜) •
            (nesterovIterate nesterovAlphaNegOne A y (k + 1) -
              nesterovIterate nesterovAlphaNegOne A y k))) :=
      ih1.add (hα.smul (ih1.sub ih0))
    exact hz.add ((A†.continuous.tendsto _).comp
      (tendsto_const_nhds.sub ((A.continuous.tendsto _).comp hz)))

end NesterovDef

/-! ### 3. Internal CFC Machinery and Operator Spectral Identities -/

section PrivateCFC

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private lemma comp_cfc_eq_cfc_comp_selfAdjoint {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (W : E →L[𝕜] F) {a : E →L[𝕜] E} {b : F →L[𝕜] F}
    (h : W ∘L a = b ∘L W) (f : ℝ → ℝ)
    (hfa : ContinuousOn f (spectrum ℝ a)) (hfb : ContinuousOn f (spectrum ℝ b))
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    W ∘L cfc f a = cfc f b ∘L W := by
  have hca := restrictScalars_cfc f a
  have hcb := restrictScalars_cfc f b
  let iE := InnerProductSpace.rclikeToReal 𝕜 E
  let iF := InnerProductSpace.rclikeToReal 𝕜 F
  have hspa := spectrum_restrictScalars a
  have hspb := spectrum_restrictScalars b
  have har := isSelfAdjoint_restrictScalars_iff.2 ha
  have hbr := isSelfAdjoint_restrictScalars_iff.2 hb
  have hW : (W.restrictScalars ℝ) ∘L (a.restrictScalars ℝ) =
      (b.restrictScalars ℝ) ∘L (W.restrictScalars ℝ) := by
    ext x
    exact congr($h x)
  have hW_star : (W.restrictScalars ℝ) ∘L star (a.restrictScalars ℝ) =
      star (b.restrictScalars ℝ) ∘L (W.restrictScalars ℝ) := by
    rw [har.star_eq, hbr.star_eq, hW]
  have hreal := ContinuousLinearMap.comp_cfc_eq_cfc_comp (𝕜 := ℝ) (W.restrictScalars ℝ)
    hW hW_star f (by rwa [hspa]) (by rwa [hspb]) har hbr
  rw [← hca, ← hcb] at hreal
  ext x
  exact congr($hreal x)

private lemma adjoint_comp_cfc_self_comp_adjoint {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →L[𝕜] Y) (f : ℝ → ℝ)
    (hf1 : ContinuousOn f (spectrum ℝ (A ∘L A†)))
    (hf2 : ContinuousOn f (spectrum ℝ (A† ∘L A))) :
    A† ∘L cfc f (A ∘L A†) = cfc f (A† ∘L A) ∘L A† :=
  comp_cfc_eq_cfc_comp_selfAdjoint (A†) rfl f hf1 hf2
    (isPositive_self_comp_adjoint A).isSelfAdjoint
    (isPositive_adjoint_comp_self A).isSelfAdjoint

private lemma spectrum_subset_Icc_of_nonneg_of_norm_le_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT0 : 0 ≤ T) (hT1 : ‖T‖ ≤ 1) :
    spectrum ℝ T ⊆ Set.Icc 0 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg hT0 ht, ?_⟩
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT0).isSelfAdjoint
  have hnorm : ‖(restrictScalarsStarAlgHom 𝕜 E) T‖ = ‖T‖ :=
    (isometry_restrictScalarsStarAlgHom 𝕜 E).norm_map_of_map_zero (map_zero _) T
  rw [restrictScalarsStarAlgHom_apply] at hnorm
  let iE := InnerProductSpace.rclikeToReal 𝕜 E
  have hsp := spectrum_restrictScalars T
  have hle : ‖t‖ ≤ ‖T.restrictScalars ℝ‖ :=
    IsometricContinuousFunctionalCalculus.norm_spectrum_le (T.restrictScalars ℝ)
      (hsp.symm ▸ ht) (isSelfAdjoint_restrictScalars_iff.2 hsa)
  rw [Real.norm_eq_abs, hnorm] at hle
  exact (le_abs_self t).trans (hle.trans hT1)

private lemma norm_cfc_le_of_selfAdjoint {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (_hT : IsSelfAdjoint T) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t ∈ spectrum ℝ T, |f t| ≤ C) :
    ‖cfc f T‖ ≤ C := by
  by_cases hf_cont : ContinuousOn f (spectrum ℝ T)
  · have hc := restrictScalars_cfc f T
    have hnorm : ‖(restrictScalarsStarAlgHom 𝕜 E) (cfc f T)‖ = ‖cfc f T‖ :=
      (isometry_restrictScalarsStarAlgHom 𝕜 E).norm_map_of_map_zero (map_zero _) (cfc f T)
    rw [restrictScalarsStarAlgHom_apply] at hnorm
    let iE := InnerProductSpace.rclikeToReal 𝕜 E
    have hsp := spectrum_restrictScalars T
    rw [← hnorm, hc]
    refine norm_cfc_le hC fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact hf t (hsp ▸ ht)
  · rw [cfc_apply_of_not_continuousOn T hf_cont, norm_zero]
    exact hC

private lemma inner_le_inner_of_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {S₁ S₂ : E →L[𝕜] E} (h : S₁ ≤ S₂) (z : E) :
    RCLike.re ⟪z, S₁ z⟫_𝕜 ≤ RCLike.re ⟪z, S₂ z⟫_𝕜 := by
  have hpos : 0 ≤ RCLike.re ⟪z, (S₂ - S₁) z⟫_𝕜 := (le_def.mp h).re_inner_nonneg_right z
  rw [sub_apply, inner_sub_right, map_sub] at hpos
  linarith

private lemma norm_sq_cfc_adjoint_apply {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →L[𝕜] Y) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ (A ∘L A†))) (z : Y) :
    ‖(A†) (cfc f (A ∘L A†) z)‖ ^ 2 =
      RCLike.re ⟪z, cfc (fun t : ℝ ↦ f t ^ 2 * t) (A ∘L A†) z⟫_𝕜 := by
  let T : Y →L[𝕜] Y := A ∘L A†
  have hsaT : IsSelfAdjoint T := (isPositive_self_comp_adjoint A).isSelfAdjoint
  have hcfa : IsSelfAdjoint (cfc f T) := cfc_predicate f T
  have hmul : cfc f T * T * cfc f T = cfc (fun t : ℝ ↦ f t ^ 2 * t) T := by
    conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ T hsaT]
    rw [← cfc_mul f (fun t ↦ t) T hf continuousOn_id,
      ← cfc_mul (fun t ↦ f t * t) f T (hf.mul continuousOn_id) hf]
    exact cfc_congr fun t _ ↦ by ring
  calc ‖(A†) (cfc f T z)‖ ^ 2
      = RCLike.re ⟪(A†) (cfc f T z), (A†) (cfc f T z)⟫_𝕜 := norm_sq_eq_re_inner _
    _ = RCLike.re ⟪cfc f T z, T (cfc f T z)⟫_𝕜 := by
        rw [adjoint_inner_left]; rfl
    _ = RCLike.re ⟪z, (cfc f T * T * cfc f T) z⟫_𝕜 := by
        nth_rw 1 [← hcfa.adjoint_eq]
        rw [adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
    _ = RCLike.re ⟪z, cfc (fun t : ℝ ↦ f t ^ 2 * t) T z⟫_𝕜 := by rw [hmul]

private lemma norm_cfc_adjoint_apply_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (spectrum ℝ (A ∘L A†)))
    (hbound : ∀ t ∈ Set.Icc 0 1, t * f t ^ 2 ≤ C ^ 2) (z : Y) :
    ‖(A†) (cfc f (A ∘L A†) z)‖ ≤ C * ‖z‖ := by
  let T : Y →L[𝕜] Y := A ∘L A†
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint A)
  have hTnorm : ‖T‖ ≤ 1 := (opNorm_comp_le A (A†)).trans (by
    rw [adjoint.norm_map, ← norm_adjoint_comp_self]; exact hA)
  have hsaT : IsSelfAdjoint T := (isPositive_self_comp_adjoint A).isSelfAdjoint
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 1 :=
    spectrum_subset_Icc_of_nonneg_of_norm_le_one hT0 hTnorm
  have hcfc_le : cfc (fun t : ℝ ↦ f t ^ 2 * t) T ≤ algebraMap ℝ (Y →L[𝕜] Y) (C ^ 2) := by
    refine cfc_le_algebraMap (fun t : ℝ ↦ f t ^ 2 * t) (C ^ 2) T (fun t ht ↦ ?_)
      (by fun_prop) hsaT
    rw [mul_comm]
    exact hbound t (hspec ht)
  have hsq : ‖(A†) (cfc f T z)‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [norm_sq_cfc_adjoint_apply A hf z]
    refine (inner_le_inner_of_le hcfc_le z).trans_eq ?_
    rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (Y →L[𝕜] Y), Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, inner_smul_right, RCLike.algebraMap_eq_ofReal,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg z))).mp hsq

private lemma cfc_eval_eq_aeval_map {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (q : ℝ[X]) {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    cfc q.eval T = Polynomial.aeval T (q.map (algebraMap ℝ 𝕜)) := by
  rw [cfc_polynomial q T hT, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℝ 𝕜 (E →L[𝕜] E)]

private lemma sub_apply_nesterovIterate_eq_cfc_priv {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    y - A (nesterovIterate α A y k) =
      cfc (nesterovResidualPoly α k).eval (A ∘L A†) y := by
  let T : Y →L[𝕜] Y := A ∘L A†
  have hsaT : IsSelfAdjoint T := (isPositive_self_comp_adjoint A).isSelfAdjoint
  have hsmul : ∀ (r : ℝ) (P : Y →L[𝕜] Y) (z : Y),
      (algebraMap ℝ (Y →L[𝕜] Y) r * P) z = (r : 𝕜) • P z := fun r P z ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (Y →L[𝕜] Y), RCLike.algebraMap_eq_ofReal,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [nesterovIterate_zero, map_zero, sub_zero, nesterovResidualPoly_zero,
      cfc_polynomial _ T hsaT]
    simp
  | one =>
    rw [nesterovIterate_one, nesterovResidualPoly_one, cfc_polynomial _ T hsaT]
    simp [T, sub_apply]
  | more k ih0 ih1 =>
    rw [nesterovIterate_add_two]
    dsimp only
    rw [map_add, map_add, map_smul, map_sub]
    have hstep : y - (A (nesterovIterate α A y (k + 1)) +
        (α (k + 1) : 𝕜) • (A (nesterovIterate α A y (k + 1)) - A (nesterovIterate α A y k)) +
        A ((A†) (y - (A (nesterovIterate α A y (k + 1)) +
          (α (k + 1) : 𝕜) • (A (nesterovIterate α A y (k + 1)) -
            A (nesterovIterate α A y k)))))) =
        (1 - T) (y - A (nesterovIterate α A y (k + 1)) +
          (α (k + 1) : 𝕜) • ((y - A (nesterovIterate α A y (k + 1))) -
            (y - A (nesterovIterate α A y k)))) := by
      simp only [T, sub_apply, one_apply_eq_self, comp_apply, map_add, map_sub, map_smul]
      module
    have hrhs : Polynomial.aeval T (nesterovResidualPoly α (k + 2)) =
        (1 - T) * (Polynomial.aeval T (nesterovResidualPoly α (k + 1)) +
          algebraMap ℝ (Y →L[𝕜] Y) (α (k + 1)) *
            (Polynomial.aeval T (nesterovResidualPoly α (k + 1)) -
              Polynomial.aeval T (nesterovResidualPoly α k))) := by
      rw [nesterovResidualPoly_add_two]
      simp only [map_mul, map_sub, map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hstep, ih1, ih0, cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT,
      cfc_polynomial _ T hsaT, hrhs, mul_def, comp_apply, add_apply, hsmul]
    simp only [sub_apply]

private lemma nesterovIterate_eq_cfc_filter_priv {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate α A y k =
      cfc (nesterovFilterPoly α k).eval (A† ∘L A) ((A†) y) := by
  let T : X →L[𝕜] X := A† ∘L A
  have hsaT : IsSelfAdjoint T := (isPositive_adjoint_comp_self A).isSelfAdjoint
  have hsmul : ∀ (r : ℝ) (P : X →L[𝕜] X) (z : X),
      (algebraMap ℝ (X →L[𝕜] X) r * P) z = (r : 𝕜) • P z := fun r P z ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (X →L[𝕜] X), RCLike.algebraMap_eq_ofReal,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [nesterovIterate_zero, nesterovFilterPoly_zero, cfc_polynomial _ T hsaT]
    simp
  | one =>
    rw [nesterovIterate_one, nesterovFilterPoly_one, cfc_polynomial _ T hsaT]
    simp
  | more k ih0 ih1 =>
    rw [nesterovIterate_add_two]
    dsimp only
    rw [ih1, ih0]
    have hres : ∀ m,
        (A†) y - T (cfc (nesterovFilterPoly α m).eval T ((A†) y)) =
          cfc (nesterovResidualPoly α m).eval T ((A†) y) := fun m ↦ by
      have hpoly := congrArg (Polynomial.aeval T) (one_sub_nesterovResidualPoly_eq_X_mul α m)
      simp only [map_sub, map_one, map_mul, Polynomial.aeval_X] at hpoly
      rw [cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT]
      have heq := congr($hpoly ((A†) y))
      simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp] at heq
      rw [← heq, sub_sub_cancel]
    have hadj_z : ∀ z : X, z + (A†) (y - A z) = z + ((A†) y - T z) := fun z ↦ by
      rw [map_sub, comp_apply]
    rw [hadj_z]
    set g1 := cfc (nesterovFilterPoly α (k + 1)).eval T ((A†) y)
    set g0 := cfc (nesterovFilterPoly α k).eval T ((A†) y)
    set c : 𝕜 := (α (k + 1) : 𝕜)
    have hsub : (A†) y - T (g1 + c • (g1 - g0)) =
        ((A†) y - T g1) + c • (((A†) y - T g1) - ((A†) y - T g0)) := by
      simp only [map_add, map_sub, map_smul]; module
    rw [hsub, hres (k + 1), hres k]
    dsimp only [g1, g0, c]
    rw [nesterovFilterPoly_add_two, cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT,
      cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT]
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, add_apply, sub_apply, hsmul]
    module

private lemma nesterovIterate_apply_sub_eq_neg_cfc_priv {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (α : ℕ → ℝ) (A : X →L[𝕜] Y) (x_dag : X) (k : ℕ) :
    nesterovIterate α A (A x_dag) k - x_dag =
      -cfc (nesterovResidualPoly α k).eval (A† ∘L A) x_dag := by
  let T : X →L[𝕜] X := A† ∘L A
  have hsaT : IsSelfAdjoint T := (isPositive_adjoint_comp_self A).isSelfAdjoint
  rw [nesterovIterate_eq_cfc_filter_priv]
  have hpoly : (1 : ℝ[X]) - nesterovResidualPoly α k =
      nesterovFilterPoly α k * Polynomial.X := by
    rw [mul_comm]; exact one_sub_nesterovResidualPoly_eq_X_mul α k
  have hae := congrArg (Polynomial.aeval T) hpoly
  simp only [map_sub, map_one, map_mul, Polynomial.aeval_X] at hae
  rw [cfc_polynomial _ T hsaT, cfc_polynomial _ T hsaT]
  have heq := congr($hae x_dag)
  simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp] at heq
  change (Polynomial.aeval T (nesterovFilterPoly α k)) (T x_dag) - x_dag = _
  rw [← heq]
  abel

private lemma abs_eval_nesterovResidualPoly_mul_le {β : ℝ} (hβ : -1 < β) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |(nesterovResidualPoly (nesterovAlpha β) k).eval t * t| ≤
      2 / ((k : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [nesterovResidualPoly_zero, Polynomial.eval_one, one_mul,
      Nat.cast_zero, zero_add]
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  · rw [abs_mul, abs_of_nonneg ht.1,
      eval_nesterovResidualPoly_eq_gegenbauer hβ hk ht.2, abs_mul]
    set s : ℝ := ((k : ℝ) + 1) / 2
    have hs : 0 < s := by positivity
    have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hgeg : |(Polynomial.gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - t)) /
        (Polynomial.gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1| ≤ 1 :=
      abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one hβ k ht
    have hrpow : |(1 - t) ^ s| *
        |(Polynomial.gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - t)) /
          (Polynomial.gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1| ≤ (1 - t) ^ s := by
      rw [abs_of_nonneg (Real.rpow_nonneg h1mt_nonneg s)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg h1mt_nonneg s) hgeg
    have hexp_1mt : (1 - t) ^ s ≤ Real.exp (-(s * t)) := by
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      exact (Real.rpow_le_rpow h1mt_nonneg h1 hs.le).trans_eq (by rw [← Real.exp_mul]; ring_nf)
    have hexp_u : s * t * Real.exp (-(s * t)) ≤ 1 := by
      have h1 : s * t ≤ Real.exp (s * t - 1) := by linarith [Real.add_one_le_exp (s * t - 1)]
      have h2 : s * t * Real.exp (-(s * t)) ≤ Real.exp (s * t - 1) * Real.exp (-(s * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have h3 : Real.exp (s * t - 1) * Real.exp (-(s * t)) = Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp (-1) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have ht_exp : (1 - t) ^ s * t ≤ 2 / ((k : ℝ) + 1) := by
      have h1 : (1 - t) ^ s * t ≤ t * Real.exp (-(s * t)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hexp_1mt ht.1
      have h2 : t * Real.exp (-(s * t)) ≤ 1 / s := by
        rw [le_div_iff₀ hs]; linarith [hexp_u]
      have h3 : 1 / s = 2 / ((k : ℝ) + 1) := by dsimp [s]; field_simp
      linarith
    exact (mul_le_mul_of_nonneg_right hrpow ht.1).trans ht_exp

private lemma tendsto_cfc_nesterovResidualPoly_apply_nhds_zero {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) {β : ℝ} (hβ : -1 < β)
    {x_dag : X} (hx : x_dag ∈ A.kerᗮ) :
    Tendsto (fun k ↦ cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
        (A† ∘L A) x_dag) atTop (nhds 0) := by
  let T : X →L[𝕜] X := A† ∘L A
  have hsaT : IsSelfAdjoint T := (isPositive_adjoint_comp_self A).isSelfAdjoint
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 1 :=
    spectrum_subset_Icc_of_nonneg_of_norm_le_one hT0 hA
  have hcl : x_dag ∈ T.range.topologicalClosure := by
    rw [← hsaT.adjoint_eq, ← T.orthogonal_ker, ker_adjoint_comp_self A]
    exact hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, ⟨z, rfl⟩, hxw⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  have hinv : Tendsto (fun k : ℕ ↦ (2 / ((k : ℝ) + 1)) * ‖z‖) atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [zero_mul] using h0.mul_const ‖z‖
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hinv (gt_mem_nhds (half_pos hε)))
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hnorm_rk : ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T‖ ≤ 1 :=
    norm_cfc_le_of_selfAdjoint hsaT zero_le_one fun t ht ↦
      abs_eval_nesterovResidualPoly_le_one hβ k (hspec ht)
  have h1 : ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (x_dag - T z)‖ < ε / 2 := by
    have hle := ((cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
      T).le_opNorm (x_dag - T z)).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_rk)
    rw [← dist_eq_norm] at hle
    exact hle.trans_lt (by simpa only [coe_coe] using hxw)
  have hmul : cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (T z) =
      cfc (fun t : ℝ ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval t * t) T z := by
    have hcomp : cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T * T =
        cfc (fun t : ℝ ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval t * t) T := by
      conv_lhs => arg 2; rw [← cfc_id' ℝ T hsaT]
      exact (cfc_mul _ (fun t ↦ t) T (by fun_prop) continuousOn_id).symm
    rw [← mul_apply_eq_comp, hcomp]
  have hnorm_mul : ‖cfc (fun t : ℝ ↦
      (nesterovResidualPoly (nesterovAlpha β) k).eval t * t) T‖ ≤
      2 / ((k : ℝ) + 1) :=
    norm_cfc_le_of_selfAdjoint hsaT (by positivity) fun t ht ↦
      abs_eval_nesterovResidualPoly_mul_le hβ k (hspec ht)
  have h2 : ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (T z)‖ < ε / 2 := by
    rw [hmul]
    exact ((cfc (fun t : ℝ ↦ (nesterovResidualPoly (nesterovAlpha β) k).eval t * t)
        T).le_opNorm z).trans_lt
      ((mul_le_mul_of_nonneg_right hnorm_mul (norm_nonneg z)).trans_lt (hK k hk))
  calc ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T x_dag‖
      ≤ ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (x_dag - T z)‖ +
          ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (T z)‖ := by
        simpa only [← map_add, sub_add_cancel] using norm_add_le
          (cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (x_dag - T z))
          (cfc (nesterovResidualPoly (nesterovAlpha β) k).eval T (T z))
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end PrivateCFC

/-! ### 4. Public Operator Polynomial and Spectral Filter Representations -/

private lemma aeval_restrictScalars_eq_aeval_map {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (q : ℝ[X]) (T : E →L[𝕜] E) (x : E) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 E
    Polynomial.aeval (T.restrictScalars ℝ) q x =
      Polynomial.aeval T (q.map (algebraMap ℝ 𝕜)) x := by
  intro _
  have hpow : ∀ m (z : E), (T.restrictScalars ℝ ^ m) z = (T ^ m) z := fun m z ↦ by
    induction m generalizing z with
    | zero => rfl
    | succ m ihm =>
      simp only [pow_succ', mul_def, comp_apply, ihm]
      rfl
  induction q using Polynomial.induction_on' generalizing x with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.map_add, map_add, map_add, add_apply, add_apply, hp₁, hp₂]
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, mul_def, comp_apply, hpow n x]
    rw [Algebra.algebraMap_eq_smul_one (A := E →L[ℝ] E),
      Algebra.algebraMap_eq_smul_one (A := E →L[𝕜] E),
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, RCLike.algebraMap_eq_ofReal]
    rfl

section Representations

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Operator residual polynomial identity `y - A x_k = r_k(A A†) y` expressed via
`Polynomial.aeval`. -/
theorem sub_apply_nesterovIterate_eq_aeval (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    y - A (nesterovIterate α A y k) =
      Polynomial.aeval (A ∘L A†)
        ((nesterovResidualPoly α k).map (algebraMap ℝ 𝕜)) y := by
  let _ : Algebra ℝ (Y →L[𝕜] Y) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (Y →L[𝕜] Y) := ContinuousLinearMap.realIsScalarTower
  rw [sub_apply_nesterovIterate_eq_cfc_priv,
    cfc_eval_eq_aeval_map _ (isPositive_self_comp_adjoint A).isSelfAdjoint]

/-- Spectral filter polynomial identity `x_k = g_k(A† A) A† y` expressed via
`Polynomial.aeval`. -/
theorem nesterovIterate_eq_aeval_filter (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y) (k : ℕ) :
    nesterovIterate α A y k =
      Polynomial.aeval (A† ∘L A)
        ((nesterovFilterPoly α k).map (algebraMap ℝ 𝕜)) ((A†) y) := by
  let _ : Algebra ℝ (X →L[𝕜] X) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.realIsScalarTower
  rw [nesterovIterate_eq_cfc_filter_priv,
    cfc_eval_eq_aeval_map _ (isPositive_adjoint_comp_self A).isSelfAdjoint]

/-- Exact-data error polynomial identity `x_k - x_dag = -r_k(A† A) x_dag` for `y = A x_dag`. -/
theorem nesterovIterate_apply_sub_eq_neg_aeval (α : ℕ → ℝ) (A : X →L[𝕜] Y) (x_dag : X) (k : ℕ) :
    nesterovIterate α A (A x_dag) k - x_dag =
      -Polynomial.aeval (A† ∘L A)
        ((nesterovResidualPoly α k).map (algebraMap ℝ 𝕜)) x_dag := by
  let _ : Algebra ℝ (X →L[𝕜] X) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.realIsScalarTower
  rw [nesterovIterate_apply_sub_eq_neg_cfc_priv,
    cfc_eval_eq_aeval_map _ (isPositive_adjoint_comp_self A).isSelfAdjoint]

/-- Operator residual polynomial identity `y - A x_k = cfc r_k.eval ((A ∘L A†).restrictScalars ℝ) y`
on the underlying real Hilbert space `InnerProductSpace.rclikeToReal 𝕜 Y`. -/
theorem sub_apply_nesterovIterate_eq_cfc_restrictScalars (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y)
    (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 Y
    y - A (nesterovIterate α A y k) =
      cfc (nesterovResidualPoly α k).eval ((A ∘L A†).restrictScalars ℝ) y := by
  intro _
  rw [sub_apply_nesterovIterate_eq_aeval,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_self_comp_adjoint A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

/-- Spectral filter polynomial identity `x_k = cfc g_k.eval ((A† ∘L A).restrictScalars ℝ) (A† y)`
on the underlying real Hilbert space `InnerProductSpace.rclikeToReal 𝕜 X`. -/
theorem nesterovIterate_eq_cfc_filter_restrictScalars (α : ℕ → ℝ) (A : X →L[𝕜] Y) (y : Y)
    (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    nesterovIterate α A y k =
      cfc (nesterovFilterPoly α k).eval ((A† ∘L A).restrictScalars ℝ) ((A†) y) := by
  intro _
  rw [nesterovIterate_eq_aeval_filter,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_adjoint_comp_self A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

/-- Exact-data error identity `x_k - x_dag = -cfc r_k.eval ((A† ∘L A).restrictScalars ℝ) x_dag`
on the underlying real Hilbert space `InnerProductSpace.rclikeToReal 𝕜 X`. -/
theorem nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars (α : ℕ → ℝ) (A : X →L[𝕜] Y)
    (x_dag : X) (k : ℕ) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    nesterovIterate α A (A x_dag) k - x_dag =
      -cfc (nesterovResidualPoly α k).eval ((A† ∘L A).restrictScalars ℝ) x_dag := by
  intro _
  rw [nesterovIterate_apply_sub_eq_neg_aeval,
    cfc_polynomial _ _ (isSelfAdjoint_restrictScalars_iff.2
      (isPositive_adjoint_comp_self A).isSelfAdjoint),
    aeval_restrictScalars_eq_aeval_map]

end Representations

/-! ### 5. Data-Error Stability (Proposition 1) -/

section Stability

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- **Sharp data-error stability bound**: if `‖A† ∘L A‖ ≤ 1`, `-1 < β`, and
`‖yδ - y‖ ≤ δ`, then for every `k : ℕ`,
`‖x_k^δ - x_k‖ ≤ √2 * √((k - 1)² + (k + 1) / 2) * δ`. -/
theorem norm_sub_nesterovIterate_le_tight {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {yδ y : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k -
        nesterovIterate (nesterovAlpha β) A y k‖ ≤
      Real.sqrt 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) * δ := by
  let _ : Algebra ℝ (X →L[𝕜] X) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.realIsScalarTower
  let _ : Algebra ℝ (Y →L[𝕜] Y) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (Y →L[𝕜] Y) := ContinuousLinearMap.realIsScalarTower
  rw [← nesterovIterate_sub, nesterovIterate_eq_cfc_filter_priv]
  have hinter := congr($(adjoint_comp_cfc_self_comp_adjoint A
    (nesterovFilterPoly (nesterovAlpha β) k).eval
    (by fun_prop) (by fun_prop)) (yδ - y))
  simp only [comp_apply] at hinter
  rw [← hinter]
  let C : ℝ := Real.sqrt 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2)
  have hC : 0 ≤ C := by positivity
  have hCsq : C ^ 2 = 2 * (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  have hbound : ∀ t ∈ Set.Icc 0 1,
      t * ((nesterovFilterPoly (nesterovAlpha β) k).eval t) ^ 2 ≤ C ^ 2 :=
    fun t ht ↦ hCsq ▸ mul_sq_eval_nesterovFilterPoly_le_tight hβ k ht
  exact (norm_cfc_adjoint_apply_le hA hC (by fun_prop) hbound (yδ - y)).trans
    (mul_le_mul_of_nonneg_left hyδ hC)

/-- **Linear data-error stability bound**: if `‖A† ∘L A‖ ≤ 1`, `-1 < β`, and
`‖yδ - y‖ ≤ δ`, then for every `k : ℕ`, `‖x_k^δ - x_k‖ ≤ √2 * k * δ`. -/
theorem norm_sub_nesterovIterate_le {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {yδ y : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k -
        nesterovIterate (nesterovAlpha β) A y k‖ ≤
      Real.sqrt 2 * (k : ℝ) * δ := by
  let _ : Algebra ℝ (X →L[𝕜] X) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.realIsScalarTower
  let _ : Algebra ℝ (Y →L[𝕜] Y) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (Y →L[𝕜] Y) := ContinuousLinearMap.realIsScalarTower
  rw [← nesterovIterate_sub, nesterovIterate_eq_cfc_filter_priv]
  have hinter := congr($(adjoint_comp_cfc_self_comp_adjoint A
    (nesterovFilterPoly (nesterovAlpha β) k).eval
    (by fun_prop) (by fun_prop)) (yδ - y))
  simp only [comp_apply] at hinter
  rw [← hinter]
  let C : ℝ := Real.sqrt 2 * (k : ℝ)
  have hC : 0 ≤ C := by positivity
  have hCsq : C ^ 2 = 2 * (k : ℝ) ^ 2 := by
    dsimp [C]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hbound : ∀ t ∈ Set.Icc 0 1,
      t * ((nesterovFilterPoly (nesterovAlpha β) k).eval t) ^ 2 ≤ C ^ 2 :=
    fun t ht ↦ hCsq ▸ mul_sq_eval_nesterovFilterPoly_le hβ k ht
  exact (norm_cfc_adjoint_apply_le hA hC (by fun_prop) hbound (yδ - y)).trans
    (mul_le_mul_of_nonneg_left hyδ hC)

/-- **Two-step stability chain** for `1 ≤ k`:
`‖x_k^δ - x_k‖ ≤ √2 * √((k - 1)² + (k + 1) / 2) * δ ≤ √2 * k * δ`. -/
theorem norm_sub_nesterovIterate_chain {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {yδ y : Y} {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) {k : ℕ} (hk : 1 ≤ k) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k -
          nesterovIterate (nesterovAlpha β) A y k‖ ≤
        Real.sqrt 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) * δ ∧
      Real.sqrt 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) * δ ≤
        Real.sqrt 2 * (k : ℝ) * δ := by
  refine ⟨norm_sub_nesterovIterate_le_tight hβ hA hyδ k, ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hyδ
  have hrad : Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) ≤ (k : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  gcongr

/-- For any `0 < δ`, the middle-to-right inequality fails at `k = 0`, where the middle
expression equals `√3 * δ` while the linear bound is `0`. -/
theorem not_norm_sub_nesterovIterate_chain_zero {δ : ℝ} (hδ : 0 < δ) :
    ¬ (Real.sqrt 2 * Real.sqrt ((((0 : ℕ) : ℝ) - 1) ^ 2 + (((0 : ℕ) : ℝ) + 1) / 2) * δ ≤
        Real.sqrt 2 * ((0 : ℕ) : ℝ) * δ) := by
  intro hle
  norm_num at hle
  linarith [show 0 < Real.sqrt 2 * (Real.sqrt 3 / Real.sqrt 2) * δ by positivity]

end Stability

/-! ### 6. Strong Convergence Without Source Conditions (Theorem 3) -/

section Convergence

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Tight deterministic total-error decomposition for noisy Nesterov iterates. -/
theorem norm_nesterovIterate_sub_le_tight {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y yδ : Y} {x_dag : X} (hx : A x_dag = y)
    {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖ ≤
      Real.sqrt 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + ((k : ℝ) + 1) / 2) * δ +
        ‖Polynomial.aeval (A† ∘L A)
          ((nesterovResidualPoly (nesterovAlpha β) k).map (algebraMap ℝ 𝕜)) x_dag‖ := by
  have htri : nesterovIterate (nesterovAlpha β) A yδ k - x_dag =
      (nesterovIterate (nesterovAlpha β) A yδ k -
        nesterovIterate (nesterovAlpha β) A y k) +
        (nesterovIterate (nesterovAlpha β) A y k - x_dag) := by
    abel
  rw [htri]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_nesterovIterate_le_tight hβ hA hyδ k) ?_)
  rw [← hx, nesterovIterate_apply_sub_eq_neg_aeval, norm_neg]

/-- Linear deterministic total-error decomposition `‖x_k^δ - x†‖ ≤ √2 * k * δ + ‖r_k(A† A) x†‖`. -/
theorem norm_nesterovIterate_sub_le {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y yδ : Y} {x_dag : X} (hx : A x_dag = y)
    {δ : ℝ} (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ) :
    ‖nesterovIterate (nesterovAlpha β) A yδ k - x_dag‖ ≤
      Real.sqrt 2 * (k : ℝ) * δ +
        ‖Polynomial.aeval (A† ∘L A)
          ((nesterovResidualPoly (nesterovAlpha β) k).map (algebraMap ℝ 𝕜)) x_dag‖ := by
  have htri : nesterovIterate (nesterovAlpha β) A yδ k - x_dag =
      (nesterovIterate (nesterovAlpha β) A yδ k -
        nesterovIterate (nesterovAlpha β) A y k) +
        (nesterovIterate (nesterovAlpha β) A y k - x_dag) := by
    abel
  rw [htri]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_nesterovIterate_le hβ hA hyδ k) ?_)
  rw [← hx, nesterovIterate_apply_sub_eq_neg_aeval, norm_neg]

/-- **Exact-data strong convergence**: when `‖A† ∘L A‖ ≤ 1`, `-1 < β`, and `x_dag` is the
minimum-norm solution of `A x = y`, the exact-data iterates converge strongly to `x_dag`. -/
theorem tendsto_nesterovIterate_exact {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_dag : X} (hx : IsMinNormSolution A y x_dag) :
    Tendsto (fun k ↦ nesterovIterate (nesterovAlpha β) A y k) atTop (nhds x_dag) := by
  let _ : Algebra ℝ (X →L[𝕜] X) := ContinuousLinearMap.realAlgebra
  let _ : IsScalarTower ℝ 𝕜 (X →L[𝕜] X) := ContinuousLinearMap.realIsScalarTower
  rw [isMinNormSolution_iff_mem_orthogonal_ker] at hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hconv := tendsto_cfc_nesterovResidualPoly_apply_nhds_zero hA hβ hx.2
  have hnorm : Tendsto (fun k ↦ ‖nesterovIterate (nesterovAlpha β) A y k - x_dag‖)
      atTop (nhds 0) := by
    simpa only [← hx.1, nesterovIterate_apply_sub_eq_neg_cfc_priv, norm_neg] using
      tendsto_zero_iff_norm_tendsto_zero.mp hconv
  exact hnorm

/-- Exact-data strong convergence for an arbitrary solution: when `‖A† ∘L A‖ ≤ 1`, `-1 < β`, and
`A x_star = y`, the exact-data Nesterov iterates converge to the minimum-norm solution
`A.kerᗮ.starProjection x_star`. -/
theorem tendsto_nesterovIterate_exact_of_apply_eq {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_star : X} (hx : A x_star = y) :
    Tendsto (fun k ↦ nesterovIterate (nesterovAlpha β) A y k) atTop
      (nhds (A.kerᗮ.starProjection x_star)) :=
  tendsto_nesterovIterate_exact hβ hA (isMinNormSolution_starProjection_orthogonal_ker A hx)

/-- **Strong convergence without source conditions**: if `‖A† ∘L A‖ ≤ 1`, `-1 < β`,
`x_dag` is the minimum-norm solution of `A x = y`, `‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`,
`k(δ) → ∞`, and `k(δ) δ → 0` as `δ → 0⁺`, then `x_{k(δ)}^{yδ δ} → x_dag` strongly in `X`. -/
theorem tendsto_nesterovIterate_of_apriori {β : ℝ} (hβ : -1 < β) {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_dag : X} (hx : IsMinNormSolution A y x_dag)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    {k : ℝ → ℕ} (hk_top : Tendsto k (𝓝[>] (0 : ℝ)) atTop)
    (hk_zero : Tendsto (fun δ ↦ (k δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (nhds 0)) :
    Tendsto (fun δ ↦ nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ))
      (𝓝[>] (0 : ℝ)) (nhds x_dag) := by
  have hex : Tendsto (fun δ ↦ nesterovIterate (nesterovAlpha β) A y (k δ))
      (𝓝[>] (0 : ℝ)) (nhds x_dag) :=
    (tendsto_nesterovIterate_exact hβ hA hx).comp hk_top
  have hstab : Tendsto (fun δ ↦ nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) -
      nesterovIterate (nesterovAlpha β) A y (k δ)) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hk_zero.const_mul (Real.sqrt 2))
    filter_upwards [hyδ] with δ hδ
    simpa only [mul_assoc] using norm_sub_nesterovIterate_le hβ hA hδ (k δ)
  simpa only [sub_add_cancel, zero_add] using hstab.add hex

end Convergence

/-! ### 7. Infinite-Dimensional Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

section Witness

private lemma invDiagL2_mem (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff hp, h2]
  have hs := (lp.hasSum_norm (p := 2) hp x).summable
  rw [h2] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private noncomputable def invDiagL2 :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n, invDiagL2_mem x⟩
      map_add' := fun x₁ x₂ ↦ by
        ext n
        change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (x₁ n + x₂ n) =
          ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x₁ n + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x₂ n
        ring
      map_smul' := fun c x ↦ by ext n; simp [mul_left_comm] }
    1
    (fun x ↦ by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
        (by norm_num : (0 : ℝ) < 2)]
      let y : lp (fun _ : ℕ ↦ ℂ) 2 :=
        ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n, invDiagL2_mem x⟩
      have hsum_Ax := lp.hasSum_norm (p := 2) hp y
      have hsum_x := lp.hasSum_norm (p := 2) hp x
      rw [h2] at hsum_Ax hsum_x
      change ‖y‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ)
      rw [← hsum_Ax.tsum_eq, ← hsum_x.tsum_eq]
      refine hsum_Ax.summable.tsum_le_tsum (fun n ↦ ?_) hsum_x.summable
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
      change ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n‖ ≤ ‖x n‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))

private lemma invDiagL2_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    invDiagL2 x n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n := rfl

private lemma invDiagL2_norm_le_one : ‖invDiagL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma invDiagL2_not_isClosed_range :
    ¬ IsClosed (invDiagL2.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hclosed
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hy_mem : Memℓp (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) 2 := by
    rw [memℓp_gen_iff hp, h2]
    have htele : Summable (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ ^ 2) := by
      refine summable_of_sum_range_le (c := (1 : ℝ)) (fun _ ↦ by positivity) fun N ↦ ?_
      have hle : ∑ n ∈ Finset.range N, ((n : ℝ) + 2)⁻¹ ^ 2 ≤
          ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2p : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [inv_pow, le_sub_iff_add_le]
        have : (((n : ℝ) + 2) ^ 2)⁻¹ + ((n : ℝ) + 2)⁻¹ =
            ((n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2 := by field_simp; ring
        rw [this, ← one_div ((n : ℝ) + 1), div_le_div_iff₀ (by positivity) h1]
        nlinarith
      refine hle.trans ?_
      have hsum : ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) =
          1 - ((N : ℝ) + 1)⁻¹ := by
        have hcongr : ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) =
            ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹) :=
          Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
        rw [hcongr, Finset.sum_range_sub' (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) N]
        norm_num
      rw [hsum]
      linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity]
    have hshift : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) :=
      (summable_nat_add_iff 1).mp (by
        refine htele.congr fun n ↦ ?_
        push_cast; ring)
    refine hshift.congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
  let y_lim : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ), hy_mem⟩
  have hy_cl : y_lim ∈ (invDiagL2.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [← hclosed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have htail : Tendsto (fun N : ℕ ↦ ‖y_lim -
        invDiagL2 (∑ n ∈ Finset.range N, lp.single 2 n (1 : ℂ))‖) atTop (nhds 0) := by
      have hs0 := lp.hasSum_norm (p := 2) hp y_lim
      rw [h2] at hs0
      simp_rw [Real.rpow_two] at hs0
      have hs_lim : Summable (fun n : ℕ ↦ ‖y_lim n‖ ^ 2) := hs0.summable
      have htsum_tend : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖y_lim n‖ ^ 2 -
          ∑ n ∈ Finset.range N, ‖y_lim n‖ ^ 2) atTop (nhds 0) := by
        rw [hs0.tsum_eq]
        have hsub0 : ‖y_lim‖ ^ 2 - ‖y_lim‖ ^ 2 = 0 := sub_self _
        rw [← hsub0]
        exact (tendsto_const_nhds (x := ‖y_lim‖ ^ 2)).sub hs0.tendsto_sum_nat
      have hsum_eq : ∀ N : ℕ,
          ‖y_lim - invDiagL2 (∑ n ∈ Finset.range N, lp.single 2 n (1 : ℂ))‖ ^ 2 =
            ∑' n : ℕ, ‖y_lim n‖ ^ 2 - ∑ n ∈ Finset.range N, ‖y_lim n‖ ^ 2 := by
        intro N
        have hN := lp.hasSum_norm (p := 2) hp
          (y_lim - invDiagL2 (∑ m ∈ Finset.range N, lp.single 2 m (1 : ℂ)))
        rw [h2] at hN
        simp_rw [Real.rpow_two] at hN
        rw [← hN.tsum_eq]
        have hcoord : ∀ n : ℕ,
            (y_lim - invDiagL2 (∑ m ∈ Finset.range N, lp.single 2 m (1 : ℂ))) n =
              if n < N then 0 else y_lim n := by
          intro n
          rw [lp.coeFn_sub, Pi.sub_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
          have hterm : ∀ m ∈ Finset.range N,
              (invDiagL2 (lp.single 2 m (1 : ℂ))) n =
                if m = n then ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) else 0 := fun m _ ↦ by
            rw [invDiagL2_apply, lp.single_apply]
            split_ifs with hm
            · subst hm; simp
            · simp [Pi.single_eq_of_ne (Ne.symm hm)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          change y_lim n - (if n ∈ Finset.range N then y_lim n else 0) = _
          by_cases hn : n < N <;> simp [hn]
        have hshift : (fun n : ℕ ↦
            ‖(y_lim - invDiagL2 (∑ m ∈ Finset.range N, lp.single 2 m (1 : ℂ))) n‖ ^ 2) =
            fun n ↦ if n < N then 0 else ‖y_lim n‖ ^ 2 := by
          ext n; rw [hcoord n]; split_ifs <;> simp
        rw [hshift]
        have hdecomp : Summable (fun n : ℕ ↦ if n < N then (0 : ℝ) else ‖y_lim n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
            (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hs_lim
        have hadd := hdecomp.sum_add_tsum_nat_add N
        have hzero : ∑ n ∈ Finset.range N, (if n < N then (0 : ℝ) else ‖y_lim n‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by simp [Finset.mem_range.mp hn]
        have htail_eq : ∑' n : ℕ, (if n + N < N then (0 : ℝ) else ‖y_lim (n + N)‖ ^ 2) =
            ∑' n : ℕ, ‖y_lim (n + N)‖ ^ 2 :=
          tsum_congr fun n ↦ by simp [show ¬(n + N < N) by omega]
        rw [hzero, zero_add, htail_eq] at hadd
        have hpart := hs_lim.sum_add_tsum_nat_add N
        linarith
      have hsqrt : Tendsto (fun N : ℕ ↦
          Real.sqrt (‖y_lim - invDiagL2 (∑ n ∈ Finset.range N, lp.single 2 n (1 : ℂ))‖ ^ 2))
          atTop (nhds (Real.sqrt 0)) := by
        simp_rw [hsum_eq]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp htsum_tend
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine ⟨invDiagL2 (∑ n ∈ Finset.range N, lp.single 2 n (1 : ℂ)), ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hN N le_rfl
  rcases hy_cl with ⟨x, hx⟩
  change invDiagL2 x = y_lim at hx
  have hx_coord : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hxn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hx
    rw [invDiagL2_apply] at hxn
    change ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * x n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) at hxn
    have hne : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    exact mul_left_cancel₀ hne (hxn.trans (mul_one _).symm)
  have hnot : ¬ Memℓp x 2 := by
    intro hxℓ
    rw [memℓp_gen_iff hp, h2] at hxℓ
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa only [hx_coord, norm_one, Real.one_rpow] using hxℓ
    have hlim := hconst.tendsto_atTop_zero
    simp at hlim
  exact hnot (lp.memℓp x)

/-- Concrete infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the compact
diagonal operator `A e_n = ((n + 1 : ℝ)⁻¹ : ℂ) • e_n` has `‖A† ∘L A‖ ≤ 1`, injective kernel,
non-closed range, nonzero minimum-norm solution `x_dag = e_0`, and Nesterov iterates converging to
`x_dag` under `k(δ) = ⌊δ^(-1/2)⌋` as `δ → 0⁺`. -/
theorem exists_nesterovIterate_apriori_witness_l2 :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (y x_dag : lp (fun _ : ℕ ↦ ℂ) 2)
      (yδ : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) (k : ℝ → ℕ),
      ‖A† ∘L A‖ ≤ 1 ∧ ¬ IsClosed (A.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsMinNormSolution A y x_dag ∧ x_dag ≠ 0 ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ) ∧
      Tendsto k (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (fun δ ↦ (k δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (nhds 0) ∧
      Tendsto (fun δ ↦ nesterovIterate (nesterovAlpha 1) A (yδ δ) (k δ))
        (𝓝[>] (0 : ℝ)) (nhds x_dag) := by
  have hAA : ‖invDiagL2† ∘L invDiagL2‖ ≤ 1 := by
    rw [norm_adjoint_comp_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) invDiagL2_norm_le_one).trans invDiagL2_norm_le_one
  let x_dag : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hAx_dag : invDiagL2 x_dag = x_dag := by
    ext n
    rw [invDiagL2_apply]
    simp only [x_dag, lp.single_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  have hker_bot : invDiagL2.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx
    ext n
    have hxn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hx
    rw [invDiagL2_apply] at hxn
    have hne : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    exact mul_eq_zero.mp hxn |>.resolve_left hne
  have hmin : IsMinNormSolution invDiagL2 x_dag x_dag := by
    rw [isMinNormSolution_iff_mem_orthogonal_ker, hker_bot]
    exact ⟨hAx_dag, by simp⟩
  have hx_ne : x_dag ≠ 0 := by
    intro h0
    have h1 : ‖x_dag‖ = 1 := by
      rw [show x_dag = lp.single 2 0 (1 : ℂ) from rfl, lp.norm_single (by norm_num)]
      norm_num
    rw [h0, norm_zero] at h1
    norm_num at h1
  let yδ : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 := fun δ ↦ x_dag + (δ : ℂ) • lp.single 2 1 (1 : ℂ)
  let k : ℝ → ℕ := fun δ ↦ Nat.floor (δ ^ (-(1 / 2 : ℝ)))
  have hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - x_dag‖ ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ_pos : 0 < δ)
    dsimp only [yδ]
    rw [add_sub_cancel_left, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
  have hk_top : Tendsto k (𝓝[>] (0 : ℝ)) atTop := by
    have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (-(1 / 2 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
      have hsqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt (δ⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv |>.congr
          fun δ ↦ (Real.sqrt_eq_rpow δ⁻¹).symm
      refine hsqrt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    exact tendsto_nat_floor_atTop.comp hrpow
  have hk_zero : Tendsto (fun δ ↦ (k δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (nhds 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine squeeze_zero_norm' ?_ hsqrt
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hfloor : (k δ : ℝ) ≤ δ ^ (-(1 / 2 : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hδ.le _)
    have hnonneg : 0 ≤ (k δ : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc (k δ : ℝ) * δ ≤ δ ^ (-(1 / 2 : ℝ)) * δ := mul_le_mul_of_nonneg_right hfloor hδ.le
      _ = Real.sqrt δ := by
        rw [Real.sqrt_eq_rpow]
        nth_rw 2 [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ]
        congr 1; norm_num
  exact ⟨invDiagL2, x_dag, x_dag, yδ, k, hAA, invDiagL2_not_isClosed_range, hmin, hx_ne,
    hyδ, hk_top, hk_zero,
    tendsto_nesterovIterate_of_apriori (by norm_num : (-1 : ℝ) < 1) hAA hmin hyδ hk_top hk_zero⟩

end Witness

end Papers.arxiv_2101_08168

end
