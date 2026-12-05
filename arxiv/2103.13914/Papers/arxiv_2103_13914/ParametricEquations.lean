module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2103_13914.ContractionTheorems
public import Papers.arxiv_2103_13914.UniformSpaces

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Parametric Operator Equations and 2×2 Matrix Contraction Criterion

This module formalizes Section 4.2 of Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko,
*Fixed Point Theorems in M-distance Spaces*, `arXiv:2103.13914v1`, under standard Lean axioms:

1. **Parametric operator equations `x = Λ z x`**: existence, uniqueness, and Picard iteration
   convergence in complete `FM`-distance spaces, both when `lam` belongs to `IsContractionOp N`
   and when `Λ z` satisfies `IsOrbitallyFixedContinuous d N (Λ z)` while `lam` is non-decreasing
   on `posCone M` and generates Cauchy iterate series.
2. **Counterexample when null-sequence preservation is omitted**: a nonempty complete
   `FM`-distance space `(Option ℕ, optionNatMDistance)` over `ℕ → ℝ` with
   `piNullSeqFamily ℕ realNullSeqFamily`, an operator `optionNatShift`, and a non-decreasing
   operator `supTailOp` whose iterate series converge (and hence are Cauchy) on `posCone (ℕ → ℝ)`
   while `x = optionNatShift z x` has no solutions.
3. **`2 × 2` matrix contractions and Zabrejko spectral-radius criterion**: positive-cone
   monotonicity of `A.mulVec` iff `A` is entrywise non-negative, the Perron root `perronRoot2 A`
   and its equality with `spectralRadius ℝ A` and `spectralRadius ℂ (A.map (algebraMap ℝ ℂ))` via
   `A.charpoly`, the Zabrejko equivalence
   `perronRoot2 A < 1 ↔ A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)`,
   equivalence with `IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) A.mulVec`,
   parametric fixed-point theorems on `Fin 2 → X`, and large-`b_z` (`b_z = 100`) instantiations.

## Main declarations

- `Papers.arxiv_2103_13914.parametric_equation_existsUnique`,
  `Papers.arxiv_2103_13914.parametric_equation_uniform_existsUnique`,
  `Papers.arxiv_2103_13914.parametric_equation_existsUnique_solutionMap`,
  `Papers.arxiv_2103_13914.parametric_equation_cone_existsUnique`,
  `Papers.arxiv_2103_13914.parametric_equation_existsUnique_of_orbital_dist`,
  `Papers.arxiv_2103_13914.parametric_equation_existsUnique_of_orbital`.
- `Papers.arxiv_2103_13914.optionNatMDistance`,
  `Papers.arxiv_2103_13914.optionNatMDistance_isFMSpace`,
  `Papers.arxiv_2103_13914.optionNatMDistance_isComplete`,
  `Papers.arxiv_2103_13914.optionNatShift`, `Papers.arxiv_2103_13914.supTailOp`,
  `Papers.arxiv_2103_13914.exists_complete_fmSpace_parametric_no_solution`.
- `Papers.arxiv_2103_13914.mat2`, `Papers.arxiv_2103_13914.perronRoot2`,
  `Papers.arxiv_2103_13914.spectralRadius_real_eq_perronRoot2`,
  `Papers.arxiv_2103_13914.spectralRadius_complex_eq_perronRoot2`,
  `Papers.arxiv_2103_13914.perronRoot2_lt_one_iff_zabrejko`,
  `Papers.arxiv_2103_13914.spectralRadius_lt_one_iff_zabrejko`,
  `Papers.arxiv_2103_13914.isContractionOp_mulVec_iff_zabrejko`,
  `Papers.arxiv_2103_13914.parametric_prodTwo_existsUnique_of_perronRoot2_lt_one`,
  `Papers.arxiv_2103_13914.parametric_prodTwo_existsUnique_of_zabrejko`,
  `Papers.arxiv_2103_13914.largeEntryMat2`,
  `Papers.arxiv_2103_13914.largeOffDiagParamOp_existsUnique`,
  `Papers.arxiv_2103_13914.largeOffDiagPiecewiseParamOp_existsUnique`.

## Source correspondence

- Section 4.2 (`arXiv:2103.13914v1`, p. 14, eqs. `operatorEquation` and `**`):
  `parametric_equation_existsUnique`, `parametric_equation_uniform_existsUnique`,
  `parametric_equation_existsUnique_of_orbital_dist`, `parametric_equation_existsUnique_of_orbital`.
- Section 4.2 (`arXiv:2103.13914v1`, p. 14, `2 × 2` matrix example & Zabrejko criterion):
  `perronRoot2`, `spectralRadius_real_eq_perronRoot2`, `perronRoot2_lt_one_iff_zabrejko`,
  `isContractionOp_mulVec_iff_zabrejko`, `parametric_prodTwo_existsUnique_of_zabrejko`,
  `largeOffDiagParamOp_existsUnique`, `largeOffDiagPiecewiseParamOp_existsUnique`.

## Formalization Notes

In Section 4.2 of `arXiv:2103.13914v1` (lines 676–689), unique solvability of `x = Λ(z, x)` is
deduced from Theorem 1 (`th::generalContraction`) assuming only that `λ : M_+ → M_+` is
non-decreasing and `∑_{n=1}^∞ λ^n(d_{X,M}(x, y))` is a Cauchy series, omitting null-sequence
preservation (`u ∈ N(M) → λ ∘ u ∈ N(M)`) and orbital continuity. On `(Option ℕ, optionNatMDistance)`
over `M = ℕ → ℝ`, `exists_complete_fmSpace_parametric_no_solution` shows that under those stated
hypotheses alone on a nonempty complete `FM`-distance space, `x = Λ(z, x)` can have no solutions;
restoring `IsContractionOp N lam` (`parametric_equation_existsUnique`) or
`IsOrbitallyFixedContinuous d N (Λ z)` (`parametric_equation_existsUnique_of_orbital_dist`) yields
unique solvability and Picard convergence.
-/

public section

open Filter Set Polynomial
open scoped Topology ENNReal NNReal Papers.arxiv_2103_13914

namespace Papers.arxiv_2103_13914

/-! ### Parametric operator equations `x = Λ z x` -/

section ParametricEquations

variable {Y X M : Type*} [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M]

/-- Point-based solvability, uniqueness, and Picard convergence for `x = Λ z x` in a complete
`FM`-distance space given `x₀ : X` and `IsContractionOp N lam`. -/
theorem parametric_equation_of_point {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (Λ : Y → X → X) (z : Y) {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hΛ : ∀ x y : X, d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y)) (x₀ : X) :
    (∃! xbar : X, xbar = Λ z xbar) ∧
      ∀ xbar : X, xbar = Λ z xbar → ∀ x : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x) xbar := by
  obtain ⟨⟨xbar, hfix, huniq⟩, hconv⟩ := general_contraction_of_point hd hcomp hlam hΛ x₀
  exact ⟨⟨xbar, hfix.symm, fun y hy ↦ huniq y hy.symm⟩, fun y hy ↦ hconv y hy.symm⟩

/-- For `z : Y`, if `Λ z` is a `lam`-contraction on a nonempty complete `FM`-distance space with
`IsContractionOp N lam`, then `x = Λ z x` has a unique solution `xbar`, and every Picard sequence
`(Λ z)^[n] x₀` converges to `xbar`. -/
theorem parametric_equation_existsUnique [Nonempty X] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (Λ : Y → X → X) (z : Y) {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hΛ : ∀ x y : X, d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y)) :
    ∃! xbar : X, xbar = Λ z xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar := by
  obtain ⟨xbar, ⟨hfix, hconv⟩, huniq⟩ := general_contraction hd hcomp hlam hΛ
  exact ⟨xbar, ⟨hfix.symm, hconv⟩, fun y ⟨hy, hyconv⟩ ↦ huniq y ⟨hy.symm, hyconv⟩⟩

/-- Unique-solution corollary for `x = Λ z x` under `IsContractionOp N lam`. -/
theorem parametric_equation_existsUnique_solution [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (Λ : Y → X → X) (z : Y) {lam : M → M} (hlam : IsContractionOp N lam)
    (hΛ : ∀ x y : X, d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y)) :
    ∃! xbar : X, xbar = Λ z xbar :=
  (parametric_equation_of_point hd hcomp Λ z hlam hΛ (Classical.arbitrary X)).1

/-- Uniform-in-parameter solvability and Picard convergence when a single `lam` satisfying
`IsContractionOp N lam` bounds `Λ z` for all `z : Y`. -/
theorem parametric_equation_uniform_existsUnique [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (Λ : Y → X → X)
    {lam : M → M} (hlam : IsContractionOp N lam)
    (hΛ : ∀ (z : Y) (x y : X), d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y)) (z : Y) :
    ∃! xbar : X, xbar = Λ z xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar :=
  parametric_equation_existsUnique hd hcomp Λ z hlam (hΛ z)

/-- Existence and uniqueness of the parametric solution map `sol : Y → X` solving
`sol z = Λ z (sol z)` with global Picard convergence for all `z : Y`. -/
theorem parametric_equation_existsUnique_solutionMap [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (Λ : Y → X → X)
    {lam : M → M} (hlam : IsContractionOp N lam)
    (hΛ : ∀ (z : Y) (x y : X), d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y)) :
    ∃! sol : Y → X, (∀ z : Y, sol z = Λ z (sol z)) ∧
      ∀ (z : Y) (x₀ : X), d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) (sol z) := by
  classical
  have hex := fun z ↦ parametric_equation_uniform_existsUnique hd hcomp Λ hlam hΛ z
  let sol : Y → X := fun z ↦ Classical.choose (hex z).exists
  have hsol := fun z ↦ Classical.choose_spec (hex z).exists
  refine ⟨sol, ⟨fun z ↦ (hsol z).1, fun z ↦ (hsol z).2⟩, fun g ⟨hg_eq, _⟩ ↦ funext fun z ↦ ?_⟩
  exact (parametric_equation_existsUnique_solution hd hcomp Λ z hlam (hΛ z)).unique
    (hg_eq z) (hsol z).1

/-- Cone-operator formulation of parametric solvability for `φ : posCone M → posCone M` satisfying
`IsConeContractionOp N φ`. -/
theorem parametric_equation_cone_existsUnique [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (Λ : Y → X → X) (z : Y) {φ : posCone M → posCone M} (hφ : IsConeContractionOp N φ)
    (hΛ : ∀ x y : X,
      d.dist (Λ z x) (Λ z y) ≤ (φ ⟨d.dist x y, mem_posCone_iff.mpr (d.dist_nonneg x y)⟩ : M)) :
    ∃! xbar : X, xbar = Λ z xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar := by
  obtain ⟨xbar, ⟨hfix, hconv⟩, huniq⟩ := general_contraction_cone hd hcomp hφ hΛ
  exact ⟨xbar, ⟨hfix.symm, hconv⟩, fun y ⟨hy, hyconv⟩ ↦ huniq y ⟨hy.symm, hyconv⟩⟩

/-- Under `IsOrbitallyFixedContinuous d N (Λ z)`, a non-decreasing map `lam` on `posCone M` whose
iterate series `∑ lam^[n + 1] (d.dist x y)` are Cauchy for all `x, y : X` yields a unique solution
`xbar = Λ z xbar` and Picard convergence without requiring `lam` to preserve `N`. -/
theorem parametric_equation_existsUnique_of_orbital_dist [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (Λ : Y → X → X) (z : Y) (hcont : IsOrbitallyFixedContinuous d N (Λ z)) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hΛ : ∀ x y : X, d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y))
    (hcauchy : ∀ x y : X, IsCauchySeries N (fun n ↦ lam^[n + 1] (d.dist x y))) :
    ∃! xbar : X, xbar = Λ z xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar := by
  have hiter_le : ∀ (x y : X) (n : ℕ),
      d.dist ((Λ z)^[n] x) ((Λ z)^[n] y) ≤ lam^[n] (d.dist x y) := fun x y n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (Λ z) n x, Function.iterate_succ_apply' (Λ z) n y,
        Function.iterate_succ_apply' lam n (d.dist x y)]
      exact (hΛ _ _).trans (hlam_mono (d.dist_nonneg _ _) ih)
  have huniq_sol : ∀ {y₁ y₂ : X}, y₁ = Λ z y₁ → y₂ = Λ z y₂ → y₁ = y₂ := fun {y₁ y₂} hy₁ hy₂ ↦ by
    have hfp₁ : Function.IsFixedPt (Λ z) y₁ := hy₁.symm
    have hfp₂ : Function.IsFixedPt (Λ z) y₂ := hy₂.symm
    have hle : ∀ n : ℕ, d.dist y₁ y₂ ≤ lam^[n + 1] (d.dist y₁ y₂) := fun n ↦ by
      have h := hiter_le y₁ y₂ (n + 1)
      rwa [hfp₁.iterate (n + 1), hfp₂.iterate (n + 1)] at h
    exact d.dist_eq_zero.mp (N.eq_zero_of_const_mem
      (N.mem_of_le (hcauchy y₁ y₂).term_mem (fun _ ↦ d.dist_nonneg y₁ y₂) hle))
  have hex_from : ∀ x₀ : X,
      ∃ xbar : X, xbar = Λ z xbar ∧ d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar := fun x₀ ↦ by
    have hstep : ∀ n : ℕ, d.dist ((Λ z)^[n + 1] x₀) ((Λ z)^[n + 2] x₀) ≤
        lam (d.dist ((Λ z)^[n] x₀) ((Λ z)^[n + 1] x₀)) := fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using hΛ ((Λ z)^[n] x₀) ((Λ z)^[n + 1] x₀)
    obtain ⟨xbar, hfix, hconv⟩ := exists_fixedPt_of_orbitalContraction hd hcomp hcont
      hlam_nonneg hlam_mono x₀ hstep (hcauchy x₀ (Λ z x₀))
    exact ⟨xbar, hfix.symm, hconv⟩
  obtain ⟨xbar, hxbar, _⟩ := hex_from (Classical.arbitrary X)
  refine ⟨xbar, ⟨hxbar, fun x₀ ↦ ?_⟩, fun y ⟨hy, _⟩ ↦ huniq_sol hy hxbar⟩
  obtain ⟨y, hy, hyconv⟩ := hex_from x₀
  rwa [huniq_sol hy hxbar] at hyconv

/-- Orbital fixed-point continuity repair for `x = Λ z x` when `∑ lam^[n + 1] a` is a Cauchy series
for every `a ∈ posCone M`. -/
theorem parametric_equation_existsUnique_of_orbital [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (Λ : Y → X → X) (z : Y) (hcont : IsOrbitallyFixedContinuous d N (Λ z)) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hΛ : ∀ x y : X, d.dist (Λ z x) (Λ z y) ≤ lam (d.dist x y))
    (hcauchy : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a)) :
    ∃! xbar : X, xbar = Λ z xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ (Λ z)^[n] x₀) xbar :=
  parametric_equation_existsUnique_of_orbital_dist hd hcomp Λ z hcont hlam_nonneg hlam_mono hΛ
    fun x y ↦ hcauchy (d.dist_nonneg x y)

end ParametricEquations

/-! ### Counterexample when null-sequence preservation of `lam` is omitted -/

section MissingNullPreservationCounterexample

/-- An `(ℕ → ℝ)`-valued distance on `Option ℕ` (`some m` for `m ∈ ℕ` and `none` for `∞`): distinct
`some m, some n` have distance `2⁻¹ ^ min m n` at coordinate `0`, while `some m` and `none` have
distance `1` at coordinate `m + 1`. -/
noncomputable def optionNatMDistance : MDistance (Option ℕ) (ℕ → ℝ) where
  dist x y :=
    match x, y with
    | some m, some n => if m = n then 0 else Pi.single 0 ((2 : ℝ)⁻¹ ^ min m n)
    | some m, none => Pi.single (m + 1) 1
    | none, some m => Pi.single (m + 1) 1
    | none, none => 0
  dist_nonneg x y k := by
    cases x <;> cases y
    · exact le_rfl
    · exact Pi.single_nonneg.mpr zero_le_one k
    · exact Pi.single_nonneg.mpr zero_le_one k
    · dsimp only
      split_ifs <;> [exact le_rfl; exact Pi.single_nonneg.mpr (by positivity) k]
  dist_comm x y := by
    cases x with
    | none => cases y <;> rfl
    | some m =>
      cases y with
      | none => rfl
      | some n =>
        dsimp only
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn, Ne.symm hmn, Nat.min_comm]
  dist_eq_zero_iff {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; cases x <;> simp⟩
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some m => exact absurd (congr_fun h (m + 1)) (by simp)
    | some m =>
      cases y with
      | none => exact absurd (congr_fun h (m + 1)) (by simp)
      | some n =>
        dsimp only at h
        split_ifs at h with hmn
        · exact congrArg some hmn
        · have h0 := congr_fun h 0
          rw [Pi.single_eq_same] at h0
          exact absurd h0 (by positivity)

/-- Distance formula between `some m` and `some n` in `optionNatMDistance`. -/
theorem optionNatMDistance_dist_some_some (m n : ℕ) :
    optionNatMDistance.dist (some m) (some n) =
      if m = n then 0 else Pi.single 0 ((2 : ℝ)⁻¹ ^ min m n) := by rfl

/-- Distance between distinct `some m` and `some n` in `optionNatMDistance`. -/
theorem optionNatMDistance_dist_some_some_of_ne {m n : ℕ} (h : m ≠ n) :
    optionNatMDistance.dist (some m) (some n) = Pi.single 0 ((2 : ℝ)⁻¹ ^ min m n) := by
  rw [optionNatMDistance_dist_some_some, ite_eq_right_iff]
  exact fun hmn ↦ absurd hmn h

/-- Distance between `some m` and `none` in `optionNatMDistance`. -/
@[simp]
theorem optionNatMDistance_dist_some_none (m : ℕ) :
    optionNatMDistance.dist (some m) none = Pi.single (m + 1) 1 := by rfl

/-- Distance between `none` and `some m` in `optionNatMDistance`. -/
@[simp]
theorem optionNatMDistance_dist_none_some (m : ℕ) :
    optionNatMDistance.dist none (some m) = Pi.single (m + 1) 1 := by rfl

private lemma optionNatMDistance_dist_none_zero (x : Option ℕ) :
    optionNatMDistance.dist x none 0 = 0 := by
  cases x <;> simp

private lemma optionNatMDistance_step_eq_of_small {M₀ p : ℕ} (hp : p ≤ M₀) {y : Option ℕ}
    (h0 : optionNatMDistance.dist (some p) y 0 < (2 : ℝ)⁻¹ ^ M₀)
    (hp1 : optionNatMDistance.dist (some p) y (p + 1) < 1) :
    y = some p := by
  cases y with
  | none =>
    rw [optionNatMDistance_dist_some_none, Pi.single_eq_same] at hp1
    exact absurd hp1 (lt_irrefl 1)
  | some q =>
    by_contra hne
    have hpq : p ≠ q := fun h ↦ hne (congrArg some h.symm)
    rw [optionNatMDistance_dist_some_some_of_ne hpq, Pi.single_eq_same] at h0
    have hpow : ((2 : ℝ)⁻¹) ^ M₀ ≤ ((2 : ℝ)⁻¹) ^ min p q :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ((Nat.min_le_left p q).trans hp)
    exact absurd (hpow.trans_lt h0) (lt_irrefl _)

private lemma optionNatMDistance_chain_bound (u : ℕ → Option ℕ) {a b M₀ : ℕ} (hab : a < b)
    (hsum0 : ∑ s ∈ Finset.Icc a (b - 1), optionNatMDistance.dist (u s) (u (s + 1)) 0 <
      (2 : ℝ)⁻¹ ^ M₀)
    (hsum_pos : ∀ p ≤ M₀,
      ∑ s ∈ Finset.Icc a (b - 1), optionNatMDistance.dist (u s) (u (s + 1)) (p + 1) < 1) :
    optionNatMDistance.dist (u a) (u b) 0 ≤ (2 : ℝ)⁻¹ ^ (M₀ + 1) ∧
      ∀ p ≤ M₀, optionNatMDistance.dist (u a) (u b) (p + 1) = 0 := by
  have hstep0 : ∀ s, a ≤ s → s ≤ b - 1 →
      optionNatMDistance.dist (u s) (u (s + 1)) 0 < (2 : ℝ)⁻¹ ^ M₀ := fun s hs1 hs2 ↦
    (Finset.single_le_sum (fun i _ ↦ optionNatMDistance.dist_nonneg (u i) (u (i + 1)) 0)
      (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)).trans_lt hsum0
  have hstep_pos : ∀ s, a ≤ s → s ≤ b - 1 → ∀ p ≤ M₀,
      optionNatMDistance.dist (u s) (u (s + 1)) (p + 1) < 1 := fun s hs1 hs2 p hp ↦
    (Finset.single_le_sum (fun i _ ↦ optionNatMDistance.dist_nonneg (u i) (u (i + 1)) (p + 1))
      (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)).trans_lt (hsum_pos p hp)
  have hprop_fwd : ∀ p ≤ M₀, u a = some p → ∀ d ≤ b - a, u (a + d) = some p := by
    intro p hp hua d hd
    induction d with
    | zero => simpa using hua
    | succ d ih =>
      have hs0 := hstep0 (a + d) (by omega) (by omega)
      have hsp := hstep_pos (a + d) (by omega) (by omega) p hp
      rw [ih (by omega)] at hs0 hsp
      simpa only [Nat.add_assoc] using optionNatMDistance_step_eq_of_small hp hs0 hsp
  have hprop_bwd : ∀ p ≤ M₀, u b = some p → u a = some p := fun p hp hub ↦ by
    have hback : ∀ d ≤ b - a, u (b - d) = some p := by
      intro d hd
      induction d with
      | zero => simpa using hub
      | succ d ih =>
        have hidx : b - (d + 1) + 1 = b - d := by omega
        have hs0 := hstep0 (b - (d + 1)) (by omega) (by omega)
        have hsp := hstep_pos (b - (d + 1)) (by omega) (by omega) p hp
        rw [hidx, ih (by omega), optionNatMDistance.dist_comm] at hs0 hsp
        exact optionNatMDistance_step_eq_of_small hp hs0 hsp
    simpa [Nat.sub_sub_self hab.le] using hback (b - a) le_rfl
  by_cases heq : u a = u b
  · rw [heq, optionNatMDistance.dist_self]
    exact ⟨by positivity, fun _ _ ↦ rfl⟩
  · have hnot_a : ∀ p ≤ M₀, u a ≠ some p := fun p hp ha_eq ↦ by
      have hb_eq : u b = some p := by
        simpa [Nat.add_sub_cancel' hab.le] using hprop_fwd p hp ha_eq (b - a) le_rfl
      exact heq (ha_eq.trans hb_eq.symm)
    have hnot_b : ∀ p ≤ M₀, u b ≠ some p := fun p hp hb_eq ↦
      heq ((hprop_bwd p hp hb_eq).trans hb_eq.symm)
    refine ⟨?_, fun p hp ↦ ?_⟩
    · cases ha_val : u a with
      | none =>
        rw [optionNatMDistance.dist_comm, optionNatMDistance_dist_none_zero]; positivity
      | some q₁ =>
        cases hb_val : u b with
        | none => rw [optionNatMDistance_dist_none_zero]; positivity
        | some q₂ =>
          have hq₁ : M₀ < q₁ := not_le.mp fun hle ↦ hnot_a q₁ hle ha_val
          have hq₂ : M₀ < q₂ := not_le.mp fun hle ↦ hnot_b q₂ hle hb_val
          have hne_q : q₁ ≠ q₂ := fun hq ↦
            heq (ha_val.trans ((congrArg some hq).trans hb_val.symm))
          rw [optionNatMDistance_dist_some_some_of_ne hne_q, Pi.single_eq_same]
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    · cases ha_val : u a with
      | none =>
        cases hb_val : u b with
        | none => simp
        | some q₂ =>
          have hne_p : q₂ ≠ p := fun hq ↦ hnot_b p hp (hb_val.trans (congrArg some hq))
          rw [optionNatMDistance_dist_none_some, Pi.single_eq_of_ne (by omega)]
      | some q₁ =>
        cases hb_val : u b with
        | none =>
          have hne_p : q₁ ≠ p := fun hq ↦ hnot_a p hp (ha_val.trans (congrArg some hq))
          rw [optionNatMDistance_dist_some_none, Pi.single_eq_of_ne (by omega)]
        | some q₂ =>
          rw [optionNatMDistance_dist_some_some]
          split_ifs <;> simp

/-- `(Option ℕ, optionNatMDistance)` is an `FM`-distance space with respect to
`piNullSeqFamily ℕ realNullSeqFamily`. -/
theorem optionNatMDistance_isFMSpace :
    optionNatMDistance.IsFMSpace (piNullSeqFamily ℕ realNullSeqFamily) := by
  rw [MDistance.isFMSpace_def]
  intro u a b _ _ hab hstep
  rw [mem_piNullSeqFamily_iff] at hstep ⊢
  have hstep_tend : ∀ j : ℕ, Tendsto
      (fun k ↦ ∑ s ∈ Finset.Icc (a k) (b k - 1), optionNatMDistance.dist (u s) (u (s + 1)) j)
      atTop (𝓝 0) := fun j ↦ by
    simpa only [orderedSum_pi_apply, orderedSum_eq_sum_Icc] using
      (mem_realNullSeqFamily_iff.mp (hstep j)).2
  have hfin_bound : ∀ M₀ : ℕ, ∀ᶠ k in atTop,
      (∑ s ∈ Finset.Icc (a k) (b k - 1), optionNatMDistance.dist (u s) (u (s + 1)) 0 <
        (2 : ℝ)⁻¹ ^ M₀) ∧
      ∀ p ≤ M₀, ∑ s ∈ Finset.Icc (a k) (b k - 1),
        optionNatMDistance.dist (u s) (u (s + 1)) (p + 1) < 1 := fun M₀ ↦ by
    have hev0 := (hstep_tend 0).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ M₀))
    have hev_pos : ∀ p ∈ Finset.range (M₀ + 1), ∀ᶠ k in atTop,
        ∑ s ∈ Finset.Icc (a k) (b k - 1),
          optionNatMDistance.dist (u s) (u (s + 1)) (p + 1) < 1 :=
      fun p _ ↦ (hstep_tend (p + 1)).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hev0, (Filter.eventually_all_finset (Finset.range (M₀ + 1))).mpr hev_pos]
      with k hk0 hkp
    exact ⟨hk0, fun p hp ↦ hkp p (Finset.mem_range.mpr (by omega))⟩
  intro j
  rw [mem_realNullSeqFamily_iff]
  refine ⟨fun k ↦ optionNatMDistance.dist_nonneg (u (a k)) (u (b k)) j, ?_⟩
  cases j with
  | zero =>
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hfin_bound M₀)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hbd := (optionNatMDistance_chain_bound u (hab k) (hK k hk).1 (hK k hk).2).1
    have hle : (2 : ℝ)⁻¹ ^ (M₀ + 1) ≤ (2 : ℝ)⁻¹ ^ M₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ M₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (optionNatMDistance.dist_nonneg _ _ 0)]
    exact (hbd.trans hle).trans_lt hM₀
  | succ m =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfin_bound m] with k hk
    exact ((optionNatMDistance_chain_bound u (hab k) hk.1 hk.2).2 m le_rfl).symm

private lemma piNullSeqFamily_cauchySeq_eventually_lt {ι X : Type*} {d : MDistance X (ι → ℝ)}
    {u : ℕ → X} (hu : d.IsCauchySeq (piNullSeqFamily ι realNullSeqFamily) u)
    (j : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ ⦃n m : ℕ⦄, K ≤ n → K ≤ m → d.dist (u n) (u m) j < ε := by
  rw [MDistance.isCauchySeq_def] at hu
  by_contra! hnot
  let P : ℕ → ℕ → Prop := fun n m ↦ n < m ∧ ε ≤ d.dist (u n) (u m) j
  have hP : ∀ K : ℕ, ∃ n m : ℕ, K ≤ n ∧ n ≤ m ∧ P n m := fun K ↦ by
    obtain ⟨n, m, hn, hm, hge⟩ := hnot K
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact ⟨n, m, hn, hlt.le, hlt, hge⟩
    · rw [d.dist_self, Pi.zero_apply] at hge; linarith
    · exact ⟨m, n, hm, hgt.le, hgt, by rwa [d.dist_comm]⟩
  classical
  let pick : ℕ → ℕ × ℕ := fun K ↦
    (Classical.choose (hP K), Classical.choose (Classical.choose_spec (hP K)))
  have hpick : ∀ K, K ≤ (pick K).1 ∧ (pick K).1 ≤ (pick K).2 ∧ P (pick K).1 (pick K).2 :=
    fun K ↦ Classical.choose_spec (Classical.choose_spec (hP K))
  let pairSeq : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (pick 0) (fun _ prev ↦ pick (prev.2 + 1)) k
  have hp_seq : ∀ k, (pairSeq k).1 ≤ (pairSeq k).2 ∧ P (pairSeq k).1 (pairSeq k).2 := fun k ↦ by
    cases k <;> [exact (hpick 0).2; exact (hpick ((pairSeq _).2 + 1)).2]
  have ha : StrictMono (fun k ↦ (pairSeq k).1) := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (hpick ((pairSeq k).2 + 1)).1; have hle := (hp_seq k).1
    change (pairSeq k).1 < (pick ((pairSeq k).2 + 1)).1; omega
  have hb : StrictMono (fun k ↦ (pairSeq k).2) := strictMono_nat_of_lt_succ fun k ↦ by
    have hk1 := (hpick ((pairSeq k).2 + 1)).1; have hk2 := (hpick ((pairSeq k).2 + 1)).2.1
    change (pairSeq k).2 < (pick ((pairSeq k).2 + 1)).2; omega
  have htend := (mem_realNullSeqFamily_iff.mp
    ((mem_piNullSeqFamily_iff ι realNullSeqFamily).mp (hu ha hb fun k ↦ (hp_seq k).2.1) j)).2
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (d.dist_nonneg _ _ j)] at hlt
  linarith [(hp_seq K).2.2]

/-- In `(Option ℕ, optionNatMDistance)`, the sequence `n ↦ some n` converges to `none` with
respect to `piNullSeqFamily ℕ realNullSeqFamily`. -/
theorem optionNatMDistance_convergesTo_none_some :
    optionNatMDistance.ConvergesTo (piNullSeqFamily ℕ realNullSeqFamily) (fun n ↦ some n) none := by
  rw [MDistance.convergesTo_def, mem_piNullSeqFamily_iff]
  intro j
  rw [mem_realNullSeqFamily_iff]
  refine ⟨fun n ↦ optionNatMDistance.dist_nonneg (some n) none j, tendsto_const_nhds.congr' ?_⟩
  rw [EventuallyEq, eventually_atTop]
  exact ⟨j, fun n hn ↦ by rw [optionNatMDistance_dist_some_none, Pi.single_eq_of_ne (by omega)]⟩

/-- `(Option ℕ, optionNatMDistance)` is complete with respect to
`piNullSeqFamily ℕ realNullSeqFamily`. -/
theorem optionNatMDistance_isComplete :
    optionNatMDistance.IsComplete (piNullSeqFamily ℕ realNullSeqFamily) := by
  rw [MDistance.isComplete_def]
  intro u hu
  by_cases hfreq : ∃ m : ℕ, ∀ K : ℕ, ∃ n ≥ K, u n = some m
  · obtain ⟨m, hm⟩ := hfreq
    obtain ⟨K₀, hK₀⟩ :=
      piNullSeqFamily_cauchySeq_eventually_lt hu 0 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)
    obtain ⟨K₁, hK₁⟩ := piNullSeqFamily_cauchySeq_eventually_lt hu (m + 1) zero_lt_one
    obtain ⟨n₀, hn₀, hun₀⟩ := hm (max K₀ K₁)
    have hconst : ∀ n ≥ max K₀ K₁, u n = some m := fun n hn ↦ by
      have hd0 := hK₀ ((le_max_left K₀ K₁).trans hn₀) ((le_max_left K₀ K₁).trans hn)
      have hdm := hK₁ ((le_max_right K₀ K₁).trans hn₀) ((le_max_right K₀ K₁).trans hn)
      rw [hun₀] at hd0 hdm
      exact optionNatMDistance_step_eq_of_small le_rfl hd0 hdm
    refine ⟨some m, ?_⟩
    rw [MDistance.convergesTo_def, mem_piNullSeqFamily_iff]
    intro j
    rw [mem_realNullSeqFamily_iff]
    refine ⟨fun n ↦ optionNatMDistance.dist_nonneg (u n) (some m) j, tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    exact ⟨max K₀ K₁, fun n hn ↦ by rw [hconst n hn, optionNatMDistance.dist_self]; rfl⟩
  · push Not at hfreq
    refine ⟨none, ?_⟩
    rw [MDistance.convergesTo_def, mem_piNullSeqFamily_iff]
    intro j
    rw [mem_realNullSeqFamily_iff]
    refine ⟨fun n ↦ optionNatMDistance.dist_nonneg (u n) none j, tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    cases j with
    | zero => exact ⟨0, fun n _ ↦ (optionNatMDistance_dist_none_zero (u n)).symm⟩
    | succ m =>
      obtain ⟨K, hK⟩ := hfreq m
      refine ⟨K, fun n hn ↦ ?_⟩
      cases hun : u n with
      | none => simp
      | some q =>
        have hqm : q ≠ m := fun h ↦ hK n hn (hun.trans (congrArg some h))
        rw [optionNatMDistance_dist_some_none, Pi.single_eq_of_ne (by omega)]

/-- Parametric shift operator on `Option ℕ` (`some m ↦ some (m + 1)`, `none ↦ some 0`). -/
def optionNatShift (_ : Unit) : Option ℕ → Option ℕ
  | some m => some (m + 1)
  | none => some 0

/-- Evaluation of `optionNatShift` on `some m`. -/
@[simp]
theorem optionNatShift_some (z : Unit) (m : ℕ) :
    optionNatShift z (some m) = some (m + 1) := by rfl

/-- Evaluation of `optionNatShift` on `none`. -/
@[simp]
theorem optionNatShift_none (z : Unit) : optionNatShift z none = some 0 := by rfl

/-- The equation `x = optionNatShift z x` has no solutions in `Option ℕ`. -/
theorem optionNatShift_no_solution (z : Unit) (x : Option ℕ) : x ≠ optionNatShift z x := by
  cases x with
  | none => simp
  | some m =>
    intro h
    rw [optionNatShift_some, Option.some.injEq] at h
    omega

/-- `optionNatShift ()` fails `IsOrbitallyFixedContinuous` because the Picard orbit of `some 0`
is `n ↦ some n`, which converges to `none`, whereas `optionNatShift () none = some 0 ≠ none`. -/
theorem not_isOrbitallyFixedContinuous_optionNatShift :
    ¬ IsOrbitallyFixedContinuous optionNatMDistance
      (piNullSeqFamily ℕ realNullSeqFamily) (optionNatShift ()) := by
  intro hcont
  rw [isOrbitallyFixedContinuous_def] at hcont
  have horbit : (fun n ↦ (optionNatShift ())^[n] (some 0)) = fun n ↦ some n := funext fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, optionNatShift_some]
  have hconv : optionNatMDistance.ConvergesTo (piNullSeqFamily ℕ realNullSeqFamily)
      (fun n ↦ (optionNatShift ())^[n] (some 0)) none := by
    rw [horbit]; exact optionNatMDistance_convergesTo_none_some
  have hfix := hcont hconv
  simp at hfix

/-- Non-decreasing operator `supTailOp : (ℕ → ℝ) → (ℕ → ℝ)` concentrating half of coordinate `0`
plus the supremum of truncated positive-index coordinates onto coordinate `0`. -/
noncomputable def supTailOp (α : ℕ → ℝ) : ℕ → ℝ :=
  Pi.single 0 ((1 / 2 : ℝ) * max 0 (α 0) + ⨆ k : ℕ, min (1 : ℝ) (max 0 (α (k + 1))))

/-- Unfolding formula for `supTailOp`. -/
theorem supTailOp_def (α : ℕ → ℝ) :
    supTailOp α =
      Pi.single 0 ((1 / 2 : ℝ) * max 0 (α 0) + ⨆ k : ℕ, min (1 : ℝ) (max 0 (α (k + 1)))) := by
  rfl

private lemma bddAbove_supTail_range (α : ℕ → ℝ) :
    BddAbove (Set.range fun k : ℕ ↦ min (1 : ℝ) (max 0 (α (k + 1)))) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact min_le_left 1 _⟩

private lemma iSup_supTail_nonneg (α : ℕ → ℝ) :
    0 ≤ ⨆ k : ℕ, min (1 : ℝ) (max 0 (α (k + 1))) :=
  le_trans (le_min zero_le_one (le_max_left 0 (α 1))) (le_ciSup (bddAbove_supTail_range α) 0)

/-- `supTailOp` takes values in `posCone (ℕ → ℝ)` for every `α : ℕ → ℝ`. -/
theorem supTailOp_nonneg (α : ℕ → ℝ) : 0 ≤ supTailOp α :=
  Pi.single_nonneg.mpr (add_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _))
    (iSup_supTail_nonneg α))

/-- `supTailOp` is monotone everywhere on `ℕ → ℝ`. -/
theorem supTailOp_mono : Monotone supTailOp := by
  intro α β hαβ j
  by_cases hj : j = 0
  · subst hj
    simp only [supTailOp, Pi.single_eq_same]
    refine add_le_add (mul_le_mul_of_nonneg_left (max_le_max le_rfl (hαβ 0)) (by norm_num))
      (ciSup_le fun k ↦ ?_)
    exact (min_le_min le_rfl (max_le_max le_rfl (hαβ (k + 1)))).trans
      (le_ciSup (bddAbove_supTail_range β) k)
  · simp [supTailOp, Pi.single_eq_of_ne hj]

private lemma optionNatMDistance_shift_some_none_le (z : Unit) (m : ℕ) :
    optionNatMDistance.dist (optionNatShift z (some m)) (optionNatShift z none) ≤
      supTailOp (optionNatMDistance.dist (some m) none) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [optionNatShift_some, optionNatShift_none,
      optionNatMDistance_dist_some_some_of_ne (Nat.succ_ne_zero m),
      Nat.min_zero, pow_zero, Pi.single_eq_same, supTailOp_def, Pi.single_eq_same]
    have hterm : (1 : ℝ) ≤ ⨆ k : ℕ,
        min (1 : ℝ) (max 0 (optionNatMDistance.dist (some m) none (k + 1))) := by
      have heval : min (1 : ℝ) (max 0 (optionNatMDistance.dist (some m) none (m + 1))) = 1 := by
        rw [optionNatMDistance_dist_some_none, Pi.single_eq_same, max_eq_right zero_le_one,
          min_self]
      have hci := le_ciSup (bddAbove_supTail_range (optionNatMDistance.dist (some m) none)) m
      rwa [heval] at hci
    have h0 : 0 ≤ (1 / 2 : ℝ) * max 0 (optionNatMDistance.dist (some m) none 0) :=
      mul_nonneg (by norm_num) (le_max_left 0 _)
    linarith
  · rw [optionNatShift_some, optionNatShift_none,
      optionNatMDistance_dist_some_some_of_ne (Nat.succ_ne_zero m), Pi.single_eq_of_ne hj]
    exact supTailOp_nonneg _ j

/-- `optionNatShift z` satisfies the global contraction inequality with respect to `supTailOp` on
`(Option ℕ, optionNatMDistance)`. -/
theorem optionNatMDistance_optionNatShift_le (z : Unit) (x y : Option ℕ) :
    optionNatMDistance.dist (optionNatShift z x) (optionNatShift z y) ≤
      supTailOp (optionNatMDistance.dist x y) := by
  by_cases hxy : x = y
  · subst hxy; rw [optionNatMDistance.dist_self]; exact supTailOp_nonneg _
  · cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some m =>
        rw [optionNatMDistance.dist_comm, optionNatMDistance.dist_comm none (some m)]
        exact optionNatMDistance_shift_some_none_le z m
    | some m =>
      cases y with
      | none => exact optionNatMDistance_shift_some_none_le z m
      | some n =>
        have hmn : m ≠ n := fun h ↦ hxy (congrArg some h)
        have hmn1 : m + 1 ≠ n + 1 := by omega
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [optionNatShift_some, optionNatShift_some,
            optionNatMDistance_dist_some_some_of_ne hmn1,
            optionNatMDistance_dist_some_some_of_ne hmn, Pi.single_eq_same,
            supTailOp_def, Pi.single_eq_same, Pi.single_eq_same,
            max_eq_right (by positivity), Nat.add_min_add_right, pow_succ']
          linarith [iSup_supTail_nonneg (Pi.single 0 ((2 : ℝ)⁻¹ ^ min m n))]
        · rw [optionNatShift_some, optionNatShift_some,
            optionNatMDistance_dist_some_some_of_ne hmn1, Pi.single_eq_of_ne hj]
          exact supTailOp_nonneg _ j

/-- Evaluating `supTailOp` on a nonnegative vector supported at coordinate `0` halves it. -/
theorem supTailOp_apply_single_zero {r : ℝ} (hr : 0 ≤ r) :
    supTailOp (Pi.single 0 r) = Pi.single 0 ((1 / 2 : ℝ) * r) := by
  rw [supTailOp_def, Pi.single_eq_same, max_eq_right hr]
  have hfun : (fun k : ℕ ↦ min (1 : ℝ) (max 0 ((Pi.single 0 r : ℕ → ℝ) (k + 1)))) = fun _ ↦ 0 := by
    ext k; rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), max_self, min_eq_right zero_le_one]
  rw [hfun, ciSup_const, add_zero]

/-- Applying `supTailOp` twice gives `Pi.single 0 ((1 / 2) * supTailOp α 0)`. -/
theorem supTailOp_supTailOp (α : ℕ → ℝ) :
    supTailOp (supTailOp α) = Pi.single 0 ((1 / 2 : ℝ) * supTailOp α 0) := by
  have hsingle : supTailOp α = Pi.single 0 (supTailOp α 0) := by
    rw [supTailOp_def, Pi.single_eq_same]
  conv_lhs => rw [hsingle]
  exact supTailOp_apply_single_zero (supTailOp_nonneg α 0)

/-- Closed-form geometric decay of all positive iterates `supTailOp^[n + 1] α`. -/
theorem supTailOp_iterate_succ (α : ℕ → ℝ) :
    ∀ n : ℕ, supTailOp^[n + 1] α = Pi.single 0 ((1 / 2 : ℝ) ^ n * supTailOp α 0)
  | 0 => by rw [Function.iterate_one, pow_zero, one_mul, supTailOp_def, Pi.single_eq_same]
  | n + 1 => by
    rw [Function.iterate_succ_apply' supTailOp (n + 1) α, supTailOp_iterate_succ α n,
      supTailOp_apply_single_zero (mul_nonneg (by positivity) (supTailOp_nonneg α 0)),
      pow_succ', mul_assoc]

private lemma sum_Icc_half_pow (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)), ih, pow_succ']; ring

/-- For every `α : ℕ → ℝ`, `∑ supTailOp^[n + 1] α` converges to
`Pi.single 0 (2 * supTailOp α 0)` with respect to `piNullSeqFamily ℕ realNullSeqFamily`. -/
theorem supTailOp_seriesConvergesTo (α : ℕ → ℝ) :
    SeriesConvergesTo (piNullSeqFamily ℕ realNullSeqFamily)
      (fun n ↦ supTailOp^[n + 1] α) (Pi.single 0 (2 * supTailOp α 0)) := by
  set c := supTailOp α 0
  have hc : 0 ≤ c := supTailOp_nonneg α 0
  rw [seriesConvergesTo_def]
  refine ⟨Pi.single_nonneg.mpr (by positivity), fun n ↦ ?_,
    fun n ↦ Pi.single 0 ((1 / 2 : ℝ) ^ n * c), ?_, fun n ↦ ?_⟩
  · rw [supTailOp_iterate_succ]
    exact Pi.single_nonneg.mpr (mul_nonneg (by positivity) hc)
  · rw [mem_piNullSeqFamily_iff]
    intro j
    rw [mem_realNullSeqFamily_iff]
    by_cases hj : j = 0
    · subst hj; simp only [Pi.single_eq_same]
      refine ⟨fun n ↦ mul_nonneg (by positivity) hc, ?_⟩
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const c
    · simp only [Pi.single_eq_of_ne hj]; exact ⟨fun _ ↦ le_rfl, tendsto_const_nhds⟩
  · ext j
    rw [Pi.add_apply, partialSum_def, orderedSum_pi_apply, orderedSum_eq_sum_Icc]
    by_cases hj : j = 0
    · subst hj; simp only [supTailOp_iterate_succ, Pi.single_eq_same]
      rw [← Finset.sum_mul, sum_Icc_half_pow]; ring
    · simp [supTailOp_iterate_succ, Pi.single_eq_of_ne hj]

/-- For every `α ∈ posCone (ℕ → ℝ)`, `∑ supTailOp^[n + 1] α` is a Cauchy series with respect to
`piNullSeqFamily ℕ realNullSeqFamily`. -/
theorem supTailOp_isCauchySeries ⦃α : ℕ → ℝ⦄ (_ : 0 ≤ α) :
    IsCauchySeries (piNullSeqFamily ℕ realNullSeqFamily) (fun n ↦ supTailOp^[n + 1] α) :=
  (supTailOp_seriesConvergesTo α).isCauchySeries

/-- `supTailOp` fails to preserve `piNullSeqFamily ℕ realNullSeqFamily` and therefore does not
satisfy `IsContractionOp`. -/
theorem not_isContractionOp_supTailOp :
    (∃ u ∈ piNullSeqFamily ℕ realNullSeqFamily,
      (fun n ↦ supTailOp (u n)) ∉ piNullSeqFamily ℕ realNullSeqFamily) ∧
      ¬ IsContractionOp (piNullSeqFamily ℕ realNullSeqFamily) supTailOp := by
  have hex : ∃ u ∈ piNullSeqFamily ℕ realNullSeqFamily,
      (fun n ↦ supTailOp (u n)) ∉ piNullSeqFamily ℕ realNullSeqFamily := by
    refine ⟨fun n ↦ optionNatMDistance.dist (some n) none,
      (MDistance.convergesTo_def _ _ _ _).mp optionNatMDistance_convergesTo_none_some,
      fun hmem ↦ ?_⟩
    have hconst : (fun n ↦ supTailOp (optionNatMDistance.dist (some n) none)) =
        fun _ ↦ Pi.single 0 (1 : ℝ) := by
      ext n j
      by_cases hj : j = 0
      · subst hj
        rw [supTailOp_def, Pi.single_eq_same, Pi.single_eq_same,
          optionNatMDistance_dist_some_none, Pi.single_eq_of_ne (Nat.succ_ne_zero n).symm,
          max_self, mul_zero, zero_add]
        refine le_antisymm (ciSup_le fun _ ↦ min_le_left 1 _) ?_
        have heval : min (1 : ℝ) (max 0 ((Pi.single (n + 1) (1 : ℝ) : ℕ → ℝ) (n + 1))) = 1 := by
          rw [Pi.single_eq_same, max_eq_right zero_le_one, min_self]
        have hci := le_ciSup (bddAbove_supTail_range (Pi.single (n + 1) (1 : ℝ))) n
        rwa [heval] at hci
      · rw [supTailOp_def, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    rw [hconst, NullSeqFamily.const_mem_iff] at hmem
    have h10 : (1 : ℝ) = 0 := by simpa using congr_fun hmem 0
    norm_num at h10
  exact ⟨hex, fun hcontr ↦ let ⟨u, hu, hnot⟩ := hex; hnot (hcontr.mem_of_mem hu)⟩

/-- Counterexample showing that on the nonempty complete `FM`-distance space
`(Option ℕ, optionNatMDistance)`, a parameter-dependent operator `optionNatShift` bounded by a
non-decreasing operator `supTailOp` whose iterate series converge (and hence are Cauchy) for every
`α ∈ posCone (ℕ → ℝ)` can have zero solutions when `supTailOp` does not preserve null sequences. -/
theorem exists_complete_fmSpace_parametric_no_solution :
    let N := piNullSeqFamily ℕ realNullSeqFamily
    optionNatMDistance.IsFMSpace N ∧
      optionNatMDistance.IsComplete N ∧
      (∀ ⦃α : ℕ → ℝ⦄, 0 ≤ α → 0 ≤ supTailOp α) ∧
      (∀ ⦃α β : ℕ → ℝ⦄, 0 ≤ α → α ≤ β → supTailOp α ≤ supTailOp β) ∧
      (∀ (z : Unit) (x y : Option ℕ),
        optionNatMDistance.dist (optionNatShift z x) (optionNatShift z y) ≤
          supTailOp (optionNatMDistance.dist x y)) ∧
      (∀ ⦃α : ℕ → ℝ⦄, 0 ≤ α → IsConvergentSeries N (fun n ↦ supTailOp^[n + 1] α)) ∧
      (∀ ⦃α : ℕ → ℝ⦄, 0 ≤ α → IsCauchySeries N (fun n ↦ supTailOp^[n + 1] α)) ∧
      ∀ (z : Unit), ¬ ∃ xbar : Option ℕ, xbar = optionNatShift z xbar :=
  ⟨optionNatMDistance_isFMSpace,
    optionNatMDistance_isComplete,
    fun α _ ↦ supTailOp_nonneg α,
    fun _ _ _ hαβ ↦ supTailOp_mono hαβ,
    optionNatMDistance_optionNatShift_le,
    fun α _ ↦ (isConvergentSeries_def _ _).mpr ⟨_, supTailOp_seriesConvergesTo α⟩,
    supTailOp_isCauchySeries,
    fun z ⟨xbar, hxbar⟩ ↦ optionNatShift_no_solution z xbar hxbar⟩

end MissingNullPreservationCounterexample

/-! ### 2×2 matrix contraction operators, spectral radius, and Zabrejko criterion -/

section MatrixTwoByTwo

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Construct a `2 × 2` real matrix from its four entries `a, b, c, d` via `Matrix.of`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] theorem mat2_zero_zero (a b c d : ℝ) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_zero_one (a b c d : ℝ) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_one_zero (a b c d : ℝ) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_one_one (a b c d : ℝ) : mat2 a b c d 1 1 = d := by rfl

/-- Entrywise nonnegativity characterization for `mat2 a b c d`. -/
theorem mat2_nonneg_iff {a b c d : ℝ} :
    (∀ i j : Fin 2, 0 ≤ mat2 a b c d i j) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d :=
  ⟨fun h ↦ ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩,
    fun ⟨ha, hb, hc, hd⟩ ↦ forall_fin2 (forall_fin2 ha hb) (forall_fin2 hc hd)⟩

private lemma mulVec_fin2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    A.mulVec x i = A i 0 * x 0 + A i 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `A.mulVec` maps `posCone (Fin 2 → ℝ)` into itself iff every entry of `A` is non-negative. -/
theorem matrix_fin2_mapsTo_posCone_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : Fin 2 → ℝ, 0 ≤ x → 0 ≤ A.mulVec x) ↔ ∀ i j : Fin 2, 0 ≤ A i j := by
  refine ⟨fun h i ↦ forall_fin2 ?_ ?_, fun hA x hx i ↦ ?_⟩
  · simpa [mulVec_fin2_apply] using h (Pi.single 0 1) (Pi.single_nonneg.mpr zero_le_one) i
  · simpa [mulVec_fin2_apply] using h (Pi.single 1 1) (Pi.single_nonneg.mpr zero_le_one) i
  · rw [mulVec_fin2_apply]
    exact add_nonneg (mul_nonneg (hA i 0) (hx 0)) (mul_nonneg (hA i 1) (hx 1))

/-- `A.mulVec` is non-decreasing on `posCone (Fin 2 → ℝ)` iff every entry of `A` is
non-negative. -/
theorem matrix_fin2_monoOn_posCone_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x y : Fin 2 → ℝ, 0 ≤ x → x ≤ y → A.mulVec x ≤ A.mulVec y) ↔
      ∀ i j : Fin 2, 0 ≤ A i j := by
  refine ⟨fun hmono ↦ (matrix_fin2_mapsTo_posCone_iff A).mp fun x hx ↦ ?_,
    fun hA x y _ hxy i ↦ ?_⟩
  · simpa only [Matrix.mulVec_zero] using hmono 0 x le_rfl hx
  · rw [mulVec_fin2_apply, mulVec_fin2_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hxy 0) (hA i 0))
      (mul_le_mul_of_nonneg_left (hxy 1) (hA i 1))

private lemma mulVec_iterate_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) {x : Fin 2 → ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 0 ≤ (A.mulVec)^[k] x
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply' A.mulVec k x]
    exact (matrix_fin2_mapsTo_posCone_iff A).mpr hA _ (mulVec_iterate_nonneg hA hx k)

private lemma mulVec_iterate_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (x : Fin 2 → ℝ) :
    ∀ k : ℕ, (A.mulVec)^[k] (c • x) = c • (A.mulVec)^[k] x
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply' A.mulVec k (c • x), mulVec_iterate_smul A c x k,
      Matrix.mulVec_smul, Function.iterate_succ_apply' A.mulVec k x]

private lemma mulVec_iterate_mono {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    ∀ (k : ℕ) ⦃x y : Fin 2 → ℝ⦄, 0 ≤ x → x ≤ y → (A.mulVec)^[k] x ≤ (A.mulVec)^[k] y
  | 0, _, _, _, hxy => hxy
  | k + 1, x, y, hx, hxy => by
    rw [Function.iterate_succ_apply' A.mulVec k x, Function.iterate_succ_apply' A.mulVec k y]
    exact (matrix_fin2_monoOn_posCone_iff A).mpr hA _ _ (mulVec_iterate_nonneg hA hx k)
      (mulVec_iterate_mono hA k hx hxy)

/-- The dominant characteristic root (Perron root) of a `2 × 2` real matrix `A`:
`((A 0 0 + A 1 1) + √((A 0 0 - A 1 1)^2 + 4 A 0 1 A 1 0)) / 2`, guarded in applications by
`0 ≤ A 0 1 * A 1 0` (in particular `∀ i j, 0 ≤ A i j`). -/
noncomputable def perronRoot2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((A 0 0 + A 1 1) + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))) / 2

/-- Unfolding formula for `perronRoot2`. -/
theorem perronRoot2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    perronRoot2 A =
      ((A 0 0 + A 1 1) + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))) / 2 := by rfl

private noncomputable def secondRoot2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((A 0 0 + A 1 1) - Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))) / 2

private lemma discr_fin2_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hbc : 0 ≤ A 0 1 * A 1 0) :
    0 ≤ (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hbc)

private lemma abs_sub_diag_le_sqrt_discr {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hbc : 0 ≤ A 0 1 * A 1 0) :
    |A 0 0 - A 1 1| ≤ Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by norm_num) hbc))

/-- Whenever `0 ≤ A 0 1 * A 1 0`, `A 0 0 ≤ perronRoot2 A` and `A 1 1 ≤ perronRoot2 A`. -/
theorem diag_le_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hbc : 0 ≤ A 0 1 * A 1 0) :
    A 0 0 ≤ perronRoot2 A ∧ A 1 1 ≤ perronRoot2 A := by
  rw [perronRoot2_def]
  have habs := abs_sub_diag_le_sqrt_discr hbc
  have h1 : A 0 0 - A 1 1 ≤ |A 0 0 - A 1 1| := le_abs_self _
  have h2 : A 1 1 - A 0 0 ≤ |A 0 0 - A 1 1| := by rw [abs_sub_comm]; exact le_abs_self _
  exact ⟨by linarith, by linarith⟩

/-- For any entrywise non-negative `2 × 2` matrix `A`, `0 ≤ perronRoot2 A`. -/
theorem perronRoot2_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    0 ≤ perronRoot2 A :=
  (hA 0 0).trans (diag_le_perronRoot2 (mul_nonneg (hA 0 1) (hA 1 0))).1

private lemma perronRoot2_sub_mul_sub {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hbc : 0 ≤ A 0 1 * A 1 0) :
    (perronRoot2 A - A 0 0) * (perronRoot2 A - A 1 1) = A 0 1 * A 1 0 := by
  set s := Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))
  have hsq : s ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) :=
    Real.sq_sqrt (discr_fin2_nonneg hbc)
  have hring : ((A 0 0 + A 1 1 + s) / 2 - A 0 0) * ((A 0 0 + A 1 1 + s) / 2 - A 1 1) =
      (s ^ 2 - (A 0 0 - A 1 1) ^ 2) / 4 := by ring
  rw [perronRoot2_def, hring, hsq]; ring

/-- Factorization of `A.charpoly` over `ℝ[X]` when `0 ≤ A 0 1 * A 1 0`. -/
theorem charpoly_fin2_eq_mul_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hbc : 0 ≤ A 0 1 * A 1 0) :
    A.charpoly =
      (X - C (perronRoot2 A)) *
        (X - C (((A 0 0 + A 1 1) -
          Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))) / 2)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  set s := Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))
  have hsq : s ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) :=
    Real.sq_sqrt (discr_fin2_nonneg hbc)
  let r₁ : ℝ := ((A 0 0 + A 1 1) + s) / 2
  let r₂ : ℝ := ((A 0 0 + A 1 1) - s) / 2
  have hsum : r₁ + r₂ = A 0 0 + A 1 1 := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    have hr : r₁ * r₂ = ((A 0 0 + A 1 1) ^ 2 - s ^ 2) / 4 := by dsimp [r₁, r₂]; ring
    rw [hr, hsq]; ring
  change X ^ 2 - C (A 0 0 + A 1 1) * X + C (A 0 0 * A 1 1 - A 0 1 * A 1 0) =
    (X - C r₁) * (X - C r₂)
  rw [← hsum, ← hprod, map_add, map_mul]; ring

/-- `perronRoot2 A` is a root of `A.charpoly` and lies in `spectrum ℝ A` whenever
`0 ≤ A 0 1 * A 1 0`. -/
theorem isRoot_charpoly_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hbc : 0 ≤ A 0 1 * A 1 0) :
    A.charpoly.IsRoot (perronRoot2 A) ∧ perronRoot2 A ∈ spectrum ℝ A := by
  have hr : A.charpoly.IsRoot (perronRoot2 A) := by
    rw [Polynomial.IsRoot.def, charpoly_fin2_eq_mul_perronRoot2 hbc]; simp
  exact ⟨hr, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr⟩

private lemma abs_secondRoot2_le_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) : |secondRoot2 A| ≤ perronRoot2 A := by
  rw [abs_le]
  have hs : 0 ≤ Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0)) := Real.sqrt_nonneg _
  have htr : 0 ≤ A 0 0 + A 1 1 := add_nonneg (hA 0 0) (hA 1 1)
  dsimp [secondRoot2, perronRoot2]
  exact ⟨by linarith, by linarith⟩

/-- Every real root of `A.charpoly` for an entrywise non-negative `2 × 2` matrix `A` has absolute
value at most `perronRoot2 A`. -/
theorem abs_le_perronRoot2_of_isRoot_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) {μ : ℝ} (hμ : A.charpoly.IsRoot μ) :
    |μ| ≤ perronRoot2 A := by
  rw [Polynomial.IsRoot.def, charpoly_fin2_eq_mul_perronRoot2 (mul_nonneg (hA 0 1) (hA 1 0)),
    eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero] at hμ
  rcases hμ with h1 | h2
  · rw [sub_eq_zero.mp h1, abs_of_nonneg (perronRoot2_nonneg hA)]
  · rw [sub_eq_zero.mp h2]; exact abs_secondRoot2_le_perronRoot2 hA

/-- Every complex root `μ : ℂ` of `(A.map (algebraMap ℝ ℂ)).charpoly` for an entrywise
non-negative `2 × 2` matrix `A` satisfies `‖μ‖ ≤ perronRoot2 A`. -/
theorem norm_le_perronRoot2_of_isRoot_charpoly_complex {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) {μ : ℂ}
    (hμ : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : ‖μ‖ ≤ perronRoot2 A := by
  rw [Matrix.charpoly_map, charpoly_fin2_eq_mul_perronRoot2 (mul_nonneg (hA 0 1) (hA 1 0)),
    Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero] at hμ
  rcases hμ with h1 | h2
  · rw [sub_eq_zero.mp h1]
    change ‖(perronRoot2 A : ℂ)‖ ≤ perronRoot2 A
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (perronRoot2_nonneg hA)]
  · rw [sub_eq_zero.mp h2]
    change ‖(secondRoot2 A : ℂ)‖ ≤ perronRoot2 A
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_secondRoot2_le_perronRoot2 hA

/-- For any entrywise non-negative `2 × 2` real matrix `A`, `spectralRadius ℝ A` equals
`ENNReal.ofReal (perronRoot2 A)`. -/
theorem spectralRadius_real_eq_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    spectralRadius ℝ A = ENNReal.ofReal (perronRoot2 A) := by
  rw [spectralRadius_eq_of_unital]
  have hnn : 0 ≤ perronRoot2 A := perronRoot2_nonneg hA
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.coe_le_coe]
    exact abs_le_perronRoot2_of_isRoot_charpoly hA (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
  · have hmem := (isRoot_charpoly_perronRoot2 (mul_nonneg (hA 0 1) (hA 1 0))).2
    have hnorm : (‖perronRoot2 A‖₊ : ℝ≥0∞) = ENNReal.ofReal (perronRoot2 A) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hnn, Real.nnNorm_of_nonneg hnn]
    exact hnorm ▸ le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ A) ↦ (‖k‖₊ : ℝ≥0∞))
      (perronRoot2 A) hmem

/-- For any entrywise non-negative `2 × 2` real matrix `A`, the complex spectral radius
`spectralRadius ℂ (A.map (algebraMap ℝ ℂ))` also equals `ENNReal.ofReal (perronRoot2 A)`. -/
theorem spectralRadius_complex_eq_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) = ENNReal.ofReal (perronRoot2 A) := by
  rw [spectralRadius_eq_of_unital]
  have hnn : 0 ≤ perronRoot2 A := perronRoot2_nonneg hA
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · have hle := norm_le_perronRoot2_of_isRoot_charpoly_complex hA
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
    rw [← coe_nnNorm] at hle
    rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.mp hle
  · have hmem : ((algebraMap ℝ ℂ) (perronRoot2 A)) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
        charpoly_fin2_eq_mul_perronRoot2 (mul_nonneg (hA 0 1) (hA 1 0)),
        Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      simp
    have hnorm : (‖(algebraMap ℝ ℂ) (perronRoot2 A)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (perronRoot2 A) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm]
      change ‖(perronRoot2 A : ℂ)‖ = perronRoot2 A
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hnorm ▸ le_iSup₂
      (f := fun k (_ : k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) ↦ (‖k‖₊ : ℝ≥0∞))
      ((algebraMap ℝ ℂ) (perronRoot2 A)) hmem

/-- Perron–Frobenius eigenvector existence for `2 × 2` non-negative matrices: `A` admits a nonzero
vector `w ∈ posCone (Fin 2 → ℝ)` satisfying `A.mulVec w = perronRoot2 A • w`. -/
theorem exists_nonneg_eigenvector_perronRoot2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    ∃ w : Fin 2 → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ A.mulVec w = perronRoot2 A • w := by
  have hbc : 0 ≤ A 0 1 * A 1 0 := mul_nonneg (hA 0 1) (hA 1 0)
  obtain ⟨h00, h11⟩ := diag_le_perronRoot2 hbc
  have hprod := perronRoot2_sub_mul_sub hbc
  by_cases hb : 0 < A 0 1
  · let w : Fin 2 → ℝ := fun i ↦ if i = 0 then A 0 1 else perronRoot2 A - A 0 0
    refine ⟨w, forall_fin2 (by change (0 : ℝ) ≤ A 0 1; exact hb.le)
        (by change (0 : ℝ) ≤ perronRoot2 A - A 0 0; linarith),
      fun h0 ↦ ne_of_gt hb (congr_fun h0 0), funext (forall_fin2 ?_ ?_)⟩
    · rw [mulVec_fin2_apply, Pi.smul_apply, smul_eq_mul]; dsimp [w]; ring
    · rw [mulVec_fin2_apply, Pi.smul_apply, smul_eq_mul]; dsimp [w]
      nlinarith
  · have hb0 : A 0 1 = 0 := le_antisymm (not_lt.mp hb) (hA 0 1)
    have hprod0 : (perronRoot2 A - A 0 0) * (perronRoot2 A - A 1 1) = 0 := by
      rw [hprod, hb0, zero_mul]
    by_cases hc : 0 < A 1 0
    · let w : Fin 2 → ℝ := fun i ↦ if i = 0 then perronRoot2 A - A 1 1 else A 1 0
      refine ⟨w, forall_fin2 (by change (0 : ℝ) ≤ perronRoot2 A - A 1 1; linarith)
          (by change (0 : ℝ) ≤ A 1 0; exact hc.le),
        fun h0 ↦ ne_of_gt hc (congr_fun h0 1), funext (forall_fin2 ?_ ?_)⟩
      · rw [mulVec_fin2_apply, hb0, Pi.smul_apply, smul_eq_mul]; dsimp [w]; nlinarith
      · rw [mulVec_fin2_apply, Pi.smul_apply, smul_eq_mul]; dsimp [w]; ring
    · have hc0 : A 1 0 = 0 := le_antisymm (not_lt.mp hc) (hA 1 0)
      rcases mul_eq_zero.mp hprod0 with hr0 | hr1
      · refine ⟨Pi.single 0 1, Pi.single_nonneg.mpr zero_le_one,
          fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h0 0),
          funext (forall_fin2 ?_ ?_)⟩
        · rw [mulVec_fin2_apply, hb0]; simp; linarith
        · rw [mulVec_fin2_apply, hc0]; simp
      · refine ⟨Pi.single 1 1, Pi.single_nonneg.mpr zero_le_one,
          fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h0 1),
          funext (forall_fin2 ?_ ?_)⟩
        · rw [mulVec_fin2_apply, hb0]; simp
        · rw [mulVec_fin2_apply, hc0]; simp; linarith

/-- Zabrejko numeric criterion for `perronRoot2 A < 1` (whenever `0 ≤ A 0 1 * A 1 0`, and in
particular for every non-negative `2 × 2` matrix): `perronRoot2 A < 1` iff `A 0 0 < 1`,
`A 1 1 < 1`, and `A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)`. -/
theorem perronRoot2_lt_one_iff_zabrejko {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hbc : 0 ≤ A 0 1 * A 1 0) :
    perronRoot2 A < 1 ↔
      A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1) := by
  set s := Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1 * A 1 0) :=
    Real.sq_sqrt (discr_fin2_nonneg hbc)
  have hident : (2 - (A 0 0 + A 1 1)) ^ 2 - s ^ 2 =
      4 * ((1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0) := by rw [hs_sq]; ring
  obtain ⟨h00, h11⟩ := diag_le_perronRoot2 hbc
  constructor
  · intro hlt
    rw [perronRoot2_def] at hlt
    exact ⟨h00.trans_lt hlt, h11.trans_lt hlt, by nlinarith⟩
  · rintro ⟨ha1, hd1, hdet⟩
    rw [perronRoot2_def]
    nlinarith

/-- Equivalence of `spectralRadius ℝ A < 1` and `spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1`
with the Zabrejko numeric inequalities for any entrywise non-negative `2 × 2` matrix `A`. -/
theorem spectralRadius_lt_one_iff_zabrejko {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) :
    (spectralRadius ℝ A < 1 ↔
        A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)) ∧
      (spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1 ↔
        A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)) := by
  have hiff : ENNReal.ofReal (perronRoot2 A) < 1 ↔ perronRoot2 A < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  rw [spectralRadius_real_eq_perronRoot2 hA, spectralRadius_complex_eq_perronRoot2 hA, hiff,
    perronRoot2_lt_one_iff_zabrejko (mul_nonneg (hA 0 1) (hA 1 0))]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Under the Zabrejko inequalities on an entrywise non-negative `2 × 2` matrix `A`, there exist a
strictly positive vector `v : Fin 2 → ℝ` and `0 ≤ r < 1` such that `A.mulVec v ≤ r • v`. -/
theorem exists_pos_subinvariant_of_zabrejko {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) (ha1 : A 0 0 < 1) (hd1 : A 1 1 < 1)
    (hbc : A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)) :
    ∃ (v : Fin 2 → ℝ) (r : ℝ), 0 < v 0 ∧ 0 < v 1 ∧ 0 ≤ r ∧ r < 1 ∧ A.mulVec v ≤ r • v := by
  have h1a : 0 < 1 - A 0 0 := sub_pos.mpr ha1
  have h1d : 0 < 1 - A 1 1 := sub_pos.mpr hd1
  have hex_t : ∃ t : ℝ, 0 < t ∧ A 0 1 * t < 1 - A 0 0 ∧ A 1 0 < (1 - A 1 1) * t := by
    by_cases hb : 0 < A 0 1
    · let lo : ℝ := A 1 0 / (1 - A 1 1)
      let hi : ℝ := (1 - A 0 0) / A 0 1
      have hlo_nn : 0 ≤ lo := div_nonneg (hA 1 0) h1d.le
      have hlo_lt_hi : lo < hi := by rw [div_lt_div_iff₀ h1d hb]; linarith
      exact ⟨(lo + hi) / 2, by linarith, (lt_div_iff₀' hb).mp (by linarith),
        (div_lt_iff₀' h1d).mp (by linarith)⟩
    · have hb0 : A 0 1 = 0 := le_antisymm (not_lt.mp hb) (hA 0 1)
      let t : ℝ := A 1 0 / (1 - A 1 1) + 1
      exact ⟨t, add_pos_of_nonneg_of_pos (div_nonneg (hA 1 0) h1d.le) zero_lt_one,
        by rw [hb0, zero_mul]; exact h1a,
        (div_lt_iff₀' h1d).mp (lt_add_of_pos_right _ zero_lt_one)⟩
  obtain ⟨t, ht_pos, hbt, hct⟩ := hex_t
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else t
  let r : ℝ := max (A 0 0 + A 0 1 * t) ((A 1 0 + A 1 1 * t) / t)
  have hr0 : 0 ≤ r :=
    (add_nonneg (hA 0 0) (mul_nonneg (hA 0 1) ht_pos.le)).trans (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by linarith) ((div_lt_one ht_pos).mpr (by linarith))
  refine ⟨v, r, zero_lt_one, ht_pos, hr0, hr1, forall_fin2 ?_ ?_⟩
  · rw [mulVec_fin2_apply, Pi.smul_apply, smul_eq_mul]; dsimp [v]
    simpa only [mul_one] using le_max_left _ _
  · rw [mulVec_fin2_apply, Pi.smul_apply, smul_eq_mul]; dsimp [v]
    rw [mul_one]; exact (div_le_iff₀ ht_pos).mp (le_max_right _ _)

private lemma mulVec_iterate_le_of_subinvariant {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) {v : Fin 2 → ℝ} (hv : 0 ≤ v) {r : ℝ} (hr : 0 ≤ r)
    (hsub : A.mulVec v ≤ r • v) :
    ∀ k : ℕ, (A.mulVec)^[k] v ≤ r ^ k • v
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply' A.mulVec k v]
    have hk := mulVec_iterate_le_of_subinvariant hA hv hr hsub k
    have hstep1 : A.mulVec ((A.mulVec)^[k] v) ≤ A.mulVec (r ^ k • v) :=
      (matrix_fin2_monoOn_posCone_iff A).mpr hA _ _ (mulVec_iterate_nonneg hA hv k) hk
    rw [Matrix.mulVec_smul] at hstep1
    have hstep2 : r ^ k • A.mulVec v ≤ r ^ k • (r • v) :=
      fun i ↦ mul_le_mul_of_nonneg_left (hsub i) (pow_nonneg hr k)
    simpa only [smul_smul, ← pow_succ] using hstep1.trans hstep2

/-- Every entrywise non-negative `2 × 2` real matrix `A` satisfying the Zabrejko inequalities
defines a contraction operator `IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily)
A.mulVec`. -/
theorem isContractionOp_mulVec_of_zabrejko {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) (ha1 : A 0 0 < 1) (hd1 : A 1 1 < 1)
    (hbc : A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1)) :
    IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) A.mulVec where
  mapsTo_posCone x hx := (matrix_fin2_mapsTo_posCone_iff A).mpr hA x hx
  monoOn_posCone x y hx hxy := (matrix_fin2_monoOn_posCone_iff A).mpr hA x y hx hxy
  mem_of_mem u hu := by
    rw [mem_prodCoordNullSeqFamily_iff] at hu ⊢
    intro i
    have hu0 := mem_realNullSeqFamily_iff.mp (hu 0)
    have hu1 := mem_realNullSeqFamily_iff.mp (hu 1)
    rw [mem_realNullSeqFamily_iff]
    refine ⟨fun n ↦ (matrix_fin2_mapsTo_posCone_iff A).mpr hA (u n)
      (fun j ↦ (mem_realNullSeqFamily_iff.mp (hu j)).1 n) i, ?_⟩
    have heq : (fun n ↦ A.mulVec (u n) i) = fun n ↦ A i 0 * u n 0 + A i 1 * u n 1 :=
      funext fun n ↦ mulVec_fin2_apply A (u n) i
    rw [heq]
    have ht0 : Tendsto (fun n ↦ A i 0 * u n 0) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu0.2.const_mul (A i 0)
    have ht1 : Tendsto (fun n ↦ A i 1 * u n 1) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu1.2.const_mul (A i 1)
    simpa only [add_zero] using ht0.add ht1
  isCauchySeries_iterate α hα := by
    obtain ⟨v, r, hv0, hv1, hr0, hr1, hsub⟩ := exists_pos_subinvariant_of_zabrejko hA ha1 hd1 hbc
    have hv_nn : 0 ≤ v := forall_fin2 hv0.le hv1.le
    let C : ℝ := max (α 0 / v 0) (α 1 / v 1)
    have hC_nn : 0 ≤ C := (div_nonneg (hα 0) hv0.le).trans (le_max_left _ _)
    have hα_le : α ≤ C • v := forall_fin2
      ((div_le_iff₀ hv0).mp (le_max_left _ _)) ((div_le_iff₀ hv1).mp (le_max_right _ _))
    rw [isCauchySeries_prodCoordNullSeqFamily_iff]
    intro i
    have hdom := (isContractionOp_mul_real hr0 hr1).isCauchySeries_iterate
      (mul_nonneg hC_nn (hv_nn i))
    refine hdom.of_le (fun n ↦ mulVec_iterate_nonneg hA hα (n + 1) i) fun n ↦ ?_
    have h1 := mulVec_iterate_mono hA (n + 1) hα hα_le i
    rw [mulVec_iterate_smul A C v (n + 1)] at h1
    have h2 : C * ((A.mulVec)^[n + 1] v i) ≤ C * (r ^ (n + 1) * v i) :=
      mul_le_mul_of_nonneg_left (mulVec_iterate_le_of_subinvariant hA hv_nn hr0 hsub (n + 1) i)
        hC_nn
    have hmul_iter : ∀ k : ℕ, (fun x : ℝ ↦ r * x)^[k] (C * v i) = r ^ k * (C * v i) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    rw [hmul_iter (n + 1)]
    exact h1.trans (h2.trans_eq (by ring))

/-- Every entrywise non-negative `2 × 2` real matrix `A` with `perronRoot2 A < 1` defines a
contraction operator `IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) A.mulVec`. -/
theorem isContractionOp_mulVec_of_perronRoot2_lt_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, 0 ≤ A i j) (hρ : perronRoot2 A < 1) :
    IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) A.mulVec := by
  obtain ⟨ha1, hd1, hbc⟩ := (perronRoot2_lt_one_iff_zabrejko (mul_nonneg (hA 0 1) (hA 1 0))).mp hρ
  exact isContractionOp_mulVec_of_zabrejko hA ha1 hd1 hbc

/-- Complete characterization of `2 × 2` matrix contraction operators: `A.mulVec` satisfies
`IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily)` iff `A` is entrywise non-negative
and satisfies the Zabrejko numeric inequalities (equivalently `perronRoot2 A < 1`). -/
theorem isContractionOp_mulVec_iff_zabrejko (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) A.mulVec ↔
      (∀ i j : Fin 2, 0 ≤ A i j) ∧
        A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 1 * A 1 0 < (1 - A 0 0) * (1 - A 1 1) := by
  refine ⟨fun hcontr ↦ ?_, fun ⟨hA, ha1, hd1, hbc⟩ ↦ isContractionOp_mulVec_of_zabrejko hA ha1 hd1
    hbc⟩
  have hA : ∀ i j : Fin 2, 0 ≤ A i j :=
    (matrix_fin2_mapsTo_posCone_iff A).mp fun x hx ↦ hcontr.mapsTo_posCone hx
  refine ⟨hA, (perronRoot2_lt_one_iff_zabrejko (mul_nonneg (hA 0 1) (hA 1 0))).mp ?_⟩
  by_contra hge
  have h1 : 1 ≤ perronRoot2 A := not_lt.mp hge
  obtain ⟨w, hw_nn, hw_ne, heig⟩ := exists_nonneg_eigenvector_perronRoot2 hA
  have hiter : ∀ k : ℕ, (A.mulVec)^[k] w = (perronRoot2 A) ^ k • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply' A.mulVec k w, ih, Matrix.mulVec_smul, heig,
        smul_smul, ← pow_succ]
  have hle : ∀ n : ℕ, w ≤ (A.mulVec)^[n + 1] w := fun n i ↦ by
    rw [hiter (n + 1), Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ h1) (hw_nn i)
  have hconst_mem : (fun _ : ℕ ↦ w) ∈ prodCoordNullSeqFamily 2 realNullSeqFamily :=
    (prodCoordNullSeqFamily 2 realNullSeqFamily).mem_of_le
      (hcontr.iterate_mem hw_nn) (fun _ ↦ hw_nn) hle
  exact hw_ne ((prodCoordNullSeqFamily 2 realNullSeqFamily).eq_zero_of_const_mem hconst_mem)

/-- Parametric fixed-point theorem on `(Fin 2 → X, prodCoordMDistance 2 dX)` for any nonempty
complete `FM`-distance space `(X, dX)` over `(ℝ, realNullSeqFamily)` and matrix bound `A z` with
`perronRoot2 (A z) < 1`. -/
theorem parametric_prodTwo_existsUnique_of_perronRoot2_lt_one {Y X : Type*} [Nonempty X]
    {dX : MDistance X ℝ} (hd : dX.IsFMSpace realNullSeqFamily)
    (hcomp : dX.IsComplete realNullSeqFamily) (Λ : Y → (Fin 2 → X) → (Fin 2 → X))
    (A : Y → Matrix (Fin 2) (Fin 2) ℝ) (z : Y)
    (hA : ∀ i j : Fin 2, 0 ≤ A z i j) (hρ : perronRoot2 (A z) < 1)
    (hΛ : ∀ x y : Fin 2 → X,
      (prodCoordMDistance 2 dX).dist (Λ z x) (Λ z y) ≤
        (A z).mulVec ((prodCoordMDistance 2 dX).dist x y)) :
    ∃! xbar : Fin 2 → X, xbar = Λ z xbar ∧
      ∀ x₀ : Fin 2 → X,
        (prodCoordMDistance 2 dX).ConvergesTo (prodCoordNullSeqFamily 2 realNullSeqFamily)
          (fun n ↦ (Λ z)^[n] x₀) xbar :=
  parametric_equation_existsUnique (prodCoordMDistance_isFMSpace hd)
    (prodCoordMDistance_isComplete hcomp) Λ z
    (isContractionOp_mulVec_of_perronRoot2_lt_one hA hρ) hΛ

/-- Parametric fixed-point theorem on `(Fin 2 → X, prodCoordMDistance 2 dX)` stated directly in
terms of Mathlib's `spectralRadius ℝ (A z) < 1`. -/
theorem parametric_prodTwo_existsUnique_of_spectralRadius_lt_one {Y X : Type*} [Nonempty X]
    {dX : MDistance X ℝ} (hd : dX.IsFMSpace realNullSeqFamily)
    (hcomp : dX.IsComplete realNullSeqFamily) (Λ : Y → (Fin 2 → X) → (Fin 2 → X))
    (A : Y → Matrix (Fin 2) (Fin 2) ℝ) (z : Y)
    (hA : ∀ i j : Fin 2, 0 ≤ A z i j) (hρ : spectralRadius ℝ (A z) < 1)
    (hΛ : ∀ x y : Fin 2 → X,
      (prodCoordMDistance 2 dX).dist (Λ z x) (Λ z y) ≤
        (A z).mulVec ((prodCoordMDistance 2 dX).dist x y)) :
    ∃! xbar : Fin 2 → X, xbar = Λ z xbar ∧
      ∀ x₀ : Fin 2 → X,
        (prodCoordMDistance 2 dX).ConvergesTo (prodCoordNullSeqFamily 2 realNullSeqFamily)
          (fun n ↦ (Λ z)^[n] x₀) xbar := by
  have hz := (spectralRadius_lt_one_iff_zabrejko hA).1.mp hρ
  exact parametric_prodTwo_existsUnique_of_perronRoot2_lt_one hd hcomp Λ A z hA
    ((perronRoot2_lt_one_iff_zabrejko (mul_nonneg (hA 0 1) (hA 1 0))).mpr hz) hΛ

/-- Explicit coordinatewise Zabrejko parametric fixed-point theorem on `Fin 2 → X` under
`a < 1`, `d < 1`, and `b * c < (1 - a) * (1 - d)` (`0 ≤ a, b, c, d`). -/
theorem parametric_prodTwo_existsUnique_of_zabrejko {Y X : Type*} [Nonempty X]
    {dX : MDistance X ℝ} (hd : dX.IsFMSpace realNullSeqFamily)
    (hcomp : dX.IsComplete realNullSeqFamily) (Λ : Y → (Fin 2 → X) → (Fin 2 → X)) (z : Y)
    {a b c d : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (ha1 : a < 1) (hd1 : d < 1) (hbc : b * c < (1 - a) * (1 - d))
    (hΛ0 : ∀ x y : Fin 2 → X,
      dX.dist (Λ z x 0) (Λ z y 0) ≤ a * dX.dist (x 0) (y 0) + b * dX.dist (x 1) (y 1))
    (hΛ1 : ∀ x y : Fin 2 → X,
      dX.dist (Λ z x 1) (Λ z y 1) ≤ c * dX.dist (x 0) (y 0) + d * dX.dist (x 1) (y 1)) :
    ∃! xbar : Fin 2 → X, xbar = Λ z xbar ∧
      ∀ (x₀ : Fin 2 → X) (i : Fin 2),
        dX.ConvergesTo realNullSeqFamily (fun n ↦ (Λ z)^[n] x₀ i) (xbar i) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := mat2 a b c d
  have hA : ∀ i j : Fin 2, 0 ≤ A i j := mat2_nonneg_iff.mpr ⟨ha0, hb0, hc0, hd0⟩
  have hΛ : ∀ x y : Fin 2 → X,
      (prodCoordMDistance 2 dX).dist (Λ z x) (Λ z y) ≤
        A.mulVec ((prodCoordMDistance 2 dX).dist x y) := fun x y ↦
    forall_fin2 (by rw [mulVec_fin2_apply]; simpa [A] using hΛ0 x y)
      (by rw [mulVec_fin2_apply]; simpa [A] using hΛ1 x y)
  obtain ⟨xbar, ⟨hxbar, hconv⟩, huniq⟩ := parametric_equation_existsUnique
    (prodCoordMDistance_isFMSpace hd) (prodCoordMDistance_isComplete hcomp) Λ z
    (isContractionOp_mulVec_of_zabrejko hA ha1 hd1 hbc) hΛ
  refine ⟨xbar, ⟨hxbar, fun x₀ ↦ prodCoordMDistance_convergesTo_iff.mp (hconv x₀)⟩,
    fun y ⟨hy, hyconv⟩ ↦ huniq y ⟨hy, fun x₀ ↦ prodCoordMDistance_convergesTo_iff.mpr (hyconv x₀)⟩⟩

/-! ### Large off-diagonal `b_z` benchmark instantiations -/

/-- For arbitrarily large `B ≥ 0`, `mat2 0 B (1 / (2 * (B + 1))) 0` has top-right entry `B` yet
satisfies `perronRoot2 < 1` and `IsContractionOp`. -/
theorem isContractionOp_arbitraryLargeOffDiag {B : ℝ} (hB : 0 ≤ B) :
    perronRoot2 (mat2 0 B (1 / (2 * (B + 1))) 0) < 1 ∧
      IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily)
        (mat2 0 B (1 / (2 * (B + 1))) 0).mulVec := by
  have hc0 : 0 ≤ (1 : ℝ) / (2 * (B + 1)) := by positivity
  have hA : ∀ i j : Fin 2, 0 ≤ mat2 0 B (1 / (2 * (B + 1))) 0 i j :=
    mat2_nonneg_iff.mpr ⟨le_rfl, hB, hc0, le_rfl⟩
  have hbc : B * (1 / (2 * (B + 1))) < (1 - 0) * (1 - 0) := by
    have hdiv : B / (2 * (B + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa only [mul_one_div, sub_zero, mul_one] using hdiv
  have hρ : perronRoot2 (mat2 0 B (1 / (2 * (B + 1))) 0) < 1 :=
    (perronRoot2_lt_one_iff_zabrejko (mul_nonneg hB hc0)).mpr ⟨zero_lt_one, zero_lt_one, hbc⟩
  exact ⟨hρ, isContractionOp_mulVec_of_perronRoot2_lt_one hA hρ⟩

/-- Concrete `2 × 2` matrix `mat2 0 100 (1 / 200) 0` with large off-diagonal entry `b = 100` and
spectral radius `√2 / 2 < 1`. -/
noncomputable def largeEntryMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 100 (1 / 200) 0

/-- `largeEntryMat2` satisfies `perronRoot2 < 1`, `spectralRadius ℝ < 1`, and `IsContractionOp`. -/
theorem isContractionOp_largeEntryMat2 :
    perronRoot2 largeEntryMat2 < 1 ∧
      spectralRadius ℝ largeEntryMat2 < 1 ∧
      IsContractionOp (prodCoordNullSeqFamily 2 realNullSeqFamily) largeEntryMat2.mulVec := by
  have hA : ∀ i j : Fin 2, 0 ≤ largeEntryMat2 i j :=
    mat2_nonneg_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hz : largeEntryMat2 0 0 < 1 ∧ largeEntryMat2 1 1 < 1 ∧
      largeEntryMat2 0 1 * largeEntryMat2 1 0 <
        (1 - largeEntryMat2 0 0) * (1 - largeEntryMat2 1 1) := by
    simp only [largeEntryMat2, mat2_zero_zero, mat2_one_one, mat2_zero_one, mat2_one_zero]
    norm_num
  exact ⟨(perronRoot2_lt_one_iff_zabrejko (mul_nonneg (hA 0 1) (hA 1 0))).mpr hz,
    (spectralRadius_lt_one_iff_zabrejko hA).1.mpr hz,
    isContractionOp_mulVec_of_zabrejko hA hz.1 hz.2.1 hz.2.2⟩

/-- Parametric coupled linear system `x ↦ (z + 100 * x 1, (1 / 200) * x 0)` on `Fin 2 → ℝ` with
large off-diagonal coupling `b_z = 100`. -/
noncomputable def largeOffDiagParamOp (z : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z + 100 * x 1 else (1 / 200 : ℝ) * x 0

@[simp]
private lemma largeOffDiagParamOp_zero (z : ℝ) (x : Fin 2 → ℝ) :
    largeOffDiagParamOp z x 0 = z + 100 * x 1 := by rfl

@[simp]
private lemma largeOffDiagParamOp_one (z : ℝ) (x : Fin 2 → ℝ) :
    largeOffDiagParamOp z x 1 = (1 / 200 : ℝ) * x 0 := by rfl

/-- `largeOffDiagParamOp z` is NOT a scalar Banach contraction (`c < 1`) with respect to
`prodSumMDistance 2` or `prodSupMDistance 2`, yet `parametric_prodTwo_existsUnique_of_zabrejko`
proves unique solvability (`xbar = (2 * z, z / 100)`) and Picard convergence from every `x₀`. -/
theorem largeOffDiagParamOp_existsUnique (z : ℝ) :
    (¬ ∃ c : ℝ, c < 1 ∧ ∀ x y : Fin 2 → ℝ,
        (prodSumMDistance 2 (metricMMetric ℝ).toMDistance).dist
          (largeOffDiagParamOp z x) (largeOffDiagParamOp z y) ≤
            c * (prodSumMDistance 2 (metricMMetric ℝ).toMDistance).dist x y) ∧
      (¬ ∃ c : ℝ, c < 1 ∧ ∀ x y : Fin 2 → ℝ,
        (prodSupMDistance 2 (metricMMetric ℝ).toMDistance).dist
          (largeOffDiagParamOp z x) (largeOffDiagParamOp z y) ≤
            c * (prodSupMDistance 2 (metricMMetric ℝ).toMDistance).dist x y) ∧
      ∃! xbar : Fin 2 → ℝ, xbar = largeOffDiagParamOp z xbar ∧
        ∀ (x₀ : Fin 2 → ℝ) (i : Fin 2),
          Tendsto (fun n ↦ (largeOffDiagParamOp z)^[n] x₀ i) atTop (𝓝 (xbar i)) := by
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have he₁0 : e₁ 0 = 0 := rfl
  have he₁1 : e₁ 1 = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc1, hle⟩
    have h := hle e₁ 0
    simp only [prodSumMDistance_dist_eq_sum, Fin.sum_univ_two, metricMMetric_dist, Real.dist_eq,
      largeOffDiagParamOp_zero, largeOffDiagParamOp_one, Pi.zero_apply, he₁0, he₁1] at h
    norm_num at h
    linarith
  · rintro ⟨c, hc1, hle⟩
    have h0_le := (le_prodSupMDistance_dist (metricMMetric ℝ).toMDistance
      (largeOffDiagParamOp z e₁) (largeOffDiagParamOp z 0) 0).trans (hle e₁ 0)
    have hsup_le : (prodSupMDistance 2 (metricMMetric ℝ).toMDistance).dist e₁ 0 ≤ 1 := by
      rw [prodSupMDistance_dist]
      refine Finset.sup'_le _ _ (forall_fin2 ?_ ?_)
      · intro _; simp [he₁0]
      · intro _; simp [metricMMetric_dist, he₁1]
    have hsup_ge : 1 ≤ (prodSupMDistance 2 (metricMMetric ℝ).toMDistance).dist e₁ 0 := by
      simp [metricMMetric_dist, he₁1]
    rw [le_antisymm hsup_le hsup_ge, metricMMetric_dist, Real.dist_eq,
      largeOffDiagParamOp_zero, largeOffDiagParamOp_zero, Pi.zero_apply, he₁1] at h0_le
    norm_num at h0_le
    linarith
  · obtain ⟨xbar, ⟨hxbar, hconv⟩, huniq⟩ := parametric_prodTwo_existsUnique_of_zabrejko
      (metricMMetric_isFMSpace ℝ realNullSeqFamily) (metricMMetric_isComplete ℝ)
      largeOffDiagParamOp z (a := 0) (b := 100) (c := 1 / 200) (d := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x y ↦ by
        simp only [metricMMetric_dist, Real.dist_eq, largeOffDiagParamOp_zero, zero_mul, zero_add]
        rw [show z + 100 * x 1 - (z + 100 * y 1) = 100 * (x 1 - y 1) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)])
      (fun x y ↦ by
        simp only [metricMMetric_dist, Real.dist_eq, largeOffDiagParamOp_one, zero_mul, add_zero]
        rw [show (1 / 200 : ℝ) * x 0 - (1 / 200 : ℝ) * y 0 = (1 / 200) * (x 0 - y 0) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)])
    refine ⟨xbar, ⟨hxbar, fun x₀ i ↦ metricMMetric_convergesTo_iff.mp (hconv x₀ i)⟩,
      fun y ⟨hy, hyconv⟩ ↦ huniq y ⟨hy, fun x₀ i ↦
        metricMMetric_convergesTo_iff.mpr (hyconv x₀ i)⟩⟩

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma abs_clamp01_sub_le (t s : ℝ) : |clamp01 t - clamp01 s| ≤ min 1 |t - s| := by
  refine le_min ?_ ((abs_max_sub_max_le_max 0 (min 1 t) 0 (min 1 s)).trans
    (max_le (by simp) ((abs_min_sub_min_le_max 1 t 1 s).trans (max_le (by simp) le_rfl))))
  dsimp [clamp01]; rw [abs_le]
  exact ⟨by linarith [le_max_left 0 (min 1 t), max_le zero_le_one (min_le_left 1 s)],
    by linarith [le_max_left 0 (min 1 s), max_le zero_le_one (min_le_left 1 t)]⟩

/-- Nonlinear parametric system on `Fin 2 → ℝ` bounded by `largeEntryMat2` (`b = 100`,
`c = 1 / 200`) on the non-metric `FM`-distance space `(ℝ, piecewiseQuadDist)`. -/
noncomputable def largeOffDiagPiecewiseParamOp (z : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z + 10 * clamp01 (x 1) else (1 / 200 : ℝ) * clamp01 (x 0)

@[simp] private lemma largeOffDiagPiecewiseParamOp_zero (z : ℝ) (x : Fin 2 → ℝ) :
    largeOffDiagPiecewiseParamOp z x 0 = z + 10 * clamp01 (x 1) := by rfl

@[simp] private lemma largeOffDiagPiecewiseParamOp_one (z : ℝ) (x : Fin 2 → ℝ) :
    largeOffDiagPiecewiseParamOp z x 1 = (1 / 200 : ℝ) * clamp01 (x 0) := by rfl

/-- Instantiation of `parametric_prodTwo_existsUnique_of_zabrejko` with `a = 0, b = 100,
c = 1 / 200, d = 0` on the genuine non-metric complete `FM`-distance space
`(ℝ, piecewiseQuadDist)`. -/
theorem largeOffDiagPiecewiseParamOp_existsUnique (z : ℝ) :
    ∃! xbar : Fin 2 → ℝ, xbar = largeOffDiagPiecewiseParamOp z xbar ∧
      ∀ (x₀ : Fin 2 → ℝ) (i : Fin 2),
        piecewiseQuadDist.ConvergesTo realNullSeqFamily
          (fun n ↦ (largeOffDiagPiecewiseParamOp z)^[n] x₀ i) (xbar i) := by
  refine parametric_prodTwo_existsUnique_of_zabrejko
    piecewiseQuadDist_isFMSpace piecewiseQuadDist_isComplete
    largeOffDiagPiecewiseParamOp z (a := 0) (b := 100) (c := 1 / 200) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · simp only [largeOffDiagPiecewiseParamOp_zero, zero_mul, zero_add]
    have hdiff : |z + 10 * clamp01 (x 1) - (z + 10 * clamp01 (y 1))| =
        10 * |clamp01 (x 1) - clamp01 (y 1)| := by
      rw [show z + 10 * clamp01 (x 1) - (z + 10 * clamp01 (y 1)) =
        10 * (clamp01 (x 1) - clamp01 (y 1)) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    have hcl := abs_clamp01_sub_le (x 1) (y 1)
    have hle1 : |clamp01 (x 1) - clamp01 (y 1)| ≤ 1 := hcl.trans (min_le_left _ _)
    have hle_abs : |clamp01 (x 1) - clamp01 (y 1)| ≤ |x 1 - y 1| := hcl.trans (min_le_right _ _)
    rw [piecewiseQuadDist_dist_eq_max, piecewiseQuadDist_dist_eq_max,
      ← sq_abs (z + 10 * clamp01 (x 1) - (z + 10 * clamp01 (y 1))), hdiff]
    refine max_le ?_ ?_
    · exact (by nlinarith [abs_nonneg (clamp01 (x 1) - clamp01 (y 1))] :
        10 * |clamp01 (x 1) - clamp01 (y 1)| ≤ 100 * |x 1 - y 1|).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · by_cases hxy : |x 1 - y 1| ≤ 1
      · exact (by nlinarith [abs_nonneg (clamp01 (x 1) - clamp01 (y 1))] :
          (10 * |clamp01 (x 1) - clamp01 (y 1)|) ^ 2 ≤ 100 * |x 1 - y 1|).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · push Not at hxy
        have h100 : (10 * |clamp01 (x 1) - clamp01 (y 1)|) ^ 2 ≤ 100 := by
          nlinarith [abs_nonneg (clamp01 (x 1) - clamp01 (y 1))]
        have hgt1 : 1 ≤ (x 1 - y 1) ^ 2 := by rw [← sq_abs]; nlinarith
        exact (by nlinarith : (10 * |clamp01 (x 1) - clamp01 (y 1)|) ^ 2 ≤
          100 * (x 1 - y 1) ^ 2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · simp only [largeOffDiagPiecewiseParamOp_one, zero_mul, add_zero]
    have hcl := abs_clamp01_sub_le (x 0) (y 0)
    have hdiff : |(1 / 200 : ℝ) * clamp01 (x 0) - (1 / 200 : ℝ) * clamp01 (y 0)| =
        (1 / 200 : ℝ) * |clamp01 (x 0) - clamp01 (y 0)| := by
      rw [show (1 / 200 : ℝ) * clamp01 (x 0) - (1 / 200 : ℝ) * clamp01 (y 0) =
        (1 / 200 : ℝ) * (clamp01 (x 0) - clamp01 (y 0)) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)]
    have hle1 : |(1 / 200 : ℝ) * clamp01 (x 0) - (1 / 200 : ℝ) * clamp01 (y 0)| ≤ 1 := by
      rw [hdiff]; linarith [hcl.trans (min_le_left _ _)]
    rw [piecewiseQuadDist_dist_of_le_one hle1, hdiff]
    exact mul_le_mul_of_nonneg_left
      ((hcl.trans (min_le_right _ _)).trans (abs_sub_le_piecewiseQuadDist (x 0) (y 0)))
      (by norm_num)

end MatrixTwoByTwo

end Papers.arxiv_2103_13914
