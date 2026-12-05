module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Dang Quang Long, "A unified
   approach to study the existence and numerical solution of functional differential equation",
   arXiv:2101.09519 (v1), https://arxiv.org/abs/2101.09519. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ThirdOrderBVP.Green
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Core Definitions for Third-Order Nonlinear Functional Differential Equations

Core operators, boundary conditions, function-space norms, domains, and continuous/discrete
iterative schemes for the third-order functional differential equation boundary value problem
`u'''(t) = f(t, u(t), u(φ(t)))` on `[0, a]` (`arXiv:2101.09519v1`).

## Main declarations

* **Boundary conditions & resonant discrepancy**:
  - `Papers.arxiv_2101_09519.bcTypeOne`, `Papers.arxiv_2101_09519.bcTypeTwo`: two-point
    third-order boundary condition constructors matching `\eqref{eq:3}` and `\eqref{eq:4}`.
  - `Papers.arxiv_2101_09519.rank_coeffMatrix_bcTypeOne_resonant`,
    `Papers.arxiv_2101_09519.infinite_solutions_resonantRankThreeBC`: witness showing that the
    rank-3 coefficient matrix condition alone permits nontrivial homogeneous solutions.
* **Differential BVP, sup-norm, domain, and Green's reduction**:
  - `Papers.arxiv_2101_09519.IsBVPSolution`: `C³([0, a])` solution predicate matching
    `\eqref{eq:2}` with boundary conditions.
  - `Papers.arxiv_2101_09519.supNormOn`: supremum norm `sup_{t ∈ [0, a]} |h(t)|`.
  - `Papers.arxiv_2101_09519.greenL1Bound_pos`: positivity of `greenL1Bound B a` for non-resonant
    `B` on `0 < a`.
  - `Papers.arxiv_2101_09519.stripRadius`, `Papers.arxiv_2101_09519.domainDM`: radius
    `‖g‖ + M₀ M` and strip domain `\mathcal{D}_M` matching `\eqref{eq:11}`.
  - `Papers.arxiv_2101_09519.bvpSolution`, `Papers.arxiv_2101_09519.fdeOp`:
    boundary-polynomial plus Green's operator reconstruction `u_ψ` and fixed-point operator `A`
    (`\eqref{eq:5}`).
* **Continuous and discrete iterative schemes**:
  - `Papers.arxiv_2101_09519.defaultPsi0`, `Papers.arxiv_2101_09519.contPsi`,
    `Papers.arxiv_2101_09519.contU`, `Papers.arxiv_2101_09519.contV`: continuous iterative
    method (`\eqref{iter1c}`–`\eqref{iter3c}`).
  - `Papers.arxiv_2101_09519.gridNode`, `Papers.arxiv_2101_09519.trapWeight`,
    `Papers.arxiv_2101_09519.trapSum`, `Papers.arxiv_2101_09519.discGreenOp`,
    `Papers.arxiv_2101_09519.discPsi`, `Papers.arxiv_2101_09519.discU`,
    `Papers.arxiv_2101_09519.discV`, `Papers.arxiv_2101_09519.gridMaxNorm`: uniform-grid
    trapezoidal rule and discrete iterative method (`\eqref{iter1d}`–`\eqref{iter3d}`).

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
* `\eqref{eq:2}`–`\eqref{eq:4}`: `Papers.arxiv_2101_09519.bcTypeOne`,
  `Papers.arxiv_2101_09519.bcTypeTwo`, `Papers.arxiv_2101_09519.IsBVPSolution`.
* `\eqref{eq:5}`–`\eqref{eq:11}`: `Papers.arxiv_2101_09519.bvpSolution`,
  `Papers.arxiv_2101_09519.fdeOp`, `Papers.arxiv_2101_09519.supNormOn`,
  `Papers.arxiv_2101_09519.stripRadius`, `Papers.arxiv_2101_09519.domainDM`.
* `\eqref{iter1c}`–`\eqref{iter3c}`: `Papers.arxiv_2101_09519.defaultPsi0`,
  `Papers.arxiv_2101_09519.contPsi`, `Papers.arxiv_2101_09519.contU`,
  `Papers.arxiv_2101_09519.contV`.
* `\eqref{iter1d}`–`\eqref{iter3d}`: `Papers.arxiv_2101_09519.gridNode`,
  `Papers.arxiv_2101_09519.trapWeight`, `Papers.arxiv_2101_09519.trapSum`,
  `Papers.arxiv_2101_09519.discGreenOp`, `Papers.arxiv_2101_09519.discPsi`,
  `Papers.arxiv_2101_09519.discU`, `Papers.arxiv_2101_09519.discV`,
  `Papers.arxiv_2101_09519.gridMaxNorm`.

## Formalization Notes

* Section 1 (`\eqref{eq:3}`–`\eqref{eq:4}`): the preprint states the boundary-condition assumption
  solely as `rank = 3` of the `3 × 6` coefficient matrix (`coeffMatrix`), which does not rule out
  resonant problems such as `ODE.ThirdOrderBVP.resonantRankThreeBC` (witnessed by
  `Papers.arxiv_2101_09519.rank_coeffMatrix_bcTypeOne_resonant` and
  `Papers.arxiv_2101_09519.infinite_solutions_resonantRankThreeBC`), and also writes endpoint `1`
  in places alongside `[0, a]`. Here `ODE.ThirdOrderBVP.IsNonresonant B a` is used for the
  well-posedness condition on `[0, a]`.
* Section 2 (`\eqref{eq:10}`) and Section 3 (`\eqref{iter2c}`): the integrals use upper limit `1`
  in place of `a`; the definitions use the interval `[0, a]`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set intervalIntegral ODE.ThirdOrderBVP

/-! ### 1. Boundary Conditions and Resonance Witness -/

/-- Type-one two-point third-order boundary condition triple matching `\eqref{eq:3}`:
two functionals at `t = 0` and one functional at `t = a`. -/
def bcTypeOne (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) : Fin 3 → BoundaryFunctional
  | 0 => BoundaryFunctional.atZero α₁ β₁ γ₁
  | 1 => BoundaryFunctional.atZero α₂ β₂ γ₂
  | 2 => BoundaryFunctional.atRight α₃ β₃ γ₃

/-- Definitional formula for `bcTypeOne`. -/
lemma bcTypeOne_def (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeOne α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ = fun i : Fin 3 ↦ match i with
      | 0 => BoundaryFunctional.atZero α₁ β₁ γ₁
      | 1 => BoundaryFunctional.atZero α₂ β₂ γ₂
      | 2 => BoundaryFunctional.atRight α₃ β₃ γ₃ := rfl

/-- Zero-th component of `bcTypeOne`. -/
@[simp, grind =]
lemma bcTypeOne_zero (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeOne α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 0 = BoundaryFunctional.atZero α₁ β₁ γ₁ := rfl

/-- First component of `bcTypeOne`. -/
@[simp, grind =]
lemma bcTypeOne_one (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeOne α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 1 = BoundaryFunctional.atZero α₂ β₂ γ₂ := rfl

/-- Second component of `bcTypeOne`. -/
@[simp, grind =]
lemma bcTypeOne_two (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeOne α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 2 = BoundaryFunctional.atRight α₃ β₃ γ₃ := rfl

/-- Type-two two-point third-order boundary condition triple matching `\eqref{eq:4}`:
one functional at `t = 0` and two functionals at `t = a`. -/
def bcTypeTwo (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) : Fin 3 → BoundaryFunctional
  | 0 => BoundaryFunctional.atZero α₁ β₁ γ₁
  | 1 => BoundaryFunctional.atRight α₂ β₂ γ₂
  | 2 => BoundaryFunctional.atRight α₃ β₃ γ₃

/-- Definitional formula for `bcTypeTwo`. -/
lemma bcTypeTwo_def (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeTwo α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ = fun i : Fin 3 ↦ match i with
      | 0 => BoundaryFunctional.atZero α₁ β₁ γ₁
      | 1 => BoundaryFunctional.atRight α₂ β₂ γ₂
      | 2 => BoundaryFunctional.atRight α₃ β₃ γ₃ := rfl

/-- Zero-th component of `bcTypeTwo`. -/
@[simp, grind =]
lemma bcTypeTwo_zero (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeTwo α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 0 = BoundaryFunctional.atZero α₁ β₁ γ₁ := rfl

/-- First component of `bcTypeTwo`. -/
@[simp, grind =]
lemma bcTypeTwo_one (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeTwo α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 1 = BoundaryFunctional.atRight α₂ β₂ γ₂ := rfl

/-- Second component of `bcTypeTwo`. -/
@[simp, grind =]
lemma bcTypeTwo_two (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℝ) :
    bcTypeTwo α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ 2 = BoundaryFunctional.atRight α₃ β₃ γ₃ := rfl

/-- `bcTypeOne 0 1 0 0 0 1 0 1 0` has coefficient matrix rank `3` yet is resonant on `[0, 1]`. -/
theorem rank_coeffMatrix_bcTypeOne_resonant :
    (coeffMatrix (bcTypeOne 0 1 0 0 0 1 0 1 0)).rank = 3 ∧
      ¬ IsNonresonant (bcTypeOne 0 1 0 0 0 1 0 1 0) 1 := by
  have hbc : bcTypeOne 0 1 0 0 0 1 0 1 0 = resonantRankThreeBC := by
    funext i
    fin_cases i <;> simp [resonantRankThreeBC_def]
  rw [hbc]
  exact rank_resonantRankThreeBC_and_not_isNonresonant

/-- Every constant function `fun _ ↦ c` satisfies the homogeneous BVP for
`ODE.ThirdOrderBVP.resonantRankThreeBC` on `[0, a]` (`0 < a`). -/
theorem infinite_solutions_resonantRankThreeBC {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ContDiffOn ℝ 3 (fun _ : ℝ ↦ c) (Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, iteratedDerivWithin 3 (fun _ : ℝ ↦ c) (Icc 0 a) t = 0) ∧
      (∀ i : Fin 3, (resonantRankThreeBC i).evalWithin a (fun _ : ℝ ↦ c) = 0) := by
  refine ⟨contDiffOn_const, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · have h3 : iteratedDeriv 3 (fun _ : ℝ ↦ c) t = 0 := by simp [iteratedDeriv_const]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      (contDiff_const (c := c)).contDiffAt ht, h3]
  · rw [(resonantRankThreeBC i).evalWithin_eq_evalOn ha contDiff_const]
    have hd1 : ∀ x : ℝ, deriv (fun _ : ℝ ↦ c) x = 0 := fun _ ↦ deriv_const _ _
    have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := fun x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext hd1, deriv_const']
    fin_cases i <;> simp [BoundaryFunctional.evalOn_def, resonantRankThreeBC_def, hd1, hd2]

/-! ### 2. Differential BVP Solution Predicate -/

/-- Solution predicate for the third-order functional differential equation BVP `\eqref{eq:2}`
with boundary conditions `B[u] = b` on `[0, a]`:
`u ∈ C³([0, a])`, `u'''(t) = f(t, u(t), u(φ(t)))` for `t ∈ [0, a]`, and
`(B i).evalWithin a u = b i`. -/
def IsBVPSolution (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 u (Icc 0 a) ∧
    (∀ t ∈ Icc 0 a, iteratedDerivWithin 3 u (Icc 0 a) t = f t (u t) (u (φ t))) ∧
    (∀ i : Fin 3, (B i).evalWithin a u = b i)

/-- Definitional formula for `IsBVPSolution`. -/
lemma isBVPSolution_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ) :
    IsBVPSolution B a b f φ u =
      (ContDiffOn ℝ 3 u (Icc 0 a) ∧
        (∀ t ∈ Icc 0 a, iteratedDerivWithin 3 u (Icc 0 a) t = f t (u t) (u (φ t))) ∧
        (∀ i : Fin 3, (B i).evalWithin a u = b i)) := rfl

/-- Characterization of `IsBVPSolution`. -/
@[simp, grind =]
lemma isBVPSolution_iff (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ) :
    IsBVPSolution B a b f φ u ↔
      ContDiffOn ℝ 3 u (Icc 0 a) ∧
        (∀ t ∈ Icc 0 a, iteratedDerivWithin 3 u (Icc 0 a) t = f t (u t) (u (φ t))) ∧
        (∀ i : Fin 3, (B i).evalWithin a u = b i) := Iff.rfl

/-- Congruence of `IsBVPSolution` under agreement on `[0, a]` when `0 ≤ a` and `φ` maps `[0, a]`
into `[0, a]`. -/
theorem isBVPSolution_congr {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {b : Fin 3 → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {φ u v : ℝ → ℝ}
    (huv : EqOn u v (Icc 0 a)) (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    IsBVPSolution B a b f φ u ↔ IsBVPSolution B a b f φ v := by
  have aux : ∀ {x y : ℝ → ℝ}, EqOn x y (Icc 0 a) →
      IsBVPSolution B a b f φ x → IsBVPSolution B a b f φ y := by
    intro x y hxy hx
    rcases (isBVPSolution_iff B a b f φ x).mp hx with ⟨hcd, hode, hbc⟩
    refine (isBVPSolution_iff B a b f φ y).mpr ⟨hcd.congr hxy.symm, fun t ht ↦ ?_, fun i ↦ ?_⟩
    · rw [iteratedDerivWithin_congr hxy.symm ht, hode t ht, hxy ht, hxy (hφ t ht)]
    · rw [(B i).evalWithin_congr ha hxy.symm, hbc i]
  exact ⟨aux huv, aux huv.symm⟩

/-! ### 3. Supremum Norm, Green's Bound Positivity, and Strip Domain -/

/-- Supremum norm `sup_{t ∈ [0, a]} |h t|` of `h : ℝ → ℝ` on `[0, a]`. -/
noncomputable def supNormOn (h : ℝ → ℝ) (a : ℝ) : ℝ :=
  sSup ((fun t ↦ |h t|) '' Icc 0 a)

/-- Definitional formula for `supNormOn`. -/
lemma supNormOn_def (h : ℝ → ℝ) (a : ℝ) :
    supNormOn h a = sSup ((fun t ↦ |h t|) '' Icc 0 a) := rfl

private lemma bddAbove_abs_image {h : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hh : ContinuousOn h (Icc 0 a)) :
    BddAbove ((fun t ↦ |h t|) '' Icc 0 a) := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ha⟩ hh.abs
  refine ⟨|h t₀|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hmax ht

/-- Nonnegativity of `supNormOn h a` when `0 ≤ a` and `h` is continuous on `[0, a]`. -/
lemma supNormOn_nonneg {h : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hh : ContinuousOn h (Icc 0 a)) :
    0 ≤ supNormOn h a := by
  have h0 : |h 0| ∈ (fun t ↦ |h t|) '' Icc 0 a := ⟨0, left_mem_Icc.mpr ha, rfl⟩
  exact (abs_nonneg (h 0)).trans (le_csSup (bddAbove_abs_image ha hh) h0)

/-- Pointwise bound `|h t| ≤ supNormOn h a` for `t ∈ [0, a]` when `h` is continuous on `[0, a]`.
-/
lemma abs_le_supNormOn {h : ℝ → ℝ} {a : ℝ} (hh : ContinuousOn h (Icc 0 a)) {t : ℝ}
    (ht : t ∈ Icc 0 a) : |h t| ≤ supNormOn h a := by
  have ha : 0 ≤ a := ht.1.trans ht.2
  exact le_csSup (bddAbove_abs_image ha hh) ⟨t, ht, rfl⟩

/-- Upper bound `supNormOn h a ≤ M` from pointwise bounds `∀ t ∈ [0, a], |h t| ≤ M` when `0 ≤ a`.
-/
lemma supNormOn_le {h : ℝ → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (hM : ∀ t ∈ Icc 0 a, |h t| ≤ M) : supNormOn h a ≤ M := by
  refine csSup_le ⟨|h 0|, 0, left_mem_Icc.mpr ha, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hM t ht

/-- Attainment of `supNormOn h a` at some point `t ∈ [0, a]` when `0 ≤ a` and `h` is continuous on
`[0, a]`. -/
lemma exists_abs_eq_supNormOn {h : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hh : ContinuousOn h (Icc 0 a)) : ∃ t ∈ Icc 0 a, |h t| = supNormOn h a := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ha⟩ hh.abs
  refine ⟨t₀, ht₀, le_antisymm (abs_le_supNormOn hh ht₀) (supNormOn_le ha fun t ht ↦ hmax ht)⟩

/-- Supremum norm of a constant function `fun _ ↦ c` on `[0, a]` (`0 ≤ a`) is `|c|`. -/
lemma supNormOn_const {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : supNormOn (fun _ ↦ c) a = |c| :=
  le_antisymm (supNormOn_le ha fun _ _ ↦ le_rfl)
    (abs_le_supNormOn continuousOn_const (left_mem_Icc.mpr ha))

/-- Symmetry of `supNormOn (fun t ↦ h₁ t - h₂ t) a`. -/
lemma supNormOn_sub_comm (h₁ h₂ : ℝ → ℝ) (a : ℝ) :
    supNormOn (fun t ↦ h₁ t - h₂ t) a = supNormOn (fun t ↦ h₂ t - h₁ t) a := by
  simp only [supNormOn_def, abs_sub_comm]

/-- Strict positivity of `greenL1Bound B a` for non-resonant boundary functionals `B` on `[0, a]`
with `0 < a`. -/
theorem greenL1Bound_pos {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) : 0 < greenL1Bound B a := by
  have hnn : 0 ≤ greenL1Bound B a := greenL1Bound_nonneg B ha.le
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hψ : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 a) := continuousOn_const
    have hgop0 : ∀ t ∈ Icc 0 a, greenOp B a (fun _ ↦ 1) t = 0 := fun t ht ↦ by
      have hle := abs_greenOp_le (B := B) (a := a) hψ (M := 1) (fun _ _ ↦ by norm_num) ht
      rw [← hzero, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    have hbp0 : ∀ t, boundaryPoly B a (fun _ ↦ 0) t = 0 := fun t ↦ by
      simp [boundaryPoly_def]
    have hbvp := (bvp_iff_eqOn_boundaryPoly_add_greenOp ha hB hψ (b := fun _ ↦ 0)
      (u := fun _ ↦ 0)).mpr fun t ht ↦ by rw [hbp0 t, hgop0 t ht, add_zero]
    have hd3 := hbvp.2.1 0 (left_mem_Icc.mpr ha.le)
    have hz : iteratedDerivWithin 3 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 a) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
        contDiff_const.contDiffAt (left_mem_Icc.mpr ha.le)]
      simp
    rw [hz] at hd3
    norm_num at hd3
  · exact hpos

/-- Radius `‖g‖ + M₀ M` defining the `u` and `v` bounds of `\mathcal{D}_M`. -/
noncomputable def stripRadius (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (M : ℝ) : ℝ :=
  supNormOn (boundaryPoly B a b) a + greenL1Bound B a * M

/-- Definitional formula for `stripRadius`. -/
lemma stripRadius_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M : ℝ) :
    stripRadius B a b M = supNormOn (boundaryPoly B a b) a + greenL1Bound B a * M := rfl

/-- Nonnegativity of `stripRadius B a b M` for `0 ≤ a` and `0 ≤ M`. -/
lemma stripRadius_nonneg {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    (b : Fin 3 → ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ stripRadius B a b M := by
  rw [stripRadius_def]
  exact add_nonneg
    (supNormOn_nonneg ha (contDiff_boundaryPoly (n := 0) B a b).continuous.continuousOn)
    (mul_nonneg (greenL1Bound_nonneg B ha) hM)

/-- Strict positivity of `stripRadius B a b M` when `0 < a`, `IsNonresonant B a`, and `0 < M`. -/
lemma stripRadius_pos {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (hB : IsNonresonant B a) (b : Fin 3 → ℝ) {M : ℝ} (hM : 0 < M) :
    0 < stripRadius B a b M := by
  rw [stripRadius_def]
  have h1 : 0 ≤ supNormOn (boundaryPoly B a b) a :=
    supNormOn_nonneg ha.le (contDiff_boundaryPoly (n := 0) B a b).continuous.continuousOn
  have h2 : 0 < greenL1Bound B a * M := mul_pos (greenL1Bound_pos ha hB) hM
  linarith

/-- Strip domain `\mathcal{D}_M` matching `\eqref{eq:11}`:
`[0, a] × [-(‖g‖ + M₀ M), ‖g‖ + M₀ M] × [-(‖g‖ + M₀ M), ‖g‖ + M₀ M]`. -/
noncomputable def domainDM (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  Icc 0 a ×ˢ Icc (-(stripRadius B a b M)) (stripRadius B a b M) ×ˢ
    Icc (-(stripRadius B a b M)) (stripRadius B a b M)

/-- Definitional formula for `domainDM`. -/
lemma domainDM_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M : ℝ) :
    domainDM B a b M =
      Icc 0 a ×ˢ Icc (-(stripRadius B a b M)) (stripRadius B a b M) ×ˢ
        Icc (-(stripRadius B a b M)) (stripRadius B a b M) := rfl

/-- Membership characterization for `domainDM`. -/
@[simp, grind =]
lemma mem_domainDM_iff (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M : ℝ)
    (p : ℝ × ℝ × ℝ) :
    p ∈ domainDM B a b M ↔
      p.1 ∈ Icc 0 a ∧ |p.2.1| ≤ stripRadius B a b M ∧ |p.2.2| ≤ stripRadius B a b M := by
  simp only [domainDM_def, mem_prod, mem_Icc, abs_le]

/-- `UniqueDiffOn` for `domainDM` when `0 < a` and `0 < stripRadius B a b M`. -/
lemma uniqueDiffOn_domainDM {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {b : Fin 3 → ℝ} {M : ℝ} (hR : 0 < stripRadius B a b M) :
    UniqueDiffOn ℝ (domainDM B a b M) := by
  rw [domainDM_def]
  exact (uniqueDiffOn_Icc ha).prod
    ((uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith)))

/-- Compactness of `domainDM B a b M`. -/
lemma isCompact_domainDM (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ) (M : ℝ) :
    IsCompact (domainDM B a b M) := by
  rw [domainDM_def]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- `(0, 0, 0) ∈ domainDM B a b M` whenever `0 ≤ a` and `0 ≤ stripRadius B a b M`. -/
lemma zero_mem_domainDM {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    {b : Fin 3 → ℝ} {M : ℝ} (hR : 0 ≤ stripRadius B a b M) :
    (0, 0, 0) ∈ domainDM B a b M := by
  rw [mem_domainDM_iff]
  refine ⟨left_mem_Icc.mpr ha, ?_, ?_⟩ <;> simpa using hR

/-! ### 4. BVP Reconstruction and Operator `A` -/

/-- Reconstructed solution `u_ψ(t) = g(t) + ∫_0^a G(t, s) ψ(s) ds` of the linear BVP
`u''' = ψ`, `B[u] = b` matching `\eqref{eq:8}`. -/
noncomputable def bvpSolution (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  boundaryPoly B a b t + greenOp B a ψ t

/-- Definitional formula for `bvpSolution`. -/
lemma bvpSolution_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (ψ : ℝ → ℝ) (t : ℝ) :
    bvpSolution B a b ψ t = boundaryPoly B a b t + greenOp B a ψ t := rfl

/-- Congruence of `bvpSolution B a b` for forcings agreeing on `[0, a]` (`0 ≤ a`). -/
lemma bvpSolution_congr {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a)
    (b : Fin 3 → ℝ) {ψ₁ ψ₂ : ℝ → ℝ} (hEq : EqOn ψ₁ ψ₂ (Icc 0 a)) (t : ℝ) :
    bvpSolution B a b ψ₁ t = bvpSolution B a b ψ₂ t := by
  rw [bvpSolution_def, bvpSolution_def, greenOp_congr ha hEq t]

/-- Continuity of `bvpSolution B a b ψ` on `[0, a]` when `0 < a` and `ContinuousOn ψ (Icc 0 a)`. -/
lemma continuousOn_bvpSolution {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) :
    ContinuousOn (bvpSolution B a b ψ) (Icc 0 a) := by
  have hfun : bvpSolution B a b ψ = fun t ↦ boundaryPoly B a b t + greenOp B a ψ t :=
    funext (bvpSolution_def B a b ψ)
  rw [hfun]
  exact (contDiff_boundaryPoly (n := 0) B a b).continuous.continuousOn.add
    (contDiffOn_three_greenOp ha hψ).continuousOn

/-- `C³([0, a])` regularity of `bvpSolution B a b ψ` when `0 < a` and `ContinuousOn ψ (Icc 0 a)`.
-/
lemma contDiffOn_three_bvpSolution {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) :
    ContDiffOn ℝ 3 (bvpSolution B a b ψ) (Icc 0 a) := by
  have hfun : bvpSolution B a b ψ = fun t ↦ boundaryPoly B a b t + greenOp B a ψ t :=
    funext (bvpSolution_def B a b ψ)
  rw [hfun]
  exact (contDiff_boundaryPoly (n := 3) B a b).contDiffOn.add (contDiffOn_three_greenOp ha hψ)

/-- Uniform `C⁰` bound `|bvpSolution B a b ψ t| ≤ stripRadius B a b M` for `t ∈ [0, a]` when
`ψ ∈ C⁰([0, a])` satisfies `|ψ s| ≤ M` on `[0, a]`. -/
theorem abs_bvpSolution_le_stripRadius {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (b : Fin 3 → ℝ) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 a)) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 a, |ψ s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 a) :
    |bvpSolution B a b ψ t| ≤ stripRadius B a b M := by
  rw [bvpSolution_def, stripRadius_def]
  have hbp : |boundaryPoly B a b t| ≤ supNormOn (boundaryPoly B a b) a :=
    abs_le_supNormOn (contDiff_boundaryPoly (n := 0) B a b).continuous.continuousOn ht
  have hgr : |greenOp B a ψ t| ≤ greenL1Bound B a * M := abs_greenOp_le hψ hM ht
  exact (abs_add_le _ _).trans (add_le_add hbp hgr)

/-- Nonlinear fixed-point operator `(A ψ)(t) = f(t, u_ψ(t), u_ψ(φ(t)))` matching `\eqref{eq:5}`.
-/
noncomputable def fdeOp (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t (bvpSolution B a b ψ t) (bvpSolution B a b ψ (φ t))

/-- Definitional formula for `fdeOp`. -/
lemma fdeOp_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (t : ℝ) :
    fdeOp B a b f φ ψ t = f t (bvpSolution B a b ψ t) (bvpSolution B a b ψ (φ t)) := rfl

/-- Congruence of `fdeOp` for forcings agreeing on `[0, a]` (`0 ≤ a`). -/
lemma fdeOp_congr {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 ≤ a) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) {ψ₁ ψ₂ : ℝ → ℝ} (hEq : EqOn ψ₁ ψ₂ (Icc 0 a)) (t : ℝ) :
    fdeOp B a b f φ ψ₁ t = fdeOp B a b f φ ψ₂ t := by
  rw [fdeOp_def, fdeOp_def, bvpSolution_congr ha b hEq t, bvpSolution_congr ha b hEq (φ t)]

/-! ### 5. Continuous Iterative Method (`\eqref{iter1c}`–`\eqref{iter3c}`) -/

/-- Default initial iterate `ψ₀(t) = f(t, 0, 0)` matching `\eqref{iter1c}`. -/
def defaultPsi0 (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  f t 0 0

/-- Definitional formula for `defaultPsi0`. -/
lemma defaultPsi0_def (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : defaultPsi0 f t = f t 0 0 := rfl

/-- Continuous-level forcing sequence `ψ_k` starting from `ψ₀` via `ψ_{k+1} = fdeOp ... ψ_k`,
matching `\eqref{iter1c}` and `\eqref{iter3c}`. -/
noncomputable def contPsi (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => ψ₀
  | k + 1 => fdeOp B a b f φ (contPsi B a b f φ ψ₀ k)

/-- Definitional formula for `contPsi`. -/
lemma contPsi_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) :
    contPsi B a b f φ ψ₀ k = match k with
      | 0 => ψ₀
      | m + 1 => fdeOp B a b f φ (contPsi B a b f φ ψ₀ m) := by
  cases k <;> rfl

/-- Base case `contPsi ... 0 = ψ₀`. -/
@[simp, grind =]
lemma contPsi_zero (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) :
    contPsi B a b f φ ψ₀ 0 = ψ₀ := rfl

/-- Inductive step `contPsi ... (k + 1) = fdeOp B a b f φ (contPsi ... k)`. -/
@[simp, grind =]
lemma contPsi_succ (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) :
    contPsi B a b f φ ψ₀ (k + 1) = fdeOp B a b f φ (contPsi B a b f φ ψ₀ k) := rfl

/-- Continuous iterate `u_k(t) = g(t) + ∫_0^a G(t, s) ψ_k(s) ds` matching `\eqref{iter2c}`. -/
noncomputable def contU (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  bvpSolution B a b (contPsi B a b f φ ψ₀ k) t

/-- Definitional formula for `contU`. -/
lemma contU_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    contU B a b f φ ψ₀ k t = bvpSolution B a b (contPsi B a b f φ ψ₀ k) t := rfl

/-- Expansion of `contU` as `bvpSolution`. -/
@[simp, grind =]
lemma contU_eq (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    contU B a b f φ ψ₀ k t = bvpSolution B a b (contPsi B a b f φ ψ₀ k) t := rfl

/-- Continuous delayed iterate `v_k(t) = u_k(φ(t))` matching `\eqref{iter2c}`. -/
noncomputable def contV (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  contU B a b f φ ψ₀ k (φ t)

/-- Definitional formula for `contV`. -/
lemma contV_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    contV B a b f φ ψ₀ k t = contU B a b f φ ψ₀ k (φ t) := rfl

/-- Expansion of `contV` as `bvpSolution` at `φ t`. -/
@[simp, grind =]
lemma contV_eq_bvpSolution (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    contV B a b f φ ψ₀ k t = bvpSolution B a b (contPsi B a b f φ ψ₀ k) (φ t) := rfl

/-- Integral representation of `contV` matching the second line of `\eqref{iter2c}` on `[0, a]`. -/
lemma contV_eq_boundaryPoly_add_greenOp (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    contV B a b f φ ψ₀ k t =
      boundaryPoly B a b (φ t) + greenOp B a (contPsi B a b f φ ψ₀ k) (φ t) := by
  rw [contV_eq_bvpSolution, bvpSolution_def]

/-! ### 6. Uniform Grid, Trapezoidal Quadrature, and Discrete Iterative Method -/

/-- Uniform grid node `t_j = j * (a / N)` on `[0, a]`. -/
noncomputable def gridNode (a : ℝ) (N j : ℕ) : ℝ :=
  trapezoidalNode 0 a N j

/-- Definitional formula for `gridNode`. -/
lemma gridNode_def (a : ℝ) (N j : ℕ) : gridNode a N j = trapezoidalNode 0 a N j := rfl

/-- Zero-th uniform grid node `gridNode a N 0 = 0`. -/
@[simp, grind =]
lemma gridNode_zero (a : ℝ) (N : ℕ) : gridNode a N 0 = 0 :=
  trapezoidalNode_zero 0 a N

/-- Right-endpoint uniform grid node `gridNode a N N = a` when `0 < N`. -/
@[simp, grind =]
lemma gridNode_self (a : ℝ) {N : ℕ} (hN : 0 < N) : gridNode a N N = a :=
  trapezoidalNode_self 0 a hN.ne'

/-- Containment of grid node `gridNode a N j` in `[0, a]` when `0 ≤ a`, `0 < N`, and `j ≤ N`. -/
lemma gridNode_mem_Icc {a : ℝ} (ha : 0 ≤ a) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    gridNode a N j ∈ Icc 0 a :=
  trapezoidalNode_mem_Icc ha hN.ne' hj

/-- Composite trapezoidal quadrature weight `ρ_j`: `1 / 2` at `j = 0` or `j = N`, and `1`
otherwise. -/
noncomputable def trapWeight (N j : ℕ) : ℝ :=
  if j = 0 ∨ j = N then 1 / 2 else 1

/-- Definitional formula for `trapWeight`. -/
lemma trapWeight_def (N j : ℕ) :
    trapWeight N j = if j = 0 ∨ j = N then 1 / 2 else 1 := rfl

/-- Nonnegativity of `trapWeight N j`. -/
lemma trapWeight_nonneg (N j : ℕ) : 0 ≤ trapWeight N j := by
  rw [trapWeight_def]
  split_ifs <;> norm_num

/-- Discrete grid max-norm `max_{0 ≤ i ≤ N} |Φ i|` on `N + 1` grid nodes. -/
noncomputable def gridMaxNorm (N : ℕ) (Φ : ℕ → ℝ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun i ↦ |Φ i|)

/-- Definitional formula for `gridMaxNorm`. -/
lemma gridMaxNorm_def (N : ℕ) (Φ : ℕ → ℝ) :
    gridMaxNorm N Φ =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun i ↦ |Φ i|) := rfl

/-- Nonnegativity of `gridMaxNorm N Φ`. -/
lemma gridMaxNorm_nonneg (N : ℕ) (Φ : ℕ → ℝ) : 0 ≤ gridMaxNorm N Φ := by
  rw [gridMaxNorm_def]
  exact (abs_nonneg (Φ 0)).trans
    (Finset.le_sup' (fun i ↦ |Φ i|) (Finset.mem_range.mpr (Nat.succ_pos N)))

/-- Pointwise bound `|Φ i| ≤ gridMaxNorm N Φ` for `i ≤ N`. -/
lemma abs_le_gridMaxNorm {N i : ℕ} (hi : i ≤ N) (Φ : ℕ → ℝ) :
    |Φ i| ≤ gridMaxNorm N Φ := by
  rw [gridMaxNorm_def]
  exact Finset.le_sup' (fun j ↦ |Φ j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Upper-bound characterization of `gridMaxNorm N Φ ≤ C`. -/
lemma gridMaxNorm_le_iff {N : ℕ} {Φ : ℕ → ℝ} {C : ℝ} :
    gridMaxNorm N Φ ≤ C ↔ ∀ i ≤ N, |Φ i| ≤ C := by
  refine ⟨fun h i hi ↦ (abs_le_gridMaxNorm hi Φ).trans h, fun h ↦ ?_⟩
  rw [gridMaxNorm_def]
  exact Finset.sup'_le _ _ fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Uniform-grid trapezoidal quadrature sum `∑ j = 0..N, (a / N) * ρ_j * F(t_j)`. -/
noncomputable def trapSum (F : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (a / N) * trapWeight N j * F (gridNode a N j)

/-- Definitional formula for `trapSum`. -/
lemma trapSum_def (F : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    trapSum F a N =
      ∑ j ∈ Finset.range (N + 1), (a / N) * trapWeight N j * F (gridNode a N j) := rfl

/-- Equality between `trapSum F a N` and `intervalIntegral.compositeTrapezoidal F 0 a N`
for `0 < N`. -/
theorem trapSum_eq_compositeTrapezoidal (F : ℝ → ℝ) (a : ℝ) {N : ℕ} (hN : 0 < N) :
    trapSum F a N = compositeTrapezoidal F 0 a N := by
  rw [trapSum_def, compositeTrapezoidal_eq_step_mul_sum_Ico F 0 a hN.ne',
    trapezoidalStep_def, sub_zero]
  have hsplit : ∑ j ∈ Finset.range (N + 1), (a / N) * trapWeight N j * F (gridNode a N j) =
      (a / N) * trapWeight N 0 * F (gridNode a N 0) +
        (∑ j ∈ Finset.Ico 1 N, (a / N) * trapWeight N j * F (gridNode a N j)) +
        (a / N) * trapWeight N N * F (gridNode a N N) := by
    let g : ℕ → ℝ := fun j ↦ (a / N) * trapWeight N j * F (gridNode a N j)
    change ∑ j ∈ Finset.range (N + 1), g j = g 0 + ∑ j ∈ Finset.Ico 1 N, g j + g N
    rw [Finset.sum_range_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hshift : ∑ j ∈ Finset.range (m + 1), g j =
        g 0 + ∑ j ∈ Finset.Ico 1 (m + 1), g j := by
      rw [Finset.sum_range_succ']
      have hbi : ∑ j ∈ Finset.range m, g (j + 1) = ∑ j ∈ Finset.Ico 1 (m + 1), g j := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le j),
            Nat.succ_lt_succ (Finset.mem_range.mp hj)⟩
        · intro j₁ _ j₂ _ h
          exact Nat.succ.inj h
        · intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      rw [hbi, add_comm]
    rw [hshift]
  have hmid : ∑ j ∈ Finset.Ico 1 N, (a / N) * trapWeight N j * F (gridNode a N j) =
      (a / N) * ∑ j ∈ Finset.Ico 1 N, F (trapezoidalNode 0 a N j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjN⟩
    have hw : trapWeight N j = 1 := by
      rw [trapWeight_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hw, mul_one, gridNode_def]
  have hw0 : trapWeight N 0 = 1 / 2 := by simp [trapWeight_def]
  have hwN : trapWeight N N = 1 / 2 := by simp [trapWeight_def]
  rw [hsplit, hmid, hw0, hwN, gridNode_zero, gridNode_self a hN]
  ring

/-- Discrete trapezoidal Green's operator `∑ j = 0..N, (a / N) * ρ_j * G(t, t_j) * Ψ j`. -/
noncomputable def discGreenOp (B : Fin 3 → BoundaryFunctional) (a : ℝ) (N : ℕ) (t : ℝ)
    (Ψ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (a / N) * trapWeight N j * greenKernel B a t (gridNode a N j) * Ψ j

/-- Definitional formula for `discGreenOp`. -/
lemma discGreenOp_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (N : ℕ) (t : ℝ) (Ψ : ℕ → ℝ) :
    discGreenOp B a N t Ψ =
      ∑ j ∈ Finset.range (N + 1),
        (a / N) * trapWeight N j * greenKernel B a t (gridNode a N j) * Ψ j := rfl

/-- When `0 < N` and `Ψ j = ψ (gridNode a N j)` for all `j ≤ N`, `discGreenOp` equals the
composite trapezoidal quadrature of `s ↦ greenKernel B a t s * ψ s` on `[0, a]`. -/
theorem discGreenOp_eq_compositeTrapezoidal (B : Fin 3 → BoundaryFunctional) (a : ℝ) {N : ℕ}
    (hN : 0 < N) (t : ℝ) {Ψ : ℕ → ℝ} {ψ : ℝ → ℝ}
    (hΨ : ∀ j ≤ N, Ψ j = ψ (gridNode a N j)) :
    discGreenOp B a N t Ψ =
      compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N := by
  rw [← trapSum_eq_compositeTrapezoidal _ a hN, trapSum_def, discGreenOp_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [hΨ j hjN]
  ring

/-- Stability estimate for `discGreenOp` in the discrete max-norm when `0 ≤ a` and `0 < N`. -/
theorem abs_discGreenOp_sub_le (B : Fin 3 → BoundaryFunctional) {a : ℝ} (ha : 0 ≤ a)
    {N : ℕ} (hN : 0 < N) (t : ℝ) (Ψ₁ Ψ₂ : ℕ → ℝ) :
    |discGreenOp B a N t Ψ₁ - discGreenOp B a N t Ψ₂| ≤
      compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N *
        gridMaxNorm N (fun j ↦ Ψ₁ j - Ψ₂ j) := by
  have hdiff : discGreenOp B a N t Ψ₁ - discGreenOp B a N t Ψ₂ =
      ∑ j ∈ Finset.range (N + 1),
        ((a / N) * trapWeight N j * greenKernel B a t (gridNode a N j)) *
          (Ψ₁ j - Ψ₂ j) := by
    rw [discGreenOp_def, discGreenOp_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htrap : compositeTrapezoidal (fun s ↦ |greenKernel B a t s|) 0 a N =
      ∑ j ∈ Finset.range (N + 1),
        (a / N) * trapWeight N j * |greenKernel B a t (gridNode a N j)| := by
    rw [← trapSum_eq_compositeTrapezoidal _ a hN, trapSum_def]
  rw [hdiff, htrap, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hstep_nn : 0 ≤ (a / N) * trapWeight N j :=
    mul_nonneg (div_nonneg ha (Nat.cast_nonneg N)) (trapWeight_nonneg N j)
  calc
    |((a / N) * trapWeight N j * greenKernel B a t (gridNode a N j)) * (Ψ₁ j - Ψ₂ j)|
        = ((a / N) * trapWeight N j * |greenKernel B a t (gridNode a N j)|) * |Ψ₁ j - Ψ₂ j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hstep_nn]
    _ ≤ ((a / N) * trapWeight N j * |greenKernel B a t (gridNode a N j)|) *
          gridMaxNorm N (fun m ↦ Ψ₁ m - Ψ₂ m) :=
          mul_le_mul_of_nonneg_left (abs_le_gridMaxNorm hjN (fun m ↦ Ψ₁ m - Ψ₂ m))
            (mul_nonneg hstep_nn (abs_nonneg _))

/-- Discrete forcing sequence `Ψ_k(t_i)` (`k : ℕ`, `i : ℕ`) matching `\eqref{iter1d}` and
`\eqref{iter3d}`. -/
noncomputable def discPsi (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => f (gridNode a N i) 0 0
  | k + 1, i =>
      let prev := discPsi B a b f φ N k
      let ui := boundaryPoly B a b (gridNode a N i) + discGreenOp B a N (gridNode a N i) prev
      let vi :=
        boundaryPoly B a b (φ (gridNode a N i)) +
          discGreenOp B a N (φ (gridNode a N i)) prev
      f (gridNode a N i) ui vi

/-- Definitional formula for `discPsi`. -/
lemma discPsi_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) :
    discPsi B a b f φ N k i = match k with
      | 0 => f (gridNode a N i) 0 0
      | m + 1 =>
          let prev := discPsi B a b f φ N m
          let ui := boundaryPoly B a b (gridNode a N i) + discGreenOp B a N (gridNode a N i) prev
          let vi :=
            boundaryPoly B a b (φ (gridNode a N i)) +
              discGreenOp B a N (φ (gridNode a N i)) prev
          f (gridNode a N i) ui vi := by
  cases k <;> rfl

/-- Base case `discPsi ... 0 i = f (gridNode a N i) 0 0` matching `\eqref{iter1d}`. -/
@[simp, grind =]
lemma discPsi_zero (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N i : ℕ) :
    discPsi B a b f φ N 0 i = f (gridNode a N i) 0 0 := rfl

/-- Inductive step for `discPsi` matching `\eqref{iter3d}` via `\eqref{iter2d}`. -/
@[simp, grind =]
lemma discPsi_succ (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) :
    discPsi B a b f φ N (k + 1) i =
      f (gridNode a N i)
        (boundaryPoly B a b (gridNode a N i) +
          discGreenOp B a N (gridNode a N i) (discPsi B a b f φ N k))
        (boundaryPoly B a b (φ (gridNode a N i)) +
          discGreenOp B a N (φ (gridNode a N i)) (discPsi B a b f φ N k)) := rfl

/-- Discrete grid approximation `U_k(t_i)` matching the first equation of `\eqref{iter2d}`. -/
noncomputable def discU (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) : ℝ :=
  boundaryPoly B a b (gridNode a N i) +
    discGreenOp B a N (gridNode a N i) (discPsi B a b f φ N k)

/-- Definitional formula for `discU`. -/
lemma discU_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) :
    discU B a b f φ N k i =
      boundaryPoly B a b (gridNode a N i) +
        discGreenOp B a N (gridNode a N i) (discPsi B a b f φ N k) := rfl

/-- Discrete delayed grid approximation `V_k(t_i)` matching the second equation of
`\eqref{iter2d}`. -/
noncomputable def discV (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) : ℝ :=
  boundaryPoly B a b (φ (gridNode a N i)) +
    discGreenOp B a N (φ (gridNode a N i)) (discPsi B a b f φ N k)

/-- Definitional formula for `discV`. -/
lemma discV_def (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) :
    discV B a b f φ N k i =
      boundaryPoly B a b (φ (gridNode a N i)) +
        discGreenOp B a N (φ (gridNode a N i)) (discPsi B a b f φ N k) := rfl

/-- Update formula `discPsi ... (k + 1) i = f (gridNode a N i) (discU ... k i) (discV ... k i)`
matching `\eqref{iter3d}`. -/
lemma discPsi_succ_eq (B : Fin 3 → BoundaryFunctional) (a : ℝ) (b : Fin 3 → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (N k i : ℕ) :
    discPsi B a b f φ N (k + 1) i =
      f (gridNode a N i) (discU B a b f φ N k i) (discV B a b f φ N k i) := rfl

end Papers.arxiv_2101_09519
