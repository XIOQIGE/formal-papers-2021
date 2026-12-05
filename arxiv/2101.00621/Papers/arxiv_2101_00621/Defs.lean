module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.Geometry.Metric.MengerEmbedding.Basic

/-!
# Polynomial Optimization Problems, Inverse POP, and Determinant Relaxation Hierarchy

This module formalizes Section I and the foundational hierarchy definitions of Section II of
Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of Candidate Solutions to
Polynomial Optimization Problems using a Determinant Relaxation Hierarchy* (`arXiv:2101.00621v1`)
under standard Lean axioms:

1. **Polynomial optimization and inverse POP** (`\eqref{eq:pop}`, `\eqref{eq:closest_obj}`):
   `PolyOptProblem`, `feasibleSet`, `IsFeasible`, `IsGlobalMin`, `IsLocalMin`, `polyCoeffL2Norm`,
   `inversePOPSet`, `inversePOPBoundedSet`, and `inversePOPBoundedVal_eq_zero_iff_isGlobalMin`.
2. **Order-`d` Lasserre and determinant hierarchies** (`\eqref{eq:lasserre}`,
   `\eqref{eq:lasserre_det}`): `polyHalfDegree_eq_sup_support`, `PolyOptProblem.minOrder`,
   `MomentVec`, `rieszVal`, `lasserreMomentMatrix`, `lasserreLocalizingMatrix`, matrix dimension
   equivalence `isLasserrePSDFeasible_iff_isLasserreDetFeasible`, convexity
   `convex_lasserreDetFeasibleSet`, and feasibility of `candidateMomentVec`.

## Main declarations

- `Papers.«arxiv-2101.00621».PolyOptProblem`,
  `Papers.«arxiv-2101.00621».PolyOptProblem.IsGlobalMin`,
  `Papers.«arxiv-2101.00621».PolyOptProblem.IsLocalMin`,
  `Papers.«arxiv-2101.00621».PolyOptProblem.inversePOPBoundedVal_eq_zero_iff_isGlobalMin`.
- `Papers.«arxiv-2101.00621».IsLasserrePSDFeasible`,
  `Papers.«arxiv-2101.00621».IsLasserreDetFeasible`,
  `Papers.«arxiv-2101.00621».isLasserrePSDFeasible_iff_isLasserreDetFeasible`,
  `Papers.«arxiv-2101.00621».convex_lasserreDetFeasibleSet`,
  `Papers.«arxiv-2101.00621».candidateMomentVec`,
  `Papers.«arxiv-2101.00621».isLasserreDetFeasible_candidateMomentVec`.

## Source correspondence

- Section I (`\eqref{eq:pop}`, `\eqref{eq:closest_obj}`): `PolyOptProblem`, `feasibleSet`,
  `IsFeasible`, `IsGlobalMin`, `IsLocalMin`, `polyCoeffL2Norm`, `inversePOPSet`,
  `inversePOPBoundedSet`, `inversePOPBoundedVal_eq_zero_iff_isGlobalMin`.
- Section II (`\eqref{eq:lasserre}`, `\eqref{eq:lasserre_det}`): `polyHalfDegree_eq_sup_support`,
  `PolyOptProblem.minOrder`, `MomentVec`, `rieszVal`, `lasserreMomentMatrix`,
  `lasserreLocalizingMatrix`, `card_lasserreMomentIndex_eq_factorial_div`,
  `card_lasserreLocalizingIndex_eq_factorial_div`, `IsLasserrePSDFeasible`,
  `IsLasserreDetFeasible`, `isLasserrePSDFeasible_iff_isLasserreDetFeasible`,
  `convex_lasserreDetFeasibleSet`, `candidateMomentVec`.

## Formalization Notes

- None in the definitions and results of this module; see `BasisAndJacobi.lean` and
  `README.md` (`## Formalization Notes`) for the degree truncation in Section II equation (8)
  and the Section III-A KKT stationarity discrepancy.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Topology

namespace Papers.arxiv_2101_00621

/-! ### 1. Polynomial Optimization Problem and Inverse POP -/

/-- Multivariate polynomial optimization problem minimizing `obj(x)` subject to `con i x ≥ 0`. -/
@[ext]
structure PolyOptProblem (n m : ℕ) where
  /-- Objective polynomial `f ∈ ℝ[x_1, ..., x_n]`. -/
  obj : MvPolynomial (Fin n) ℝ
  /-- Inequality constraint polynomials `g_1, ..., g_m ∈ ℝ[x_1, ..., x_n]`. -/
  con : Fin m → MvPolynomial (Fin n) ℝ

section POPDefs

variable {n m : ℕ}

/-- Semialgebraic feasible set `{x ∈ ℝ^n | ∀ i, 0 ≤ g_i(x)}` of `P`. -/
def PolyOptProblem.feasibleSet (P : PolyOptProblem n m) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, 0 ≤ eval x (P.con i)}

theorem PolyOptProblem.feasibleSet_def (P : PolyOptProblem n m) :
    P.feasibleSet = {x | ∀ i : Fin m, 0 ≤ eval x (P.con i)} := rfl

@[simp, grind =]
theorem PolyOptProblem.mem_feasibleSet_iff {P : PolyOptProblem n m} {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ ∀ i : Fin m, 0 ≤ eval x (P.con i) := Iff.rfl

/-- Feasibility predicate for `x ∈ ℝ^n`. -/
def PolyOptProblem.IsFeasible (P : PolyOptProblem n m) (x : Fin n → ℝ) : Prop := x ∈ P.feasibleSet

@[simp, grind =]
theorem PolyOptProblem.isFeasible_iff {P : PolyOptProblem n m} {x : Fin n → ℝ} :
    P.IsFeasible x ↔ ∀ i : Fin m, 0 ≤ eval x (P.con i) := Iff.rfl

/-- Global optimality of a feasible point `xHat ∈ ℝ^n` for `P`. -/
def PolyOptProblem.IsGlobalMin (P : PolyOptProblem n m) (xHat : Fin n → ℝ) : Prop :=
  xHat ∈ P.feasibleSet ∧ IsMinOn (fun x ↦ eval x P.obj) P.feasibleSet xHat

@[simp, grind =]
theorem PolyOptProblem.isGlobalMin_iff {P : PolyOptProblem n m} {xHat : Fin n → ℝ} :
    P.IsGlobalMin xHat ↔
      xHat ∈ P.feasibleSet ∧ ∀ x ∈ P.feasibleSet, eval xHat P.obj ≤ eval x P.obj := Iff.rfl

theorem PolyOptProblem.IsGlobalMin.isFeasible {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    (h : P.IsGlobalMin xHat) : P.IsFeasible xHat := h.1

theorem PolyOptProblem.IsGlobalMin.eval_le {P : PolyOptProblem n m} {xHat x : Fin n → ℝ}
    (h : P.IsGlobalMin xHat) (hx : x ∈ P.feasibleSet) : eval xHat P.obj ≤ eval x P.obj := h.2 hx

/-- Local optimality of a feasible point `xHat ∈ ℝ^n` for `P`. -/
def PolyOptProblem.IsLocalMin (P : PolyOptProblem n m) (xHat : Fin n → ℝ) : Prop :=
  xHat ∈ P.feasibleSet ∧ IsLocalMinOn (fun x ↦ eval x P.obj) P.feasibleSet xHat

@[simp, grind =]
theorem PolyOptProblem.isLocalMin_iff {P : PolyOptProblem n m} {xHat : Fin n → ℝ} :
    P.IsLocalMin xHat ↔
      xHat ∈ P.feasibleSet ∧ IsLocalMinOn (fun x ↦ eval x P.obj) P.feasibleSet xHat := Iff.rfl

/-- Every global minimizer of `P` is a local minimizer of `P`. -/
theorem PolyOptProblem.IsGlobalMin.isLocalMin {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    (h : P.IsGlobalMin xHat) : P.IsLocalMin xHat := ⟨h.1, h.2.isLocalMinOn⟩

/-- Euclidean `ℓ_2` norm `√(∑_α p_α^2)` of the coefficient vector of `p`. -/
noncomputable def polyCoeffL2Norm (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ α ∈ p.support, (p.coeff α) ^ 2)

theorem polyCoeffL2Norm_def (p : MvPolynomial (Fin n) ℝ) :
    polyCoeffL2Norm p = Real.sqrt (∑ α ∈ p.support, (p.coeff α) ^ 2) := rfl

theorem polyCoeffL2Norm_nonneg (p : MvPolynomial (Fin n) ℝ) : 0 ≤ polyCoeffL2Norm p :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem polyCoeffL2Norm_zero (n : ℕ) : polyCoeffL2Norm (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [polyCoeffL2Norm_def]

/-- Each coefficient magnitude `|p.coeff α|` is bounded by `polyCoeffL2Norm p`. -/
theorem abs_coeff_le_polyCoeffL2Norm (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    |p.coeff α| ≤ polyCoeffL2Norm p := by
  classical
  by_cases hα : α ∈ p.support
  · rw [← Real.sqrt_sq_eq_abs, polyCoeffL2Norm_def]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hα)
  · rw [notMem_support_iff.mp hα, abs_zero]; exact polyCoeffL2Norm_nonneg p

/-- Definite separation: `polyCoeffL2Norm p = 0` iff `p = 0`. -/
@[simp, grind =]
theorem polyCoeffL2Norm_eq_zero_iff {p : MvPolynomial (Fin n) ℝ} :
    polyCoeffL2Norm p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ by subst hp; exact polyCoeffL2Norm_zero n⟩
  ext α; exact abs_nonpos_iff.mp (h0 ▸ abs_coeff_le_polyCoeffL2Norm p α)

private lemma eq_sum_bounded_of_totalDegree_le {D : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ D) :
    p = ∑ α : BoundedDegreeIndex (Fin n) D, C (p.coeff α.1) * monomial α.1 1 := by
  classical
  let emb : BoundedDegreeIndex (Fin n) D ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ Finset.univ.map emb := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ s ∈ Finset.univ.map emb, monomial s (p.coeff s) :=
        p.as_sum.trans <| Finset.sum_subset hsub fun s _ hs ↦ by
          rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex (Fin n) D, C (p.coeff α.1) * monomial α.1 1 := by
        rw [Finset.sum_map]; dsimp only [emb, Function.Embedding.coeFn_mk]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [C_mul_monomial, mul_one]

/-- Point-evaluation continuity bound for bounded-degree polynomials under `polyCoeffL2Norm`. -/
theorem abs_eval_le_polyCoeffL2Norm_mul {D : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ D) (x : Fin n → ℝ) :
    |eval x p| ≤ polyCoeffL2Norm p * ∑ α : BoundedDegreeIndex (Fin n) D, |monomialVec D x α| := by
  conv_lhs => rw [eq_sum_bounded_of_totalDegree_le hp]
  simp only [map_sum, map_mul, eval_C, eval_monomial_eq_monomialVec]
  calc |∑ α : BoundedDegreeIndex (Fin n) D, p.coeff α.1 * monomialVec D x α|
      ≤ ∑ α : BoundedDegreeIndex (Fin n) D, |p.coeff α.1| * |monomialVec D x α| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ α : BoundedDegreeIndex (Fin n) D, polyCoeffL2Norm p * |monomialVec D x α| :=
        Finset.sum_le_sum fun α _ ↦
          mul_le_mul_of_nonneg_right (abs_coeff_le_polyCoeffL2Norm p α.1) (abs_nonneg _)
    _ = polyCoeffL2Norm p * ∑ α : BoundedDegreeIndex (Fin n) D, |monomialVec D x α| :=
        (Finset.mul_sum _ _ _).symm

/-- Feasible set of surrogate objectives `fHat` in the inverse POP at `xHat`. -/
def PolyOptProblem.inversePOPSet (P : PolyOptProblem n m) (xHat : Fin n → ℝ) :
    Set (MvPolynomial (Fin n) ℝ) :=
  {fHat | ∀ x ∈ P.feasibleSet, eval xHat fHat ≤ eval x fHat}

theorem PolyOptProblem.inversePOPSet_def (P : PolyOptProblem n m) (xHat : Fin n → ℝ) :
    P.inversePOPSet xHat = {fHat | ∀ x ∈ P.feasibleSet, eval xHat fHat ≤ eval x fHat} := rfl

@[simp, grind =]
theorem PolyOptProblem.mem_inversePOPSet_iff {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    {fHat : MvPolynomial (Fin n) ℝ} :
    fHat ∈ P.inversePOPSet xHat ↔ ∀ x ∈ P.feasibleSet, eval xHat fHat ≤ eval x fHat := Iff.rfl

/-- A feasible candidate `xHat` is globally optimal iff `P.obj ∈ P.inversePOPSet xHat`. -/
theorem PolyOptProblem.isGlobalMin_iff_obj_mem_inversePOPSet (P : PolyOptProblem n m)
    {xHat : Fin n → ℝ} (hx : P.IsFeasible xHat) :
    P.IsGlobalMin xHat ↔ P.obj ∈ P.inversePOPSet xHat := ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- Bounded-degree feasible set `{fHat ∈ inversePOPSet | deg(fHat) ≤ D}` of Lasserre's inverse
POP in `ℝ[x]_D`. -/
def PolyOptProblem.inversePOPBoundedSet (P : PolyOptProblem n m) (D : ℕ) (xHat : Fin n → ℝ) :
    Set (MvPolynomial (Fin n) ℝ) :=
  {fHat | fHat ∈ P.inversePOPSet xHat ∧ fHat.totalDegree ≤ D}

theorem PolyOptProblem.inversePOPBoundedSet_def (P : PolyOptProblem n m) (D : ℕ)
    (xHat : Fin n → ℝ) :
    P.inversePOPBoundedSet D xHat =
      {fHat | fHat ∈ P.inversePOPSet xHat ∧ fHat.totalDegree ≤ D} := rfl

@[simp, grind =]
theorem PolyOptProblem.mem_inversePOPBoundedSet_iff {P : PolyOptProblem n m} {D : ℕ}
    {xHat : Fin n → ℝ} {fHat : MvPolynomial (Fin n) ℝ} :
    fHat ∈ P.inversePOPBoundedSet D xHat ↔
      (∀ x ∈ P.feasibleSet, eval xHat fHat ≤ eval x fHat) ∧ fHat.totalDegree ≤ D := Iff.rfl

/-- Optimal value `inf_{fHat ∈ inversePOPSet} ‖f - fHat‖_2` of the unrestricted inverse POP. -/
noncomputable def PolyOptProblem.inversePOPVal (P : PolyOptProblem n m) (xHat : Fin n → ℝ) : ℝ :=
  sInf ((fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPSet xHat)

theorem PolyOptProblem.inversePOPVal_def (P : PolyOptProblem n m) (xHat : Fin n → ℝ) :
    P.inversePOPVal xHat =
      sInf ((fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPSet xHat) := rfl

/-- Optimal value `inf_{fHat ∈ inversePOPBoundedSet D} ‖f - fHat‖_2` of the degree-`D` inverse
POP. -/
noncomputable def PolyOptProblem.inversePOPBoundedVal (P : PolyOptProblem n m) (D : ℕ)
    (xHat : Fin n → ℝ) : ℝ :=
  sInf ((fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPBoundedSet D xHat)

theorem PolyOptProblem.inversePOPBoundedVal_def (P : PolyOptProblem n m) (D : ℕ)
    (xHat : Fin n → ℝ) :
    P.inversePOPBoundedVal D xHat =
      sInf ((fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPBoundedSet D xHat) := rfl

/-- If `xHat` is globally optimal for `P`, then `P.inversePOPVal xHat = 0`. -/
theorem PolyOptProblem.inversePOPVal_eq_zero_of_isGlobalMin {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} (h : P.IsGlobalMin xHat) : P.inversePOPVal xHat = 0 := by
  rw [inversePOPVal_def]
  have hmem : (0 : ℝ) ∈ (fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPSet xHat :=
    ⟨P.obj, h.2, by simp⟩
  exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact polyCoeffL2Norm_nonneg _⟩ hmem)
    (le_csInf ⟨0, hmem⟩ (by rintro _ ⟨_, -, rfl⟩; exact polyCoeffL2Norm_nonneg _))

/-- Zero objective norm in the inverse POP certifies global optimality of `xHat`. -/
theorem PolyOptProblem.isGlobalMin_of_exists_inversePOPSet_norm_zero {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} (hx : P.IsFeasible xHat)
    (h0 : ∃ fHat ∈ P.inversePOPSet xHat, polyCoeffL2Norm (P.obj - fHat) = 0) :
    P.IsGlobalMin xHat := by
  obtain ⟨fHat, hfHat, hnorm⟩ := h0
  rwa [isGlobalMin_iff_obj_mem_inversePOPSet P hx,
    sub_eq_zero.mp (polyCoeffL2Norm_eq_zero_iff.mp hnorm)]

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

/-- **Inverse POP Zero-Gap Optimality Characterization**: for `xHat ∈ P.feasibleSet` and
`P.obj.totalDegree ≤ D`, `P.inversePOPBoundedVal D xHat = 0` iff `P.IsGlobalMin xHat`. -/
theorem PolyOptProblem.inversePOPBoundedVal_eq_zero_iff_isGlobalMin (P : PolyOptProblem n m)
    {D : ℕ} {xHat : Fin n → ℝ} (hx : P.IsFeasible xHat) (hdeg : P.obj.totalDegree ≤ D) :
    P.inversePOPBoundedVal D xHat = 0 ↔ P.IsGlobalMin xHat := by
  refine ⟨fun hval ↦ ⟨hx, fun x hxK ↦ ?_⟩, fun hmin ↦ ?_⟩
  · change eval xHat P.obj ≤ eval x P.obj
    let Kx : ℝ := (∑ α : BoundedDegreeIndex (Fin n) D, |monomialVec D xHat α|) +
      (∑ α : BoundedDegreeIndex (Fin n) D, |monomialVec D x α|) + 1
    have hKx_pos : 0 < Kx := by
      linarith [Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦ abs_nonneg (monomialVec D xHat α),
        Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦ abs_nonneg (monomialVec D x α)]
    have hle_inf : (eval xHat P.obj - eval x P.obj) / Kx ≤ P.inversePOPBoundedVal D xHat := by
      rw [inversePOPBoundedVal_def]
      have h0mem : (0 : MvPolynomial (Fin n) ℝ) ∈ P.inversePOPBoundedSet D xHat := by simp
      refine le_csInf ⟨_, ⟨0, h0mem, rfl⟩⟩ ?_
      rintro _ ⟨fHat, ⟨hfHat, hfdeg⟩, rfl⟩
      rw [div_le_iff₀ hKx_pos]
      have hd_sub := totalDegree_sub_le hdeg hfdeg
      have hev1 := abs_eval_le_polyCoeffL2Norm_mul hd_sub xHat
      have hev2 := abs_eval_le_polyCoeffL2Norm_mul hd_sub x
      rw [map_sub] at hev1 hev2
      dsimp only [Kx]
      linarith [(le_abs_self (eval xHat P.obj - eval xHat fHat)).trans hev1,
        (neg_le_abs (eval x P.obj - eval x fHat)).trans hev2, hfHat x hxK,
        polyCoeffL2Norm_nonneg (P.obj - fHat)]
    rw [hval, div_le_iff₀ hKx_pos, zero_mul] at hle_inf; linarith
  · rw [inversePOPBoundedVal_def]
    have hmem :
        (0 : ℝ) ∈ (fun fHat ↦ polyCoeffL2Norm (P.obj - fHat)) '' P.inversePOPBoundedSet D xHat :=
      ⟨P.obj, ⟨hmin.2, hdeg⟩, by simp⟩
    exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact polyCoeffL2Norm_nonneg _⟩ hmem)
      (le_csInf ⟨0, hmem⟩ (by rintro _ ⟨_, -, rfl⟩; exact polyCoeffL2Norm_nonneg _))

end POPDefs

/-! ### 2. Lasserre Moment Hierarchy and Determinant Relaxation Hierarchy -/

private lemma nat_ceil_div_two_eq (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h' : (k : ℝ) ≤ (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ _)
    linarith
  · by_cases hk : k = 0
    · subst hk; simp
    · have h1' : (2 : ℝ) * (((k + 1) / 2 - 1 : ℕ) : ℝ) < (k : ℝ) := by
        exact_mod_cast (by omega : 2 * ((k + 1) / 2 - 1) < k)
      have hle := Nat.lt_ceil.mpr (by linarith : (((k + 1) / 2 - 1 : ℕ) : ℝ) < (k : ℝ) / 2)
      omega

/-- Support-maximum characterization of `polyHalfDegree`. -/
theorem polyHalfDegree_eq_sup_support {σ : Type*} (g : MvPolynomial σ ℝ) :
    polyHalfDegree g = g.support.sup fun α ↦ (α.degree + 1) / 2 := by
  classical
  apply le_antisymm
  · by_cases hsupp : g.support.Nonempty
    · obtain ⟨α, hα, hdeg⟩ :=
        Finset.exists_mem_eq_sup g.support hsupp fun β : σ →₀ ℕ ↦ β.sum fun _ e ↦ e
      have htot : g.totalDegree = α.degree := hdeg
      rw [polyHalfDegree_def, htot]
      exact Finset.le_sup (f := fun β : σ →₀ ℕ ↦ (β.degree + 1) / 2) hα
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsupp |> support_eq_empty.mp]; simp
  · refine Finset.sup_le fun α hα ↦ ?_
    have hle : α.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hα
    rw [polyHalfDegree_def]; omega

/-- Support-ceiling characterization `polyHalfDegree g = max { ⌈|α| / 2⌉ : g_α ≠ 0 }`. -/
theorem polyHalfDegree_eq_sup_support_ceil {σ : Type*} (g : MvPolynomial σ ℝ) :
    polyHalfDegree g = g.support.sup fun α ↦ ⌈(α.degree : ℝ) / 2⌉₊ := by
  rw [polyHalfDegree_eq_sup_support]
  exact Finset.sup_congr rfl fun α _ ↦ (nat_ceil_div_two_eq α.degree).symm

section HierarchyDefs

variable {n m d : ℕ}

/-- Minimum Lasserre relaxation order `d^{\mathrm{min}} := max_i ⌈deg(g_i) / 2⌉`. -/
noncomputable def PolyOptProblem.minOrder (P : PolyOptProblem n m) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ polyHalfDegree (P.con i)

theorem PolyOptProblem.minOrder_def (P : PolyOptProblem n m) :
    P.minOrder = Finset.univ.sup fun i : Fin m ↦ polyHalfDegree (P.con i) := rfl

theorem PolyOptProblem.conHalfDegree_le_minOrder (P : PolyOptProblem n m) (i : Fin m) :
    polyHalfDegree (P.con i) ≤ P.minOrder :=
  Finset.le_sup (f := fun j : Fin m ↦ polyHalfDegree (P.con j)) (Finset.mem_univ i)

@[simp, grind =]
theorem PolyOptProblem.minOrder_le_iff {P : PolyOptProblem n m} :
    P.minOrder ≤ d ↔ ∀ i : Fin m, polyHalfDegree (P.con i) ≤ d := by
  rw [minOrder_def, Finset.sup_le_iff]; simp

/-- Carrier of real truncated moment sequences `(y_α)_{|α| ≤ 2d}`. -/
abbrev MomentVec (n d : ℕ) : Type := BoundedDegreeIndex (Fin n) (2 * d) → ℝ

/-- Canonical multi-index `0` in `BoundedDegreeIndex (Fin n) (2 * d)`. -/
def zeroMomentIdx (n d : ℕ) : BoundedDegreeIndex (Fin n) (2 * d) := ⟨0, by simp⟩

@[simp, grind =]
theorem coe_zeroMomentIdx (n d : ℕ) : (zeroMomentIdx n d).1 = 0 := rfl

/-- Riesz linear functional value `L_y(p) := ∑_{|α| ≤ 2d} p_α y_α`. -/
noncomputable def rieszVal (p : MvPolynomial (Fin n) ℝ) (y : MomentVec n d) : ℝ :=
  truncatedRieszMap d y p

theorem rieszVal_def (p : MvPolynomial (Fin n) ℝ) (y : MomentVec n d) :
    rieszVal p y = truncatedRieszMap d y p := rfl

@[simp, grind =]
theorem rieszVal_apply (p : MvPolynomial (Fin n) ℝ) (y : MomentVec n d) :
    rieszVal p y = ∑ α : BoundedDegreeIndex (Fin n) (2 * d), p.coeff α.1 * y α := rfl

theorem rieszVal_one (y : MomentVec n d) : rieszVal 1 y = y (zeroMomentIdx n d) :=
  truncatedRieszMap_one d y

theorem rieszVal_C (c : ℝ) (y : MomentVec n d) :
    rieszVal (C c) y = c * y (zeroMomentIdx n d) := by
  rw [rieszVal_def, C_eq_smul_one, map_smul, smul_eq_mul, truncatedRieszMap_one, zeroMomentIdx]

theorem rieszVal_add_right (p : MvPolynomial (Fin n) ℝ) (y₁ y₂ : MomentVec n d) :
    rieszVal p (y₁ + y₂) = rieszVal p y₁ + rieszVal p y₂ := by
  simp [rieszVal_apply, mul_add, Finset.sum_add_distrib]

theorem rieszVal_smul_right (p : MvPolynomial (Fin n) ℝ) (c : ℝ) (y : MomentVec n d) :
    rieszVal p (c • y) = c * rieszVal p y := by
  simp [rieszVal_apply, Finset.mul_sum, mul_left_comm]

private lemma truncatedRieszMap_add_vec (y₁ y₂ : MomentVec n d) :
    truncatedRieszMap d (y₁ + y₂) = truncatedRieszMap d y₁ + truncatedRieszMap d y₂ :=
  LinearMap.ext fun p ↦ rieszVal_add_right p y₁ y₂

private lemma truncatedRieszMap_smul_vec (c : ℝ) (y : MomentVec n d) :
    truncatedRieszMap d (c • y) = c • truncatedRieszMap d y :=
  LinearMap.ext fun p ↦ rieszVal_smul_right p c y

/-- Support-sum formula for `rieszVal p y` when `p.totalDegree ≤ 2 * d`. -/
theorem rieszVal_eq_sum_support {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * d)
    (y : MomentVec n d) :
    rieszVal p y =
      ∑ α ∈ p.support.attach,
        p.coeff α.1 * y ⟨α.1, (MvPolynomial.le_totalDegree α.2).trans hp⟩ := by
  classical
  have hp_sum : p = ∑ α ∈ p.support.attach, p.coeff α.1 • monomial α.1 (1 : ℝ) := by
    conv_lhs => rw [p.as_sum]
    rw [← Finset.sum_attach p.support]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [rieszVal_def]; conv_lhs => rw [hp_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_smul, smul_eq_mul,
      truncatedRieszMap_monomial d y ⟨α.1, (MvPolynomial.le_totalDegree α.2).trans hp⟩]

/-- Truncated moment matrix `M_d(y)` of order `d`. -/
noncomputable def lasserreMomentMatrix (y : MomentVec n d) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ :=
  momentMatrix d (truncatedRieszMap d y)

theorem lasserreMomentMatrix_def (y : MomentVec n d) :
    lasserreMomentMatrix y = momentMatrix d (truncatedRieszMap d y) := rfl

@[simp, grind =]
theorem lasserreMomentMatrix_apply (y : MomentVec n d) (α β : BoundedDegreeIndex (Fin n) d) :
    lasserreMomentMatrix y α β =
      y ⟨α.1 + β.1, by rw [map_add]; have := α.2; have := β.2; omega⟩ :=
  momentMatrix_truncatedRieszMap_apply d y α β

theorem lasserreMomentMatrix_isSymm (y : MomentVec n d) : (lasserreMomentMatrix y).IsSymm :=
  momentMatrix_isSymm d (truncatedRieszMap d y)

@[simp]
theorem lasserreMomentMatrix_add (y₁ y₂ : MomentVec n d) :
    lasserreMomentMatrix (y₁ + y₂) = lasserreMomentMatrix y₁ + lasserreMomentMatrix y₂ := by
  rw [lasserreMomentMatrix_def, truncatedRieszMap_add_vec, momentMatrix_add]; rfl

@[simp]
theorem lasserreMomentMatrix_smul (c : ℝ) (y : MomentVec n d) :
    lasserreMomentMatrix (c • y) = c • lasserreMomentMatrix y := by
  rw [lasserreMomentMatrix_def, truncatedRieszMap_smul_vec, momentMatrix_smul]; rfl

/-- Order-`d` localizing matrix `M_{d - k_i}(g_i y)` associated with constraint `i` of `P`. -/
noncomputable def lasserreLocalizingMatrix (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y : MomentVec n d) :
    Matrix (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))
      (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) ℝ :=
  localizingMatrix (d - polyHalfDegree (P.con i)) (P.con i) (truncatedRieszMap d y)

theorem lasserreLocalizingMatrix_def (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y : MomentVec n d) :
    lasserreLocalizingMatrix P d i y =
      localizingMatrix (d - polyHalfDegree (P.con i)) (P.con i) (truncatedRieszMap d y) := rfl

@[simp, grind =]
theorem lasserreLocalizingMatrix_apply (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y : MomentVec n d) (α β : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    lasserreLocalizingMatrix P d i y α β =
      truncatedRieszMap d y (P.con i * monomial (α.1 + β.1) 1) := rfl

theorem lasserreLocalizingMatrix_isSymm (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y : MomentVec n d) : (lasserreLocalizingMatrix P d i y).IsSymm :=
  localizingMatrix_isSymm _ _ _

@[simp]
theorem lasserreLocalizingMatrix_add (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y₁ y₂ : MomentVec n d) :
    lasserreLocalizingMatrix P d i (y₁ + y₂) =
      lasserreLocalizingMatrix P d i y₁ + lasserreLocalizingMatrix P d i y₂ := by
  rw [lasserreLocalizingMatrix_def, truncatedRieszMap_add_vec, localizingMatrix_add_map]; rfl

@[simp]
theorem lasserreLocalizingMatrix_smul (P : PolyOptProblem n m) (d : ℕ) (i : Fin m) (c : ℝ)
    (y : MomentVec n d) :
    lasserreLocalizingMatrix P d i (c • y) = c • lasserreLocalizingMatrix P d i y := by
  rw [lasserreLocalizingMatrix_def, truncatedRieszMap_smul_vec, localizingMatrix_smul_map]; rfl

/-- Explicit bounded-index entry formula `∑_{|γ| ≤ 2 k_i} g_{i,γ} y_{α + β + γ}` when `k_i ≤ d`. -/
theorem lasserreLocalizingMatrix_apply_of_le (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (y : MomentVec n d)
    (α β : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    lasserreLocalizingMatrix P d i y α β =
      ∑ γ : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (P.con i)),
        (P.con i).coeff γ.1 *
          y ⟨α.1 + β.1 + γ.1, by
            rw [map_add, map_add]; have := α.2; have := β.2; have := γ.2; omega⟩ := by
  have hg : P.con i * monomial (α.1 + β.1) 1 =
      (∑ γ : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (P.con i)),
        C ((P.con i).coeff γ.1) * monomial γ.1 1) * monomial (α.1 + β.1) 1 :=
    congrArg (· * monomial (α.1 + β.1) 1)
      (eq_sum_bounded_of_totalDegree_le (totalDegree_le_two_mul_polyHalfDegree (P.con i)))
  rw [lasserreLocalizingMatrix_apply, hg, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hdeg : (α.1 + β.1 + γ.1).degree ≤ 2 * d := by
    rw [map_add, map_add]; have := α.2; have := β.2; have := γ.2; omega
  have hmul : C ((P.con i).coeff γ.1) * monomial γ.1 (1 : ℝ) * monomial (α.1 + β.1) 1 =
      (P.con i).coeff γ.1 • monomial (α.1 + β.1 + γ.1) 1 := by
    rw [mul_assoc, monomial_mul_monomial, one_mul, ← smul_eq_C_mul, add_comm γ.1 (α.1 + β.1)]
  rw [hmul, map_smul, smul_eq_mul, truncatedRieszMap_monomial d y ⟨α.1 + β.1 + γ.1, hdeg⟩]

/-- Binomial size formula `n_0 = (n + d).choose n` for `M_d(y)`. -/
theorem card_lasserreMomentIndex (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n) d) = (n + d).choose n := by
  rw [card_boundedDegreeIndex (Fin n) d, Fintype.card_fin, add_comm d n]

/-- Factorial-quotient size formula `n_0 = (n + d)! / (n! d!)` for `M_d(y)`. -/
theorem card_lasserreMomentIndex_eq_factorial_div (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n) d) =
      (n + d).factorial / (n.factorial * d.factorial) := by
  rw [card_lasserreMomentIndex, Nat.choose_eq_factorial_div_factorial (Nat.le_add_right n d),
    Nat.add_sub_cancel_left]

/-- Binomial size formula `n_i = (n + (d - k_i)).choose n` for `M_{d - k_i}(g_i y)`. -/
theorem card_lasserreLocalizingIndex (P : PolyOptProblem n m) (d : ℕ) (i : Fin m) :
    Fintype.card (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) =
      (n + (d - polyHalfDegree (P.con i))).choose n :=
  card_lasserreMomentIndex n (d - polyHalfDegree (P.con i))

/-- Factorial-quotient size formula `n_i = (n + d - k_i)! / (n! (d - k_i)!)` for
`M_{d - k_i}(g_i y)`. -/
theorem card_lasserreLocalizingIndex_eq_factorial_div (P : PolyOptProblem n m) (d : ℕ)
    (i : Fin m) :
    Fintype.card (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) =
      (n + (d - polyHalfDegree (P.con i))).factorial /
        (n.factorial * (d - polyHalfDegree (P.con i)).factorial) :=
  card_lasserreMomentIndex_eq_factorial_div n (d - polyHalfDegree (P.con i))

/-- Positive-semidefinite feasibility of `y` in the order-`d` Lasserre moment hierarchy. -/
def IsLasserrePSDFeasible (P : PolyOptProblem n m) (d : ℕ) (y : MomentVec n d) : Prop :=
  y (zeroMomentIdx n d) = 1 ∧ (lasserreMomentMatrix y).PosSemidef ∧
    ∀ i : Fin m, (lasserreLocalizingMatrix P d i y).PosSemidef

@[simp, grind =]
theorem isLasserrePSDFeasible_iff {P : PolyOptProblem n m} {y : MomentVec n d} :
    IsLasserrePSDFeasible P d y ↔
      y (zeroMomentIdx n d) = 1 ∧ (lasserreMomentMatrix y).PosSemidef ∧
        ∀ i : Fin m, (lasserreLocalizingMatrix P d i y).PosSemidef := Iff.rfl

/-- Principal-minor feasibility of `y` in the order-`d` determinant hierarchy. -/
def IsLasserreDetFeasible (P : PolyOptProblem n m) (d : ℕ) (y : MomentVec n d) : Prop :=
  y (zeroMomentIdx n d) = 1 ∧
    (∀ I : Finset (BoundedDegreeIndex (Fin n) d),
      I.Nonempty → 0 ≤ (lasserreMomentMatrix y).principalMinor I) ∧
    ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
      J.Nonempty → 0 ≤ (lasserreLocalizingMatrix P d i y).principalMinor J

@[simp, grind =]
theorem isLasserreDetFeasible_iff {P : PolyOptProblem n m} {y : MomentVec n d} :
    IsLasserreDetFeasible P d y ↔
      y (zeroMomentIdx n d) = 1 ∧
        (∀ I : Finset (BoundedDegreeIndex (Fin n) d),
          I.Nonempty → 0 ≤ (lasserreMomentMatrix y).principalMinor I) ∧
        ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
          J.Nonempty → 0 ≤ (lasserreLocalizingMatrix P d i y).principalMinor J := Iff.rfl

private lemma posSemidef_iff_forall_nonempty_principalMinor_nonneg {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.PosSemidef ↔ ∀ I : Finset ι, I.Nonempty → 0 ≤ M.principalMinor I := by
  refine ⟨fun hpsd I _ ↦ ?_, fun hpm ↦
    PaperLib.Matrix.IsSymm.posSemidef_of_forall_principalMinor_nonneg hM fun I ↦ ?_⟩
  · rw [Matrix.principalMinor_def]
    have hsub : (M.submatrix (Subtype.val : I → ι) Subtype.val).PosSemidef := hpsd.submatrix _
    by_cases h0 : (M.submatrix (Subtype.val : I → ι) Subtype.val).det = 0
    · simp [h0]
    · exact (hsub.posDef_iff_det_ne_zero.mpr h0).det_pos.le
  · by_cases hI : I.Nonempty
    · exact hpm I hI
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Matrix.principalMinor_empty]; exact zero_le_one

/-- **Sylvester Equivalence of the Moment and Determinant Hierarchies**: `y` is feasible for the
order-`d` Lasserre SDP hierarchy iff `y` is feasible for the order-`d` determinant hierarchy. -/
theorem isLasserrePSDFeasible_iff_isLasserreDetFeasible (P : PolyOptProblem n m) (d : ℕ)
    (y : MomentVec n d) :
    IsLasserrePSDFeasible P d y ↔ IsLasserreDetFeasible P d y := by
  rw [isLasserrePSDFeasible_iff, isLasserreDetFeasible_iff,
    posSemidef_iff_forall_nonempty_principalMinor_nonneg (lasserreMomentMatrix_isSymm y)]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    posSemidef_iff_forall_nonempty_principalMinor_nonneg (lasserreLocalizingMatrix_isSymm P d i y)

/-- Equality of feasible sets of the PSD moment hierarchy and the determinant hierarchy. -/
theorem lasserrePSDFeasibleSet_eq_lasserreDetFeasibleSet (P : PolyOptProblem n m) (d : ℕ) :
    {y : MomentVec n d | IsLasserrePSDFeasible P d y} =
      {y : MomentVec n d | IsLasserreDetFeasible P d y} :=
  Set.ext (isLasserrePSDFeasible_iff_isLasserreDetFeasible P d)

/-- Equality of optimal values of the PSD moment hierarchy and the determinant hierarchy. -/
theorem lasserrePSDOptimalVal_eq_lasserreDetOptimalVal (P : PolyOptProblem n m) (d : ℕ) :
    sInf (rieszVal P.obj '' {y : MomentVec n d | IsLasserrePSDFeasible P d y}) =
      sInf (rieszVal P.obj '' {y : MomentVec n d | IsLasserreDetFeasible P d y}) := by
  rw [lasserrePSDFeasibleSet_eq_lasserreDetFeasibleSet]

/-- Convexity of `{y | IsLasserrePSDFeasible P d y}`. -/
theorem convex_lasserrePSDFeasibleSet (P : PolyOptProblem n m) (d : ℕ) :
    Convex ℝ {y : MomentVec n d | IsLasserrePSDFeasible P d y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨by simp [hy₁.1, hy₂.1, hab], ?_, fun i ↦ ?_⟩
  · rw [lasserreMomentMatrix_add, lasserreMomentMatrix_smul, lasserreMomentMatrix_smul]
    exact (hy₁.2.1.smul ha).add (hy₂.2.1.smul hb)
  · rw [lasserreLocalizingMatrix_add, lasserreLocalizingMatrix_smul,
      lasserreLocalizingMatrix_smul]
    exact ((hy₁.2.2 i).smul ha).add ((hy₂.2.2 i).smul hb)

/-- **Convexity of the Determinant-Relaxed Feasible Region**: `{y | IsLasserreDetFeasible P d y}`
is convex over `ℝ`. -/
theorem convex_lasserreDetFeasibleSet (P : PolyOptProblem n m) (d : ℕ) :
    Convex ℝ {y : MomentVec n d | IsLasserreDetFeasible P d y} := by
  rw [← lasserrePSDFeasibleSet_eq_lasserreDetFeasibleSet]; exact convex_lasserrePSDFeasibleSet P d

/-- Candidate truncated moment vector `\hat{y} := (\hat{x}^α)_{|α| ≤ 2d}` induced by `xHat`. -/
noncomputable def candidateMomentVec (d : ℕ) (xHat : Fin n → ℝ) : MomentVec n d :=
  monomialVec (2 * d) xHat

theorem candidateMomentVec_def (d : ℕ) (xHat : Fin n → ℝ) :
    candidateMomentVec d xHat = monomialVec (2 * d) xHat := rfl

@[simp, grind =]
theorem candidateMomentVec_apply (d : ℕ) (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    candidateMomentVec d xHat α = ∏ k : Fin n, xHat k ^ α.1 k := rfl

theorem candidateMomentVec_zeroMomentIdx (d : ℕ) (xHat : Fin n → ℝ) :
    candidateMomentVec d xHat (zeroMomentIdx n d) = 1 := by simp [candidateMomentVec_apply]

/-- On `p` with `p.totalDegree ≤ 2 * d`, `rieszVal p (candidateMomentVec d xHat) = eval xHat p`. -/
theorem rieszVal_candidateMomentVec {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * d)
    (xHat : Fin n → ℝ) : rieszVal p (candidateMomentVec d xHat) = eval xHat p := by
  conv_rhs => rw [eq_sum_bounded_of_totalDegree_le hp]
  simp only [rieszVal_apply, candidateMomentVec_def, map_sum, map_mul, eval_C,
    eval_monomial_eq_monomialVec]

/-- Rank-one outer-product formula `M_d(\hat{y}) = v_d(\hat{x}) v_d(\hat{x})ᵀ`. -/
theorem lasserreMomentMatrix_candidateMomentVec (d : ℕ) (xHat : Fin n → ℝ) :
    lasserreMomentMatrix (candidateMomentVec d xHat) =
      Matrix.vecMulVec (monomialVec d xHat) (monomialVec d xHat) := by
  rw [← momentMatrix_eval_eq_vecMulVec]; ext α β
  rw [lasserreMomentMatrix_apply, momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval,
    eval_monomial_eq_monomialVec (d := 2 * d) xHat
      ⟨α.1 + β.1, by rw [map_add]; have := α.2; have := β.2; omega⟩, candidateMomentVec_def]

/-- Scaled rank-one outer-product formula `M_{d - k_i}(g_i \hat{y}) = g_i(\hat{x}) v vᵀ` when
`k_i ≤ d`. -/
theorem lasserreLocalizingMatrix_candidateMomentVec (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ) :
    lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) =
      eval xHat (P.con i) •
        Matrix.vecMulVec (monomialVec (d - polyHalfDegree (P.con i)) xHat)
          (monomialVec (d - polyHalfDegree (P.con i)) xHat) := by
  rw [← localizingMatrix_eval_eq_smul_vecMulVec]; ext α β
  rw [lasserreLocalizingMatrix_apply, localizingMatrix_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval]
  have hdeg : (P.con i * monomial (α.1 + β.1) (1 : ℝ)).totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_le_two_mul_polyHalfDegree (P.con i)
    have h2 : (monomial (α.1 + β.1) (1 : ℝ)).totalDegree ≤ (α.1 + β.1).degree :=
      totalDegree_monomial_le _ _
    rw [map_add] at h2; have := α.2; have := β.2; omega
  exact rieszVal_candidateMomentVec hdeg xHat

/-- Every feasible point `xHat` lifts to a PSD-feasible moment vector for `d ≥ P.minOrder`. -/
theorem isLasserrePSDFeasible_candidateMomentVec {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    (hx : P.IsFeasible xHat) (hd : P.minOrder ≤ d) :
    IsLasserrePSDFeasible P d (candidateMomentVec d xHat) := by
  refine ⟨candidateMomentVec_zeroMomentIdx d xHat, ?_, fun i ↦ ?_⟩
  · rw [lasserreMomentMatrix_candidateMomentVec, ← momentMatrix_eval_eq_vecMulVec]
    exact posSemidef_momentMatrix_eval d xHat
  · rw [lasserreLocalizingMatrix_candidateMomentVec P
        ((P.conHalfDegree_le_minOrder i).trans hd) xHat,
      ← localizingMatrix_eval_eq_smul_vecMulVec]
    exact posSemidef_localizingMatrix_eval_of_nonneg _ (hx i)

/-- Every feasible point `xHat` lifts to a determinant-feasible moment vector for
`d ≥ P.minOrder`. -/
theorem isLasserreDetFeasible_candidateMomentVec {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    (hx : P.IsFeasible xHat) (hd : P.minOrder ≤ d) :
    IsLasserreDetFeasible P d (candidateMomentVec d xHat) :=
  (isLasserrePSDFeasible_iff_isLasserreDetFeasible P d _).mp
    (isLasserrePSDFeasible_candidateMomentVec hx hd)

end HierarchyDefs

end Papers.arxiv_2101_00621
