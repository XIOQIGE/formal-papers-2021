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

public import Papers.arxiv_2101_00621.CofactorBridge

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

/-!
# Section III-A: Univariate Polynomial Optimization Benchmark

This module formalizes the univariate constrained polynomial optimization benchmark in Section III-A
and Table I of Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of Candidate
Solutions to Polynomial Optimization Problems using a Determinant Relaxation Hierarchy*
(`arXiv:2101.00621v1`) under standard Lean axioms:

1. **Problem formulation (`univariatePop`)**: minimizing
   `f(x) = (1 / 4) x^4 + (1 / 8) x^3 - 2 x^2 - (3 / 2) x + 7` subject to `-x^2 + 5 ≥ 0`
   (`cdc.tex:282`), together with the explicit second-order (`d = 2`) moment matrix `M_2(y)`,
   localizing matrix `M_1(g y)`, and 11 principal-minor inequalities (`\eqref{eq:non-convex1}`–
   `\eqref{eq:non-convex2}`, `cdc.tex:380-402`).
2. **Exact KKT stationarity vs printed equation (16) (`cdc.tex:457-493`)**: formalizes the exact
   5-coordinate stationarity equations of the Lagrangian (`cdc.tex:404-415`) and exhibits an
   explicit counterexample (`not_printedUniEq16Stationarity_univariateCertMultipliers`) showing that
   the printed equation (16) in `cdc.tex` omits the localizing terms
   `-5 λ_{1,{1}} + 5 (y_4 - 5 y_2) λ_{1,{1,2}}` in the `y_0`-equation and prints
   `+ 2 y_2^2 λ_{0,{1,3}}` instead of `+ 2 y_2 λ_{0,{1,3}}` in the `y_2`-equation.
3. **Global certification at `x = 2` & local-minimum infeasibility at `x = -2` (`Table I`)**:
   constructs the exact 4-multiplier rational dual bundle `univariateCertMultipliers`
   (`λ = 1`, `λ_{0,{1,2}} = 7 / 32`, `λ_{0,{1,3}} = 9 / 32`, `λ_{1,{1,2}} = 1 / 32`) certifying
   `SatisfiesLinearDetKKT univariatePop 2 ![2] univariateCertMultipliers` and
   `univariatePop.IsGlobalMin ![2]`, while proving `univariatePop.IsLocalMin ![-2]`,
   `¬ univariatePop.IsGlobalMin ![-2]`, and infeasibility of `SatisfiesLinearDetKKT univariatePop d`
   at `x = -2` for every `d ≥ 2`.

## Main declarations

- `Papers.«arxiv-2101.00621».univariatePop`,
  `Papers.«arxiv-2101.00621».univariateObjVal`,
  `Papers.«arxiv-2101.00621».univariatePop_minOrder_le_two`,
  `Papers.«arxiv-2101.00621».univariatePop_obj_totalDegree_le_four`,
  `Papers.«arxiv-2101.00621».isLasserreDetFeasible_univariatePop_two_iff`.
- `Papers.«arxiv-2101.00621».PrintedUniEq16Stationarity`,
  `Papers.«arxiv-2101.00621».univariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».satisfiesLinearDetKKT_univariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».not_printedUniEq16Stationarity_univariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».univariateGlobalMin_isGlobalMin`.
- `Papers.«arxiv-2101.00621».univariateLocalMin_isLocalMin`,
  `Papers.«arxiv-2101.00621».univariateLocalMin_not_isGlobalMin`,
  `Papers.«arxiv-2101.00621».not_satisfiesLinearDetKKT_univariateLocalMin`.

## Source correspondence

- Section III-A, equation `(11)` (`cdc.tex:282`), `(12)` (`cdc.tex:303-322`), `(13)`–`(14)`
  (`cdc.tex:380-402`), Lagrangian `(15)` (`cdc.tex:404-415`), `(16)` (`cdc.tex:457-493`), and
  Table I (`cdc.tex:520-533`): `univariatePop`, `isLasserreDetFeasible_univariatePop_two_iff`,
  `PrintedUniEq16Stationarity`, `univariateCertMultipliers`,
  `satisfiesLinearDetKKT_univariateCertMultipliers`,
  `not_printedUniEq16Stationarity_univariateCertMultipliers`,
  `univariateGlobalMin_isGlobalMin`, `univariateLocalMin_isLocalMin`,
  `not_satisfiesLinearDetKKT_univariateLocalMin`.

## Formalization Notes

- In Section III-A, equation (16) (`cdc.tex:460, 464`), the first stationarity equation (`∂L/∂y_0`)
  omits `-5 λ_{1,{1}} + 5 (y_4 - 5 y_2) λ_{1,{1,2}}`, and the third stationarity equation
  (`∂L/∂y_2`) prints `+ 2 y_2^2 λ_{0,{1,3}}` instead of `+ 2 y_2 λ_{0,{1,3}}`. Theorem
  `not_printedUniEq16Stationarity_univariateCertMultipliers` proves that the true global-minimum
  certificate `univariateCertMultipliers` at `x = 2` fails the printed equation (16).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Topology

namespace Papers.arxiv_2101_00621

/-! ### 1. Univariate POP Formulation & Order-2 Principal-Minor System -/

/-- The Section III-A univariate polynomial optimization problem minimizing
`(1 / 4) x^4 + (1 / 8) x^3 - 2 x^2 - (3 / 2) x + 7` subject to `-x^2 + 5 ≥ 0`
(`cdc.tex:282`). -/
noncomputable def univariatePop : PolyOptProblem 1 1 where
  obj := C (1 / 4) * X 0 ^ 4 + C (1 / 8) * X 0 ^ 3 - C 2 * X 0 ^ 2 - C (3 / 2) * X 0 + C 7
  con := fun _ ↦ -X 0 ^ 2 + C 5

/-- Closed-form scalar evaluation of `univariatePop.obj` at `x : ℝ`. -/
noncomputable def univariateObjVal (x : ℝ) : ℝ :=
  (1 / 4) * x ^ 4 + (1 / 8) * x ^ 3 - 2 * x ^ 2 - (3 / 2) * x + 7

@[simp, grind =]
theorem eval_univariatePop_obj (x : Fin 1 → ℝ) :
    eval x univariatePop.obj = univariateObjVal (x 0) := by
  simp [univariatePop, univariateObjVal]

@[simp, grind =]
theorem eval_univariatePop_con (i : Fin 1) (x : Fin 1 → ℝ) :
    eval x (univariatePop.con i) = -(x 0 ^ 2) + 5 := by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp [univariatePop]

theorem univariatePop_isFeasible_iff {x : Fin 1 → ℝ} :
    univariatePop.IsFeasible x ↔ x 0 ^ 2 ≤ 5 := by
  rw [PolyOptProblem.isFeasible_iff]
  refine ⟨fun h ↦ by have h0 := h 0; simp only [eval_univariatePop_con] at h0; linarith,
    fun h i ↦ by simp only [eval_univariatePop_con]; linarith⟩

private lemma uni_totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

/-- Half-degree ceiling of the univariate constraint `-x^2 + 5` is `1`. -/
theorem polyHalfDegree_univariatePop_con (i : Fin 1) :
    polyHalfDegree (univariatePop.con i) = 1 := by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  have hle : polyHalfDegree (univariatePop.con 0) ≤ 1 := by
    rw [polyHalfDegree_le_iff]; dsimp only [univariatePop]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    have hneg :
        (-(X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2).totalDegree ≤
          ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2).totalDegree := by
      rw [show -(X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2 =
        (-1 : ℝ) • ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2) by simp]
      exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) _
    exact hneg.trans ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
  have hge : 1 ≤ polyHalfDegree (univariatePop.con 0) := by
    have hcoeff : (univariatePop.con 0).coeff (Finsupp.single 0 2) = -1 := by
      dsimp only [univariatePop]
      rw [show -(X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2 + C 5 = C 5 - X 0 ^ 2 by ring,
        coeff_sub, coeff_C, X_pow_eq_monomial, coeff_monomial]
      have h0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
        simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
      simp [h0]
    have hmem : Finsupp.single 0 2 ∈ (univariatePop.con 0).support :=
      mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have htd : 2 ≤ (univariatePop.con 0).totalDegree := by
      simpa using MvPolynomial.le_totalDegree hmem
    rw [polyHalfDegree_def]; omega
  omega

/-- Minimum relaxation order `d^{\mathrm{min}} ≤ 2` for `univariatePop`. -/
theorem univariatePop_minOrder_le_two : univariatePop.minOrder ≤ 2 :=
  univariatePop.minOrder_le_iff.mpr fun i ↦ by rw [polyHalfDegree_univariatePop_con i]; omega

/-- Objective degree bound `univariatePop.obj.totalDegree ≤ 2 * 2`. -/
theorem univariatePop_obj_totalDegree_le_four : univariatePop.obj.totalDegree ≤ 2 * 2 := by
  dsimp only [univariatePop]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine uni_totalDegree_sub_le ?_
    ((MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp))
  refine uni_totalDegree_sub_le ?_
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_pow _ 4).trans (by simp))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_pow _ 3).trans (by simp))

/-- Canonical degree-`k` moment multi-index `(k)` in `BoundedDegreeIndex (Fin 1) 4` for `k < 5`. -/
noncomputable def uniMom4Idx (k : Fin 5) : BoundedDegreeIndex (Fin 1) 4 :=
  ⟨Finsupp.single 0 k.1, by simp [Nat.le_of_lt_succ k.2]⟩

/-- Canonical degree-`k` moment multi-index `(k)` in `BoundedDegreeIndex (Fin 1) 2` for `k < 3`. -/
noncomputable def uniMom2Idx (k : Fin 3) : BoundedDegreeIndex (Fin 1) 2 :=
  ⟨Finsupp.single 0 k.1, by simp [Nat.le_of_lt_succ k.2]⟩

/-- Canonical degree-`k` localizing multi-index `(k)` in
`BoundedDegreeIndex (Fin 1) (2 - polyHalfDegree (univariatePop.con 0))` for `k < 2`. -/
noncomputable def uniLoc1Idx (k : Fin 2) :
    BoundedDegreeIndex (Fin 1) (2 - polyHalfDegree (univariatePop.con 0)) :=
  ⟨Finsupp.single 0 k.1, by rw [polyHalfDegree_univariatePop_con 0]; simp [Nat.le_of_lt_succ k.2]⟩

private lemma fin1_finsupp_degree_eq (α : Fin 1 →₀ ℕ) : α.degree = α 0 := by
  change ∑ i ∈ α.support, α i = α 0
  rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
    Fin.sum_univ_one]

/-- Injectivity of `uniMom2Idx`. -/
theorem uniMom2Idx_injective : Function.Injective uniMom2Idx := by
  intro a b h
  have hval := congrArg (fun z : BoundedDegreeIndex (Fin 1) 2 ↦ z.1 0) h
  simp only [uniMom2Idx, Finsupp.single_eq_same] at hval
  exact Fin.ext hval

/-- Surjectivity of `uniMom2Idx`. -/
theorem uniMom2Idx_surjective : Function.Surjective uniMom2Idx := by
  rintro ⟨α, hα⟩
  have hle : α 0 ≤ 2 := by rw [← fin1_finsupp_degree_eq]; exact hα
  refine ⟨⟨α 0, Nat.lt_succ_of_le hle⟩, ?_⟩
  apply Subtype.ext; refine Finsupp.ext fun i ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp [uniMom2Idx]

/-- Equivalence between `Fin 3` and the degree-`≤ 2` univariate multi-indices. -/
noncomputable def uniMom2Equiv : Fin 3 ≃ BoundedDegreeIndex (Fin 1) 2 :=
  Equiv.ofBijective uniMom2Idx ⟨uniMom2Idx_injective, uniMom2Idx_surjective⟩

/-- Injectivity of `uniLoc1Idx`. -/
theorem uniLoc1Idx_injective : Function.Injective uniLoc1Idx := by
  intro a b h
  have hval := congrArg
    (fun z : BoundedDegreeIndex (Fin 1) (2 - polyHalfDegree (univariatePop.con 0)) ↦ z.1 0) h
  simp only [uniLoc1Idx, Finsupp.single_eq_same] at hval
  exact Fin.ext hval

/-- Surjectivity of `uniLoc1Idx`. -/
theorem uniLoc1Idx_surjective : Function.Surjective uniLoc1Idx := by
  rintro ⟨α, hα⟩
  have hle : α 0 ≤ 1 := by
    have hk := polyHalfDegree_univariatePop_con 0
    have hdeg : α.degree ≤ 2 - polyHalfDegree (univariatePop.con 0) := hα
    rw [hk, fin1_finsupp_degree_eq] at hdeg; omega
  refine ⟨⟨α 0, Nat.lt_succ_of_le hle⟩, ?_⟩
  apply Subtype.ext; refine Finsupp.ext fun i ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp [uniLoc1Idx]

/-- Equivalence between `Fin 2` and the degree-`≤ 1` univariate localizing multi-indices. -/
noncomputable def uniLoc1Equiv :
    Fin 2 ≃ BoundedDegreeIndex (Fin 1) (2 - polyHalfDegree (univariatePop.con 0)) :=
  Equiv.ofBijective uniLoc1Idx ⟨uniLoc1Idx_injective, uniLoc1Idx_surjective⟩

/-- Explicit `3 × 3` Hankel moment matrix `M_2(y)` in equation `(12)` (`cdc.tex:310-314`). -/
theorem lasserreMomentMatrix_univariate_two_submatrix (y : MomentVec 1 2) :
    (lasserreMomentMatrix y).submatrix uniMom2Equiv uniMom2Equiv =
      !![y (uniMom4Idx 0), y (uniMom4Idx 1), y (uniMom4Idx 2);
         y (uniMom4Idx 1), y (uniMom4Idx 2), y (uniMom4Idx 3);
         y (uniMom4Idx 2), y (uniMom4Idx 3), y (uniMom4Idx 4)] := by
  have heq : ∀ x : Fin 3, uniMom2Equiv x = uniMom2Idx x := fun _ ↦ rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, heq, lasserreMomentMatrix_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    congr 1 <;> apply Subtype.ext <;> refine Finsupp.ext fun k ↦ ?_ <;>
    have hk : k = 0 := Subsingleton.elim k 0 <;> subst hk <;>
    simp [uniMom2Idx, uniMom4Idx]

private lemma uni_loc_submatrix_entry (y : MomentVec 1 2) (a b : Fin 2)
    (c₁ c₂ : Fin 5) (hc₁ : c₁.1 = a.1 + b.1 + 2) (hc₂ : c₂.1 = a.1 + b.1) :
    (lasserreLocalizingMatrix univariatePop 2 0 y).submatrix uniLoc1Equiv uniLoc1Equiv a b =
      -y (uniMom4Idx c₁) + 5 * y (uniMom4Idx c₂) := by
  have hk0 : polyHalfDegree (univariatePop.con 0) = 1 := polyHalfDegree_univariatePop_con 0
  rw [Matrix.submatrix_apply]
  change lasserreLocalizingMatrix univariatePop 2 0 y (uniLoc1Idx a) (uniLoc1Idx b) = _
  rw [lasserreLocalizingMatrix_apply_of_le univariatePop (by omega) y]
  let g₁ : BoundedDegreeIndex (Fin 1) (2 * polyHalfDegree (univariatePop.con 0)) :=
    ⟨Finsupp.single 0 2, by rw [hk0]; simp⟩
  let g₀ : BoundedDegreeIndex (Fin 1) (2 * polyHalfDegree (univariatePop.con 0)) :=
    ⟨0, by simp⟩
  have hne : g₁ ≠ g₀ := fun h ↦ by
    have hv := congrArg (fun z : BoundedDegreeIndex (Fin 1) _ ↦ z.1 0) h
    simp [g₁, g₀] at hv
  have hcon_coeff : ∀ δ : Fin 1 →₀ ℕ,
      (univariatePop.con 0).coeff δ =
        -(if δ = Finsupp.single 0 2 then (1 : ℝ) else 0) +
          if δ = 0 then (5 : ℝ) else 0 := fun δ ↦ by
    dsimp only [univariatePop]
    rw [show -(X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2 + C 5 = C 5 - X 0 ^ 2 by ring,
      coeff_sub, coeff_C, X_pow_eq_monomial, coeff_monomial]
    by_cases h2 : δ = Finsupp.single 0 2 <;> by_cases h0 : δ = 0 <;>
      simp [h2, h0, eq_comm]
  refine (Finset.sum_eq_add g₁ g₀ hne ?_
    (fun h ↦ False.elim (h (Finset.mem_univ _)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
  · intro γ _ ⟨hγ1, hγ2⟩
    rw [hcon_coeff]
    have hne2 : γ.1 ≠ Finsupp.single 0 2 := fun h ↦ hγ1 <| Subtype.ext h
    have hne0 : γ.1 ≠ 0 := fun h ↦ hγ2 <| Subtype.ext h
    simp [hne2, hne0]
  · have hc1_val : (univariatePop.con 0).coeff g₁.1 = -1 := by
      rw [hcon_coeff]
      have hne0 : g₁.1 ≠ 0 := fun h ↦ by
        have hv := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp [g₁] at hv
      simp [g₁, hne0]
    have hc2_val : (univariatePop.con 0).coeff g₀.1 = 5 := by
      rw [hcon_coeff]
      have hne2 : g₀.1 ≠ Finsupp.single 0 2 := fun h ↦ by
        have hv := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp [g₀] at hv
      simp [g₀, hne2]
    have hidx1 : (⟨(uniLoc1Idx a).1 + (uniLoc1Idx b).1 + g₁.1,
        by rw [map_add, map_add]; have := (uniLoc1Idx a).2; have := (uniLoc1Idx b).2
           have := g₁.2; omega⟩ : BoundedDegreeIndex (Fin 1) 4) =
        uniMom4Idx c₁ := Subtype.ext <| Finsupp.ext fun k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp [uniLoc1Idx, g₁, uniMom4Idx]; omega
    have hidx2 : (⟨(uniLoc1Idx a).1 + (uniLoc1Idx b).1 + g₀.1,
        by rw [map_add, map_add]; have := (uniLoc1Idx a).2; have := (uniLoc1Idx b).2
           have := g₀.2; omega⟩ : BoundedDegreeIndex (Fin 1) 4) =
        uniMom4Idx c₂ := Subtype.ext <| Finsupp.ext fun k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp [uniLoc1Idx, g₀, uniMom4Idx]; omega
    rw [hc1_val, hc2_val, hidx1, hidx2]; ring

/-- Explicit `2 × 2` localizing matrix `M_1(g y)` in equation `(12)` (`cdc.tex:315-318`). -/
theorem lasserreLocalizingMatrix_univariate_two_submatrix (y : MomentVec 1 2) :
    (lasserreLocalizingMatrix univariatePop 2 0 y).submatrix uniLoc1Equiv uniLoc1Equiv =
      !![-y (uniMom4Idx 2) + 5 * y (uniMom4Idx 0), -y (uniMom4Idx 3) + 5 * y (uniMom4Idx 1);
         -y (uniMom4Idx 3) + 5 * y (uniMom4Idx 1), -y (uniMom4Idx 4) + 5 * y (uniMom4Idx 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact uni_loc_submatrix_entry y 0 0 2 0 rfl rfl
  · exact uni_loc_submatrix_entry y 0 1 3 1 rfl rfl
  · exact uni_loc_submatrix_entry y 1 0 3 1 rfl rfl
  · exact uni_loc_submatrix_entry y 1 1 4 2 rfl rfl

private lemma principalMinor_pair_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3} (hab : a ≠ b) :
    M.principalMinor {a, b} = M a a * M b b - M a b * M b a := by
  let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
    { toFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x ↦ if x.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := by
        rintro ⟨x, hx⟩; apply Subtype.ext; dsimp only
        rcases Finset.mem_insert.mp hx with h | h
        · simp [h]
        · have hxb : x = b := Finset.mem_singleton.mp h; simp [hxb, hab.symm] }
  rw [Matrix.principalMinor_def, ← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
  simp [e]

private lemma vecCons3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- **Explicit 11-Inequality Determinant Relaxation (`\eqref{eq:non-convex2}`, `cdc.tex:386-402`)**:
`IsLasserreDetFeasible univariatePop 2 y` holds if and only if `y_0 = 1` and all `7` principal
minors of `M_2(y)` and `3` principal minors of `M_1(g y)` are nonnegative. -/
theorem isLasserreDetFeasible_univariatePop_two_iff (y : MomentVec 1 2) :
    IsLasserreDetFeasible univariatePop 2 y ↔
      let y₀ := y (uniMom4Idx 0)
      let y₁ := y (uniMom4Idx 1)
      let y₂ := y (uniMom4Idx 2)
      let y₃ := y (uniMom4Idx 3)
      let y₄ := y (uniMom4Idx 4)
      y₀ = 1 ∧
      0 ≤ y₀ ∧ 0 ≤ y₂ ∧ 0 ≤ y₄ ∧
      0 ≤ y₀ * y₂ - y₁ ^ 2 ∧
      0 ≤ y₀ * y₄ - y₂ ^ 2 ∧
      0 ≤ y₂ * y₄ - y₃ ^ 2 ∧
      0 ≤ y₀ * (y₂ * y₄ - y₃ ^ 2) - y₁ * (y₁ * y₄ - y₃ * y₂) + y₂ * (y₁ * y₃ - y₂ ^ 2) ∧
      0 ≤ -y₂ + 5 * y₀ ∧
      0 ≤ -y₄ + 5 * y₂ ∧
      0 ≤ (-y₂ + 5 * y₀) * (-y₄ + 5 * y₂) - (-y₃ + 5 * y₁) ^ 2 := by
  dsimp only
  have hy0_eq : y (zeroMomentIdx 1 2) = y (uniMom4Idx 0) := by
    congr 1; apply Subtype.ext; refine Finsupp.ext fun k ↦ ?_
    have hk : k = 0 := Subsingleton.elim k 0; subst hk
    simp [uniMom4Idx]
  rw [isLasserreDetFeasible_iff, hy0_eq, Fin.forall_fin_one]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hmom, hloc⟩
    have hm_sub : ∀ S : Finset (Fin 3), S.Nonempty →
        0 ≤ ((lasserreMomentMatrix y).submatrix uniMom2Equiv uniMom2Equiv).principalMinor S := by
      intro S hS
      change 0 ≤ ((lasserreMomentMatrix y).submatrix
        uniMom2Equiv.toEmbedding uniMom2Equiv.toEmbedding).principalMinor S
      rw [Matrix.principalMinor_submatrix]
      exact hmom _ hS.map
    have hl_sub : ∀ S : Finset (Fin 2), S.Nonempty →
        0 ≤ ((lasserreLocalizingMatrix univariatePop 2 0 y).submatrix
          uniLoc1Equiv uniLoc1Equiv).principalMinor S := by
      intro S hS
      change 0 ≤ ((lasserreLocalizingMatrix univariatePop 2 0 y).submatrix
        uniLoc1Equiv.toEmbedding uniLoc1Equiv.toEmbedding).principalMinor S
      rw [Matrix.principalMinor_submatrix]
      exact hloc _ hS.map
    have h0 := hm_sub {0} (Finset.singleton_nonempty _)
    have h1 := hm_sub {1} (Finset.singleton_nonempty _)
    have h2 := hm_sub {2} (Finset.singleton_nonempty _)
    have h01 := hm_sub {0, 1} (Finset.insert_nonempty _ _)
    have h02 := hm_sub {0, 2} (Finset.insert_nonempty _ _)
    have h12 := hm_sub {1, 2} (Finset.insert_nonempty _ _)
    have h012 := hm_sub Finset.univ Finset.univ_nonempty
    have hl0 := hl_sub {0} (Finset.singleton_nonempty _)
    have hl1 := hl_sub {1} (Finset.singleton_nonempty _)
    have hl01 := hl_sub Finset.univ Finset.univ_nonempty
    rw [lasserreMomentMatrix_univariate_two_submatrix] at h0 h1 h2 h01 h02 h12 h012
    rw [lasserreLocalizingMatrix_univariate_two_submatrix] at hl0 hl1 hl01
    rw [Matrix.principalMinor_singleton] at h0 h1 h2 hl0 hl1
    rw [principalMinor_pair_fin3 _ (by decide : (0 : Fin 3) ≠ 1)] at h01
    rw [principalMinor_pair_fin3 _ (by decide : (0 : Fin 3) ≠ 2)] at h02
    rw [principalMinor_pair_fin3 _ (by decide : (1 : Fin 3) ≠ 2)] at h12
    rw [Matrix.principalMinor_univ, Matrix.det_fin_three] at h012
    rw [Matrix.principalMinor_univ, Matrix.det_fin_two] at hl01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vecCons3_two]
      at h0 h1 h2 h01 h02 h12 h012 hl0 hl1 hl01
    refine ⟨h0, h1, h2, by linarith, by linarith, by linarith, by linarith,
      hl0, hl1, by linarith⟩
  · rintro ⟨h0, h2, h4, h01, h02, h12, h012, hl0, hl1, hl01⟩
    refine ⟨fun I hI ↦ ?_, fun J hJ ↦ ?_⟩
    · have hmap : (I.preimage uniMom2Equiv uniMom2Equiv.injective.injOn).map
          uniMom2Equiv.toEmbedding = I := by ext x; simp
      rw [← hmap, ← Matrix.principalMinor_submatrix]
      change 0 ≤ ((lasserreMomentMatrix y).submatrix uniMom2Equiv uniMom2Equiv).principalMinor _
      rw [lasserreMomentMatrix_univariate_two_submatrix]
      have hS_ne : (I.preimage uniMom2Equiv uniMom2Equiv.injective.injOn).Nonempty := by
        obtain ⟨x, hx⟩ := hI
        exact ⟨uniMom2Equiv.symm x, Finset.mem_preimage.mpr (by simpa using hx)⟩
      generalize I.preimage uniMom2Equiv uniMom2Equiv.injective.injOn = S at hS_ne ⊢
      by_cases h0m : (0 : Fin 3) ∈ S <;> by_cases h1m : (1 : Fin 3) ∈ S <;>
        by_cases h2m : (2 : Fin 3) ∈ S
      · have hS_eq : S = Finset.univ := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, Matrix.principalMinor_univ, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          vecCons3_two]; linarith
      · have hS_eq : S = {0, 1} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, principalMinor_pair_fin3 _ (by decide : (0 : Fin 3) ≠ 1)]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · have hS_eq : S = {0, 2} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, principalMinor_pair_fin3 _ (by decide : (0 : Fin 3) ≠ 2)]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, vecCons3_two]; linarith
      · have hS_eq : S = {0} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, Matrix.principalMinor_singleton]; exact h0
      · have hS_eq : S = {1, 2} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, principalMinor_pair_fin3 _ (by decide : (1 : Fin 3) ≠ 2)]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          vecCons3_two]; linarith
      · have hS_eq : S = {1} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, Matrix.principalMinor_singleton]; exact h2
      · have hS_eq : S = {2} := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        rw [hS_eq, Matrix.principalMinor_singleton]; exact h4
      · have hS_eq : S = ∅ := by ext x; fin_cases x <;> simp [h0m, h1m, h2m]
        simp [hS_eq] at hS_ne
    · have hmap : (J.preimage uniLoc1Equiv uniLoc1Equiv.injective.injOn).map
          uniLoc1Equiv.toEmbedding = J := by ext x; simp
      rw [← hmap, ← Matrix.principalMinor_submatrix]
      change 0 ≤ ((lasserreLocalizingMatrix univariatePop 2 0 y).submatrix
        uniLoc1Equiv uniLoc1Equiv).principalMinor _
      rw [lasserreLocalizingMatrix_univariate_two_submatrix]
      have hS_ne : (J.preimage uniLoc1Equiv uniLoc1Equiv.injective.injOn).Nonempty := by
        obtain ⟨x, hx⟩ := hJ
        exact ⟨uniLoc1Equiv.symm x, Finset.mem_preimage.mpr (by simpa using hx)⟩
      generalize J.preimage uniLoc1Equiv uniLoc1Equiv.injective.injOn = S at hS_ne ⊢
      by_cases h0m : (0 : Fin 2) ∈ S <;> by_cases h1m : (1 : Fin 2) ∈ S
      · have hS_eq : S = Finset.univ := by ext x; fin_cases x <;> simp [h0m, h1m]
        rw [hS_eq, Matrix.principalMinor_univ, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · have hS_eq : S = {0} := by ext x; fin_cases x <;> simp [h0m, h1m]
        rw [hS_eq, Matrix.principalMinor_singleton]; exact hl0
      · have hS_eq : S = {1} := by ext x; fin_cases x <;> simp [h0m, h1m]
        rw [hS_eq, Matrix.principalMinor_singleton]; exact hl1
      · have hS_eq : S = ∅ := by ext x; fin_cases x <;> simp [h0m, h1m]
        simp [hS_eq] at hS_ne

/-! ### 2. Printed Equation (16) Discrepancy & Exact Order-2 Global Certificate at `x = 2` -/

/-- The 5 stationarity equations printed in equation `(16)` of `cdc.tex:457-474` (which omit
`-5 λ_{1,{1}} + 5 (y_4 - 5 y_2) λ_{1,{1,2}}` in the `y_0`-equation and print `+ 2 y_2^2 λ_{0,{1,3}}`
instead of `+ 2 y_2 λ_{0,{1,3}}` in the `y_2`-equation). -/
def PrintedUniEq16Stationarity (y : MomentVec 1 2) (μ : DetKKTMultipliers univariatePop 2) :
    Prop :=
  let y₀ := y (uniMom4Idx 0)
  let y₁ := y (uniMom4Idx 1)
  let y₂ := y (uniMom4Idx 2)
  let y₃ := y (uniMom4Idx 3)
  let y₄ := y (uniMom4Idx 4)
  let l01 := μ.lamMom {uniMom2Idx 0}
  let l02 := μ.lamMom {uniMom2Idx 1}
  let l03 := μ.lamMom {uniMom2Idx 2}
  let l012 := μ.lamMom {uniMom2Idx 0, uniMom2Idx 1}
  let l013 := μ.lamMom {uniMom2Idx 0, uniMom2Idx 2}
  let l023 := μ.lamMom {uniMom2Idx 1, uniMom2Idx 2}
  let l0123 := μ.lamMom {uniMom2Idx 0, uniMom2Idx 1, uniMom2Idx 2}
  let l11 := μ.lamLoc 0 {uniLoc1Idx 0}
  let l12 := μ.lamLoc 0 {uniLoc1Idx 1}
  let l112 := μ.lamLoc 0 {uniLoc1Idx 0, uniLoc1Idx 1}
  7 - μ.lamEq - l01 - y₂ * l012 - y₄ * l013 - (y₂ * y₄ - y₃ ^ 2) * l0123 = 0 ∧
  -(3 / 2) + 2 * y₁ * l012 - (-2 * y₁ * y₄ + 2 * y₃ * y₂) * l0123 +
    10 * (-y₃ + 5 * y₁) * l112 = 0 ∧
  -2 - l02 - y₀ * l012 + 2 * y₂ ^ 2 * l013 - y₄ * l023 +
    (-y₀ * y₄ - y₁ * y₃ - y₁ * y₃ + 3 * y₂ ^ 2) * l0123 + l11 - 5 * l12 +
    (-y₄ + 10 * y₂ - 25 * y₀) * l112 = 0 ∧
  1 / 8 + 2 * y₃ * l023 - (-2 * y₀ * y₃ + 2 * y₁ * y₂) * l0123 - (-2 * y₃ + 10 * y₁) * l112 = 0 ∧
  1 / 4 - l03 - y₀ * l013 - y₂ * l023 - (y₀ * y₂ - y₁ ^ 2) * l0123 + l12 +
    (-y₂ + 5 * y₀) * l112 = 0

private lemma uni_ne_m0_m1 : uniMom2Idx 0 ≠ uniMom2Idx 1 := fun h ↦
  absurd (uniMom2Idx_injective h) (by decide)

private lemma uni_ne_m0_m2 : uniMom2Idx 0 ≠ uniMom2Idx 2 := fun h ↦
  absurd (uniMom2Idx_injective h) (by decide)

private lemma uni_ne_l0_l1 : uniLoc1Idx 0 ≠ uniLoc1Idx 1 := fun h ↦
  absurd (uniLoc1Idx_injective h) (by decide)

private lemma uni_pair_ne_01_02 :
    ({uniMom2Idx 0, uniMom2Idx 1} : Finset _) ≠ {uniMom2Idx 0, uniMom2Idx 2} := fun h ↦ by
  have hmem : uniMom2Idx 1 ∈ ({uniMom2Idx 0, uniMom2Idx 2} : Finset _) := h ▸ by simp
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact uni_ne_m0_m1 h1.symm
  · exact absurd (uniMom2Idx_injective (Finset.mem_singleton.mp h2)) (by decide)

/-- Exact 4-multiplier order-`2` linear KKT dual bundle certifying global optimality of
`xHat = ![2]` for `univariatePop`: `λ = 1`, `λ_{0,{1,2}} = 7 / 32`, `λ_{0,{1,3}} = 9 / 32`, and
`λ_{1,{1,2}} = 1 / 32`. -/
noncomputable def univariateCertMultipliers : DetKKTMultipliers univariatePop 2 where
  lamEq := 1
  lamMom I :=
    if I = {uniMom2Idx 0, uniMom2Idx 1} then 7 / 32
    else if I = {uniMom2Idx 0, uniMom2Idx 2} then 9 / 32
    else 0
  lamLoc _ J :=
    if J = {uniLoc1Idx 0, uniLoc1Idx 1} then 1 / 32
    else 0

/-- **Order-2 Linear KKT Certification at `x = 2` (`Table I`)**: `univariateCertMultipliers`
satisfies `SatisfiesLinearDetKKT univariatePop 2 ![2] univariateCertMultipliers`. -/
theorem satisfiesLinearDetKKT_univariateCertMultipliers :
    SatisfiesLinearDetKKT univariatePop 2 ![2] univariateCertMultipliers := by
  let S₀ : Finset (Finset (BoundedDegreeIndex (Fin 1) 2)) :=
    {{uniMom2Idx 0, uniMom2Idx 1}, {uniMom2Idx 0, uniMom2Idx 2}}
  let S : ∀ i : Fin 1,
      Finset (Finset (BoundedDegreeIndex (Fin 1) (2 - polyHalfDegree (univariatePop.con i)))) :=
    fun _ ↦ {{uniLoc1Idx 0, uniLoc1Idx 1}}
  refine satisfiesLinearDetKKT_of_poly_eq univariatePop_obj_totalDegree_le_four ![2]
    univariateCertMultipliers S₀ ?_ ?_ S ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> exact Finset.insert_nonempty _ _
  · intro I _ hnot
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [univariateCertMultipliers, hnot.1, hnot.2]
  · intro i J hJ; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Finset.mem_singleton.mp hJ]; exact Finset.insert_nonempty _ _
  · intro i J _ hnot; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hne : J ≠ {uniLoc1Idx 0, uniLoc1Idx 1} := fun h ↦ hnot (Finset.mem_singleton.mpr h)
    simp [univariateCertMultipliers, hne]
  · have hS₀_sum :
        (∑ I ∈ S₀, univariateCertMultipliers.lamMom I • momCofactorPoly 2 ![2] I) =
          (7 / 32 : ℝ) • momCofactorPoly 2 ![2] {uniMom2Idx 0, uniMom2Idx 1} +
          (9 / 32 : ℝ) • momCofactorPoly 2 ![2] {uniMom2Idx 0, uniMom2Idx 2} := by
      dsimp only [S₀]; rw [Finset.sum_pair uni_pair_ne_01_02]
      simp [univariateCertMultipliers, uni_pair_ne_01_02.symm]
    have hS_sum :
        (∑ i : Fin 1, ∑ J ∈ S i,
          univariateCertMultipliers.lamLoc i J • locCofactorPoly univariatePop 2 i ![2] J) =
          (1 / 32 : ℝ) •
            locCofactorPoly univariatePop 2 0 ![2] {uniLoc1Idx 0, uniLoc1Idx 1} := by
      rw [Fin.sum_univ_one]; dsimp only [S]
      rw [Finset.sum_singleton]; simp [univariateCertMultipliers]
    have hk0 : polyHalfDegree (univariatePop.con 0) ≤ 2 := by
      rw [polyHalfDegree_univariatePop_con 0]; omega
    rw [hS₀_sum, hS_sum,
      momCofactorPoly_pair ![2] uni_ne_m0_m1,
      momCofactorPoly_pair ![2] uni_ne_m0_m2,
      locCofactorPoly_pair univariatePop hk0 ![2] uni_ne_l0_l1]
    have hvm0 : monomialVec 2 ![2] (uniMom2Idx 0) = 1 := by simp [monomialVec_apply, uniMom2Idx]
    have hvm1 : monomialVec 2 ![2] (uniMom2Idx 1) = 2 := by
      simp [monomialVec_apply, uniMom2Idx]
    have hvm2 : monomialVec 2 ![2] (uniMom2Idx 2) = 4 := by
      simp [monomialVec_apply, uniMom2Idx]; norm_num
    have hvl0 : monomialVec (2 - polyHalfDegree (univariatePop.con 0)) ![2] (uniLoc1Idx 0) = 1 := by
      simp [monomialVec_apply, uniLoc1Idx]
    have hvl1 : monomialVec (2 - polyHalfDegree (univariatePop.con 0)) ![2] (uniLoc1Idx 1) = 2 := by
      simp [monomialVec_apply, uniLoc1Idx]
    have hmm0 : (monomial (uniMom2Idx 0).1 (1 : ℝ)) = 1 := by simp [uniMom2Idx]
    have hmm1 : (monomial (uniMom2Idx 1).1 (1 : ℝ)) = X 0 := by simp [uniMom2Idx, X]
    have hmm2 : (monomial (uniMom2Idx 2).1 (1 : ℝ)) = X 0 ^ 2 := by
      simp [uniMom2Idx, X_pow_eq_monomial]
    have hml0 : (monomial (uniLoc1Idx 0).1 (1 : ℝ)) = 1 := by simp [uniLoc1Idx]
    have hml1 : (monomial (uniLoc1Idx 1).1 (1 : ℝ)) = X 0 := by simp [uniLoc1Idx, X]
    have hev0 : eval (![2] : Fin 1 → ℝ) (univariatePop.con 0) = 1 := by
      simp [eval_univariatePop_con]; norm_num
    rw [hvm0, hvm1, hvm2, hvl0, hvl1, hmm0, hmm1, hmm2, hml0, hml1, hev0]
    dsimp only [univariateCertMultipliers, univariatePop]
    simp only [smul_eq_C_mul, map_one, map_ofNat]
    ring_nf
    have hc2 : (2 : MvPolynomial (Fin 1) ℝ) = C 2 := map_ofNat C 2
    have hc4 : (4 : MvPolynomial (Fin 1) ℝ) = C 4 := map_ofNat C 4
    have hc6 : (6 : MvPolynomial (Fin 1) ℝ) = C 6 := map_ofNat C 6
    have hc8 : (8 : MvPolynomial (Fin 1) ℝ) = C 8 := map_ofNat C 8
    have hc16 : (16 : MvPolynomial (Fin 1) ℝ) = C 16 := map_ofNat C 16
    have hc20 : (20 : MvPolynomial (Fin 1) ℝ) = C 20 := map_ofNat C 20
    rw [hc2, hc4, hc6, hc8, hc16, hc20]
    simp only [mul_assoc, ← map_mul]
    norm_num
    have h4 : (C (9 / 32) - C (1 / 32) : MvPolynomial (Fin 1) ℝ) = C (1 / 4) := by
      rw [← map_sub]; norm_num
    have h2 : (C (7 / 32) + C (1 / 32) - C (9 / 4) : MvPolynomial (Fin 1) ℝ) = -C 2 := by
      rw [← map_add, ← map_sub, ← map_neg]; norm_num
    have h1 : (-C (7 / 8) - C (5 / 8) : MvPolynomial (Fin 1) ℝ) = -C (3 / 2) := by
      rw [← map_neg, ← map_sub]; norm_num
    have h0 : (C (7 / 8) + C (9 / 2) + C (5 / 8) : MvPolynomial (Fin 1) ℝ) = C 6 := by
      rw [← map_add, ← map_add]; norm_num
    linear_combination -X 0 ^ 4 * h4 - X 0 ^ 2 * h2 - X 0 * h1 - h0
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> simp [univariateCertMultipliers, uni_pair_ne_01_02.symm] <;>
      norm_num
  · intro i J hJ; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [Finset.mem_singleton.mp hJ]; simp [univariateCertMultipliers]
  · intro α hα
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hα
    exfalso; rcases hα with h | h
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair uni_ne_m0_m1] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair uni_ne_m0_m2] at hc; omega
  · intro i α hα; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hc := congrArg Finset.card (Finset.mem_singleton.mp hα)
    rw [Finset.card_singleton, Finset.card_pair uni_ne_l0_l1] at hc; omega

/-- **Printed Equation (16) Discrepancy Counterexample (`cdc.tex:460, 464`)**: at the global
minimizer `x = 2` (`\hat{y} = (1, 2, 4, 8, 16)`), the true linear KKT multiplier bundle
`univariateCertMultipliers` violates the printed stationarity system `PrintedUniEq16Stationarity`
(specifically, the first printed equation gives `7 - 1 - 4 * (7 / 32) - 16 * (9 / 32) = 5 / 8 ≠ 0`
because it omits `5 (y_4 - 5 y_2) λ_{1,{1,2}} = -5 / 8`). -/
theorem not_printedUniEq16Stationarity_univariateCertMultipliers :
    ¬ PrintedUniEq16Stationarity (candidateMomentVec 2 ![2]) univariateCertMultipliers := by
  intro ⟨heq0, _⟩
  have hy2 : candidateMomentVec 2 ![2] (uniMom4Idx 2) = 4 := by
    simp [candidateMomentVec_apply, uniMom4Idx]; norm_num
  have hy3 : candidateMomentVec 2 ![2] (uniMom4Idx 3) = 8 := by
    simp [candidateMomentVec_apply, uniMom4Idx]; norm_num
  have hy4 : candidateMomentVec 2 ![2] (uniMom4Idx 4) = 16 := by
    simp [candidateMomentVec_apply, uniMom4Idx]; norm_num
  have hl01 : univariateCertMultipliers.lamMom {uniMom2Idx 0} = 0 := by
    have h1 : ({uniMom2Idx 0} : Finset _) ≠ {uniMom2Idx 0, uniMom2Idx 1} := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair uni_ne_m0_m1] at hc; omega
    have h2 : ({uniMom2Idx 0} : Finset _) ≠ {uniMom2Idx 0, uniMom2Idx 2} := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair uni_ne_m0_m2] at hc; omega
    simp [univariateCertMultipliers, h1, h2]
  have hl012 : univariateCertMultipliers.lamMom {uniMom2Idx 0, uniMom2Idx 1} = 7 / 32 := by
    simp [univariateCertMultipliers]
  have hl013 : univariateCertMultipliers.lamMom {uniMom2Idx 0, uniMom2Idx 2} = 9 / 32 := by
    simp [univariateCertMultipliers, uni_pair_ne_01_02.symm]
  have hl0123 :
      univariateCertMultipliers.lamMom {uniMom2Idx 0, uniMom2Idx 1, uniMom2Idx 2} = 0 := by
    have h1 : ({uniMom2Idx 0, uniMom2Idx 1, uniMom2Idx 2} : Finset _) ≠
        {uniMom2Idx 0, uniMom2Idx 1} := fun h ↦ by
      have hmem : uniMom2Idx 2 ∈ ({uniMom2Idx 0, uniMom2Idx 1} : Finset _) := h ▸ by simp
      rcases Finset.mem_insert.mp hmem with h' | h'
      · exact uni_ne_m0_m2 h'.symm
      · exact absurd (uniMom2Idx_injective (Finset.mem_singleton.mp h')) (by decide)
    have h2 : ({uniMom2Idx 0, uniMom2Idx 1, uniMom2Idx 2} : Finset _) ≠
        {uniMom2Idx 0, uniMom2Idx 2} := fun h ↦ by
      have hmem : uniMom2Idx 1 ∈ ({uniMom2Idx 0, uniMom2Idx 2} : Finset _) := h ▸ by simp
      rcases Finset.mem_insert.mp hmem with h' | h'
      · exact uni_ne_m0_m1 h'.symm
      · exact absurd (uniMom2Idx_injective (Finset.mem_singleton.mp h')) (by decide)
    simp [univariateCertMultipliers, h1, h2]
  have hlam : univariateCertMultipliers.lamEq = 1 := rfl
  rw [hy2, hy3, hy4, hlam, hl01, hl012, hl013, hl0123] at heq0
  norm_num at heq0

/-- **Global Optimality of `x = 2` (`Table I`)**: certified by `univariateCertMultipliers` at
relaxation order `d = 2`. -/
theorem univariateGlobalMin_isGlobalMin : univariatePop.IsGlobalMin ![2] :=
  isGlobalMin_of_satisfiesLinearDetKKT
    (univariatePop_isFeasible_iff.mpr (by norm_num))
    univariatePop_minOrder_le_two
    univariatePop_obj_totalDegree_le_four
    satisfiesLinearDetKKT_univariateCertMultipliers

/-! ### 3. Local Minimizer at `x = -2` & Linear KKT Infeasibility (`Table I`) -/

/-- `x = -2` is feasible for `univariatePop` (`-(-2)^2 + 5 = 1 ≥ 0`). -/
theorem univariateLocalMin_isFeasible : univariatePop.IsFeasible ![-2] :=
  univariatePop_isFeasible_iff.mpr (by norm_num)

/-- `x = -2` is a strict local minimizer of `univariatePop` with objective value `5`
(`cdc.tex:280`, Table I). -/
theorem univariateLocalMin_isLocalMin : univariatePop.IsLocalMin ![-2] := by
  refine ⟨univariateLocalMin_isFeasible, ?_⟩
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds ![-2] (by norm_num : (0 : ℝ) < 1)) ?_
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)] at hx
  have hx0 : |x 0 - (-2)| < 1 := by simpa [Real.norm_eq_abs] using hx 0
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx0
  dsimp only
  rw [eval_univariatePop_obj, eval_univariatePop_obj]
  simp only [Matrix.cons_val_zero, univariateObjVal]
  have hfact :
      (1 / 4) * x 0 ^ 4 + (1 / 8) * x 0 ^ 3 - 2 * x 0 ^ 2 - (3 / 2) * x 0 + 7 -
        ((1 / 4) * (-2 : ℝ) ^ 4 + (1 / 8) * (-2 : ℝ) ^ 3 - 2 * (-2 : ℝ) ^ 2 -
          (3 / 2) * (-2 : ℝ) + 7) =
        (1 / 8) * (x 0 + 2) ^ 2 * (2 * x 0 ^ 2 - 7 * x 0 + 4) := by ring
  have hquad_pos : 0 < 2 * x 0 ^ 2 - 7 * x 0 + 4 := by nlinarith
  have hnonneg : 0 ≤ (1 / 8) * (x 0 + 2) ^ 2 * (2 * x 0 ^ 2 - 7 * x 0 + 4) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hquad_pos.le
  linarith

/-- `x = -2` is not a global minimizer of `univariatePop` since `f(2) = 1 < 5 = f(-2)`. -/
theorem univariateLocalMin_not_isGlobalMin : ¬ univariatePop.IsGlobalMin ![-2] := by
  intro hglob
  have hle := hglob.eval_le (univariatePop_isFeasible_iff.mpr (by norm_num) :
    univariatePop.IsFeasible ![2])
  rw [eval_univariatePop_obj, eval_univariatePop_obj] at hle
  simp only [Matrix.cons_val_zero, univariateObjVal] at hle
  norm_num at hle

/-- For every relaxation order `d ≥ 2`, the order-`d` linear determinant KKT system is
infeasible at `x = -2` (`Table I`). -/
theorem not_satisfiesLinearDetKKT_univariateLocalMin (d : ℕ) (hd : 2 ≤ d)
    (μ : DetKKTMultipliers univariatePop d) :
    ¬ SatisfiesLinearDetKKT univariatePop d ![-2] μ := by
  intro hKKT
  have hd_min : univariatePop.minOrder ≤ d := univariatePop_minOrder_le_two.trans hd
  have hdeg : univariatePop.obj.totalDegree ≤ 2 * d :=
    univariatePop_obj_totalDegree_le_four.trans (by omega)
  exact univariateLocalMin_not_isGlobalMin
    (isGlobalMin_of_satisfiesLinearDetKKT univariateLocalMin_isFeasible hd_min hdeg hKKT)

end Papers.arxiv_2101_00621
