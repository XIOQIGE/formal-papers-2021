module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2104_06675.NuclearNormLMO
public import Papers.arxiv_2104_06675.PolytopeLMO

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Polynomial Regression and Nuclear-Norm Matrix Completion Applications

Formalizes the constrained convex application problems and Frank–Wolfe guarantees in Sections 4.1
and 4.2 of Besançon, Carderera, and Pokutta (*FrankWolfe.jl*,
`main.tex`):

1. **Polynomial Regression via $\ell_1$-Constrained Least Squares (Section 4.1, Equation (2))**:
   - Multivariate monomial library `{a : Fin n → ℕ | ∑ j, a j ≤ d}` with exact basis dimension
     `(n + d).choose d` (`card_monomialExponents_eq`, e.g., `(15 + 4).choose 4 = 3876` for `n = 15`,
     `d = 4`), monomial evaluation `monomialEval a x = ∏ j, (x j) ^ (a j)`, and polynomial feature
     design matrix `polyDesignMatrix`.
   - Least-squares objective `polyRegObj A y c = ‖y - A.toEuclideanLin c‖ ^ 2` with exact gradient
     `polyRegGrad A y c = (2 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin c - y)`, convexity,
     `2 * ‖A‖₂ ^ 2`-Lipschitz gradient smoothness, attainment of global minima on
     `Optimization.l1Ball r`, and sparse Frank–Wolfe trajectory convergence via `l1BallLMO` where
     iterates initialized at `0` have at most `t` nonzero entries at step `t`.
2. **Low-Rank Matrix Completion over the Nuclear-Norm Ball (Section 4.2, Equation (3))**:
   - Observed-entry mask `I : Finset (Fin m × Fin n)` and masked least-squares objective
     `matrixCompObj I Y X = ∑ p ∈ I, (X p.1 p.2 - Y p.1 p.2) ^ 2`.
   - Exact Frobenius gradient `matrixCompGrad I Y X` (`2 * (X_{i,j} - Y_{i,j})` for `(i, j) ∈ I`
     and `0` outside `I`), convexity, sharp `2`-Lipschitz gradient smoothness, global minimum
     attainment on `nuclearNormBall m n τ`, and low-rank Frank–Wolfe trajectory convergence via
     `nuclearNormLMO` with `(Xseq t).rank ≤ t` from `Xseq 0 = 0`.

## Main declarations

- `Papers.arxiv_2104_06675.monomialExponents`, `Papers.arxiv_2104_06675.card_monomialExponents_eq`,
  `Papers.arxiv_2104_06675.card_monomialExponents_fifteen_four`,
  `Papers.arxiv_2104_06675.monomialEval`, `Papers.arxiv_2104_06675.polyDesignMatrix`.
- `Papers.arxiv_2104_06675.polyRegObj`, `Papers.arxiv_2104_06675.polyRegGrad`,
  `Papers.arxiv_2104_06675.hasFDerivAt_polyRegObj`, `Papers.arxiv_2104_06675.convexOn_polyRegObj`,
  `Papers.arxiv_2104_06675.hasLipschitzGrad_polyRegObj`,
  `Papers.arxiv_2104_06675.exists_isMinOn_polyRegObj_l1Ball`,
  `Papers.arxiv_2104_06675.polyRegIterates`,
  `Papers.arxiv_2104_06675.sub_le_and_card_support_le_polyRegIterates`.
- `Papers.arxiv_2104_06675.matrixCompMask`, `Papers.arxiv_2104_06675.matrixCompObj`,
  `Papers.arxiv_2104_06675.matrixCompGrad`, `Papers.arxiv_2104_06675.hasFDerivAt_matrixCompObj`,
  `Papers.arxiv_2104_06675.convexOn_matrixCompObj`,
  `Papers.arxiv_2104_06675.hasLipschitzGrad_matrixCompObj`,
  `Papers.arxiv_2104_06675.exists_isMinOn_matrixCompObj_nuclearNormBall`,
  `Papers.arxiv_2104_06675.matrixCompIterates`,
  `Papers.arxiv_2104_06675.sub_le_and_rank_le_matrixCompIterates`.

## Source correspondence

- Section 4.1, Equation (2) (`main.tex`, lines 339–382):
  `monomialExponents`, `card_monomialExponents_eq`, `card_monomialExponents_fifteen_four`,
  `monomialEval`, `polyDesignMatrix`, `polyRegObj`, `polyRegGrad`, `convexOn_polyRegObj`,
  `hasLipschitzGrad_polyRegObj`, `exists_isMinOn_polyRegObj_l1Ball`,
  `sub_le_and_card_support_le_polyRegIterates`.
- Section 4.2, Equation (3) (`main.tex`, lines 406–455):
  `matrixCompObj`, `matrixCompGrad`, `convexOn_matrixCompObj`, `hasLipschitzGrad_matrixCompObj`,
  `exists_isMinOn_matrixCompObj_nuclearNormBall`, `sub_le_and_rank_le_matrixCompIterates`.
-/

public section

open Finset Set
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2104_06675

section MonomialFeatureLibrary

/-- Multi-indices `a : Fin n → ℕ` of total degree `∑ j, a j ≤ d` indexing the multivariate
monomial basis `∏ j, x_j ^ (a_j)` (Section 4.1, line 371). -/
@[expose, nolint defsWithUnderscore]
def monomialExponents (n d : ℕ) : Set (Fin n → ℕ) :=
  {a | ∑ j : Fin n, a j ≤ d}

/-- Definitional unfolding of `monomialExponents`. -/
theorem monomialExponents_def (n d : ℕ) :
    monomialExponents n d = {a : Fin n → ℕ | ∑ j : Fin n, a j ≤ d} := rfl

@[simp, grind =]
theorem mem_monomialExponents_iff {n d : ℕ} {a : Fin n → ℕ} :
    a ∈ monomialExponents n d ↔ ∑ j : Fin n, a j ≤ d := Iff.rfl

private def monomialExponentsEquivSym (n d : ℕ) :
    {a : Fin n → ℕ // a ∈ monomialExponents n d} ≃ Sym (Option (Fin n)) d where
  toFun a :=
    ⟨(Finset.univ.val.bind fun j : Fin n ↦ Multiset.replicate (a.1 j) (some j)) +
        Multiset.replicate (d - ∑ j : Fin n, a.1 j) none, by
      have hcard_bind :
          (Finset.univ.val.bind fun j : Fin n ↦ Multiset.replicate (a.1 j) (some j)).card =
            ∑ j : Fin n, a.1 j := by
        rw [Multiset.card_bind]
        have hsum : (Finset.univ.val.map fun j : Fin n ↦
            (Multiset.replicate (a.1 j) (some j)).card).sum = ∑ j : Fin n, a.1 j := by
          simp only [Multiset.card_replicate]
          rfl
        exact hsum
      rw [Multiset.card_add, hcard_bind, Multiset.card_replicate,
        Nat.add_sub_of_le (mem_monomialExponents_iff.1 a.2)]⟩
  invFun s :=
    ⟨fun j ↦ Multiset.count (some j) s.1, by
      rw [mem_monomialExponents_iff]
      have hcard_s : s.1.card = d := s.2
      have hsub : (Finset.univ.image (some : Fin n → Option (Fin n))).sum
          (fun x ↦ Multiset.count x s.1) ≤ s.1.card := by
        calc (Finset.univ.image (some : Fin n → Option (Fin n))).sum
              (fun x ↦ Multiset.count x s.1)
            ≤ (Finset.univ : Finset (Option (Fin n))).sum (fun x ↦ Multiset.count x s.1) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = s.1.card := by simp
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at hsub
      exact hsub.trans_eq hcard_s⟩
  left_inv a := by
    ext j
    simp only [Multiset.count_add, Multiset.count_replicate, reduceCtorEq, ↓reduceIte, add_zero]
    rw [Multiset.count_bind]
    have hmap : (Finset.univ.val.map fun i : Fin n ↦
        Multiset.count (some j) (Multiset.replicate (a.1 i) (some i))).sum =
        ∑ i : Fin n, if i = j then a.1 i else 0 := by
      have hfun : (fun i : Fin n ↦ Multiset.count (some j)
          (Multiset.replicate (a.1 i) (some i))) =
          fun i : Fin n ↦ if i = j then a.1 i else 0 := by
        ext i
        rw [Multiset.count_replicate]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hfun]
      rfl
    rw [hmap, Finset.sum_ite_eq']
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    cases x with
    | none =>
      simp only [Multiset.count_add, Multiset.count_replicate_self]
      have hnone_zero : Multiset.count none
          (Finset.univ.val.bind fun j : Fin n ↦ Multiset.replicate (a := some j)
            (Multiset.count (some j) s.1)) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨j, _, hj⟩ := Multiset.mem_bind.1 hmem
        rw [Multiset.mem_replicate] at hj
        exact absurd hj.2 (by simp)
      rw [hnone_zero, zero_add]
      have htot : s.1.card = Multiset.count none s.1 +
          ∑ j : Fin n, Multiset.count (some j) s.1 := by
        have h1 : s.1.card = ∑ x : Option (Fin n), Multiset.count x s.1 := by simp
        rw [h1, Fintype.sum_option]
      have hcard_s : s.1.card = d := s.2
      omega
    | some j =>
      simp only [Multiset.count_add, Multiset.count_replicate, reduceCtorEq, ↓reduceIte, add_zero]
      rw [Multiset.count_bind]
      have hmap : (Finset.univ.val.map fun i : Fin n ↦
          Multiset.count (some j)
            (Multiset.replicate (Multiset.count (some i) s.1) (some i))).sum =
          ∑ i : Fin n, if i = j then Multiset.count (some i) s.1 else 0 := by
        have hfun : (fun i : Fin n ↦ Multiset.count (some j)
            (Multiset.replicate (Multiset.count (some i) s.1) (some i))) =
            fun i : Fin n ↦ if i = j then Multiset.count (some i) s.1 else 0 := by
          ext i
          rw [Multiset.count_replicate]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [hfun]
        rfl
      rw [hmap, Finset.sum_ite_eq']
      simp

/-- **Exact dimension of the degree-`≤ d` polynomial basis on `ℝ^n` (Section 4.1)**:
there are `(n + d).choose d` multi-indices `a : Fin n → ℕ` with `∑ j, a j ≤ d`. -/
theorem card_monomialExponents_eq (n d : ℕ) :
    Nat.card (monomialExponents n d) = (n + d).choose d := by
  rw [Nat.card_congr (monomialExponentsEquivSym n d), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose]
  simp [Fintype.card_option, Fintype.card_fin, Nat.add_right_comm n 1 d]

/-- Section 4.1 concrete polynomial feature dimension: for `n = 15` input features and maximum
degree `d = 4`, the monomial library has size `(15 + 4).choose 4 = 3876`. -/
theorem card_monomialExponents_fifteen_four :
    Nat.card (monomialExponents 15 4) = 3876 := by
  rw [card_monomialExponents_eq]
  decide

/-- Evaluation of a multivariate monomial `∏ j, (x j) ^ (a j)` on `x : Fin n → ℝ`
(Section 4.1, line 371). -/
@[expose, nolint defsWithUnderscore]
def monomialEval {n : ℕ} (a : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, (x j) ^ (a j)

/-- Definitional unfolding of `monomialEval`. -/
theorem monomialEval_def {n : ℕ} (a : Fin n → ℕ) (x : Fin n → ℝ) :
    monomialEval a x = ∏ j : Fin n, (x j) ^ (a j) := rfl

@[simp, grind =]
theorem monomialEval_apply {n : ℕ} (a : Fin n → ℕ) (x : Fin n → ℝ) :
    monomialEval a x = ∏ j : Fin n, (x j) ^ (a j) := rfl

/-- Polynomial regression design matrix `A ∈ ℝ^{N × m}` constructed from sample points
`pts : Fin N → (Fin n → ℝ)` and basis multi-indices `basis : Fin m → (Fin n → ℕ)`:
`A k i = ∏ j, (pts k j) ^ (basis i j)`. -/
@[expose, nolint defsWithUnderscore]
def polyDesignMatrix {N m n : ℕ} (pts : Fin N → (Fin n → ℝ))
    (basis : Fin m → (Fin n → ℕ)) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun k i ↦ monomialEval (basis i) (pts k)

@[simp, grind =]
theorem polyDesignMatrix_apply {N m n : ℕ} (pts : Fin N → (Fin n → ℝ))
    (basis : Fin m → (Fin n → ℕ)) (k : Fin N) (i : Fin m) :
    polyDesignMatrix pts basis k i = monomialEval (basis i) (pts k) := rfl

end MonomialFeatureLibrary

section PolynomialRegression

/-- Least-squares objective `‖y - A c‖₂ ^ 2` on `EuclideanSpace ℝ (Fin m)` for Equation (2)
(Section 4.1, line 363). -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyRegObj {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖y - A.toEuclideanLin c‖ ^ 2

/-- Definitional unfolding of `polyRegObj`. -/
theorem polyRegObj_def {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin m)) :
    polyRegObj A y c = ‖y - A.toEuclideanLin c‖ ^ 2 := rfl

/-- Exact Euclidean gradient `2 • Aᵀ (A c - y)` of `polyRegObj A y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyRegGrad {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (2 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin c - y)

/-- Definitional unfolding of `polyRegGrad`. -/
theorem polyRegGrad_def {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin m)) :
    polyRegGrad A y c = (2 : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin c - y) := rfl

private lemma inner_toEuclideanLin_transpose {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Fréchet derivative of `polyRegObj A y` at `c`: `innerSL ℝ (polyRegGrad A y c)`. -/
theorem hasFDerivAt_polyRegObj {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (polyRegObj A y) (innerSL ℝ (polyRegGrad A y c)) c := by
  let Lmap : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    A.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦ y)
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N)) c :=
    hasFDerivAt_const y c
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ Lmap z) Lmap c := Lmap.hasFDerivAt
  have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ y - A.toEuclideanLin z)
      (-Lmap) c :=
    (h1.sub h2).congr_fderiv (zero_sub Lmap)
  have hsq : HasFDerivAt (polyRegObj A y)
      (2 • (innerSL ℝ (y - A.toEuclideanLin c)).comp (-Lmap)) c := haff.norm_sq
  refine hsq.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Lmap, LinearMap.coe_toContinuousLinearMap', polyRegGrad_def,
    inner_smul_left, conj_trivial]
  rw [inner_neg_right, inner_toEuclideanLin_transpose A (y - A.toEuclideanLin c) h,
    show y - A.toEuclideanLin c = -(A.toEuclideanLin c - y) by abel, map_neg, inner_neg_left]
  ring

/-- `polyRegObj A y` is convex on every convex set `C ⊆ EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_polyRegObj {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {C : Set (EuclideanSpace ℝ (Fin m))} (hC : Convex ℝ C) :
    ConvexOn ℝ C (polyRegObj A y) := by
  refine ⟨hC, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [polyRegObj_def, map_add, map_smul, smul_eq_mul]
  have hcomb : y - (a • A.toEuclideanLin u + b • A.toEuclideanLin v) =
      a • (y - A.toEuclideanLin u) + b • (y - A.toEuclideanLin v) := by
    calc y - (a • A.toEuclideanLin u + b • A.toEuclideanLin v)
        = (a + b) • y - (a • A.toEuclideanLin u + b • A.toEuclideanLin v) := by
            rw [hab, one_smul]
      _ = a • (y - A.toEuclideanLin u) + b • (y - A.toEuclideanLin v) := by
            rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]
  have htri : ‖a • (y - A.toEuclideanLin u) + b • (y - A.toEuclideanLin v)‖ ≤
      a * ‖y - A.toEuclideanLin u‖ + b * ‖y - A.toEuclideanLin v‖ := by
    calc ‖a • (y - A.toEuclideanLin u) + b • (y - A.toEuclideanLin v)‖
        ≤ ‖a • (y - A.toEuclideanLin u)‖ + ‖b • (y - A.toEuclideanLin v)‖ := norm_add_le _ _
      _ = a * ‖y - A.toEuclideanLin u‖ + b * ‖y - A.toEuclideanLin v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq_le : (a * ‖y - A.toEuclideanLin u‖ + b * ‖y - A.toEuclideanLin v‖) ^ 2 ≤
      a * ‖y - A.toEuclideanLin u‖ ^ 2 + b * ‖y - A.toEuclideanLin v‖ ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hdiff : a * ‖y - A.toEuclideanLin u‖ ^ 2 + (1 - a) * ‖y - A.toEuclideanLin v‖ ^ 2 -
        (a * ‖y - A.toEuclideanLin u‖ + (1 - a) * ‖y - A.toEuclideanLin v‖) ^ 2 =
        a * (1 - a) * (‖y - A.toEuclideanLin u‖ - ‖y - A.toEuclideanLin v‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (‖y - A.toEuclideanLin u‖ - ‖y - A.toEuclideanLin v‖))]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq_le

/-- `polyRegObj A y` has `(2 * ‖A‖₂ ^ 2)`-Lipschitz gradient `polyRegGrad A y`. -/
theorem hasLipschitzGrad_polyRegObj {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    TauCeti.HasLipschitzGrad (2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (polyRegObj A y) (polyRegGrad A y) := by
  let Lmap := A.toEuclideanLin.toContinuousLinearMap
  let Ltmap := Aᵀ.toEuclideanLin.toContinuousLinearMap
  have hLt_le : ‖Ltmap‖ ≤ ‖Lmap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Lmap) fun u ↦ ?_
    by_cases h0 : ‖Ltmap u‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖Ltmap u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖Ltmap u‖ ^ 2 ≤ (‖Lmap‖ * ‖u‖) * ‖Ltmap u‖ := by
        calc ‖Ltmap u‖ ^ 2 = ⟪Ltmap u, Ltmap u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪u, Lmap (Ltmap u)⟫_ℝ := (inner_toEuclideanLin_transpose A u (Ltmap u)).symm
          _ ≤ ‖u‖ * ‖Lmap (Ltmap u)‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖Lmap‖ * ‖Ltmap u‖) :=
              mul_le_mul_of_nonneg_left (Lmap.le_opNorm _) (norm_nonneg u)
          _ = (‖Lmap‖ * ‖u‖) * ‖Ltmap u‖ := by ring
      nlinarith
  refine ⟨by positivity, hasFDerivAt_polyRegObj A y, fun c₁ c₂ ↦ ?_⟩
  have hdiff : polyRegGrad A y c₁ - polyRegGrad A y c₂ =
      (2 : ℝ) • Ltmap (Lmap (c₁ - c₂)) := by
    simp only [polyRegGrad_def, Ltmap, Lmap, LinearMap.coe_toContinuousLinearMap']
    rw [← smul_sub, ← map_sub, show (A.toEuclideanLin c₁ - y) - (A.toEuclideanLin c₂ - y) =
      A.toEuclideanLin c₁ - A.toEuclideanLin c₂ by abel, ← map_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * ‖Ltmap (Lmap (c₁ - c₂))‖
      ≤ 2 * (‖Ltmap‖ * ‖Lmap (c₁ - c₂)‖) :=
          mul_le_mul_of_nonneg_left (Ltmap.le_opNorm _) (by norm_num)
    _ ≤ 2 * (‖Lmap‖ * (‖Lmap‖ * ‖c₁ - c₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hLt_le (Lmap.le_opNorm _) (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = 2 * ‖Lmap‖ ^ 2 * ‖c₁ - c₂‖ := by ring

/-- Global minimum attainment for Equation (2) over `Optimization.l1Ball r` (`0 ≤ r`). -/
theorem exists_isMinOn_polyRegObj_l1Ball {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ cStar ∈ Optimization.l1Ball r, IsMinOn (polyRegObj A y) (Optimization.l1Ball r) cStar := by
  obtain ⟨cStar, hcStar, hmin⟩ := (isCompact_l1Ball m r).exists_isMinOn (l1Ball_nonempty m hr)
    (hasLipschitzGrad_polyRegObj A y).continuous.continuousOn
  exact ⟨cStar, hcStar, hmin⟩

/-- Explicit Frank–Wolfe trajectory for polynomial regression on `Optimization.l1Ball r` using
`l1BallLMO r` and `TauCeti.frankWolfeStepSize`, initialized at `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyRegIterates {N m : ℕ} [NeZero m] (A : Matrix (Fin N) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => 0
  | t + 1 =>
    let ct := polyRegIterates A y r t
    ct + TauCeti.frankWolfeStepSize t • (l1BallLMO r (polyRegGrad A y ct) - ct)

/-- **Sparse Frank–Wolfe convergence for $\ell_1$-constrained polynomial regression (Section 4.1)**:
for `0 ≤ r`, the `polyRegIterates` trajectory stays inside `Optimization.l1Ball r`, has at most `t`
nonzero coefficients at iteration `t`, and satisfies the `O(1 / t)` primal convergence bound. -/
theorem sub_le_and_card_support_le_polyRegIterates {N m : ℕ} [NeZero m]
    (A : Matrix (Fin N) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    let cSeq := polyRegIterates A y r
    let vSeq := fun t ↦ l1BallLMO r (polyRegGrad A y (cSeq t))
    IsVanillaFWSeq (Optimization.l1Ball r) (polyRegGrad A y) TauCeti.frankWolfeStepSize
        cSeq vSeq ∧
      (∀ t, cSeq t ∈ Optimization.l1Ball r) ∧
      (∀ t, (Finset.univ.filter fun i : Fin m ↦ cSeq t i ≠ 0).card ≤ t) ∧
      ∀ {cStar : EuclideanSpace ℝ (Fin m)}, cStar ∈ Optimization.l1Ball r →
        ∀ {t : ℕ}, 1 ≤ t →
          polyRegObj A y (cSeq t) - polyRegObj A y cStar ≤
            2 * ((2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
              Metric.diam (Optimization.l1Ball (d := Fin m) r) ^ 2) / ((t : ℝ) + 2) := by
  intro cSeq vSeq
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ Optimization.l1Ball r := by
    simp [Optimization.mem_l1Ball_iff, hr]
  have hseq : IsVanillaFWSeq (Optimization.l1Ball r) (polyRegGrad A y)
      TauCeti.frankWolfeStepSize cSeq vSeq :=
    ⟨h0_mem, fun t ↦ ⟨isLinearMin_l1BallLMO hr (polyRegGrad A y (cSeq t)), rfl⟩⟩
  have hconv : Convex ℝ (Optimization.l1Ball (d := Fin m) r) := Optimization.convex_l1Ball r
  have hbdd : Bornology.IsBounded (Optimization.l1Ball (d := Fin m) r) :=
    (isCompact_l1Ball m r).isBounded
  have hmem : ∀ t, cSeq t ∈ Optimization.l1Ball r :=
    hseq.mem_of_mem_Icc hconv TauCeti.frankWolfeStepSize_mem_Icc
  have hsupp : ∀ t, (Finset.univ.filter fun i : Fin m ↦ cSeq t i ≠ 0).card ≤ t := by
    intro t
    induction t with
    | zero => simp [cSeq, polyRegIterates]
    | succ k ih =>
      have hstep : cSeq (k + 1) =
          (1 - TauCeti.frankWolfeStepSize k) • cSeq k +
            TauCeti.frankWolfeStepSize k • vSeq k := by
        change cSeq k + TauCeti.frankWolfeStepSize k • (vSeq k - cSeq k) = _
        exact add_smul_sub_eq_convex_combo _ _ _
      have hsub : (Finset.univ.filter fun i : Fin m ↦ cSeq (k + 1) i ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin m ↦ cSeq k i ≠ 0) ∪
            (Finset.univ.filter fun i : Fin m ↦ vSeq k i ≠ 0) := by
        intro i hi
        have hne : cSeq (k + 1) i ≠ 0 := (Finset.mem_filter.1 hi).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_contra hboth
        push Not at hboth
        have hck0 : cSeq k i = 0 := hboth.1 (Finset.mem_univ i)
        have hvk0 : vSeq k i = 0 := hboth.2 (Finset.mem_univ i)
        apply hne
        rw [hstep]
        simp [hck0, hvk0]
      have hv_card : (Finset.univ.filter fun i : Fin m ↦ vSeq k i ≠ 0).card ≤ 1 := by
        rcases hr.eq_or_lt with rfl | hr_pos
        · have hv_mem : vSeq k ∈ Optimization.l1Ball (d := Fin m) 0 :=
            (isLinearMin_l1BallLMO (le_refl 0) (polyRegGrad A y (cSeq k))).mem
          have hsum0 : ∑ i : Fin m, |vSeq k i| = 0 :=
            le_antisymm (Optimization.mem_l1Ball_iff.1 hv_mem)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          have hv0 : vSeq k = 0 := by
            ext i
            exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1
              hsum0 i (Finset.mem_univ i))
          simp [hv0]
        · exact (card_support_l1BallLMO_eq_one hr_pos _).le
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (add_le_add ih hv_card)
  refine ⟨hseq, hmem, hsupp, fun {_} hcStar {_} ht ↦ ?_⟩
  exact sub_le_of_isVanillaFWSeq_agnostic hconv hbdd
    (convexOn_polyRegObj A y hconv) (hasLipschitzGrad_polyRegObj A y) hseq hcStar ht

end PolynomialRegression

section MatrixCompletion

/-- Entrywise projection onto an observed-entry index set `I : Finset (Fin m × Fin n)`: retains
`A i j` when `(i, j) ∈ I` and sets unobserved entries to `0`. -/
@[expose, nolint defsWithUnderscore]
def matrixCompMask {m n : ℕ} (I : Finset (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ I then A i j else 0

@[simp, grind =]
theorem matrixCompMask_apply {m n : ℕ} (I : Finset (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matrixCompMask I A i j = if (i, j) ∈ I then A i j else 0 := rfl

/-- Observed-entry least-squares objective `∑ p ∈ I, (X p.1 p.2 - Y p.1 p.2) ^ 2` for
Equation (3) (Section 4.2, line 419). -/
@[expose, nolint defsWithUnderscore]
def matrixCompObj {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ p ∈ I, (X p.1 p.2 - Y p.1 p.2) ^ 2

/-- Definitional unfolding of `matrixCompObj`. -/
theorem matrixCompObj_def {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y X : Matrix (Fin m) (Fin n) ℝ) :
    matrixCompObj I Y X = ∑ p ∈ I, (X p.1 p.2 - Y p.1 p.2) ^ 2 := rfl

/-- Exact Frobenius gradient `2 • P_I(X - Y)` of `matrixCompObj I Y`. -/
@[expose, nolint defsWithUnderscore]
def matrixCompGrad {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ I then 2 * (X i j - Y i j) else 0

@[simp, grind =]
theorem matrixCompGrad_apply {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matrixCompGrad I Y X i j = if (i, j) ∈ I then 2 * (X i j - Y i j) else 0 := rfl

private lemma hasFDerivAt_of_quad_remainder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g x : E} {C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ y : E, |f y - f x - ⟪g, y - x⟫_ℝ| ≤ C * ‖y - x‖ ^ 2) :
    HasFDerivAt f (innerSL ℝ g) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    have hle := hrem (x + h)
    simp only [add_sub_cancel_left, hC0, zero_mul, innerSL_apply_apply] at hle ⊢
    calc ‖f (x + h) - f x - ⟪g, h⟫_ℝ‖ = |f (x + h) - f x - ⟪g, h⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ 0 := hle
      _ ≤ ε * ‖h‖ := mul_nonneg hε.le (norm_nonneg h)
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε hCpos)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hle := hrem (x + h)
    simp only [add_sub_cancel_left, innerSL_apply_apply] at hle ⊢
    calc ‖f (x + h) - f x - ⟪g, h⟫_ℝ‖ = |f (x + h) - f x - ⟪g, h⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ C * ‖h‖ ^ 2 := hle
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
          ((lt_div_iff₀' hCpos).1 hh).le (norm_nonneg h)

/-- Exact Fréchet derivative of `matrixCompObj I Y` under the Frobenius inner product. -/
theorem hasFDerivAt_matrixCompObj {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y X : Matrix (Fin m) (Fin n) ℝ) :
    let _ : Module ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace.toModule
    HasFDerivAt (matrixCompObj I Y) (innerSL ℝ (matrixCompGrad I Y X)) X := by
  let _ : Module ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace.toModule
  refine hasFDerivAt_of_quad_remainder zero_le_one fun M ↦ ?_
  have hinner : ⟪matrixCompGrad I Y X, M - X⟫_ℝ =
      ∑ p ∈ I, 2 * (X p.1 p.2 - Y p.1 p.2) * (M p.1 p.2 - X p.1 p.2) := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, ← Fintype.sum_prod_type']
    have hrhs : ∑ p : Fin m × Fin n, matrixCompGrad I Y X p.1 p.2 * (M - X) p.1 p.2 =
        ∑ p : Fin m × Fin n,
          if p ∈ I then 2 * (X p.1 p.2 - Y p.1 p.2) * (M p.1 p.2 - X p.1 p.2) else 0 := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      simp only [matrixCompGrad_apply, Matrix.sub_apply]
      split_ifs <;> ring
    rw [hrhs, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdiff : matrixCompObj I Y M - matrixCompObj I Y X -
      ⟪matrixCompGrad I Y X, M - X⟫_ℝ =
      ∑ p ∈ I, (M p.1 p.2 - X p.1 p.2) ^ 2 := by
    rw [matrixCompObj_def, matrixCompObj_def, hinner, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hnn : 0 ≤ ∑ p ∈ I, (M p.1 p.2 - X p.1 p.2) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  rw [hdiff, abs_of_nonneg hnn, one_mul, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, ← Fintype.sum_prod_type']
  have hfull : ∑ p : Fin m × Fin n, (M - X) p.1 p.2 * (M - X) p.1 p.2 =
      ∑ p : Fin m × Fin n, (M p.1 p.2 - X p.1 p.2) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.sub_apply, sq]
  rw [hfull]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun p _ _ ↦ sq_nonneg _

/-- `matrixCompObj I Y` is convex on every convex set `C ⊆ Matrix (Fin m) (Fin n) ℝ`. -/
theorem convexOn_matrixCompObj {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {C : Set (Matrix (Fin m) (Fin n) ℝ)} (hC : Convex ℝ C) :
    ConvexOn ℝ C (matrixCompObj I Y) := by
  refine ⟨hC, fun A _ B _ a b ha hb hab ↦ ?_⟩
  simp only [matrixCompObj_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hid : a * (A p.1 p.2 - Y p.1 p.2) ^ 2 + (1 - a) * (B p.1 p.2 - Y p.1 p.2) ^ 2 -
      (a * A p.1 p.2 + (1 - a) * B p.1 p.2 - Y p.1 p.2) ^ 2 =
      a * (1 - a) * (A p.1 p.2 - B p.1 p.2) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (A p.1 p.2 - B p.1 p.2))]

/-- `matrixCompObj I Y` has `2`-Lipschitz gradient `matrixCompGrad I Y` under the Frobenius norm. -/
theorem hasLipschitzGrad_matrixCompObj {m n : ℕ} (I : Finset (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    TauCeti.HasLipschitzGrad 2 (matrixCompObj I Y) (matrixCompGrad I Y) := by
  refine ⟨by norm_num, hasFDerivAt_matrixCompObj I Y, fun X₁ X₂ ↦ ?_⟩
  have hsq : ‖matrixCompGrad I Y X₁ - matrixCompGrad I Y X₂‖ ^ 2 ≤
      (2 * ‖X₁ - X₂‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.sub_apply, matrixCompGrad_apply]
    split_ifs
    · have hid : (2 * (X₁ i j - Y i j) - 2 * (X₂ i j - Y i j)) *
          (2 * (X₁ i j - Y i j) - 2 * (X₂ i j - Y i j)) =
          4 * ((X₁ i j - X₂ i j) * (X₁ i j - X₂ i j)) := by ring
      linarith
    · simp only [sub_zero, zero_mul]
      nlinarith [sq_nonneg (X₁ i j - X₂ i j)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Global minimum attainment for Equation (3) over `nuclearNormBall m n τ` (`0 ≤ τ`). -/
theorem exists_isMinOn_matrixCompObj_nuclearNormBall {m n : ℕ}
    (I : Finset (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ XStar ∈ nuclearNormBall m n τ,
      IsMinOn (matrixCompObj I Y) (nuclearNormBall m n τ) XStar := by
  obtain ⟨XStar, hXStar, hmin⟩ := (isCompact_nuclearNormBall m n τ).exists_isMinOn
    (nuclearNormBall_nonempty m n hτ) (hasLipschitzGrad_matrixCompObj I Y).continuous.continuousOn
  exact ⟨XStar, hXStar, hmin⟩

private lemma inner_ip_smul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (r : ℝ) (a b : X) : ⟪r • a, b⟫_ℝ = r * ⟪a, b⟫_ℝ := by
  rw [inner_smul_left, conj_trivial]

private lemma ip_smul_eq_matrix_smul {m n : ℕ} (r : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (@HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      (@instHSMul ℝ _ Matrix.frobeniusInnerProductSpace.toModule.toSMul) r M) = r • M := by
  let lhs : Matrix (Fin m) (Fin n) ℝ :=
    @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      (@instHSMul ℝ _ Matrix.frobeniusInnerProductSpace.toModule.toSMul) r M
  have hlhs (Z : Matrix (Fin m) (Fin n) ℝ) : ⟪lhs, Z⟫_ℝ = r * ⟪M, Z⟫_ℝ :=
    inner_ip_smul r M Z
  have hinner (Z : Matrix (Fin m) (Fin n) ℝ) : ⟪lhs - r • M, Z⟫_ℝ = 0 := by
    rw [inner_sub_left, hlhs Z, Matrix.frobenius_inner_smul_left, conj_trivial, sub_self]
  have hsq : ‖lhs - r • M‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner _
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-- Explicit Frank–Wolfe trajectory for nuclear-norm matrix completion using `nuclearNormLMO τ`
and `TauCeti.frankWolfeStepSize`, initialized at `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matrixCompIterates {m n : ℕ} [NeZero m] [NeZero n]
    (I : Finset (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => 0
  | t + 1 =>
    let Xt := matrixCompIterates I Y τ t
    Xt + TauCeti.frankWolfeStepSize t • (nuclearNormLMO τ (matrixCompGrad I Y Xt) - Xt)

private lemma convex_frob_of_smul_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Set X} (smul' : ℝ → X → X) (hsmul : ∀ r a, r • a = smul' r a)
    (hC : ∀ a ∈ C, ∀ b ∈ C, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → smul' u a + smul' v b ∈ C) :
    Convex ℝ C := fun a ha b hb u v hu hv huv ↦ by
  rw [hsmul u a, hsmul v b]
  exact hC a ha b hb u v hu hv huv

private lemma convexOn_frob_of_smul_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Set X} {f : X → ℝ} (smul' : ℝ → X → X) (hsmul : ∀ r a, r • a = smul' r a)
    (hC : Convex ℝ C)
    (hf : ∀ a ∈ C, ∀ b ∈ C, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      f (smul' u a + smul' v b) ≤ u * f a + v * f b) :
    ConvexOn ℝ C f :=
  ⟨hC, fun a ha b hb u v hu hv huv ↦ by
    rw [hsmul u a, hsmul v b]
    exact hf a ha b hb u v hu hv huv⟩

/-- **Low-rank Frank–Wolfe convergence for nuclear-norm matrix completion (Section 4.2,
Equation (3))**: for `0 < τ`, `matrixCompIterates I Y τ` stays inside `nuclearNormBall m n τ`, has
rank at most `t` at iteration `t` (`≤ 95` at `t = 95`), uses rank-`1` extreme atoms, and achieves
the `O(1 / t)` primal suboptimality bound. -/
theorem sub_le_and_rank_le_matrixCompIterates {m n : ℕ} [NeZero m] [NeZero n]
    (I : Finset (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let XSeq := matrixCompIterates I Y τ
    let VSeq := fun t ↦ nuclearNormLMO τ (matrixCompGrad I Y (XSeq t))
    IsVanillaFWSeq (nuclearNormBall m n τ) (matrixCompGrad I Y) TauCeti.frankWolfeStepSize
        XSeq VSeq ∧
      (∀ t, XSeq t ∈ nuclearNormBall m n τ) ∧
      (∀ t, VSeq t ∈ (nuclearNormBall m n τ).extremePoints ℝ ∧ (VSeq t).rank = 1) ∧
      (∀ t, (XSeq t).rank ≤ t) ∧
      ∀ {XStar : Matrix (Fin m) (Fin n) ℝ}, XStar ∈ nuclearNormBall m n τ →
        ∀ {t : ℕ}, 1 ≤ t →
          matrixCompObj I Y (XSeq t) - matrixCompObj I Y XStar ≤
            2 * (2 * Metric.diam (nuclearNormBall m n τ) ^ 2) / ((t : ℝ) + 2) := by
  intro XSeq VSeq
  have h0_mem : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ nuclearNormBall m n τ := by
    simp [mem_nuclearNormBall_iff, hτ.le]
  have hseq : IsVanillaFWSeq (nuclearNormBall m n τ) (matrixCompGrad I Y)
      TauCeti.frankWolfeStepSize XSeq VSeq := by
    refine ⟨h0_mem, fun k ↦ ⟨isLinearMin_nuclearNormLMO hτ.le _, ?_⟩⟩
    rw [ip_smul_eq_matrix_smul]
    rfl
  have hconv : Convex ℝ (nuclearNormBall m n τ) := convex_nuclearNormBall m n τ
  have hbdd : Bornology.IsBounded (nuclearNormBall m n τ) :=
    (isCompact_nuclearNormBall m n τ).isBounded
  let mSmul : ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ := fun r M ↦ r • M
  have hconv_frob := convex_frob_of_smul_eq mSmul ip_smul_eq_matrix_smul
    fun A hA B hB u v hu hv huv ↦ hconv hA hB hu hv huv
  have hmem : ∀ t, XSeq t ∈ nuclearNormBall m n τ :=
    hseq.mem_of_mem_Icc hconv_frob TauCeti.frankWolfeStepSize_mem_Icc
  have hv_ext : ∀ t, VSeq t ∈ (nuclearNormBall m n τ).extremePoints ℝ :=
    fun t ↦ nuclearNormLMO_mem_extremePoints hτ _
  have hv_rank : ∀ t, (VSeq t).rank = 1 :=
    fun t ↦ rank_nuclearNormLMO_eq_one hτ _
  have hrank : ∀ t, (XSeq t).rank ≤ t :=
    hseq.rank_le_of_nuclearNormBall hτ hv_ext rfl
  have hf_conv_frob := convexOn_frob_of_smul_eq mSmul ip_smul_eq_matrix_smul hconv_frob
    fun A hA B hB u v hu hv huv ↦ (convexOn_matrixCompObj I Y hconv).2 hA hB hu hv huv
  refine ⟨hseq, hmem, fun t ↦ ⟨hv_ext t, hv_rank t⟩, hrank, fun {_} hXStar {_} ht ↦ ?_⟩
  exact sub_le_of_isVanillaFWSeq_agnostic hconv_frob hbdd
    hf_conv_frob (hasLipschitzGrad_matrixCompObj I Y) hseq hXStar ht

end MatrixCompletion

end Papers.arxiv_2104_06675
