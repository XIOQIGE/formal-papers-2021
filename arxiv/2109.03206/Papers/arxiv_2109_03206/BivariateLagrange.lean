module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant

/-!
# Bivariate Lagrange Interpolation and Chebyshev Tensor Grids

This module formalizes the bivariate polynomial space $\Pi_{n,m}$, the discrete nodal grid space
$X_{n,m}$ with row-major vectorization, tensor-product Lagrange cardinal bases and interpolation
operators, univariate differentiation-matrix formulas for collocated partial derivatives, ascending
Chebyshev extremal tensor grids with $O(\log n \cdot \log m)$ Lebesgue constant bounds, and the
separable interpolation error decomposition from Dimitri Breda, Simone De Reggi, Francesca
Scarabel, Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing $R_0$ in
epidemic models with two structures* (`arXiv:2109.03206v1`).

## Main declarations

- `DiscreteGrid`, `gridFlattenEquiv`, `discreteGridLinearEquiv`:
  the discrete grid space $X_{n,m} = (\mathrm{Fin}(n + 1) \times \mathrm{Fin}(m + 1)) \to
  \mathbb{R}$ and its row-major index bijection $k = i(m + 1) + j$ onto
  $\mathrm{Fin}((n + 1)(m + 1)) \to \mathbb{R}$.
- `bivarPolySpace`: the submodule $\Pi_{n,m} \subseteq \mathbb{R}[X_0, X_1]$ of real
  bivariate polynomials of coordinate degree at most $n$ in $X_0$ and at most $m$ in $X_1$.
- `bivarLagrangeBasisPoly`, `bivarInterpolatePoly`,
  `bivarInterpolate`: tensor-product Lagrange basis polynomials
  $\ell_{x,i}(X_0)\ell_{y,j}(X_1)$, polynomial interpolants in $\Pi_{n,m}$, and their pointwise
  evaluation on $\mathbb{R} \times \mathbb{R}$.
- `bivarInterpolate_nodes`, `bivarInterpolate_eq_nodalReconstruct_fst`,
  `bivarInterpolate_eq_nodalReconstruct_snd`, `bivarInterpolatePoly_eval_eq_self`,
  `bivarPolyEquivGrid`, `finrank_bivarPolySpace`: nodal interpolation, iterated
  univariate reconstruction via `Lagrange.nodalReconstruct`, polynomial reproduction on
  $\Pi_{n,m}$, the linear isomorphism $\Pi_{n,m} \simeq_{\mathbb{R}} X_{n,m}$, and
  $\dim_{\mathbb{R}} \Pi_{n,m} = (n + 1)(m + 1)$.
- `deriv_fst_bivarInterpolate_mul_node`,
  `deriv_snd_bivarInterpolate_mul_node`,
  `deriv_fst_bivarInterpolate_node`,
  `deriv_snd_bivarInterpolate_node`: Kronecker reduction of collocated partial derivatives
  of bivariate interpolants to univariate `Lagrange.derivMatrix` sums.
- `chebyshevExtremalNodes`, `bivarLebesgueSum`,
  `lebesgueSum_chebyshevExtremalNodes_le`,
  `bivarLebesgueSum_chebyshevExtremalNodes_le`: ascending Chebyshev extremal nodes on
  $[x_0, \bar{x}]$ and $[y_0, \bar{y}]$ and the explicit $(2\pi + 6 + 3\log n)(2\pi + 6 + 3\log m)$
  bivariate Lebesgue bound via `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le`.
- `bivarInterpolate_separable`, `univarInterpError`,
  `bivar_separable_interp_error_eq`, `abs_bivar_separable_interp_error_le`,
  `erratum_unibi_printed_sign_counterexample`: tensor-product factorization on separable
  data, the repaired identity for bivariate separable interpolation error, its triangle-inequality
  bound, and a concrete Chebyshev extremal grid witness for the sign discrepancy in the printed
  identity.

## Source correspondence

Corresponds to Section 3 and Section 4 of `R02_CAMWA.tex`
(`arXiv:2109.03206v1`):
- Section 3 (`lines 221–227`, Footnote 5 `line 226`): `DiscreteGrid`,
  `gridFlattenEquiv`, `discreteGridLinearEquiv`, `bivarPolySpace`,
  `bivarPolyEquivGrid`, `finrank_bivarPolySpace`.
- Section 4.1 (`lines 278–283`): `bivarLagrangeBasisPoly`,
  `bivarInterpolatePoly`, `bivarInterpolate`,
  `eval_bivarInterpolatePoly_eq_bivarInterpolate`,
  `bivarInterpolatePoly_mem_bivarPolySpace`, `bivarInterpolate_nodes`,
  `bivarInterpolate_eq_nodalReconstruct_fst`,
  `bivarInterpolate_eq_nodalReconstruct_snd`,
  `bivarInterpolatePoly_eval_eq_self`.
- Section 4.1 (`lines 296–308`): `deriv_fst_bivarInterpolate_mul_node`,
  `deriv_snd_bivarInterpolate_mul_node`,
  `deriv_fst_bivarInterpolate_node`,
  `deriv_snd_bivarInterpolate_node`.
- Section 4.1 (`line 311`): `chebyshevExtremalNodes`,
  `chebyshevExtremalNodes_zero`, `chebyshevExtremalNodes_last`,
  `strictMono_chebyshevExtremalNodes`, `injective_chebyshevExtremalNodes`,
  `chebyshevExtremalNodes_mem_Icc`, `bivarLebesgueSum`,
  `bivarLebesgueSum_eq_mul_lebesgueSum`,
  `abs_bivarInterpolate_le_bivarLebesgueSum_mul`,
  `bivarLebesgueSum_chebyshevExtremalNodes_le`.
- Section 4.2 (`lines 326–331`, `\eqref{unibi}`): `bivarInterpolate_separable`,
  `univarInterpError`, `bivar_separable_interp_error_eq`,
  `abs_bivar_separable_interp_error_le`,
  `erratum_unibi_printed_sign_counterexample`.

## Formalization notes

- **Statement discrepancy in `\eqref{unibi}` (`R02_CAMWA.tex`, Section 4.2, line 328,
  `arXiv:2109.03206v1`)**: For a separable function $\phi(x, y) = f(x)g(y)$ with bivariate
  interpolant $\phi_{n,m}(x, y) = p_n(x)q_m(y)$ and univariate errors $e_n(f) = f - p_n$,
  $e_m(g) = g - q_m$, equation `\eqref{unibi}` prints
  $\phi - \phi_{n,m} = e_n(f)g + f e_m(g) + e_n(f)e_m(g)$. Expanding
  $fg - (f - e_n(f))(g - e_m(g))$ yields a minus sign on the quadratic remainder term:
  $\phi - \phi_{n,m} = e_n(f)g + f e_m(g) - e_n(f)e_m(g)$, formalized in
  `bivar_separable_interp_error_eq` (with the corresponding triangle-inequality upper
  bound `abs_bivar_separable_interp_error_le`, which leaves the qualitative convergence
  rate conclusion on line 330 unchanged). On the non-degenerate Chebyshev extremal grid
  $n = m = 1$ on $[0, 1]^2$ with smooth positive-interior factors $f(x) = x^2$ and $g(y) = y^2$ at
  $(1/2, 1/2)$, the true interpolation error equals $-3/16$ whereas the printed expression with
  `$+$` evaluates to $-1/16$ (`erratum_unibi_printed_sign_counterexample`).
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2109_03206

/-! ### Discrete grid space, row-major index flattening, and bivariate polynomial space -/

/-- The discrete grid space `Fin (n + 1) × Fin (m + 1) → ℝ` of real nodal arrays on an
`(n + 1) × (m + 1)` tensor grid. -/
abbrev DiscreteGrid (n m : ℕ) : Type :=
  Fin (n + 1) × Fin (m + 1) → ℝ

/-- Row-major bijection `Fin (n + 1) × Fin (m + 1) ≃ Fin ((n + 1) * (m + 1))` sending `(i, j)` to
`i * (m + 1) + j` with inverse `k ↦ (k / (m + 1), k % (m + 1))`. -/
def gridFlattenEquiv (n m : ℕ) : Fin (n + 1) × Fin (m + 1) ≃ Fin ((n + 1) * (m + 1)) where
  toFun ij :=
    ⟨ij.1.1 * (m + 1) + ij.2.1,
      calc ij.1.1 * (m + 1) + ij.2.1
          < ij.1.1 * (m + 1) + (m + 1) := Nat.add_lt_add_left ij.2.isLt _
        _ = (ij.1.1 + 1) * (m + 1) := by ring
        _ ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ij.1.isLt)⟩
  invFun k :=
    (⟨k.1 / (m + 1), Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩,
      ⟨k.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    ext <;> dsimp only
    · rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt j.isLt, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Explicit `Fin` constructor formula for `gridFlattenEquiv`. -/
theorem gridFlattenEquiv_def (n m : ℕ) (ij : Fin (n + 1) × Fin (m + 1)) :
    gridFlattenEquiv n m ij =
      ⟨ij.1.1 * (m + 1) + ij.2.1,
        calc ij.1.1 * (m + 1) + ij.2.1
            < ij.1.1 * (m + 1) + (m + 1) := Nat.add_lt_add_left ij.2.isLt _
          _ = (ij.1.1 + 1) * (m + 1) := by ring
          _ ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ij.1.isLt)⟩ := by
  rfl

@[simp, grind =]
theorem val_gridFlattenEquiv_apply (n m : ℕ) (ij : Fin (n + 1) × Fin (m + 1)) :
    (gridFlattenEquiv n m ij : ℕ) = (ij.1 : ℕ) * (m + 1) + (ij.2 : ℕ) := by
  rfl

@[simp, grind =]
theorem gridFlattenEquiv_symm_apply (n m : ℕ) (k : Fin ((n + 1) * (m + 1))) :
    (gridFlattenEquiv n m).symm k =
      (⟨(k : ℕ) / (m + 1), Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩,
        ⟨(k : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
  rfl

/-- Row-major linear equivalence between `DiscreteGrid n m` and flattened vectors in
`Fin ((n + 1) * (m + 1)) → ℝ` induced by `gridFlattenEquiv`. -/
def discreteGridLinearEquiv (n m : ℕ) :
    DiscreteGrid n m ≃ₗ[ℝ] (Fin ((n + 1) * (m + 1)) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (gridFlattenEquiv n m).symm

/-- Definitional unfolding of `discreteGridLinearEquiv` via `LinearEquiv.funCongrLeft`. -/
theorem discreteGridLinearEquiv_def (n m : ℕ) :
    discreteGridLinearEquiv n m = LinearEquiv.funCongrLeft ℝ ℝ (gridFlattenEquiv n m).symm := by
  rfl

@[simp, grind =]
theorem discreteGridLinearEquiv_apply (n m : ℕ) (Φ : DiscreteGrid n m)
    (k : Fin ((n + 1) * (m + 1))) :
    discreteGridLinearEquiv n m Φ k = Φ ((gridFlattenEquiv n m).symm k) := by
  rfl

@[simp, grind =]
theorem discreteGridLinearEquiv_symm_apply (n m : ℕ) (v : Fin ((n + 1) * (m + 1)) → ℝ)
    (ij : Fin (n + 1) × Fin (m + 1)) :
    (discreteGridLinearEquiv n m).symm v ij = v (gridFlattenEquiv n m ij) := by
  rfl

/-- The real vector space `Π_{n,m}` of bivariate polynomials in `MvPolynomial (Fin 2) ℝ` having
degree at most `n` in variable `0` and degree at most `m` in variable `1`. -/
def bivarPolySpace (n m : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {p | p.degreeOf 0 ≤ n ∧ p.degreeOf 1 ≤ m}
  add_mem' {p q} hp hq :=
    ⟨(MvPolynomial.degreeOf_add_le 0 p q).trans (max_le hp.1 hq.1),
      (MvPolynomial.degreeOf_add_le 1 p q).trans (max_le hp.2 hq.2)⟩
  zero_mem' := by simp [MvPolynomial.degreeOf_zero]
  smul_mem' c {p} hp := by
    rw [Algebra.smul_def]
    exact ⟨(MvPolynomial.degreeOf_C_mul_le p 0 c).trans hp.1,
      (MvPolynomial.degreeOf_C_mul_le p 1 c).trans hp.2⟩

/-- Underlying carrier set of `bivarPolySpace`. -/
theorem bivarPolySpace_def (n m : ℕ) :
    (bivarPolySpace n m : Set (MvPolynomial (Fin 2) ℝ)) =
      {p | p.degreeOf 0 ≤ n ∧ p.degreeOf 1 ≤ m} := by
  rfl

@[simp, grind =]
theorem mem_bivarPolySpace_iff {n m : ℕ} {p : MvPolynomial (Fin 2) ℝ} :
    p ∈ bivarPolySpace n m ↔ p.degreeOf 0 ≤ n ∧ p.degreeOf 1 ≤ m := by
  rfl

/-! ### Bivariate Lagrange cardinal basis and tensor-product interpolation -/

/-- The `(i, j)`-th bivariate Lagrange basis polynomial `ℓ_{x,i}(X_0) * ℓ_{y,j}(X_1)` in
`MvPolynomial (Fin 2) ℝ` associated with nodes `xNodes` and `yNodes`. -/
noncomputable def bivarLagrangeBasisPoly {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (i : Fin (n + 1)) (j : Fin (m + 1)) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.aeval (MvPolynomial.X 0) (Lagrange.basis Finset.univ xNodes i) *
    Polynomial.aeval (MvPolynomial.X 1) (Lagrange.basis Finset.univ yNodes j)

/-- Definitional formula for `bivarLagrangeBasisPoly`. -/
theorem bivarLagrangeBasisPoly_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    bivarLagrangeBasisPoly xNodes yNodes i j =
      Polynomial.aeval (MvPolynomial.X 0) (Lagrange.basis Finset.univ xNodes i) *
        Polynomial.aeval (MvPolynomial.X 1) (Lagrange.basis Finset.univ yNodes j) := by
  rfl

private lemma eval_aeval_X_fin2 (v : Fin 2 → ℝ) (k : Fin 2) (p : ℝ[X]) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X k) p) = p.eval (v k) := by
  change (MvPolynomial.aeval v) (Polynomial.aeval (MvPolynomial.X k) p) = p.eval (v k)
  have hcomp :
      (MvPolynomial.aeval v).comp
          (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ)) =
        Polynomial.aeval (v k) := by
    ext
    simp
  simpa using DFunLike.congr_fun hcomp p

@[simp, grind =]
theorem eval_bivarLagrangeBasisPoly {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (i : Fin (n + 1)) (j : Fin (m + 1)) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (bivarLagrangeBasisPoly xNodes yNodes i j) =
      (Lagrange.basis Finset.univ xNodes i).eval (v 0) *
        (Lagrange.basis Finset.univ yNodes j).eval (v 1) := by
  rw [bivarLagrangeBasisPoly_def, map_mul, eval_aeval_X_fin2, eval_aeval_X_fin2]

private lemma degreeOf_aeval_X_self_le (k : Fin 2) (p : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) p).degreeOf k ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.degreeOf_C_mul_le _ k _).trans ?_
  rw [MvPolynomial.degreeOf_X_self_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)

private lemma degreeOf_aeval_X_of_ne {l k : Fin 2} (hlk : l ≠ k) (p : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) p).degreeOf l = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le l _ _).trans (Finset.sup_le fun d _ ↦ ?_)
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.degreeOf_C_mul_le _ l _).trans ?_
  rw [MvPolynomial.degreeOf_X_pow_of_ne d hlk]

private lemma natDegree_lagrange_basis_le {M : ℕ} (ξ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    (Lagrange.basis Finset.univ ξ i).natDegree ≤ M := by
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (ξ i) (ξ j)).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hij : ξ i = ξ j
        · rw [hij, Lagrange.natDegree_basisDivisor_self]
          exact zero_le_one
        · rw [Lagrange.natDegree_basisDivisor_of_ne hij]
    _ = M := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- Every tensor-product Lagrange basis polynomial belongs to `bivarPolySpace n m`. -/
theorem bivarLagrangeBasisPoly_mem_bivarPolySpace {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    bivarLagrangeBasisPoly xNodes yNodes i j ∈ bivarPolySpace n m := by
  rw [mem_bivarPolySpace_iff, bivarLagrangeBasisPoly_def]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
    rw [degreeOf_aeval_X_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    exact (degreeOf_aeval_X_self_le 0 _).trans (natDegree_lagrange_basis_le xNodes i)
  · refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
    rw [degreeOf_aeval_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    exact (degreeOf_aeval_X_self_le 1 _).trans (natDegree_lagrange_basis_le yNodes j)

/-- The bivariate Lagrange interpolating polynomial
`∑ i, ∑ j, Φ (i, j) • bivarLagrangeBasisPoly xNodes yNodes i j` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def bivarInterpolatePoly {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) : MvPolynomial (Fin 2) ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), Φ (i, j) • bivarLagrangeBasisPoly xNodes yNodes i j

/-- Definitional double-sum expansion of `bivarInterpolatePoly`. -/
theorem bivarInterpolatePoly_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) :
    bivarInterpolatePoly xNodes yNodes Φ =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        Φ (i, j) • bivarLagrangeBasisPoly xNodes yNodes i j := by
  rfl

/-- Pointwise bivariate Lagrange interpolant
`z ↦ ∑ i, ∑ j, ℓ_{x,i}(z.1) * ℓ_{y,j}(z.2) * Φ (i, j)` on `ℝ × ℝ`. -/
noncomputable def bivarInterpolate {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (Lagrange.basis Finset.univ xNodes i).eval z.1 *
      (Lagrange.basis Finset.univ yNodes j).eval z.2 * Φ (i, j)

/-- Function-level unfolding of `bivarInterpolate`. -/
theorem bivarInterpolate_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) :
    bivarInterpolate xNodes yNodes Φ =
      fun z ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (Lagrange.basis Finset.univ xNodes i).eval z.1 *
          (Lagrange.basis Finset.univ yNodes j).eval z.2 * Φ (i, j) := by
  rfl

@[simp, grind =]
theorem bivarInterpolate_apply {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) :
    bivarInterpolate xNodes yNodes Φ z =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (Lagrange.basis Finset.univ xNodes i).eval z.1 *
          (Lagrange.basis Finset.univ yNodes j).eval z.2 * Φ (i, j) := by
  rfl

/-- Evaluating `bivarInterpolatePoly xNodes yNodes Φ` at `![z.1, z.2]` agrees with
`bivarInterpolate xNodes yNodes Φ z`. -/
theorem eval_bivarInterpolatePoly_eq_bivarInterpolate {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) :
    MvPolynomial.eval ![z.1, z.2] (bivarInterpolatePoly xNodes yNodes Φ) =
      bivarInterpolate xNodes yNodes Φ z := by
  rw [bivarInterpolatePoly_def, bivarInterpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_bivarLagrangeBasisPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every bivariate Lagrange interpolating polynomial `bivarInterpolatePoly xNodes yNodes Φ`
belongs to `bivarPolySpace n m`. -/
theorem bivarInterpolatePoly_mem_bivarPolySpace {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) :
    bivarInterpolatePoly xNodes yNodes Φ ∈ bivarPolySpace n m := by
  rw [bivarInterpolatePoly_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (bivarLagrangeBasisPoly_mem_bivarPolySpace xNodes yNodes i j)

/-- Iterated univariate reconstruction formula for `bivarInterpolate`, reconstructing
first along the second coordinate and then along the first coordinate. -/
theorem bivarInterpolate_eq_nodalReconstruct_fst {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) :
    bivarInterpolate xNodes yNodes Φ z =
      Lagrange.nodalReconstruct xNodes
        (fun i ↦ Lagrange.nodalReconstruct yNodes (fun j ↦ Φ (i, j)) z.2) z.1 := by
  simp only [bivarInterpolate_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Iterated univariate reconstruction formula for `bivarInterpolate`, reconstructing
first along the first coordinate and then along the second coordinate. -/
theorem bivarInterpolate_eq_nodalReconstruct_snd {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) :
    bivarInterpolate xNodes yNodes Φ z =
      Lagrange.nodalReconstruct yNodes
        (fun j ↦ Lagrange.nodalReconstruct xNodes (fun i ↦ Φ (i, j)) z.1) z.2 := by
  simp only [bivarInterpolate_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal interpolation property: for injective `xNodes` and `yNodes`, `bivarInterpolate`
reproduces `Φ (i, j)` at every tensor-grid node `(xNodes i, yNodes j)`. -/
theorem bivarInterpolate_nodes {n m : ℕ} {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    (hx : Function.Injective xNodes) (hy : Function.Injective yNodes) (Φ : DiscreteGrid n m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    bivarInterpolate xNodes yNodes Φ (xNodes i, yNodes j) = Φ (i, j) := by
  rw [bivarInterpolate_eq_nodalReconstruct_fst, Lagrange.nodalReconstruct_node hx,
    Lagrange.nodalReconstruct_node hy]

private lemma bivarInterpolatePoly_sum {ι : Type*} {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (s : Finset ι) (Φ : ι → DiscreteGrid n m) :
    bivarInterpolatePoly xNodes yNodes (fun ij ↦ ∑ a ∈ s, Φ a ij) =
      ∑ a ∈ s, bivarInterpolatePoly xNodes yNodes (Φ a) := by
  simp only [bivarInterpolatePoly_def, Finset.sum_smul]
  trans ∑ i : Fin (n + 1), ∑ a ∈ s, ∑ j : Fin (m + 1),
      Φ a (i, j) • bivarLagrangeBasisPoly xNodes yNodes i j
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

private lemma bivarInterpolatePoly_smul {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (c : ℝ) (Φ : DiscreteGrid n m) :
    bivarInterpolatePoly xNodes yNodes (fun ij ↦ c * Φ ij) =
      c • bivarInterpolatePoly xNodes yNodes Φ := by
  simp only [bivarInterpolatePoly_def, Finset.smul_sum, mul_smul]

private lemma aeval_X_eq_sum_basis {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (k : Fin 2) {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) p =
      ∑ i : Fin (M + 1), p.eval (ξ i) •
        Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ)
          (Lagrange.basis Finset.univ ξ i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  conv_lhs => rw [Lagrange.eq_interpolate hξ.injOn hdeg, Lagrange.interpolate_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.smul_def]

private lemma bivarInterpolatePoly_monomial {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    (s : Fin 2 →₀ ℕ) (hs0 : s 0 ≤ n) (hs1 : s 1 ≤ m) (c : ℝ) :
    bivarInterpolatePoly xNodes yNodes
        (fun ij ↦ MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] (MvPolynomial.monomial s c)) =
      MvPolynomial.monomial s c := by
  have hmon : MvPolynomial.monomial s c =
      c • (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
          (Polynomial.X ^ s 0 : ℝ[X]) *
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
          (Polynomial.X ^ s 1 : ℝ[X])) := by
    rw [MvPolynomial.monomial_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp
  have hev : ∀ ij : Fin (n + 1) × Fin (m + 1),
      MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] (MvPolynomial.monomial s c) =
        c * ((Polynomial.X ^ s 0 : ℝ[X]).eval (xNodes ij.1) *
          (Polynomial.X ^ s 1 : ℝ[X]).eval (yNodes ij.2)) := fun ij ↦ by
    rw [hmon, Algebra.smul_def, map_mul, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      eval_aeval_X_fin2, eval_aeval_X_fin2]
    simp
  simp_rw [hev]
  rw [bivarInterpolatePoly_smul, hmon]
  congr 1
  rw [aeval_X_eq_sum_basis hx 0 ((Polynomial.natDegree_X_pow_le (s 0)).trans hs0),
    aeval_X_eq_sum_basis hy 1 ((Polynomial.natDegree_X_pow_le (s 1)).trans hs1),
    Finset.sum_mul_sum, bivarInterpolatePoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, bivarLagrangeBasisPoly_def]

/-- **Bivariate polynomial reproduction**: for injective `xNodes` and `yNodes`, every bivariate
polynomial `p ∈ bivarPolySpace n m` is reconstructed from its values on the `(n + 1) × (m + 1)`
tensor grid. -/
theorem bivarInterpolatePoly_eval_eq_self {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ bivarPolySpace n m) :
    bivarInterpolatePoly xNodes yNodes (fun ij ↦ MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] p) =
      p := by
  rw [mem_bivarPolySpace_iff] at hp
  conv_rhs => rw [p.as_sum]
  have hev : ∀ ij : Fin (n + 1) × Fin (m + 1),
      MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] p =
        ∑ s ∈ p.support,
          MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] (MvPolynomial.monomial s (p.coeff s)) :=
    fun ij ↦ by
      conv_lhs => rw [p.as_sum]
      exact map_sum _ _ _
  simp_rw [hev]
  rw [bivarInterpolatePoly_sum]
  exact Finset.sum_congr rfl fun s hs ↦
    bivarInterpolatePoly_monomial hx hy s
      ((MvPolynomial.monomial_le_degreeOf 0 hs).trans hp.1)
      ((MvPolynomial.monomial_le_degreeOf 1 hs).trans hp.2) (p.coeff s)

/-- Linear equivalence between `bivarPolySpace n m` and `DiscreteGrid n m` given by nodal evaluation
at `(xNodes i, yNodes j)` and inverse `bivarInterpolatePoly xNodes yNodes`, for injective node
families `xNodes` and `yNodes`. -/
noncomputable def bivarPolyEquivGrid {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes)
    (hy : Function.Injective yNodes) :
    bivarPolySpace n m ≃ₗ[ℝ] DiscreteGrid n m where
  toFun p ij := MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] p.1
  map_add' p q := funext fun ij ↦ map_add _ p.1 q.1
  map_smul' c p := funext fun ij ↦ by
    simp [Algebra.smul_def]
  invFun Φ := ⟨bivarInterpolatePoly xNodes yNodes Φ,
    bivarInterpolatePoly_mem_bivarPolySpace xNodes yNodes Φ⟩
  left_inv p := Subtype.ext (bivarInterpolatePoly_eval_eq_self hx hy p.2)
  right_inv Φ := funext fun ⟨i, j⟩ ↦ by
    dsimp only
    rw [eval_bivarInterpolatePoly_eq_bivarInterpolate (z := (xNodes i, yNodes j)),
      bivarInterpolate_nodes hx hy]

@[simp, grind =]
theorem bivarPolyEquivGrid_apply {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes)
    (hy : Function.Injective yNodes) (p : bivarPolySpace n m)
    (ij : Fin (n + 1) × Fin (m + 1)) :
    bivarPolyEquivGrid hx hy p ij = MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] p.1 := by
  rfl

@[simp, grind =]
theorem coe_bivarPolyEquivGrid_symm_apply {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes)
    (hy : Function.Injective yNodes) (Φ : DiscreteGrid n m) :
    ((bivarPolyEquivGrid hx hy).symm Φ : MvPolynomial (Fin 2) ℝ) =
      bivarInterpolatePoly xNodes yNodes Φ := by
  rfl

private lemma injective_finNatCast {M : ℕ} :
    Function.Injective (fun i : Fin (M + 1) ↦ (i : ℝ)) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_inj.mp h)

/-- `bivarPolySpace n m` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalBivarPolySpace (n m : ℕ) :
    FiniteDimensional ℝ (bivarPolySpace n m) :=
  (bivarPolyEquivGrid (n := n) (m := m) injective_finNatCast injective_finNatCast).symm
    |>.finiteDimensional

/-- The dimension of `bivarPolySpace n m` over `ℝ` equals `(n + 1) * (m + 1)`. -/
theorem finrank_bivarPolySpace (n m : ℕ) :
    Module.finrank ℝ (bivarPolySpace n m) = (n + 1) * (m + 1) := by
  let e := (bivarPolyEquivGrid (n := n) (m := m) injective_finNatCast injective_finNatCast).trans
    (discreteGridLinearEquiv n m)
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-! ### Collocated partial derivatives via univariate Lagrange differentiation matrices -/

/-- **First-variable collocated partial derivative identity**: for injective `yNodes`,
differentiating the bivariate Lagrange interpolant of `(i, j) ↦ b (xNodes i) (yNodes j) * Φ (i, j)`
with respect to the first variable along `y = yNodes j` at `x = xNodes i` reduces to the univariate
`Lagrange.derivMatrix` sum along column `j`. -/
theorem deriv_fst_bivarInterpolate_mul_node {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    {yNodes : Fin (m + 1) → ℝ} (hy : Function.Injective yNodes) (b : ℝ → ℝ → ℝ)
    (Φ : DiscreteGrid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    deriv (fun x ↦ bivarInterpolate xNodes yNodes
        (fun ij ↦ b (xNodes ij.1) (yNodes ij.2) * Φ ij) (x, yNodes j)) (xNodes i) =
      ∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i k * b (xNodes k) (yNodes j) * Φ (k, j) := by
  have hfun : (fun x ↦ bivarInterpolate xNodes yNodes
        (fun ij ↦ b (xNodes ij.1) (yNodes ij.2) * Φ ij) (x, yNodes j)) =
      Lagrange.nodalReconstruct xNodes (fun k ↦ b (xNodes k) (yNodes j) * Φ (k, j)) := by
    ext x
    rw [bivarInterpolate_eq_nodalReconstruct_fst]
    dsimp only
    have hinner : (fun k ↦ Lagrange.nodalReconstruct yNodes
          (fun h ↦ b (xNodes k) (yNodes h) * Φ (k, h)) (yNodes j)) =
        fun k ↦ b (xNodes k) (yNodes j) * Φ (k, j) :=
      funext fun k ↦ Lagrange.nodalReconstruct_node hy _ j
    rw [hinner]
  rw [hfun, Lagrange.deriv_nodalReconstruct_node_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_assoc]

/-- **Second-variable collocated partial derivative identity**: for injective `xNodes`,
differentiating the bivariate Lagrange interpolant of `(i, j) ↦ d (xNodes i) (yNodes j) * Φ (i, j)`
with respect to the second variable along `x = xNodes i` at `y = yNodes j` reduces to the univariate
`Lagrange.derivMatrix` sum along row `i`. -/
theorem deriv_snd_bivarInterpolate_mul_node {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    (hx : Function.Injective xNodes) (yNodes : Fin (m + 1) → ℝ) (d : ℝ → ℝ → ℝ)
    (Φ : DiscreteGrid n m) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    deriv (fun y ↦ bivarInterpolate xNodes yNodes
        (fun ij ↦ d (xNodes ij.1) (yNodes ij.2) * Φ ij) (xNodes i, y)) (yNodes j) =
      ∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j h * d (xNodes i) (yNodes h) * Φ (i, h) := by
  have hfun : (fun y ↦ bivarInterpolate xNodes yNodes
        (fun ij ↦ d (xNodes ij.1) (yNodes ij.2) * Φ ij) (xNodes i, y)) =
      Lagrange.nodalReconstruct yNodes (fun h ↦ d (xNodes i) (yNodes h) * Φ (i, h)) := by
    ext y
    rw [bivarInterpolate_eq_nodalReconstruct_snd]
    dsimp only
    have hinner : (fun h ↦ Lagrange.nodalReconstruct xNodes
          (fun k ↦ d (xNodes k) (yNodes h) * Φ (k, h)) (xNodes i)) =
        fun h ↦ d (xNodes i) (yNodes h) * Φ (i, h) :=
      funext fun h ↦ Lagrange.nodalReconstruct_node hx _ i
    rw [hinner]
  rw [hfun, Lagrange.deriv_nodalReconstruct_node_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_assoc]

/-- Specialization of `deriv_fst_bivarInterpolate_mul_node` to unit weight `b = 1`. -/
theorem deriv_fst_bivarInterpolate_node {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    {yNodes : Fin (m + 1) → ℝ} (hy : Function.Injective yNodes) (Φ : DiscreteGrid n m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    deriv (fun x ↦ bivarInterpolate xNodes yNodes Φ (x, yNodes j)) (xNodes i) =
      ∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i k * Φ (k, j) := by
  simpa using deriv_fst_bivarInterpolate_mul_node xNodes hy (fun _ _ ↦ 1) Φ i j

/-- Specialization of `deriv_snd_bivarInterpolate_mul_node` to unit weight `d = 1`. -/
theorem deriv_snd_bivarInterpolate_node {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    (hx : Function.Injective xNodes) (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    deriv (fun y ↦ bivarInterpolate xNodes yNodes Φ (xNodes i, y)) (yNodes j) =
      ∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j h * Φ (i, h) := by
  simpa using deriv_snd_bivarInterpolate_mul_node hx yNodes (fun _ _ ↦ 1) Φ i j

/-! ### Ascending Chebyshev extremal nodes and bivariate Lebesgue constant bound -/

/-- Ascending Chebyshev extremal (Chebyshev–Lobatto) nodes on `[x₀, xBar]`, defined by reflecting
and affinely scaling `Polynomial.Chebyshev.clenshawCurtisNode n i = cos (i * π / n)`. -/
noncomputable def chebyshevExtremalNodes (x₀ xBar : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (x₀ + xBar) / 2 - (xBar - x₀) / 2 * Polynomial.Chebyshev.clenshawCurtisNode n i

/-- Definitional affine formula for `chebyshevExtremalNodes`. -/
theorem chebyshevExtremalNodes_def (x₀ xBar : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    chebyshevExtremalNodes x₀ xBar n i =
      (x₀ + xBar) / 2 - (xBar - x₀) / 2 * Polynomial.Chebyshev.clenshawCurtisNode n i := by
  rfl

/-- The initial Chebyshev extremal node equals the left endpoint `x₀`. -/
@[simp, grind =]
theorem chebyshevExtremalNodes_zero (x₀ xBar : ℝ) (n : ℕ) :
    chebyshevExtremalNodes x₀ xBar n 0 = x₀ := by
  rw [chebyshevExtremalNodes_def, Polynomial.Chebyshev.clenshawCurtisNode_zero]
  ring

/-- For `1 ≤ n`, the final Chebyshev extremal node equals the right endpoint `xBar`. -/
theorem chebyshevExtremalNodes_last (x₀ xBar : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    chebyshevExtremalNodes x₀ xBar n (Fin.last n) = xBar := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [chebyshevExtremalNodes_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Fin.val_last,
    mul_div_cancel_left₀ _ hn_ne, Real.cos_pi]
  ring

/-- For `x₀ < xBar`, `chebyshevExtremalNodes x₀ xBar n` is strictly increasing on `Fin (n + 1)`. -/
theorem strictMono_chebyshevExtremalNodes {x₀ xBar : ℝ} (hx : x₀ < xBar) (n : ℕ) :
    StrictMono (chebyshevExtremalNodes x₀ xBar n) := by
  intro i j hij
  rw [chebyshevExtremalNodes_def, chebyshevExtremalNodes_def]
  have hanti : Polynomial.Chebyshev.clenshawCurtisNode n j <
      Polynomial.Chebyshev.clenshawCurtisNode n i :=
    Polynomial.Chebyshev.strictAnti_clenshawCurtisNode n hij
  have hpos : 0 < (xBar - x₀) / 2 := half_pos (sub_pos.mpr hx)
  have hmul := mul_lt_mul_of_pos_left hanti hpos
  linarith

/-- For `x₀ < xBar`, the `(n + 1)` Chebyshev extremal nodes on `[x₀, xBar]` are pairwise
distinct. -/
theorem injective_chebyshevExtremalNodes {x₀ xBar : ℝ} (hx : x₀ < xBar) (n : ℕ) :
    Function.Injective (chebyshevExtremalNodes x₀ xBar n) :=
  (strictMono_chebyshevExtremalNodes hx n).injective

/-- For `x₀ ≤ xBar`, every Chebyshev extremal node belongs to `Set.Icc x₀ xBar`. -/
theorem chebyshevExtremalNodes_mem_Icc {x₀ xBar : ℝ} (hx : x₀ ≤ xBar) (n : ℕ) (i : Fin (n + 1)) :
    chebyshevExtremalNodes x₀ xBar n i ∈ Set.Icc x₀ xBar := by
  rw [chebyshevExtremalNodes_def]
  have hc := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n i
  constructor <;> nlinarith [hc.1, hc.2, hx]

/-- Pointwise bivariate Lebesgue sum
`∑ i, ∑ j, |ℓ_{x,i}(z.1) * ℓ_{y,j}(z.2)|` on `ℝ × ℝ` associated with `xNodes` and `yNodes`. -/
noncomputable def bivarLebesgueSum {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
      (Lagrange.basis Finset.univ yNodes j).eval z.2|

/-- Function-level unfolding of `bivarLebesgueSum`. -/
theorem bivarLebesgueSum_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ) :
    bivarLebesgueSum xNodes yNodes =
      fun z ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
          (Lagrange.basis Finset.univ yNodes j).eval z.2| := by
  rfl

@[simp, grind =]
theorem bivarLebesgueSum_apply {n m : ℕ} (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ)
    (z : ℝ × ℝ) :
    bivarLebesgueSum xNodes yNodes z =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
          (Lagrange.basis Finset.univ yNodes j).eval z.2| := by
  rfl

/-- The pointwise bivariate Lebesgue sum is everywhere nonnegative. -/
theorem bivarLebesgueSum_nonneg {n m : ℕ} (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ)
    (z : ℝ × ℝ) :
    0 ≤ bivarLebesgueSum xNodes yNodes z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Tensor-product factorization of the bivariate Lebesgue sum into the product of univariate
`Lagrange.lebesgueSum` values. -/
theorem bivarLebesgueSum_eq_mul_lebesgueSum {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (z : ℝ × ℝ) :
    bivarLebesgueSum xNodes yNodes z =
      Lagrange.lebesgueSum xNodes z.1 * Lagrange.lebesgueSum yNodes z.2 := by
  rw [bivarLebesgueSum_apply, Lagrange.lebesgueSum_apply, Lagrange.lebesgueSum_apply,
    Finset.sum_mul_sum]
  simp_rw [abs_mul]

/-- Pointwise stability bound for `bivarInterpolate` in terms of
`bivarLebesgueSum` and a uniform nodal bound `M`. -/
theorem abs_bivarInterpolate_le_bivarLebesgueSum_mul {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) {M : ℝ}
    (hΦ : ∀ ij : Fin (n + 1) × Fin (m + 1), |Φ ij| ≤ M) (z : ℝ × ℝ) :
    |bivarInterpolate xNodes yNodes Φ z| ≤ bivarLebesgueSum xNodes yNodes z * M := by
  calc |bivarInterpolate xNodes yNodes Φ z|
      ≤ ∑ i : Fin (n + 1), |∑ j : Fin (m + 1),
          (Lagrange.basis Finset.univ xNodes i).eval z.1 *
            (Lagrange.basis Finset.univ yNodes j).eval z.2 * Φ (i, j)| := by
        rw [bivarInterpolate_apply]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
            (Lagrange.basis Finset.univ yNodes j).eval z.2 * Φ (i, j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
            (Lagrange.basis Finset.univ yNodes j).eval z.2| * |Φ (i, j)| := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          |(Lagrange.basis Finset.univ xNodes i).eval z.1 *
            (Lagrange.basis Finset.univ yNodes j).eval z.2| * M := by
        gcongr with i _ j _
        exact hΦ (i, j)
    _ = bivarLebesgueSum xNodes yNodes z * M := by
        rw [bivarLebesgueSum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Pointwise stability bound for `bivarInterpolate` in terms of
`bivarLebesgueSum` and the sup-norm `‖Φ‖` on `DiscreteGrid n m`. -/
theorem abs_bivarInterpolate_le_bivarLebesgueSum_mul_norm {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (z : ℝ × ℝ) :
    |bivarInterpolate xNodes yNodes Φ z| ≤ bivarLebesgueSum xNodes yNodes z * ‖Φ‖ :=
  abs_bivarInterpolate_le_bivarLebesgueSum_mul xNodes yNodes Φ
    (fun ij ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm Φ ij) z

/-- Logarithmic upper bound on the univariate Lebesgue sum for ascending Chebyshev extremal nodes
on `[x₀, xBar]`: for `1 ≤ n`, `x₀ < xBar`, and `t ∈ Set.Icc x₀ xBar`,
`Lagrange.lebesgueSum (chebyshevExtremalNodes x₀ xBar n) t ≤ 2 * π + 6 + 3 * log n`. -/
theorem lebesgueSum_chebyshevExtremalNodes_le {x₀ xBar : ℝ} (hx : x₀ < xBar) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc x₀ xBar) :
    Lagrange.lebesgueSum (chebyshevExtremalNodes x₀ xBar n) t ≤
      2 * Real.pi + 6 + 3 * Real.log n := by
  have hdx : 0 < xBar - x₀ := sub_pos.mpr hx
  set t₀ : ℝ := (x₀ + xBar) / 2
  set dt : ℝ := -((xBar - x₀) / 2)
  have hdt : dt ≠ 0 := neg_ne_zero.mpr (half_pos hdx).ne'
  set τ : ℝ := (x₀ + xBar - 2 * t) / (xBar - x₀)
  have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hdx]
      linarith [ht.2]
    · rw [div_le_iff₀ hdx]
      linarith [ht.1]
  have ht_eq : t = t₀ + dt * τ := by
    dsimp only [t₀, dt, τ]
    field_simp [hdx.ne']
    ring
  have hnodes_eq : chebyshevExtremalNodes x₀ xBar n =
      fun k ↦ t₀ + dt * Polynomial.Chebyshev.clenshawCurtisNode n k := by
    ext k
    rw [chebyshevExtremalNodes_def]
    dsimp only [t₀, dt]
    ring
  have hsum_eq : Lagrange.lebesgueSum (chebyshevExtremalNodes x₀ xBar n) t =
      Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.clenshawCurtisNode n)
        ⟨τ, hτ_mem⟩ := by
    rw [Lagrange.lebesgueSum_apply, Lagrange.lebesgueFunction_apply, hnodes_eq, ht_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lagrange.eval_basis_affine hdt]
  calc Lagrange.lebesgueSum (chebyshevExtremalNodes x₀ xBar n) t
      = Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.clenshawCurtisNode n)
          ⟨τ, hτ_mem⟩ := hsum_eq
    _ ≤ |Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.clenshawCurtisNode n)
          ⟨τ, hτ_mem⟩| := le_abs_self _
    _ ≤ Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.clenshawCurtisNode n) := by
        simpa only [Real.norm_eq_abs, ← Lagrange.lebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm
            (Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.clenshawCurtisNode n))
            ⟨τ, hτ_mem⟩
    _ ≤ 2 * Real.pi + 6 + 3 * Real.log n :=
        Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le hn

/-- **Logarithmic bivariate Lebesgue bound for Chebyshev extremal tensor grids**: for `1 ≤ n`,
`1 ≤ m`, `x₀ < xBar`, `y₀ < yBar`, and every `z ∈ Set.Icc x₀ xBar ×ˢ Set.Icc y₀ yBar`, the
bivariate Lebesgue sum is bounded by `(2 * π + 6 + 3 * log n) * (2 * π + 6 + 3 * log m)`. -/
theorem bivarLebesgueSum_chebyshevExtremalNodes_le {x₀ xBar y₀ yBar : ℝ} (hx : x₀ < xBar)
    (hy : y₀ < yBar) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {z : ℝ × ℝ}
    (hz : z ∈ Set.Icc x₀ xBar ×ˢ Set.Icc y₀ yBar) :
    bivarLebesgueSum (chebyshevExtremalNodes x₀ xBar n) (chebyshevExtremalNodes y₀ yBar m) z ≤
      (2 * Real.pi + 6 + 3 * Real.log n) * (2 * Real.pi + 6 + 3 * Real.log m) := by
  rw [bivarLebesgueSum_eq_mul_lebesgueSum]
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hbd_n : 0 ≤ 2 * Real.pi + 6 + 3 * Real.log n := by positivity
  exact mul_le_mul (lebesgueSum_chebyshevExtremalNodes_le hx hn hz.1)
    (lebesgueSum_chebyshevExtremalNodes_le hy hm hz.2)
    (Lagrange.lebesgueSum_nonneg _ _) hbd_n

/-! ### Separable interpolation factorization, repaired error identity, and sign counterexample -/

/-- **Separable tensor-product interpolation factorization**: the bivariate Lagrange interpolant of
a separable grid `(i, j) ↦ f (xNodes i) * g (yNodes j)` factors pointwise as the product of the two
univariate `Lagrange.nodalReconstruct` interpolants. -/
theorem bivarInterpolate_separable {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2)) (x, y) =
      Lagrange.nodalReconstruct xNodes (f ∘ xNodes) x *
        Lagrange.nodalReconstruct yNodes (g ∘ yNodes) y := by
  rw [bivarInterpolate_apply, Lagrange.nodalReconstruct_apply, Lagrange.nodalReconstruct_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul]
  ring

/-- Pointwise univariate Lagrange interpolation error
`x ↦ f x - Lagrange.nodalReconstruct xNodes (f ∘ xNodes) x`. -/
noncomputable def univarInterpError {n : ℕ} (xNodes : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - Lagrange.nodalReconstruct xNodes (f ∘ xNodes) x

/-- Function-level unfolding of `univarInterpError`. -/
theorem univarInterpError_def {n : ℕ} (xNodes : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    univarInterpError xNodes f =
      fun x ↦ f x - Lagrange.nodalReconstruct xNodes (f ∘ xNodes) x := by
  rfl

@[simp, grind =]
theorem univarInterpError_apply {n : ℕ} (xNodes : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    univarInterpError xNodes f x = f x - Lagrange.nodalReconstruct xNodes (f ∘ xNodes) x := by
  rfl

/-- **Exact bivariate error decomposition for separable functions**: for any node families `xNodes`,
`yNodes` and functions `f, g : ℝ → ℝ`, the bivariate interpolation error of `(x, y) ↦ f x * g y`
equals `e_n(f)(x) * g(y) + f(x) * e_m(g)(y) - e_n(f)(x) * e_m(g)(y)`. -/
theorem bivar_separable_interp_error_eq {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    f x * g y -
        bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2)) (x, y) =
      univarInterpError xNodes f x * g y + f x * univarInterpError yNodes g y -
        univarInterpError xNodes f x * univarInterpError yNodes g y := by
  rw [bivarInterpolate_separable, univarInterpError_apply, univarInterpError_apply]
  ring

/-- **Triangle-inequality bound for separable bivariate interpolation error**: the modulus of the
bivariate interpolation error of `(x, y) ↦ f x * g y` is bounded by
`|e_n(f)(x)| * |g(y)| + |f(x)| * |e_m(g)(y)| + |e_n(f)(x)| * |e_m(g)(y)|`. -/
theorem abs_bivar_separable_interp_error_le {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (f g : ℝ → ℝ) (x y : ℝ) :
    |f x * g y -
        bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2)) (x, y)| ≤
      |univarInterpError xNodes f x| * |g y| + |f x| * |univarInterpError yNodes g y| +
        |univarInterpError xNodes f x| * |univarInterpError yNodes g y| := by
  rw [bivar_separable_interp_error_eq]
  calc |univarInterpError xNodes f x * g y + f x * univarInterpError yNodes g y -
          univarInterpError xNodes f x * univarInterpError yNodes g y|
      ≤ |univarInterpError xNodes f x * g y + f x * univarInterpError yNodes g y| +
          |univarInterpError xNodes f x * univarInterpError yNodes g y| := abs_sub _ _
    _ ≤ (|univarInterpError xNodes f x * g y| + |f x * univarInterpError yNodes g y|) +
          |univarInterpError xNodes f x * univarInterpError yNodes g y| := by
        gcongr
        exact abs_add_le _ _
    _ = |univarInterpError xNodes f x| * |g y| + |f x| * |univarInterpError yNodes g y| +
          |univarInterpError xNodes f x| * |univarInterpError yNodes g y| := by
        rw [abs_mul, abs_mul, abs_mul]

/-- **Sign witness for separable bivariate interpolation error on Chebyshev extremal nodes**: on
`[0, 1]²` with `n = m = 1`, `xNodes = yNodes = chebyshevExtremalNodes 0 1 1`, and `f(x) = x²`,
`g(y) = y²` evaluated at `(1 / 2, 1 / 2)`, the true bivariate interpolation error equals `-3 / 16`,
whereas replacing `- e_1(f) * e_1(g)` by `+ e_1(f) * e_1(g)` yields `-1 / 16 ≠ -3 / 16`. -/
theorem erratum_unibi_printed_sign_counterexample :
    let xNodes : Fin 2 → ℝ := chebyshevExtremalNodes 0 1 1
    let yNodes : Fin 2 → ℝ := chebyshevExtremalNodes 0 1 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun y ↦ y ^ 2
    f (1 / 2) * g (1 / 2) -
        bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2))
          (1 / 2, 1 / 2) = -3 / 16 ∧
      univarInterpError xNodes f (1 / 2) * g (1 / 2) +
          f (1 / 2) * univarInterpError yNodes g (1 / 2) +
          univarInterpError xNodes f (1 / 2) * univarInterpError yNodes g (1 / 2) = -1 / 16 ∧
      f (1 / 2) * g (1 / 2) -
          bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2))
            (1 / 2, 1 / 2) ≠
        univarInterpError xNodes f (1 / 2) * g (1 / 2) +
          f (1 / 2) * univarInterpError yNodes g (1 / 2) +
          univarInterpError xNodes f (1 / 2) * univarInterpError yNodes g (1 / 2) := by
  intro xNodes yNodes f g
  have hinj : Function.Injective xNodes :=
    injective_chebyshevExtremalNodes zero_lt_one 1
  have hx0 : xNodes 0 = 0 := chebyshevExtremalNodes_zero 0 1 1
  have hx1 : xNodes 1 = 1 := chebyshevExtremalNodes_last 0 1 le_rfl
  have hsample : (f ∘ xNodes) = fun j : Fin 2 ↦ (Polynomial.X : ℝ[X]).eval (xNodes j) := by
    ext j
    fin_cases j
    · simp [f, hx0]
    · change f (xNodes 1) = (Polynomial.X : ℝ[X]).eval (xNodes 1)
      simp [f, hx1]
  have hrecon : Lagrange.nodalReconstruct xNodes (f ∘ xNodes) (1 / 2) = 1 / 2 := by
    rw [hsample, Lagrange.nodalReconstruct_eval_poly hinj Polynomial.natDegree_X_le]
    simp
  have herr : univarInterpError xNodes f (1 / 2) = -1 / 4 := by
    rw [univarInterpError_apply, hrecon]
    dsimp only [f]
    norm_num
  have hbiv : f (1 / 2) * g (1 / 2) -
      bivarInterpolate xNodes yNodes (fun ij ↦ f (xNodes ij.1) * g (yNodes ij.2))
        (1 / 2, 1 / 2) = -3 / 16 := by
    rw [bivarInterpolate_separable]
    change f (1 / 2) * f (1 / 2) -
      Lagrange.nodalReconstruct xNodes (f ∘ xNodes) (1 / 2) *
        Lagrange.nodalReconstruct xNodes (f ∘ xNodes) (1 / 2) = -3 / 16
    rw [hrecon]
    dsimp only [f]
    norm_num
  have hplus : univarInterpError xNodes f (1 / 2) * g (1 / 2) +
      f (1 / 2) * univarInterpError yNodes g (1 / 2) +
      univarInterpError xNodes f (1 / 2) * univarInterpError yNodes g (1 / 2) = -1 / 16 := by
    change univarInterpError xNodes f (1 / 2) * f (1 / 2) +
      f (1 / 2) * univarInterpError xNodes f (1 / 2) +
      univarInterpError xNodes f (1 / 2) * univarInterpError xNodes f (1 / 2) = -1 / 16
    rw [herr]
    dsimp only [f]
    norm_num
  refine ⟨hbiv, hplus, ?_⟩
  rw [hbiv, hplus]
  norm_num

end Papers.arxiv_2109_03206

end
