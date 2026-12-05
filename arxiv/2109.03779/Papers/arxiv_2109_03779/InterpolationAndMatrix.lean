module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Occorsio, Giuliana Ramella, Woula
   Themistoclakis, "Lagrange-Chebyshev Interpolation for image resizing", arXiv:2109.03779,
   https://arxiv.org/abs/2109.03779. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03779.NodesAndGrid
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroBasis

/-!
# Bivariate Lagrange-Chebyshev Interpolation, Matrix Factorization, and RGB Image Resizing

This module formalizes the bivariate tensor-product Lagrange-Chebyshev interpolation operator,
its Vandermonde-like matrix representation, its trigonometric fast-cosine-transform evaluation
formulas, and its extension to three-channel RGB color images:

1. **Fundamental Lagrange polynomials and trigonometric expansion**: univariate fundamental
   Lagrange polynomials `lagrangeBasis` on first-kind Chebyshev zero nodes `chebyshevNode`, product
   formula, Kronecker delta and partition-of-unity properties, identification with
   `Polynomial.Chebyshev.chebyshevZeroNode`, and closed-form cosine-sum expansion.
2. **Bivariate tensor-product Lagrange-Chebyshev polynomial and nodal interpolation**: the
   multivariate polynomial interpolant `lciMvPoly`, pointwise evaluation `lciEval`, function
   interpolation operator `lciInterp`, and exact nodal interpolation on $n \times m$ Chebyshev
   grids for $n, m > 0$.
3. **Resized gray-level images and two-sided matrix factorization**: the resized output matrix
   `lciResizeGray`, function-sampled resizing `lciResizeGrayFromFn`, Vandermonde-like evaluation
   matrices `lagrangeEvalMatrix`, the matrix factorization $I^{\mathrm{out}} = V_1^{\mathsf{T}}
   I^{\mathrm{in}} V_2$, and fast cosine-sum entries of $V_1$ and $V_2$.
4. **RGB color image resizing and concrete witness**: channelwise three-component color
   interpolation `lciInterpRGB`, resized RGB image `lciResizeRGB`, channelwise matrix product
   factorization, and a concrete $2 \times 2 \to 3 \times 3$ bilinear polynomial reproduction
   witness.

## Main declarations

* `Papers.arxiv_2109_03779.lagrangeBasis`, `Papers.arxiv_2109_03779.lagrangeBasis_def`,
  `Papers.arxiv_2109_03779.eval_lagrangeBasis_eq_prod`,
  `Papers.arxiv_2109_03779.lagrangeBasis_succ_eq_basis`,
  `Papers.arxiv_2109_03779.eval_lagrangeBasis_self`,
  `Papers.arxiv_2109_03779.eval_lagrangeBasis_of_ne`,
  `Papers.arxiv_2109_03779.sum_eval_lagrangeBasis`,
  `Papers.arxiv_2109_03779.eval_lagrangeBasis_cos`: fundamental Lagrange polynomials on
  Chebyshev zeros and their trigonometric cosine expansion.
* `Papers.arxiv_2109_03779.lciMvPoly`, `Papers.arxiv_2109_03779.lciMvPoly_def`,
  `Papers.arxiv_2109_03779.lciMvPoly_succ_eq_tensorInterpolate2D`,
  `Papers.arxiv_2109_03779.lciEval`, `Papers.arxiv_2109_03779.lciEval_def`,
  `Papers.arxiv_2109_03779.lciEval_eq_sum`, `Papers.arxiv_2109_03779.lciInterp`,
  `Papers.arxiv_2109_03779.lciInterp_def`, `Papers.arxiv_2109_03779.lciInterp_eq_sum`,
  `Papers.arxiv_2109_03779.lciEval_chebyshevNode`,
  `Papers.arxiv_2109_03779.lciInterp_chebyshevNode`: bivariate tensor-product Lagrange-Chebyshev
  interpolant and nodal interpolation property.
* `Papers.arxiv_2109_03779.lciResizeGray`, `Papers.arxiv_2109_03779.lciResizeGray_def`,
  `Papers.arxiv_2109_03779.lciResizeGray_apply`,
  `Papers.arxiv_2109_03779.lciResizeGrayFromFn`,
  `Papers.arxiv_2109_03779.lciResizeGrayFromFn_def`,
  `Papers.arxiv_2109_03779.lciResizeGrayFromFn_apply`,
  `Papers.arxiv_2109_03779.lagrangeEvalMatrix`,
  `Papers.arxiv_2109_03779.lagrangeEvalMatrix_def`,
  `Papers.arxiv_2109_03779.lagrangeEvalMatrix_apply`,
  `Papers.arxiv_2109_03779.lagrangeEvalMatrix_succ_eq_evalMatrix`,
  `Papers.arxiv_2109_03779.lciResizeGray_eq_transpose_mul`,
  `Papers.arxiv_2109_03779.lagrangeEvalMatrix_apply_cos`: resized gray-level output matrix,
  Vandermonde-like matrices, two-sided matrix factorization, and fast cosine entries.
* `Papers.arxiv_2109_03779.lciInterpRGB`, `Papers.arxiv_2109_03779.lciInterpRGB_def`,
  `Papers.arxiv_2109_03779.lciInterpRGB_chebyshevNode`,
  `Papers.arxiv_2109_03779.lciResizeRGB`, `Papers.arxiv_2109_03779.lciResizeRGB_def`,
  `Papers.arxiv_2109_03779.lciResizeRGB_apply`,
  `Papers.arxiv_2109_03779.lciResizeRGB_entry`,
  `Papers.arxiv_2109_03779.lciResizeRGB_eq_transpose_mul`: three-channel RGB image interpolation
  and resizing.
* `Papers.arxiv_2109_03779.lciResizeGray_bilinear_exact_witness`: concrete bilinear image
  reproduction and matrix factorization witness.

## Source correspondence

`LCI_arXiv.tex`:
* Section 2 (Re-sampling gray-level images): fundamental Lagrange polynomials, trigonometric
  expansion, bivariate tensor-product Lagrange-Chebyshev polynomial, nodal interpolation
  property, output image $I^{\mathrm{out}}$, Vandermonde-like evaluation matrices $V_1, V_2$,
  two-sided matrix product $I^{\mathrm{out}} = V_1^{\mathsf{T}} I^{\mathrm{in}} V_2$, and
  fast cosine transform formulas.
* Section 3 (Re-sampling RGB color images): three-channel color interpolation, output image
  $\mathbf{I}^{\mathrm{out}}$, and componentwise matrix factorization.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2109_03779

/-! ### Fundamental Lagrange polynomials and trigonometric expansion -/

/-- The $k$-th fundamental Lagrange polynomial $\ell_k^\mu$ associated with the first-kind Chebyshev
zero nodes `chebyshevNode μ`. -/
noncomputable def lagrangeBasis (μ : ℕ) (k : Fin μ) : ℝ[X] :=
  Lagrange.basis Finset.univ (chebyshevNode μ) k

/-- Definitional formula for `lagrangeBasis`. -/
theorem lagrangeBasis_def (μ : ℕ) (k : Fin μ) :
    lagrangeBasis μ k = Lagrange.basis Finset.univ (chebyshevNode μ) k := by
  rfl

/-- Product formula for the fundamental Lagrange polynomial `lagrangeBasis μ k` evaluated at
$\xi \in \mathbb{R}$. -/
theorem eval_lagrangeBasis_eq_prod (μ : ℕ) (k : Fin μ) (ξ : ℝ) :
    (lagrangeBasis μ k).eval ξ =
      ∏ s ∈ Finset.univ.erase k,
        (ξ - chebyshevNode μ s) / (chebyshevNode μ k - chebyshevNode μ s) := by
  rw [lagrangeBasis_def, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]

/-- Identification of `lagrangeBasis (n + 1) k` with `Lagrange.basis Finset.univ
(Polynomial.Chebyshev.chebyshevZeroNode n) k`. -/
theorem lagrangeBasis_succ_eq_basis (n : ℕ) (k : Fin (n + 1)) :
    lagrangeBasis (n + 1) k =
      Lagrange.basis Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode n) k := by
  rw [lagrangeBasis_def]
  congr 1
  funext i
  exact chebyshevNode_succ_eq_chebyshevZeroNode n i

/-- Kronecker diagonal property: for $\mu > 0$, `lagrangeBasis μ k` evaluates to $1$ at its own
node `chebyshevNode μ k`. -/
theorem eval_lagrangeBasis_self {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    (lagrangeBasis μ k).eval (chebyshevNode μ k) = 1 := by
  rw [lagrangeBasis_def]
  exact Lagrange.eval_basis_self (injective_chebyshevNode hμ).injOn (Finset.mem_univ k)

/-- Kronecker off-diagonal property: `lagrangeBasis μ k` evaluates to $0$ at `chebyshevNode μ i`
whenever $k \ne i$. -/
theorem eval_lagrangeBasis_of_ne (μ : ℕ) {k i : Fin μ} (hki : k ≠ i) :
    (lagrangeBasis μ k).eval (chebyshevNode μ i) = 0 := by
  rw [lagrangeBasis_def]
  exact Lagrange.eval_basis_of_ne hki (Finset.mem_univ i)

/-- Partition of unity: for $\mu > 0$, the fundamental Lagrange polynomials `lagrangeBasis μ k`
sum to $1$ at every $\xi \in \mathbb{R}$. -/
theorem sum_eval_lagrangeBasis {μ : ℕ} (hμ : 0 < μ) (ξ : ℝ) :
    ∑ k : Fin μ, (lagrangeBasis μ k).eval ξ = 1 := by
  have hne : (Finset.univ : Finset (Fin μ)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hμ
  have hsum : ∑ k : Fin μ, lagrangeBasis μ k = 1 :=
    Lagrange.sum_basis (injective_chebyshevNode hμ).injOn hne
  calc
    ∑ k : Fin μ, (lagrangeBasis μ k).eval ξ
      = (∑ k : Fin μ, lagrangeBasis μ k).eval ξ := (Polynomial.eval_finsetSum _ _ _).symm
    _ = (1 : ℝ[X]).eval ξ := by rw [hsum]
    _ = 1 := Polynomial.eval_one

/-- Trigonometric cosine-sum expansion of the fundamental Lagrange polynomial `lagrangeBasis μ k`
evaluated at $\cos t$ for $\mu > 0$. -/
theorem eval_lagrangeBasis_cos {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) (t : ℝ) :
    (lagrangeBasis μ k).eval (Real.cos t) =
      (2 / (μ : ℝ)) *
        (1 / 2 +
          ∑ r ∈ Finset.Icc 1 (μ - 1),
            Real.cos ((2 * (k : ℝ) + 1) * (r : ℝ) * Real.pi / (2 * (μ : ℝ))) *
              Real.cos ((r : ℝ) * t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ.ne'
  rw [lagrangeBasis_succ_eq_basis, Polynomial.Chebyshev.eval_chebyshevZeroLagrangeBasis_cos]
  push_cast
  rfl

/-! ### Bivariate tensor-product Lagrange-Chebyshev polynomial and nodal interpolation -/

/-- Bivariate tensor-product Lagrange-Chebyshev interpolation polynomial associated with an
$n \times m$ gray-level matrix `Iin`. -/
noncomputable def lciMvPoly {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    MvPolynomial.C (Iin i j) *
      ((lagrangeBasis n i).aeval (MvPolynomial.X 0) *
        (lagrangeBasis m j).aeval (MvPolynomial.X 1))

/-- Definitional formula for `lciMvPoly`. -/
theorem lciMvPoly_def {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) :
    lciMvPoly Iin =
      ∑ i : Fin n, ∑ j : Fin m,
        MvPolynomial.C (Iin i j) *
          ((lagrangeBasis n i).aeval (MvPolynomial.X 0) *
            (lagrangeBasis m j).aeval (MvPolynomial.X 1)) := by
  rfl

/-- Identification of `lciMvPoly` on $(n + 1) \times (m + 1)$ matrices with
`Lagrange.tensorInterpolate2D` at first-kind Chebyshev zero nodes. -/
theorem lciMvPoly_succ_eq_tensorInterpolate2D {n m : ℕ}
    (Iin : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    lciMvPoly Iin =
      Lagrange.tensorInterpolate2D
        (Polynomial.Chebyshev.chebyshevZeroNode n)
        (Polynomial.Chebyshev.chebyshevZeroNode m)
        Iin := by
  rw [lciMvPoly_def, Lagrange.tensorInterpolate2D_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangeBasis_succ_eq_basis, lagrangeBasis_succ_eq_basis]

/-- Pointwise evaluation of the bivariate Lagrange-Chebyshev polynomial `lciMvPoly Iin` at
$(x, y) \in \mathbb{R}^2$. -/
noncomputable def lciEval {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) (x y : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y] (lciMvPoly Iin)

/-- Definitional formula for `lciEval`. -/
theorem lciEval_def {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) (x y : ℝ) :
    lciEval Iin x y = MvPolynomial.eval ![x, y] (lciMvPoly Iin) := by
  rfl

private lemma eval_mvPolynomial_aeval_X (p : ℝ[X]) (v : Fin 2 → ℝ) (k : Fin 2) :
    MvPolynomial.eval v (p.aeval (MvPolynomial.X k)) = p.eval (v k) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval v).comp (algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) =
      RingHom.id ℝ := by
    ext a
    simp
  rw [hcomp, MvPolynomial.eval_X]
  rfl

/-- Double-sum expansion of `lciEval Iin x y` in terms of univariate fundamental Lagrange
polynomials. -/
@[simp, grind =]
theorem lciEval_eq_sum {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) (x y : ℝ) :
    lciEval Iin x y =
      ∑ i : Fin n, ∑ j : Fin m,
        Iin i j * (lagrangeBasis n i).eval x * (lagrangeBasis m j).eval y := by
  rw [lciEval_def, lciMvPoly_def]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_mvPolynomial_aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

/-- Bivariate tensor-product Lagrange-Chebyshev interpolant $L_{n,m} f(x, y)$ of a scalar function
$f : \mathbb{R}^2 \to \mathbb{R}$ sampled on the $n \times m$ Chebyshev grid. -/
noncomputable def lciInterp (f : ℝ × ℝ → ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  lciEval (sampleGrayImage f n m) x y

/-- Definitional formula for `lciInterp`. -/
theorem lciInterp_def (f : ℝ × ℝ → ℝ) (n m : ℕ) (x y : ℝ) :
    lciInterp f n m x y = lciEval (sampleGrayImage f n m) x y := by
  rfl

/-- Double-sum expansion of `lciInterp f n m x y` at $(x, y) \in \mathbb{R}^2$. -/
theorem lciInterp_eq_sum (f : ℝ × ℝ → ℝ) (n m : ℕ) (x y : ℝ) :
    lciInterp f n m x y =
      ∑ i : Fin n, ∑ j : Fin m,
        f (chebyshevNode n i, chebyshevNode m j) *
          (lagrangeBasis n i).eval x * (lagrangeBasis m j).eval y := by
  rw [lciInterp_def, lciEval_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sampleGrayImage_apply]

/-- Nodal interpolation property for `lciEval`: for $n, m > 0$, evaluating `lciEval Iin` at
$(x_i^n, x_j^m)$ recovers the matrix entry `Iin i j`. -/
theorem lciEval_chebyshevNode {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (Iin : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    lciEval Iin (chebyshevNode n i) (chebyshevNode m j) = Iin i j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [lciEval_def, lciMvPoly_succ_eq_tensorInterpolate2D,
    chebyshevNode_succ_eq_chebyshevZeroNode, chebyshevNode_succ_eq_chebyshevZeroNode]
  exact Lagrange.eval_tensorInterpolate2D_node
    (Polynomial.Chebyshev.injective_chebyshevZeroNode n)
    (Polynomial.Chebyshev.injective_chebyshevZeroNode m) Iin i j

/-- Nodal interpolation property for `lciInterp`: for $n, m > 0$, `lciInterp f n m` interpolates
$f$ at every point $(x_i^n, x_j^m)$ of the $n \times m$ Chebyshev grid. -/
theorem lciInterp_chebyshevNode {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : ℝ × ℝ → ℝ) (i : Fin n) (j : Fin m) :
    lciInterp f n m (chebyshevNode n i) (chebyshevNode m j) =
      f (chebyshevNode n i, chebyshevNode m j) := by
  rw [lciInterp_def, lciEval_chebyshevNode hn hm, sampleGrayImage_apply]

/-! ### Resized gray-level output image, Vandermonde-like matrices, and fast cosine forms -/

/-- Resized $N \times M$ gray-level output image $I^{\mathrm{out}}$ obtained by evaluating the
bivariate Lagrange-Chebyshev interpolant of `Iin` on the $N \times M$ Chebyshev grid. -/
noncomputable def lciResizeGray {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ)
    (N M : ℕ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun k h ↦ lciEval Iin (chebyshevNode N k) (chebyshevNode M h)

/-- Definitional formula for `lciResizeGray`. -/
theorem lciResizeGray_def {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ) (N M : ℕ) :
    lciResizeGray Iin N M =
      Matrix.of fun k h ↦ lciEval Iin (chebyshevNode N k) (chebyshevNode M h) := by
  rfl

/-- Entrywise evaluation of `lciResizeGray`. -/
@[simp, grind =]
theorem lciResizeGray_apply {n m : ℕ} (Iin : Matrix (Fin n) (Fin m) ℝ)
    (N M : ℕ) (k : Fin N) (h : Fin M) :
    lciResizeGray Iin N M k h = lciEval Iin (chebyshevNode N k) (chebyshevNode M h) := by
  rfl

/-- Gray-level image resizing directly from a continuous scalar image $f : \mathbb{R}^2 \to
\mathbb{R}$ sampled on the $n \times m$ Chebyshev grid and resampled on the $N \times M$
Chebyshev grid. -/
noncomputable def lciResizeGrayFromFn (f : ℝ × ℝ → ℝ) (n m N M : ℕ) :
    Matrix (Fin N) (Fin M) ℝ :=
  lciResizeGray (sampleGrayImage f n m) N M

/-- Definitional formula for `lciResizeGrayFromFn`. -/
theorem lciResizeGrayFromFn_def (f : ℝ × ℝ → ℝ) (n m N M : ℕ) :
    lciResizeGrayFromFn f n m N M = lciResizeGray (sampleGrayImage f n m) N M := by
  rfl

/-- Entrywise evaluation of `lciResizeGrayFromFn` in terms of `lciInterp`. -/
@[simp, grind =]
theorem lciResizeGrayFromFn_apply (f : ℝ × ℝ → ℝ) (n m N M : ℕ) (k : Fin N) (h : Fin M) :
    lciResizeGrayFromFn f n m N M k h =
      lciInterp f n m (chebyshevNode N k) (chebyshevNode M h) := by
  rfl

/-- Vandermonde-like evaluation matrix $V \in \mathbb{R}^{n \times N}$ with entries
$V_{ik} = \ell_i^n(x_k^N)$. -/
noncomputable def lagrangeEvalMatrix (n N : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i k ↦ (lagrangeBasis n i).eval (chebyshevNode N k)

/-- Definitional formula for `lagrangeEvalMatrix`. -/
theorem lagrangeEvalMatrix_def (n N : ℕ) :
    lagrangeEvalMatrix n N =
      Matrix.of fun i k ↦ (lagrangeBasis n i).eval (chebyshevNode N k) := by
  rfl

/-- Entrywise evaluation of `lagrangeEvalMatrix`. -/
@[simp, grind =]
theorem lagrangeEvalMatrix_apply (n N : ℕ) (i : Fin n) (k : Fin N) :
    lagrangeEvalMatrix n N i k = (lagrangeBasis n i).eval (chebyshevNode N k) := by
  rfl

/-- Identification of `lagrangeEvalMatrix (n + 1) (N + 1)` with `Lagrange.evalMatrix` at
first-kind Chebyshev zero nodes. -/
theorem lagrangeEvalMatrix_succ_eq_evalMatrix (n N : ℕ) :
    lagrangeEvalMatrix (n + 1) (N + 1) =
      Lagrange.evalMatrix
        (Polynomial.Chebyshev.chebyshevZeroNode n)
        (Polynomial.Chebyshev.chebyshevZeroNode N) := by
  ext i k
  rw [lagrangeEvalMatrix_apply, Lagrange.evalMatrix_apply,
    lagrangeBasis_succ_eq_basis, chebyshevNode_succ_eq_chebyshevZeroNode]

/-- Two-sided matrix factorization $I^{\mathrm{out}} = V_1^{\mathsf{T}} I^{\mathrm{in}} V_2$
for gray-level Lagrange-Chebyshev image resizing. -/
theorem lciResizeGray_eq_transpose_mul {n m : ℕ}
    (Iin : Matrix (Fin n) (Fin m) ℝ) (N M : ℕ) :
    lciResizeGray Iin N M = (lagrangeEvalMatrix n N)ᵀ * Iin * lagrangeEvalMatrix m M := by
  ext k h
  simp only [lciResizeGray_apply, lciEval_eq_sum, Matrix.mul_apply, Matrix.transpose_apply,
    lagrangeEvalMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fast cosine-transform entry formula for `lagrangeEvalMatrix n N` when $n > 0$. -/
theorem lagrangeEvalMatrix_apply_cos {n : ℕ} (hn : 0 < n) (N : ℕ)
    (i : Fin n) (k : Fin N) :
    lagrangeEvalMatrix n N i k =
      (2 / (n : ℝ)) *
        (1 / 2 +
          ∑ r ∈ Finset.Icc 1 (n - 1),
            Real.cos ((2 * (i : ℝ) + 1) * (r : ℝ) * Real.pi / (2 * (n : ℝ))) *
              Real.cos ((2 * (k : ℝ) + 1) * (r : ℝ) * Real.pi / (2 * (N : ℝ)))) := by
  rw [lagrangeEvalMatrix_apply, chebyshevNode_eq_cos, eval_lagrangeBasis_cos hn]
  refine congrArg (fun S ↦ (2 / (n : ℝ)) * (1 / 2 + S)) ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  ring_nf

/-! ### RGB color image resizing -/

/-- Channelwise bivariate Lagrange-Chebyshev interpolation of a three-channel RGB image
$\mathbf{f} : \mathbb{R}^2 \to \mathrm{Fin}\,3 \to \mathbb{R}$. -/
noncomputable def lciInterpRGB (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ)
    (x y : ℝ) (c : Fin 3) : ℝ :=
  lciInterp (fun p ↦ f p c) n m x y

/-- Definitional formula for `lciInterpRGB`. -/
theorem lciInterpRGB_def (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ) (x y : ℝ) (c : Fin 3) :
    lciInterpRGB f n m x y c = lciInterp (fun p ↦ f p c) n m x y := by
  rfl

/-- Nodal interpolation property for `lciInterpRGB`: for $n, m > 0$, `lciInterpRGB f n m`
interpolates every channel $c \in \mathrm{Fin}\,3$ at $(x_i^n, x_j^m)$. -/
theorem lciInterpRGB_chebyshevNode {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : ℝ × ℝ → Fin 3 → ℝ) (i : Fin n) (j : Fin m) (c : Fin 3) :
    lciInterpRGB f n m (chebyshevNode n i) (chebyshevNode m j) c =
      f (chebyshevNode n i, chebyshevNode m j) c := by
  rw [lciInterpRGB_def, lciInterp_chebyshevNode hn hm]

/-- Resized $N \times M$ three-channel RGB color output image $\mathbf{I}^{\mathrm{out}}$
computed by applying gray-level Lagrange-Chebyshev resizing to each color channel. -/
noncomputable def lciResizeRGB {n m : ℕ} (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ)
    (N M : ℕ) : Fin 3 → Matrix (Fin N) (Fin M) ℝ :=
  fun c ↦ lciResizeGray (Iin c) N M

/-- Definitional formula for `lciResizeRGB`. -/
theorem lciResizeRGB_def {n m : ℕ} (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ) (N M : ℕ) :
    lciResizeRGB Iin N M = fun c ↦ lciResizeGray (Iin c) N M := by
  rfl

/-- Channelwise evaluation of `lciResizeRGB`. -/
@[simp, grind =]
theorem lciResizeRGB_apply {n m : ℕ} (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ)
    (N M : ℕ) (c : Fin 3) :
    lciResizeRGB Iin N M c = lciResizeGray (Iin c) N M := by
  rfl

/-- Entrywise evaluation of `lciResizeRGB` at channel $c$ and grid indices $(k, h)$. -/
theorem lciResizeRGB_entry {n m : ℕ} (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ)
    (N M : ℕ) (c : Fin 3) (k : Fin N) (h : Fin M) :
    lciResizeRGB Iin N M c k h =
      lciEval (Iin c) (chebyshevNode N k) (chebyshevNode M h) := by
  rfl

/-- Componentwise two-sided matrix factorization
$I^{\mathrm{out}}_c = V_1^{\mathsf{T}} I^{\mathrm{in}}_c V_2$ for RGB color image resizing. -/
theorem lciResizeRGB_eq_transpose_mul {n m : ℕ}
    (Iin : Fin 3 → Matrix (Fin n) (Fin m) ℝ) (N M : ℕ) (c : Fin 3) :
    lciResizeRGB Iin N M c =
      (lagrangeEvalMatrix n N)ᵀ * Iin c * lagrangeEvalMatrix m M := by
  rw [lciResizeRGB_apply, lciResizeGray_eq_transpose_mul]

/-! ### Concrete non-vacuity witness -/

private lemma eval_lagrangeBasis_two_zero (ξ : ℝ) :
    (lagrangeBasis 2 0).eval ξ =
      (ξ - chebyshevNode 2 1) / (chebyshevNode 2 0 - chebyshevNode 2 1) := by
  rw [eval_lagrangeBasis_eq_prod]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.prod_singleton]

private lemma eval_lagrangeBasis_two_one (ξ : ℝ) :
    (lagrangeBasis 2 1).eval ξ =
      (ξ - chebyshevNode 2 0) / (chebyshevNode 2 1 - chebyshevNode 2 0) := by
  rw [eval_lagrangeBasis_eq_prod]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.prod_singleton]

/-- Concrete non-vacuity witness on a non-constant bilinear image $f(x, y) = 2x + 3y + 1$:
sampling $f$ on the $2 \times 2$ Chebyshev grid and resizing to $3 \times 3$ reproduces the exact
$3 \times 3$ Chebyshev grid samples and agrees with the two-sided Vandermonde-like matrix
product. -/
theorem lciResizeGray_bilinear_exact_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
    lciResizeGrayFromFn f 2 2 3 3 = sampleGrayImage f 3 3 ∧
      lciResizeGrayFromFn f 2 2 3 3 =
        (lagrangeEvalMatrix 2 3)ᵀ * sampleGrayImage f 2 2 * lagrangeEvalMatrix 2 3 := by
  dsimp only
  set f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2 + 1
  have hne : chebyshevNode 2 0 ≠ chebyshevNode 2 1 :=
    (injective_chebyshevNode (by omega)).ne (by decide)
  have hsub0 : chebyshevNode 2 0 - chebyshevNode 2 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub1 : chebyshevNode 2 1 - chebyshevNode 2 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hinterp : ∀ x y : ℝ, lciInterp f 2 2 x y = f (x, y) := by
    intro x y
    rw [lciInterp_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [eval_lagrangeBasis_two_zero, eval_lagrangeBasis_two_one, f]
    field_simp [hsub0, hsub1]
    ring
  have hrepro : lciResizeGrayFromFn f 2 2 3 3 = sampleGrayImage f 3 3 := by
    ext k h
    rw [lciResizeGrayFromFn_apply, sampleGrayImage_apply, hinterp]
  exact ⟨hrepro, lciResizeGray_eq_transpose_mul (sampleGrayImage f 2 2) 3 3⟩

end Papers.arxiv_2109_03779

end
