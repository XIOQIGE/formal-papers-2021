module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrderedSchur
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2110_04840.SpectrumLongTerm
public import TauCeti.Analysis.Matrix.Exponential.Block

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Ordered Schur Decomposition and Adjoint Gradient Norm Lower Bounds

This module formalizes the ordered Schur decomposition, block matrix exponential reduction,
exact adjoint gradient norm ratio identity, and non-vanishing block projection lower bounds for
HBNODE and GHBNODE from Section 4 of *Heavy Ball Neural Ordinary Differential Equations*
(`arXiv:2110.04840v1`). All results are proved under standard Lean axioms.

## Main declarations

* `no_real_schur_oscillatory_hbnode`: Erratum 5 counterexample showing real orthogonal
  upper-triangular Schur forms do not exist in general over $\mathbb{R}$.
* `exp_conj_unitary`, `exp_neg_eq_conj_of_neg_eq_conj`, `vecMul_exp_neg_eq`,
  `norm_vecMul_unitary`, `norm_vecMul_conjTranspose_unitary`, `norm_vecMul_orthogonal`, and
  `norm_vecMul_transpose_orthogonal`: unitary/orthogonal exponential conjugation and Euclidean norm
  invariance on `EuclideanSpace`.
* `norm_vecMul_exp_neg_div_eq_complex` and `norm_vecMul_exp_neg_div_eq`: exact gradient ratio
  identities.
* `vecMul_fromBlocks_zero₂₁_inl`, `norm_vecMul_fromBlocks_zero₂₁_le_complex`, and
  `norm_vecMul_fromBlocks_zero₂₁_le`: block upper-triangular Euclidean norm projection lower bounds.
* `exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix` and
  `exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits`:
  ordered Schur block exponential and gradient norm lower bounds over $\mathbb{C}$ and $\mathbb{R}$,
  plus damped-oscillator non-vacuity witnesses
  (`schur_gradient_bound_complex_damped_oscillator_witness`,
  `schur_gradient_bound_real_overdamped_oscillator_witness`).

## Source correspondence & errata

* Section 4, Equations `\label{eq:sgfsfxvb}` and
  `\label{eq:ratio:HBNODE}`: all declarations above.
* **Erratum 5** (Section 4, `arXiv:2110.04840v1`): real orthogonal
  upper-triangular Schur forms fail for oscillatory real HBNODE matrices such as $N = 1$, $t = 0$,
  $T = 1$, $\gamma = 0$, $\bm{J} = I$, $\bm{F} = -I$ ($\chi_{-\bm{M}}(X) = X^2 + 1$;
  `no_real_schur_oscillatory_hbnode`). The repaired result uses a complex unitary Schur form
  (`exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix`) and recovers a
  real orthogonal form whenever $\chi_{-\bm{M}}$ splits over $\mathbb{R}$
  (`exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits`).
-/

public section

namespace Papers.arxiv_2110_04840

open Matrix Polynomial
open scoped BigOperators Matrix Matrix.Norms.Frobenius

private lemma charpoly_reindex {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m R) :
    (Matrix.reindex e e A).charpoly = A.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Matrix.det_reindex_self e A.charmatrix]
  congr 1; ext i j
  simp only [Matrix.charmatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hsymm : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
    simp [hij, hsymm]

/-- Counterexample showing that a real orthogonal upper-triangular Schur decomposition does not
exist in general for the real HBNODE integrated matrix $-\bm{M}$: for $N = 1$, $t = 0$, $T = 1$,
$\gamma = 0$, $\bm{J} = \bm{I}$, and $\bm{F} = -\bm{I}$, the matrix $-\bm{M}$ has characteristic
polynomial $X^2 + 1$ with no real roots. -/
theorem no_real_schur_oscillatory_hbnode :
    let M := ghbnodeIntegratedMatrix (0 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1)
    ¬ ∃ (Q U : Matrix (Fin 2) (Fin 2) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      U.IsUpperTriangular ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv (-M) = Q * U * Qᵀ := by
  intro M; rintro ⟨Q, U, hQ, hU, hEq⟩
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ)
  have hchar_eq : (-M).charpoly = U.charpoly := by
    calc (-M).charpoly
        = (Matrix.reindex finSumFinEquiv finSumFinEquiv (-M)).charpoly :=
            (charpoly_reindex finSumFinEquiv (-M)).symm
      _ = (Q * U * Qᵀ).charpoly := by rw [hEq]
      _ = (Qᵀ * (Q * U)).charpoly := Matrix.charpoly_mul_comm (Q * U) Qᵀ
      _ = ((Qᵀ * Q) * U).charpoly := by rw [Matrix.mul_assoc]
      _ = U.charpoly := by rw [hQ2, Matrix.one_mul]
  have hU10 : U 1 0 = 0 := hU (show (0 : Fin 2) < 1 by decide)
  have hU_eval : U.charpoly.eval (U 0 0) = 0 := by
    have hUchar : U.charpoly = (X - C (U 0 0)) * (X - C (U 1 1)) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, hU10]
    rw [hUchar]; simp
  have hM_eval : (-M).charpoly.eval (U 0 0) = (U 0 0) ^ 2 + 1 := by
    dsimp only [M]; rw [eval_charpoly_neg_ghbnodeIntegratedMatrix]
    have h1 : ((0 - 1 : ℝ) ^ 2 • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (-1))).charpoly = X + C 1 := by
      simp [Matrix.charpoly, Matrix.charmatrix, sub_eq_add_neg]
    rw [h1]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hcontra : (U 0 0) ^ 2 + 1 = 0 := by rw [← hM_eval, hchar_eq, hU_eval]
  nlinarith [sq_nonneg (U 0 0)]

/-- For a unitary matrix $\bm{Q} \in U(m)$ over $\mathbb{C}$ and any matrix $\bm{U}$,
$\exp(\bm{Q}\bm{U}\bm{Q}^*) = \bm{Q}\exp(\bm{U})\bm{Q}^*$. -/
theorem exp_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q ∈ Matrix.unitaryGroup m ℂ) (U : Matrix m m ℂ) :
    NormedSpace.exp (Q * U * Qᴴ) = Q * NormedSpace.exp U * Qᴴ := by
  have hQ1 : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hQ2 : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  let u : (Matrix m m ℂ)ˣ := ⟨Q, Qᴴ, hQ1, hQ2⟩
  exact NormedSpace.exp_units_conj u U

/-- If $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^\top$ for an orthogonal matrix $\bm{Q}$
($\bm{Q}\bm{Q}^\top = \bm{I}$ and $\bm{Q}^\top\bm{Q} = \bm{I}$), then
$\exp(-\bm{M}) = \bm{Q}\exp(\bm{U})\bm{Q}^\top$. -/
theorem exp_neg_eq_conj_of_neg_eq_conj {m : Type*} [Fintype m] [DecidableEq m]
    {M Q U : Matrix m m ℝ} (hM : -M = Q * U * Qᵀ) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    NormedSpace.exp (-M) = Q * NormedSpace.exp U * Qᵀ := by
  let u : (Matrix m m ℝ)ˣ := ⟨Q, Qᵀ, hQ1, hQ2⟩
  have hu : (↑u : Matrix m m ℝ) * U * (↑u⁻¹ : Matrix m m ℝ) = Q * U * Qᵀ := rfl
  rw [hM, ← hu]
  exact NormedSpace.exp_units_conj u U

/-- Under the Schur decomposition $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^\top$ with orthogonal $\bm{Q}$,
the row-vector adjoint state $\bm{a}_T \exp(-\bm{M})$ equals
$(\bm{v}^\top \exp(\bm{U}))\bm{Q}^\top$ where $\bm{v}^\top = \bm{a}_T \bm{Q}$. -/
theorem vecMul_exp_neg_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M Q U : Matrix m m ℝ} (hM : -M = Q * U * Qᵀ) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (aT : m → ℝ) :
    aT ᵥ* NormedSpace.exp (-M) = ((aT ᵥ* Q) ᵥ* NormedSpace.exp U) ᵥ* Qᵀ := by
  rw [exp_neg_eq_conj_of_neg_eq_conj hM hQ1 hQ2, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul]

private lemma star_vecMul_eq_conjTranspose_mulVec {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (w : m → 𝕜) (Q : Matrix m m 𝕜) :
    star (w ᵥ* Q) = Qᴴ *ᵥ star w := by
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul]

private lemma norm_vecMul_unitary_rclike {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {Q : Matrix m m 𝕜} (hQ : Q ∈ Matrix.unitaryGroup m 𝕜) (w : m → 𝕜) :
    ‖WithLp.toLp 2 (w ᵥ* Q)‖ = ‖WithLp.toLp 2 w‖ := by
  have hQ1 : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hdot : (w ᵥ* Q) ⬝ᵥ star (w ᵥ* Q) = w ⬝ᵥ star w := by
    calc
      (w ᵥ* Q) ⬝ᵥ star (w ᵥ* Q) = (w ᵥ* Q) ⬝ᵥ (Qᴴ *ᵥ star w) := by
        rw [star_vecMul_eq_conjTranspose_mulVec]
      _ = ((w ᵥ* Q) ᵥ* Qᴴ) ⬝ᵥ star w := Matrix.dotProduct_mulVec (w ᵥ* Q) Qᴴ (star w)
      _ = (w ᵥ* (Q * Qᴴ)) ⬝ᵥ star w := by rw [Matrix.vecMul_vecMul]
      _ = w ⬝ᵥ star w := by rw [hQ1, Matrix.vecMul_one]
  have hre := congrArg RCLike.re hdot
  have hsum_eq : ∀ u : m → 𝕜, RCLike.re (u ⬝ᵥ star u) = ∑ i : m, ‖u i‖ ^ 2 := by
    intro u
    simp only [dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simpa [hsum_eq] using hre

/-- Right-multiplication of a row vector by a unitary matrix $\bm{Q} \in U(m)$ preserves the
canonical Euclidean norm on `EuclideanSpace ℂ m`. -/
theorem norm_vecMul_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q ∈ Matrix.unitaryGroup m ℂ) (w : m → ℂ) :
    ‖WithLp.toLp 2 (w ᵥ* Q)‖ = ‖WithLp.toLp 2 w‖ :=
  norm_vecMul_unitary_rclike hQ w

/-- Right-multiplication of a row vector by $\bm{Q}^*$ for a unitary matrix $\bm{Q} \in U(m)$
preserves the canonical Euclidean norm on `EuclideanSpace ℂ m`. -/
theorem norm_vecMul_conjTranspose_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q ∈ Matrix.unitaryGroup m ℂ) (w : m → ℂ) :
    ‖WithLp.toLp 2 (w ᵥ* Qᴴ)‖ = ‖WithLp.toLp 2 w‖ := by
  have hQH : Qᴴ ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hQ
  exact norm_vecMul_unitary hQH w

/-- Right-multiplication of a row vector by a real orthogonal matrix $\bm{Q} \in O(m)$ preserves
the canonical Euclidean norm on `EuclideanSpace ℝ m`. -/
theorem norm_vecMul_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (w : m → ℝ) :
    ‖WithLp.toLp 2 (w ᵥ* Q)‖ = ‖WithLp.toLp 2 w‖ :=
  norm_vecMul_unitary_rclike hQ w

/-- Right-multiplication of a row vector by $\bm{Q}^\top$ for a real orthogonal matrix
$\bm{Q} \in O(m)$ preserves the canonical Euclidean norm on `EuclideanSpace ℝ m`. -/
theorem norm_vecMul_transpose_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (w : m → ℝ) :
    ‖WithLp.toLp 2 (w ᵥ* Qᵀ)‖ = ‖WithLp.toLp 2 w‖ := by
  have hQT : Qᵀ ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ)
  exact norm_vecMul_orthogonal hQT w

private lemma exp_conj_unitary_rclike {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {Q : Matrix m m 𝕜} (hQ : Q ∈ Matrix.unitaryGroup m 𝕜) (U : Matrix m m 𝕜) :
    NormedSpace.exp (Q * U * Qᴴ) = Q * NormedSpace.exp U * Qᴴ := by
  let u : (Matrix m m 𝕜)ˣ :=
    ⟨Q, Qᴴ, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.mem_unitaryGroup_iff'.mp hQ⟩
  exact NormedSpace.exp_units_conj u U

private lemma norm_vecMul_exp_conj_div_eq_rclike {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m]
    {negM Q U : Matrix m m 𝕜} (hM : negM = Q * U * Qᴴ) (hQ : Q ∈ Matrix.unitaryGroup m 𝕜)
    {aT : EuclideanSpace 𝕜 m} (_haT : aT ≠ 0) :
    let v : EuclideanSpace 𝕜 m := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
    let e : EuclideanSpace 𝕜 m := (‖v‖⁻¹ : ℝ) • v
    ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ =
      ‖WithLp.toLp 2 (e.ofLp ᵥ* NormedSpace.exp U)‖ := by
  intro v e
  have hQH : Qᴴ ∈ Matrix.unitaryGroup m 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hQ
  have hv_norm : ‖v‖ = ‖aT‖ := norm_vecMul_unitary_rclike hQ aT.ofLp
  have hsmul : e.ofLp ᵥ* NormedSpace.exp U = (‖v‖⁻¹ : ℝ) • (v.ofLp ᵥ* NormedSpace.exp U) := by
    ext i
    simp [e, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc, Algebra.smul_def]
  have hnorm_e : ‖WithLp.toLp 2 (e.ofLp ᵥ* NormedSpace.exp U)‖ =
      ‖v‖⁻¹ * ‖WithLp.toLp 2 (v.ofLp ᵥ* NormedSpace.exp U)‖ := by
    rw [hsmul]
    change ‖(‖v‖⁻¹ : ℝ) • WithLp.toLp 2 (v.ofLp ᵥ* NormedSpace.exp U)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  have hvec : aT.ofLp ᵥ* NormedSpace.exp negM =
      ((aT.ofLp ᵥ* Q) ᵥ* NormedSpace.exp U) ᵥ* Qᴴ := by
    rw [hM, exp_conj_unitary_rclike hQ U, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  rw [hvec, norm_vecMul_unitary_rclike hQH, hnorm_e, hv_norm, div_eq_inv_mul]

/-- Exact complex gradient norm ratio identity on `EuclideanSpace ℂ m` under unitary Schur
decomposition $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^*$:
$\|\bm{a}_T \exp(-\bm{M})\| / \|\bm{a}_T\| = \|\bm{e} \exp(\bm{U})\|$ where
$\bm{v} = \bm{a}_T \bm{Q}$ and $\bm{e} = \|\bm{v}\|^{-1} \bm{v}$. -/
theorem norm_vecMul_exp_neg_div_eq_complex {m : Type*} [Fintype m] [DecidableEq m]
    {negM Q U : Matrix m m ℂ} (hM : negM = Q * U * Qᴴ) (hQ : Q ∈ Matrix.unitaryGroup m ℂ)
    {aT : EuclideanSpace ℂ m} (haT : aT ≠ 0) :
    let v : EuclideanSpace ℂ m := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
    let e : EuclideanSpace ℂ m := (‖v‖⁻¹ : ℝ) • v
    ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ =
      ‖WithLp.toLp 2 (e.ofLp ᵥ* NormedSpace.exp U)‖ :=
  norm_vecMul_exp_conj_div_eq_rclike hM hQ haT

/-- Exact real gradient norm ratio identity on `EuclideanSpace ℝ m` under orthogonal Schur
decomposition $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^\top$. -/
theorem norm_vecMul_exp_neg_div_eq {m : Type*} [Fintype m] [DecidableEq m]
    {negM Q U : Matrix m m ℝ} (hM : negM = Q * U * Qᵀ) (hQ : Q ∈ Matrix.orthogonalGroup m ℝ)
    {aT : EuclideanSpace ℝ m} (haT : aT ≠ 0) :
    let v : EuclideanSpace ℝ m := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
    let e : EuclideanSpace ℝ m := (‖v‖⁻¹ : ℝ) • v
    ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ =
      ‖WithLp.toLp 2 (e.ofLp ᵥ* NormedSpace.exp U)‖ :=
  norm_vecMul_exp_conj_div_eq_rclike hM hQ haT

/-- First-block projection of a row vector multiplied by a block upper-triangular matrix
$\begin{bmatrix} E_L & P \\ 0 & E_V \end{bmatrix}$. -/
theorem vecMul_fromBlocks_zero₂₁_inl {R m₁ m₂ : Type*} [CommSemiring R]
    [Fintype m₁] [Fintype m₂]
    (EL : Matrix m₁ m₁ R) (P : Matrix m₁ m₂ R) (EV : Matrix m₂ m₂ R) (e : m₁ ⊕ m₂ → R) :
    (e ᵥ* Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ R) EV) ∘ Sum.inl =
      (e ∘ Sum.inl) ᵥ* EL := by
  ext i
  change (∑ x : m₁ ⊕ m₂, e x * Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ R) EV x (Sum.inl i)) =
    ∑ k : m₁, e (Sum.inl k) * EL k i
  rw [Fintype.sum_sum_type]
  simp

private lemma norm_vecMul_fromBlocks_zero₂₁_le_rclike {𝕜 m₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂]
    (EL : Matrix m₁ m₁ 𝕜) (P : Matrix m₁ m₂ 𝕜) (EV : Matrix m₂ m₂ 𝕜) (e : m₁ ⊕ m₂ → 𝕜) :
    ‖WithLp.toLp 2 ((e ∘ Sum.inl) ᵥ* EL)‖ ≤
      ‖WithLp.toLp 2 (e ᵥ* Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ 𝕜) EV)‖ := by
  rw [← vecMul_fromBlocks_zero₂₁_inl EL P EV e,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  let w := e ᵥ* Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ 𝕜) EV
  change (∑ i : m₁, ‖w (Sum.inl i)‖ ^ 2) ≤ ∑ x : m₁ ⊕ m₂, ‖w x‖ ^ 2
  rw [Fintype.sum_sum_type, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Block upper-triangular Euclidean norm projection lower bound over $\mathbb{C}$:
$\|\bm{e}_L E_L\| \le \|\bm{e} \begin{bmatrix} E_L & P \\ 0 & E_V \end{bmatrix}\|$ on
`EuclideanSpace ℂ`. -/
theorem norm_vecMul_fromBlocks_zero₂₁_le_complex {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (EL : Matrix m₁ m₁ ℂ) (P : Matrix m₁ m₂ ℂ) (EV : Matrix m₂ m₂ ℂ) (e : m₁ ⊕ m₂ → ℂ) :
    ‖WithLp.toLp 2 ((e ∘ Sum.inl) ᵥ* EL)‖ ≤
      ‖WithLp.toLp 2 (e ᵥ* Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ ℂ) EV)‖ :=
  norm_vecMul_fromBlocks_zero₂₁_le_rclike EL P EV e

/-- Block upper-triangular Euclidean norm projection lower bound over $\mathbb{R}$:
$\|\bm{e}_L E_L\| \le \|\bm{e} \begin{bmatrix} E_L & P \\ 0 & E_V \end{bmatrix}\|$ on
`EuclideanSpace ℝ`. -/
theorem norm_vecMul_fromBlocks_zero₂₁_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (EL : Matrix m₁ m₁ ℝ) (P : Matrix m₁ m₂ ℝ) (EV : Matrix m₂ m₂ ℝ) (e : m₁ ⊕ m₂ → ℝ) :
    ‖WithLp.toLp 2 ((e ∘ Sum.inl) ᵥ* EL)‖ ≤
      ‖WithLp.toLp 2 (e ᵥ* Matrix.fromBlocks EL P (0 : Matrix m₂ m₁ ℝ) EV)‖ :=
  norm_vecMul_fromBlocks_zero₂₁_le_rclike EL P EV e

private lemma exp_reindex {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m 𝕜) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  ext i j
  conv_rhs => rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  apply Matrix.exp_apply_eq_of_forall_pow_apply_eq
  intro k
  have hpow : (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) := by
    have h := map_pow (Matrix.reindexAlgEquiv 𝕜 𝕜 e) A k
    simpa [Matrix.coe_reindexAlgEquiv] using h.symm
  rw [hpow, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma vecMul_reindex_symm {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (e : α ≃ β) (w : β → R) (A : Matrix β β R) :
    (w ∘ e) ᵥ* Matrix.reindex e.symm e.symm A = (w ᵥ* A) ∘ e := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  exact Equiv.sum_comp e (fun k ↦ w k * A k (e j))

private lemma norm_toLp_comp_equiv {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    (e : α ≃ β) (u : β → 𝕜) :
    ‖WithLp.toLp 2 (u ∘ e)‖ = ‖WithLp.toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun k ↦ ‖u k‖ ^ 2)

private lemma exists_ordered_schur_block_exp_norm_lower_bound_rclike
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {A : Matrix (Fin d) (Fin d) 𝕜}
    (hSplits : A.charpoly.Splits) (P : 𝕜 → Prop) [DecidablePred P] :
    let m : ℕ := (A.charpoly.roots.filter P).card
    ∃ (hm : m ≤ d)
      (Q Tmat : Matrix (Fin d) (Fin d) 𝕜)
      (UL : Matrix (Fin m) (Fin m) 𝕜)
      (R : Matrix (Fin m) (Fin (d - m)) 𝕜)
      (UV : Matrix (Fin (d - m)) (Fin (d - m)) 𝕜),
      let e : Fin m ⊕ Fin (d - m) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
      Q ∈ Matrix.unitaryGroup (Fin d) 𝕜 ∧
      Tmat.IsUpperTriangular ∧
      A = Q * Tmat * Qᴴ ∧
      Matrix.reindex e.symm e.symm Tmat = Matrix.fromBlocks UL R 0 UV ∧
      UL.IsUpperTriangular ∧
      UV.IsUpperTriangular ∧
      (∀ i : Fin m, P (UL i i)) ∧
      (∀ j : Fin (d - m), ¬ P (UV j j)) ∧
      NormedSpace.exp (Matrix.fromBlocks UL R 0 UV) =
        Matrix.fromBlocks (NormedSpace.exp UL)
          (NormedSpace.exp (Matrix.fromBlocks UL R 0 UV)).toBlocks₁₂ 0
          (NormedSpace.exp UV) ∧
      ∀ (aT : EuclideanSpace 𝕜 (Fin d)), aT ≠ 0 →
        let v : EuclideanSpace 𝕜 (Fin d) := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
        let eVec : EuclideanSpace 𝕜 (Fin d) := (‖v‖⁻¹ : ℝ) • v
        let eL : EuclideanSpace 𝕜 (Fin m) :=
          WithLp.toLp 2 (fun i : Fin m ↦ eVec.ofLp (e (Sum.inl i)))
        ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp A)‖ / ‖aT‖ =
          ‖WithLp.toLp 2 (eVec.ofLp ᵥ* NormedSpace.exp Tmat)‖ ∧
        ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖ ≤
          ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp A)‖ / ‖aT‖ := by
  intro m
  let m₁ : Multiset 𝕜 := A.charpoly.roots.filter P
  let m₂ : Multiset 𝕜 := A.charpoly.roots.filter (fun z ↦ ¬ P z)
  let L : List 𝕜 := m₁.toList ++ m₂.toList
  have hL : (L : Multiset 𝕜) = A.charpoly.roots := by
    simp only [L, ← Multiset.coe_add, Multiset.coe_toList]
    exact Multiset.filter_add_not P A.charpoly.roots
  have hlen : L.length = d := Matrix.length_eq_of_coe_eq_roots_charpoly hSplits hL
  have hm₁_len : m₁.toList.length = m := Multiset.length_toList m₁
  have hm : m ≤ d := by
    have hL_len : L.length = m₁.toList.length + m₂.toList.length := List.length_append
    omega
  obtain ⟨Q, hQ, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq hSplits hL
  let Tmat : Matrix (Fin d) (Fin d) 𝕜 := star Q * A * Q
  let e : Fin m ⊕ Fin (d - m) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let UL : Matrix (Fin m) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ Tmat (e (Sum.inl i)) (e (Sum.inl j))
  let R : Matrix (Fin m) (Fin (d - m)) 𝕜 :=
    Matrix.of fun i j ↦ Tmat (e (Sum.inl i)) (e (Sum.inr j))
  let UV : Matrix (Fin (d - m)) (Fin (d - m)) 𝕜 :=
    Matrix.of fun i j ↦ Tmat (e (Sum.inr i)) (e (Sum.inr j))
  have he_inl : ∀ i : Fin m, (e (Sum.inl i)).val = i.val := by
    intro i; simp [e, finSumFinEquiv]
  have he_inr : ∀ j : Fin (d - m), (e (Sum.inr j)).val = m + j.val := by
    intro j; simp [e, finSumFinEquiv]
  have hQ1 : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hA_eq : A = Q * Tmat * Qᴴ := by
    dsimp only [Tmat]
    change A = Q * (Qᴴ * A * Q) * Qᴴ
    calc
      A = 1 * A * 1 := by simp
      _ = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQ1]
      _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp [Matrix.mul_assoc]
  have hreidx : Matrix.reindex e.symm e.symm Tmat = Matrix.fromBlocks UL R 0 UV := by
    ext (i | i) (j | j)
    · simp [UL, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp [R, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      apply htri
      dsimp only [id_eq]
      rw [Fin.lt_def, he_inl, he_inr]
      omega
    · simp [UV, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hUL_tri : UL.IsUpperTriangular := by
    intro i j hij
    simp only [UL, Matrix.of_apply]
    apply htri
    dsimp only [id_eq] at hij ⊢
    rw [Fin.lt_def, he_inl, he_inl]
    exact Fin.lt_def.mp hij
  have hUV_tri : UV.IsUpperTriangular := by
    intro i j hij
    simp only [UV, Matrix.of_apply]
    apply htri
    dsimp only [id_eq] at hij ⊢
    rw [Fin.lt_def, he_inr, he_inr]
    have hlt := Fin.lt_def.mp hij
    omega
  have hUL_P : ∀ i : Fin m, P (UL i i) := by
    intro i
    simp only [UL, Matrix.of_apply]
    have hd := hdiag (e (Sum.inl i))
    have hlt : (e (Sum.inl i)).val < m₁.toList.length := by rw [he_inl, hm₁_len]; exact i.isLt
    have hget : L[(e (Sum.inl i)).val]'((e (Sum.inl i)).isLt.trans_eq hlen.symm) =
        m₁.toList[(e (Sum.inl i)).val]'hlt := by
      simp only [L]
      exact List.getElem_append_left hlt
    have hmem : Tmat (e (Sum.inl i)) (e (Sum.inl i)) ∈ m₁ := by
      change (star Q * A * Q) (e (Sum.inl i)) (e (Sum.inl i)) ∈ m₁
      rw [hd, hget, ← Multiset.mem_toList]
      exact List.getElem_mem _
    exact (Multiset.mem_filter.mp hmem).2
  have hUV_notP : ∀ j : Fin (d - m), ¬ P (UV j j) := by
    intro j
    simp only [UV, Matrix.of_apply]
    have hd := hdiag (e (Sum.inr j))
    have hge : m₁.toList.length ≤ (e (Sum.inr j)).val := by rw [he_inr, hm₁_len]; omega
    have hL_len : L.length = m₁.toList.length + m₂.toList.length := List.length_append
    have hget : L[(e (Sum.inr j)).val]'((e (Sum.inr j)).isLt.trans_eq hlen.symm) =
        m₂.toList[(e (Sum.inr j)).val - m₁.toList.length]'(by
          have := (e (Sum.inr j)).isLt; omega) := by
      simp only [L]
      exact List.getElem_append_right hge
    have hmem : Tmat (e (Sum.inr j)) (e (Sum.inr j)) ∈ m₂ := by
      change (star Q * A * Q) (e (Sum.inr j)) (e (Sum.inr j)) ∈ m₂
      rw [hd, hget, ← Multiset.mem_toList]
      exact List.getElem_mem _
    exact (Multiset.mem_filter.mp hmem).2
  have hexp_blk : NormedSpace.exp (Matrix.fromBlocks UL R 0 UV) =
      Matrix.fromBlocks (NormedSpace.exp UL)
        (NormedSpace.exp (Matrix.fromBlocks UL R 0 UV)).toBlocks₁₂ 0
        (NormedSpace.exp UV) :=
    Matrix.exp_fromBlocks_zero₂₁_eq_fromBlocks UL R UV
  refine ⟨hm, Q, Tmat, UL, R, UV, hQ, htri, hA_eq, hreidx, hUL_tri, hUV_tri, hUL_P, hUV_notP,
    hexp_blk, ?_⟩
  intro aT haT v eVec eL
  have hratio : ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp A)‖ / ‖aT‖ =
      ‖WithLp.toLp 2 (eVec.ofLp ᵥ* NormedSpace.exp Tmat)‖ :=
    norm_vecMul_exp_conj_div_eq_rclike hA_eq hQ haT
  refine ⟨hratio, ?_⟩
  rw [hratio]
  calc
    ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖
        = ‖WithLp.toLp 2 (((eVec.ofLp ∘ e) ∘ Sum.inl) ᵥ* NormedSpace.exp UL)‖ := rfl
    _ ≤ ‖WithLp.toLp 2 ((eVec.ofLp ∘ e) ᵥ*
          Matrix.fromBlocks (NormedSpace.exp UL)
            (NormedSpace.exp (Matrix.fromBlocks UL R 0 UV)).toBlocks₁₂ 0
            (NormedSpace.exp UV))‖ :=
        norm_vecMul_fromBlocks_zero₂₁_le_rclike _ _ _ (eVec.ofLp ∘ e)
    _ = ‖WithLp.toLp 2 ((eVec.ofLp ∘ e) ᵥ* NormedSpace.exp (Matrix.fromBlocks UL R 0 UV))‖ := by
        rw [← hexp_blk]
    _ = ‖WithLp.toLp 2 ((eVec.ofLp ∘ e) ᵥ*
          NormedSpace.exp (Matrix.reindex e.symm e.symm Tmat))‖ := by
        rw [← hreidx]
    _ = ‖WithLp.toLp 2 ((eVec.ofLp ∘ e) ᵥ*
          Matrix.reindex e.symm e.symm (NormedSpace.exp Tmat))‖ := by
        rw [exp_reindex]
    _ = ‖WithLp.toLp 2 ((eVec.ofLp ᵥ* NormedSpace.exp Tmat) ∘ e)‖ := by
        rw [vecMul_reindex_symm]
    _ = ‖WithLp.toLp 2 (eVec.ofLp ᵥ* NormedSpace.exp Tmat)‖ :=
        norm_toLp_comp_equiv e _

/-- **Full ordered unitary Schur decomposition and non-vanishing gradient norm lower bound for
GHBNODE/HBNODE**: for $t \le T$, $\gamma \le 2a$, and arbitrary complex block matrices
$\bm{J}, \bm{F} \in \mathbb{C}^{N \times N}$, the negated integrated matrix
$-\bm{M} = -(t - T)\bm{H}$ admits a unitary Schur decomposition $-\bm{M} = \bm{Q}\bm{T}\bm{Q}^*$
partitioned into an upper block $\bm{U}_L \in \mathbb{C}^{m \times m}$ with $m \ge N$ whose
eigenvalues all have real part at least $(t - T)a$ and a lower block $\bm{U}_V$ whose eigenvalues
have real part strictly less than $(t - T)a$, such that $\exp(\bm{T})$ is block upper-triangular
with diagonal blocks $\exp(\bm{U}_L)$ and $\exp(\bm{U}_V)$ and every nonzero adjoint vector
$\bm{a}_T \in \mathbb{C}^{2N}$ satisfies
$\|\bm{e}_L \exp(\bm{U}_L)\| \le \|\bm{a}_T \exp(-\bm{M})\| / \|\bm{a}_T\|$. -/
theorem exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix
    {N : ℕ} {t T γ a : ℝ} (htT : t ≤ T) (hγa : γ ≤ 2 * a)
    (J F : Matrix (Fin N) (Fin N) ℂ) :
    let negM : Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (-ghbnodeIntegratedMatrix (t : ℂ) (T : ℂ) (γ : ℂ) J F)
    ∃ (m : ℕ) (_ : N ≤ m) (_ : m ≤ N + N)
      (Q Tmat : Matrix (Fin (N + N)) (Fin (N + N)) ℂ)
      (UL : Matrix (Fin m) (Fin m) ℂ)
      (R : Matrix (Fin m) (Fin (N + N - m)) ℂ)
      (UV : Matrix (Fin (N + N - m)) (Fin (N + N - m)) ℂ),
      let e : Fin m ⊕ Fin (N + N - m) ≃ Fin (N + N) :=
        finSumFinEquiv.trans (finCongr (by omega))
      Q ∈ Matrix.unitaryGroup (Fin (N + N)) ℂ ∧
      Tmat.IsUpperTriangular ∧
      negM = Q * Tmat * Qᴴ ∧
      Matrix.reindex e.symm e.symm Tmat = Matrix.fromBlocks UL R 0 UV ∧
      UL.IsUpperTriangular ∧
      UV.IsUpperTriangular ∧
      (∀ i : Fin m, (t - T) * a ≤ (UL i i).re) ∧
      (∀ j : Fin (N + N - m), (UV j j).re < (t - T) * a) ∧
      NormedSpace.exp (Matrix.fromBlocks UL R 0 UV) =
        Matrix.fromBlocks (NormedSpace.exp UL)
          (NormedSpace.exp (Matrix.fromBlocks UL R 0 UV)).toBlocks₁₂ 0
          (NormedSpace.exp UV) ∧
      ∀ (aT : EuclideanSpace ℂ (Fin (N + N))), aT ≠ 0 →
        let v : EuclideanSpace ℂ (Fin (N + N)) := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
        let eVec : EuclideanSpace ℂ (Fin (N + N)) := (‖v‖⁻¹ : ℝ) • v
        let eL : EuclideanSpace ℂ (Fin m) :=
          WithLp.toLp 2 (fun i : Fin m ↦ eVec.ofLp (e (Sum.inl i)))
        ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ =
          ‖WithLp.toLp 2 (eVec.ofLp ᵥ* NormedSpace.exp Tmat)‖ ∧
        ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖ ≤
          ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ := by
  intro negM
  let P : ℂ → Prop := fun z ↦ (t - T) * a ≤ z.re
  have hSplits : negM.charpoly.Splits := IsAlgClosed.splits negM.charpoly
  obtain ⟨hm_hi, Q, Tmat, UL, R, UV, hQ, htri, hEq, hreidx, hUL_tri, hUV_tri,
      hUL_P, hUV_notP, hexp_blk, hbound⟩ :=
    exists_ordered_schur_block_exp_norm_lower_bound_rclike hSplits P
  have hm_lo : N ≤ (negM.charpoly.roots.filter P).card := by
    have hchar : negM.charpoly =
        (-ghbnodeIntegratedMatrix (t : ℂ) (T : ℂ) (γ : ℂ) J F).charpoly :=
      charpoly_reindex finSumFinEquiv _
    rw [hchar]
    simpa [P] using card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix htT hγa J F
  refine ⟨(negM.charpoly.roots.filter P).card, hm_lo, hm_hi, Q, Tmat, UL, R, UV,
    hQ, htri, hEq, hreidx, hUL_tri, hUV_tri, hUL_P, ?_, hexp_blk, hbound⟩
  intro j
  exact not_le.mp (hUV_notP j)

private lemma charpoly_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
  rw [Matrix.charpoly, Matrix.charpoly]
  change (A.map Complex.ofReal).charmatrix.det =
    (Polynomial.mapRingHom Complex.ofRealHom) A.charmatrix.det
  rw [RingHom.map_det]; congr 1; ext i j
  simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma monic_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map (fun z : ℂ ↦ (X - C z : ℂ[X]))).prod).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t iht => rw [Multiset.map_cons, Multiset.prod_cons]; exact (monic_X_sub_C b).mul iht

private lemma roots_map_ofReal_of_splits {p : ℝ[X]} (hmonic : p.Monic) (hSplits : p.Splits) :
    (p.map Complex.ofRealHom).roots = p.roots.map Complex.ofReal := by
  have hprod : (p.roots.map (fun r : ℝ ↦ (X - C r : ℝ[X]))).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      hSplits.natDegree_eq_card_roots.symm
  have hmap : p.map Complex.ofRealHom =
      ((p.roots.map Complex.ofReal).map (fun z : ℂ ↦ (X - C z : ℂ[X]))).prod := by
    conv_lhs => rw [← hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  rw [hmap]; generalize p.roots.map Complex.ofReal = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hne : (X - C a) * (s.map (fun z : ℂ ↦ (X - C z : ℂ[X]))).prod ≠ 0 :=
      ((monic_X_sub_C a).mul (monic_prod_X_sub_C s)).ne_zero
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, ih]; rfl

/-- **Real-orthogonal Schur specialization**: when the characteristic polynomial of the real
negated integrated matrix $-\bm{M} = -(t - T)\bm{H}$ splits over $\mathbb{R}$, the ordered Schur
decomposition and non-vanishing gradient norm lower bound hold with a real orthogonal matrix
$\bm{Q} \in O(2N)$ on `EuclideanSpace ℝ (Fin (N + N))`. -/
theorem exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits
    {N : ℕ} {t T γ a : ℝ} (htT : t ≤ T) (hγa : γ ≤ 2 * a)
    {J F : Matrix (Fin N) (Fin N) ℝ}
    (hSplits : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (-ghbnodeIntegratedMatrix t T γ J F)).charpoly.Splits) :
    let negM : Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (-ghbnodeIntegratedMatrix t T γ J F)
    ∃ (m : ℕ) (_ : N ≤ m) (_ : m ≤ N + N)
      (Q Tmat : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
      (UL : Matrix (Fin m) (Fin m) ℝ)
      (R : Matrix (Fin m) (Fin (N + N - m)) ℝ)
      (UV : Matrix (Fin (N + N - m)) (Fin (N + N - m)) ℝ),
      let e : Fin m ⊕ Fin (N + N - m) ≃ Fin (N + N) :=
        finSumFinEquiv.trans (finCongr (by omega))
      Q ∈ Matrix.orthogonalGroup (Fin (N + N)) ℝ ∧
      Tmat.IsUpperTriangular ∧
      negM = Q * Tmat * Qᵀ ∧
      Matrix.reindex e.symm e.symm Tmat = Matrix.fromBlocks UL R 0 UV ∧
      UL.IsUpperTriangular ∧
      UV.IsUpperTriangular ∧
      (∀ i : Fin m, (t - T) * a ≤ UL i i) ∧
      (∀ j : Fin (N + N - m), UV j j < (t - T) * a) ∧
      NormedSpace.exp (Matrix.fromBlocks UL R 0 UV) =
        Matrix.fromBlocks (NormedSpace.exp UL)
          (NormedSpace.exp (Matrix.fromBlocks UL R 0 UV)).toBlocks₁₂ 0
          (NormedSpace.exp UV) ∧
      ∀ (aT : EuclideanSpace ℝ (Fin (N + N))), aT ≠ 0 →
        let v : EuclideanSpace ℝ (Fin (N + N)) := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
        let eVec : EuclideanSpace ℝ (Fin (N + N)) := (‖v‖⁻¹ : ℝ) • v
        let eL : EuclideanSpace ℝ (Fin m) :=
          WithLp.toLp 2 (fun i : Fin m ↦ eVec.ofLp (e (Sum.inl i)))
        ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ =
          ‖WithLp.toLp 2 (eVec.ofLp ᵥ* NormedSpace.exp Tmat)‖ ∧
        ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖ ≤
          ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ := by
  intro negM
  let P : ℝ → Prop := fun r ↦ (t - T) * a ≤ r
  obtain ⟨hm_hi, Q, Tmat, UL, R, UV, hQ, htri, hEq, hreidx, hUL_tri, hUV_tri,
      hUL_P, hUV_notP, hexp_blk, hbound⟩ :=
    exists_ordered_schur_block_exp_norm_lower_bound_rclike hSplits P
  have hm_lo : N ≤ (negM.charpoly.roots.filter P).card := by
    have hmap_eq : negM.map Complex.ofReal =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (-ghbnodeIntegratedMatrix (t : ℂ) (T : ℂ) (γ : ℂ)
            (J.map Complex.ofReal) (F.map Complex.ofReal)) := by
      ext i j
      simp only [negM, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
      · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
      · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
      · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
      · by_cases hij : i₂ = j₂ <;> simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def, hij]
    have hroots : (negM.map Complex.ofReal).charpoly.roots =
        negM.charpoly.roots.map Complex.ofReal := by
      rw [charpoly_map_ofReal, roots_map_ofReal_of_splits (Matrix.charpoly_monic negM) hSplits]
    have hcard_eq : ((negM.map Complex.ofReal).charpoly.roots.filter
        (fun z : ℂ ↦ (t - T) * a ≤ z.re)).card = (negM.charpoly.roots.filter P).card := by
      rw [hroots, Multiset.filter_map, Multiset.card_map]; congr 1
    rw [← hcard_eq, hmap_eq, charpoly_reindex finSumFinEquiv _]
    simpa using card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix htT hγa
      (J.map Complex.ofReal) (F.map Complex.ofReal)
  exact ⟨(negM.charpoly.roots.filter P).card, hm_lo, hm_hi, Q, Tmat, UL, R, UV,
    hQ, htri, hEq, hreidx, hUL_tri, hUV_tri, hUL_P, fun j ↦ not_le.mp (hUV_notP j),
    hexp_blk, hbound⟩

/-! ### Non-Vacuity Witnesses on Genuine Damped Oscillator Matrices -/

/-- Non-vacuity witness for the complex unitary ordered Schur gradient bound on a genuine
underdamped harmonic oscillator ($N = 1$, $t = 0$, $T = 1$, $\gamma = 1$, $a = 1$, $\bm{J} = I$,
$\bm{F} = -I$), whose characteristic polynomial $X^2 + X + 1$ has non-real complex roots. -/
theorem schur_gradient_bound_complex_damped_oscillator_witness :
    let negM : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (-ghbnodeIntegratedMatrix (0 : ℂ) 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1))
    let aT : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    aT ≠ 0 ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 2) (Q Tmat : Matrix (Fin 2) (Fin 2) ℂ)
      (UL : Matrix (Fin m) (Fin m) ℂ),
      let e : Fin m ⊕ Fin (2 - m) ≃ Fin 2 := finSumFinEquiv.trans (finCongr (by omega))
      let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
      let eL : EuclideanSpace ℂ (Fin m) :=
        WithLp.toLp 2 (fun i : Fin m ↦ ((‖v‖⁻¹ : ℝ) • v).ofLp (e (Sum.inl i)))
      Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Tmat.IsUpperTriangular ∧ negM = Q * Tmat * Qᴴ ∧
      (∀ i : Fin m, (-1 : ℝ) ≤ (UL i i).re) ∧
      ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖ ≤
        ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ := by
  intro negM aT
  have haT : aT ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h; simp [aT] at h0
  obtain ⟨m, hm_lo, hm_hi, Q, Tmat, UL, _, _, hQ, htri, hEq, _, _, _, hUL_re, _, _, hbound⟩ :=
    exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix
      (N := 1) (t := 0) (T := 1) (γ := 1) (a := 1)
      (by norm_num) (by norm_num) (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1)
  exact ⟨haT, m, hm_lo, hm_hi, Q, Tmat, UL, hQ, htri, hEq,
    fun i ↦ by simpa using hUL_re i, (hbound aT haT).2⟩

/-- Non-vacuity witness for the real orthogonal ordered Schur gradient bound on a genuine
overdamped harmonic oscillator ($N = 1$, $t = 0$, $T = 1$, $\gamma = 3$, $a = 3/2$, $\bm{J} = I$,
$\bm{F} = -2I$), whose characteristic polynomial $(X + 1)(X + 2)$ splits over $\mathbb{R}$ with
distinct real roots $-1 \ge -3/2$ and $-2 < -3/2$. -/
theorem schur_gradient_bound_real_overdamped_oscillator_witness :
    let J : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    let negM : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (-ghbnodeIntegratedMatrix (0 : ℝ) 1 3 J F)
    let aT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    aT ≠ 0 ∧ negM.charpoly.Splits ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ 2) (Q Tmat : Matrix (Fin 2) (Fin 2) ℝ)
      (UL : Matrix (Fin m) (Fin m) ℝ),
      let e : Fin m ⊕ Fin (2 - m) ≃ Fin 2 := finSumFinEquiv.trans (finCongr (by omega))
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (aT.ofLp ᵥ* Q)
      let eL : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun i : Fin m ↦ ((‖v‖⁻¹ : ℝ) • v).ofLp (e (Sum.inl i)))
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Tmat.IsUpperTriangular ∧ negM = Q * Tmat * Qᵀ ∧
      (∀ i : Fin m, (-(3 / 2 : ℝ)) ≤ UL i i) ∧
      ‖WithLp.toLp 2 (eL.ofLp ᵥ* NormedSpace.exp UL)‖ ≤
        ‖WithLp.toLp 2 (aT.ofLp ᵥ* NormedSpace.exp negM)‖ / ‖aT‖ := by
  intro J F negM aT
  have haT : aT ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h; simp [aT] at h0
  have hchar : negM.charpoly = (X - C (-1 : ℝ)) * (X - C (-2 : ℝ)) := by
    dsimp only [negM, J, F]
    rw [charpoly_reindex finSumFinEquiv, charpoly_neg_ghbnodeIntegratedMatrix]
    have h1 : ((0 - 1 : ℝ) ^ 2 • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((-2 : ℝ) • 1))).charpoly =
        X + C 2 := by
      simp [Matrix.charpoly, Matrix.charmatrix, sub_eq_add_neg]
    rw [h1, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have h3 : ((0 - 1 : ℝ) * 3) = -3 := by norm_num
    rw [h3]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hSplits : negM.charpoly.Splits := by
    rw [hchar]
    exact (Polynomial.Splits.X_sub_C (-1 : ℝ)).mul (Polynomial.Splits.X_sub_C (-2 : ℝ))
  obtain ⟨m, hm_lo, hm_hi, Q, Tmat, UL, _, _, hQ, htri, hEq, _, _, _, hUL_re, _, _, hbound⟩ :=
    exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits
      (N := 1) (t := 0) (T := 1) (γ := 3) (a := (3 / 2 : ℝ))
      (by norm_num) (by norm_num) hSplits
  exact ⟨haT, hSplits, m, hm_lo, hm_hi, Q, Tmat, UL, hQ, htri, hEq,
    fun i ↦ by simpa using hUL_re i, (hbound aT haT).2⟩

end Papers.arxiv_2110_04840
