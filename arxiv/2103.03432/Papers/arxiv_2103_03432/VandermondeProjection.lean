module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RectangularVandermonde.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial Secret-Sharing Encoding and Rectangular Vandermonde Projections

This module formalizes the polynomial secret-sharing encoding, rectangular Vandermonde matrices,
Gram matrices, and least-squares orthogonal projection operators from Sections IV.A, IV.C, and V
of Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh, *"Network Consensus with Privacy:
A Secret Sharing Method"* (`arXiv:2103.03432v1`).

## Main declarations

* `Papers.«arxiv-2103.03432».encodingPoly`, `Papers.«arxiv-2103.03432».encodingEval`,
  `Papers.«arxiv-2103.03432».encodeState`: the secret-sharing encoding polynomial
  $f_i(\theta) = x + \sum_{\ell=1}^p a_\ell \theta^\ell$, its evaluation, and the resulting vector
  of channel shares at keys $s_1, \dots, s_M$.
* `Papers.«arxiv-2103.03432».vandermondeRect`, `Papers.«arxiv-2103.03432».vandermondeCol`,
  `Papers.«arxiv-2103.03432».gramVandermonde`,
  `Papers.«arxiv-2103.03432».vandermondeRect_eq_rectVandermonde`,
  `Papers.«arxiv-2103.03432».vandermondeRect_eq_powerVandermonde_transpose`: the $M \times (p + 1)$
  rectangular Vandermonde matrix $\Phi_i$, its monomial columns $v_m = ((s_1)^m, \dots, (s_M)^m)$,
  its Gram matrix $\Phi_i^T \Phi_i$, and bridges to `Matrix.rectVandermonde` and
  `Matrix.powerVandermonde`.
* `Papers.«arxiv-2103.03432».mulVec_vandermondeRect_injective`,
  `Papers.«arxiv-2103.03432».linearIndependent_cols_vandermondeRect`,
  `Papers.«arxiv-2103.03432».rank_vandermondeRect`,
  `Papers.«arxiv-2103.03432».posDef_gramVandermonde`: full column rank
  $\mathrm{rank}(\Phi_i) = p + 1$ and positive definiteness of $\Phi_i^T \Phi_i$ when the channel
  keys $s_k$ are distinct and $p + 1 \le M$.
* `Papers.«arxiv-2103.03432».projCoeffMatrix`, `Papers.«arxiv-2103.03432».projEncodedMatrix`: the
  least-squares coefficient projection $T_i = (\Phi_i^T \Phi_i)^{-1} \Phi_i^T$ and subspace
  orthogonal projection $\overline{T}_i = \Phi_i T_i$, together with their action on monomial
  columns, symmetry, idempotence, $\{0, 1\}$ spectrum, Pythagorean decomposition, norm
  contraction, orthogonal complement kernel, subspace nesting, and least-squares optimality
  (`least_squares_projCoeffMatrix`, `least_squares_projCoeffMatrix_eq_iff`,
  `least_squares_projCoeffMatrix_norm`, `least_squares_projCoeffMatrix_norm_eq_iff`).

## Source correspondence

* `encodingPoly`, `encodingEval` ↔ Section IV.A, eq. (5) (`\label{eq:encoding_polynomial}`)
* `encodeState` ↔ Section IV.A, eq. (6) (`\label{eq:rik_encoding_function}`)
* `vandermondeRect` ↔ Section IV.C, eq. (10) (`\label{eq:Vandermonde}`)
* `vandermondeCol` ↔ Section V.B, eq. (27) (`\label{eq:definition_v_i}`)
* `rank_vandermondeRect` ↔ Section IV.C, line 795 ($\mathrm{rank}(\Phi_i) = p_i + 1$)
* `projCoeffMatrix`, `projEncodedMatrix` ↔ Section IV.C, eq. (9b) (`\label{eq:update_law_b}`)
  and Section V.A, line 914 ($\overline{T}_i = \Phi_i T_i$)
* `transpose_projEncodedMatrix`, `projEncodedMatrix_mul_self`,
  `eigenvalue_projEncodedMatrix_eq_zero_or_one`,
  `projEncodedMatrix_mul_projEncodedMatrix_of_le` ↔ Section V.A, lines 1007–1009, and
  Section V.B, line 1233
* `least_squares_projCoeffMatrix`, `least_squares_projCoeffMatrix_eq_iff`,
  `least_squares_projCoeffMatrix_norm`, `least_squares_projCoeffMatrix_norm_eq_iff` ↔
  Section IV.C, lines 812–820

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03432

open scoped BigOperators Matrix Polynomial

/-! ### Encoding Polynomials and Secret Shares -/

section EncodingPoly

variable {M p : ℕ}

/-- The secret-sharing encoding polynomial
$f(\theta) = x + \sum_{\ell=0}^{p-1} a_\ell \theta^{\ell+1}$
with constant term $x$ and degree at most $p$. -/
noncomputable def encodingPoly (x : ℝ) (a : Fin p → ℝ) : ℝ[X] :=
  Polynomial.C x + ∑ ℓ : Fin p, Polynomial.C (a ℓ) * Polynomial.X ^ (ℓ.1 + 1)

/-- Explicit formula for `encodingPoly`. -/
theorem encodingPoly_def (x : ℝ) (a : Fin p → ℝ) :
    encodingPoly x a =
      Polynomial.C x + ∑ ℓ : Fin p, Polynomial.C (a ℓ) * Polynomial.X ^ (ℓ.1 + 1) := by rfl

/-- Evaluation of the secret-sharing encoding polynomial at a point $\theta \in \mathbb{R}$,
given by $x + \sum_{\ell=0}^{p-1} a_\ell \theta^{\ell+1}$. -/
def encodingEval (x : ℝ) (a : Fin p → ℝ) (θ : ℝ) : ℝ :=
  x + ∑ ℓ : Fin p, a ℓ * θ ^ (ℓ.1 + 1)

/-- Explicit formula for `encodingEval`. -/
theorem encodingEval_def (x : ℝ) (a : Fin p → ℝ) (θ : ℝ) :
    encodingEval x a θ = x + ∑ ℓ : Fin p, a ℓ * θ ^ (ℓ.1 + 1) := by rfl

@[simp, grind =]
theorem eval_encodingPoly (x : ℝ) (a : Fin p → ℝ) (θ : ℝ) :
    (encodingPoly x a).eval θ = encodingEval x a θ := by
  simp [encodingPoly_def, encodingEval_def, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem encodingEval_zero (x : ℝ) (a : Fin p → ℝ) :
    encodingEval x a 0 = x := by
  simp [encodingEval_def]

/-- The `natDegree` of `encodingPoly x a` is at most $p$. -/
theorem natDegree_encodingPoly_le (x : ℝ) (a : Fin p → ℝ) :
    (encodingPoly x a).natDegree ≤ p := by
  rw [encodingPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le p, fun ℓ _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le (a ℓ) (ℓ.1 + 1)).trans (Nat.succ_le_of_lt ℓ.2)

/-- The `degree` of `encodingPoly x a` is strictly less than $p + 1$. -/
theorem degree_encodingPoly_lt (x : ℝ) (a : Fin p → ℝ) :
    (encodingPoly x a).degree < ↑(p + 1) :=
  (Polynomial.degree_le_natDegree).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_encodingPoly_le x a)))

/-- The $M$-tuple of encoded shares $r^k = f(s_k)$ generated by evaluating the encoding polynomial
at the channel keys $s_1, \dots, s_M$. -/
def encodeState (s : Fin M → ℝ) (x : ℝ) (a : Fin p → ℝ) : Fin M → ℝ :=
  fun k ↦ encodingEval x a (s k)

/-- Explicit formula for `encodeState`. -/
theorem encodeState_def (s : Fin M → ℝ) (x : ℝ) (a : Fin p → ℝ) :
    encodeState s x a = fun k ↦ encodingEval x a (s k) := by rfl

@[simp, grind =]
theorem encodeState_apply (s : Fin M → ℝ) (x : ℝ) (a : Fin p → ℝ) (k : Fin M) :
    encodeState s x a k = encodingEval x a (s k) := by rfl

/-- Linearity of `encodingEval` with respect to addition of states and coefficient vectors. -/
theorem encodingEval_add (x₁ x₂ : ℝ) (a₁ a₂ : Fin p → ℝ) (θ : ℝ) :
    encodingEval (x₁ + x₂) (a₁ + a₂) θ = encodingEval x₁ a₁ θ + encodingEval x₂ a₂ θ := by
  simp only [encodingEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Linearity of `encodingEval` with respect to scalar multiplication. -/
theorem encodingEval_smul (c x : ℝ) (a : Fin p → ℝ) (θ : ℝ) :
    encodingEval (c * x) (c • a) θ = c * encodingEval x a θ := by
  simp only [encodingEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Linearity of `encodeState` with respect to addition of states and coefficient vectors. -/
theorem encodeState_add (s : Fin M → ℝ) (x₁ x₂ : ℝ) (a₁ a₂ : Fin p → ℝ) :
    encodeState s (x₁ + x₂) (a₁ + a₂) = encodeState s x₁ a₁ + encodeState s x₂ a₂ := by
  ext k
  exact encodingEval_add x₁ x₂ a₁ a₂ (s k)

/-- Linearity of `encodeState` with respect to scalar multiplication. -/
theorem encodeState_smul (s : Fin M → ℝ) (c x : ℝ) (a : Fin p → ℝ) :
    encodeState s (c * x) (c • a) = c • encodeState s x a := by
  ext k
  exact encodingEval_smul c x a (s k)

/-- Finite sum of `encodingEval` across an index set equals `encodingEval` of the summed states
and summed coefficients. -/
theorem sum_encodingEval {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → Fin p → ℝ) (θ : ℝ) :
    (∑ i ∈ S, encodingEval (x i) (a i) θ) =
      encodingEval (∑ i ∈ S, x i) (fun ℓ ↦ ∑ i ∈ S, a i ℓ) θ := by
  simp only [encodingEval_def, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Finite sum of `encodeState` across an index set equals `encodeState` of the summed states
and summed coefficients. -/
theorem sum_encodeState {ι : Type*} (S : Finset ι) (s : Fin M → ℝ)
    (x : ι → ℝ) (a : ι → Fin p → ℝ) (k : Fin M) :
    (∑ i ∈ S, encodeState s (x i) (a i) k) =
      encodeState s (∑ i ∈ S, x i) (fun ℓ ↦ ∑ i ∈ S, a i ℓ) k :=
  sum_encodingEval S x a (s k)

end EncodingPoly

/-! ### Rectangular Vandermonde Matrix and Least-Squares Projections -/

section VandermondeAndProjections

variable {M p : ℕ}

/-- The $M \times (p + 1)$ rectangular Vandermonde matrix $\Phi$ associated with key sequence
$s : \mathrm{Fin}\,M \to \mathbb{R}$, with entries $\Phi_{k, \ell} = (s_k)^\ell$. -/
def vandermondeRect (s : Fin M → ℝ) (p : ℕ) : Matrix (Fin M) (Fin (p + 1)) ℝ :=
  Matrix.of fun k ℓ ↦ (s k) ^ ℓ.1

/-- Explicit formula for `vandermondeRect`. -/
theorem vandermondeRect_def (s : Fin M → ℝ) (p : ℕ) :
    vandermondeRect s p = Matrix.of fun k ℓ ↦ (s k) ^ ℓ.1 := by rfl

@[simp, grind =]
theorem vandermondeRect_apply (s : Fin M → ℝ) (p : ℕ) (k : Fin M) (ℓ : Fin (p + 1)) :
    vandermondeRect s p k ℓ = (s k) ^ ℓ.1 := by rfl

/-- Identification of `vandermondeRect s p` with Mathlib's homogeneous rectangular Vandermonde
matrix `Matrix.rectVandermonde s 1 (p + 1)`. -/
theorem vandermondeRect_eq_rectVandermonde (s : Fin M → ℝ) (p : ℕ) :
    vandermondeRect s p = Matrix.rectVandermonde s 1 (p + 1) := by
  ext k ℓ
  simp [Matrix.rectVandermonde_apply]

/-- Identification of `vandermondeRect s p` with the transpose of PaperLib's rectangular
power Vandermonde matrix `Matrix.powerVandermonde (p + 1) s`. -/
theorem vandermondeRect_eq_powerVandermonde_transpose (s : Fin M → ℝ) (p : ℕ) :
    vandermondeRect s p = (Matrix.powerVandermonde (p + 1) s)ᵀ := by
  ext k ℓ
  simp

/-- The $m$-th monomial column vector $v_m = ((s_1)^m, \dots, (s_M)^m) \in \mathbb{R}^M$ of the
Vandermonde matrix. -/
def vandermondeCol (s : Fin M → ℝ) (m : ℕ) : Fin M → ℝ :=
  fun k ↦ (s k) ^ m

/-- Explicit formula for `vandermondeCol`. -/
theorem vandermondeCol_def (s : Fin M → ℝ) (m : ℕ) :
    vandermondeCol s m = fun k ↦ (s k) ^ m := by rfl

@[simp, grind =]
theorem vandermondeCol_apply (s : Fin M → ℝ) (m : ℕ) (k : Fin M) :
    vandermondeCol s m k = (s k) ^ m := by rfl

@[simp]
theorem col_vandermondeRect (s : Fin M → ℝ) (p : ℕ) (ℓ : Fin (p + 1)) :
    (vandermondeRect s p).col ℓ = vandermondeCol s ℓ.1 := by rfl

/-- Multiplying `vandermondeRect s p` by the $\ell$-th standard basis vector yields
`vandermondeCol s ℓ.1`. -/
theorem vandermondeRect_mulVec_single (s : Fin M → ℝ) (p : ℕ) (ℓ : Fin (p + 1)) :
    (vandermondeRect s p).mulVec (Pi.single ℓ 1) = vandermondeCol s ℓ.1 := by
  ext k
  simp [Matrix.mulVec]

/-- Multiplying the rectangular Vandermonde matrix $\Phi$ by the stacked vector
$\mathrm{cons}(x, a) = (x, a_1, \dots, a_p)^T$ produces `encodeState s x a`. -/
theorem vandermondeRect_mulVec_cons (s : Fin M → ℝ) (x : ℝ) (a : Fin p → ℝ) :
    (vandermondeRect s p).mulVec (Fin.cons x a) = encodeState s x a := by
  ext k
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, Fin.sum_univ_succ, Fin.val_zero,
    pow_zero, Fin.cons_zero, one_mul, Fin.val_succ, Fin.cons_succ, encodeState_apply,
    encodingEval_def]
  exact congrArg (x + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)

/-- Restricting the rows of `vandermondeRect s p` to the first $p + 1$ indices yields the square
Vandermonde matrix `Matrix.vandermonde (s ∘ Fin.castLE hp)`. -/
theorem submatrix_vandermondeRect_castLE (s : Fin M → ℝ) (hp : p + 1 ≤ M) :
    (vandermondeRect s p).submatrix (Fin.castLE hp) id =
      Matrix.vandermonde (s ∘ Fin.castLE hp) := by
  ext i j
  rfl

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then multiplication by
`vandermondeRect s p` is injective (full column rank). -/
theorem mulVec_vandermondeRect_injective {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : Function.Injective (vandermondeRect s p).mulVec := by
  intro v w hvw
  have hsub : (Matrix.vandermonde (s ∘ Fin.castLE hp)).mulVec v =
      (Matrix.vandermonde (s ∘ Fin.castLE hp)).mulVec w :=
    funext fun i ↦ congr_fun hvw (Fin.castLE hp i)
  have hdet : (Matrix.vandermonde (s ∘ Fin.castLE hp)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hs.comp (Fin.castLE_injective hp))
  exact Matrix.mulVec_injective_of_det_ne_zero hdet hsub

/-- If the key sequence $s$ is injective and $p + 1 \le M$, the columns of `vandermondeRect s p`
are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_cols_vandermondeRect {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) :
    LinearIndependent ℝ (fun ℓ : Fin (p + 1) ↦ fun k : Fin M ↦ vandermondeRect s p k ℓ) :=
  Matrix.mulVec_injective_iff.mp (mulVec_vandermondeRect_injective hs hp)

/-- If the key sequence $s$ is injective and $p + 1 \le M$, the rank of the rectangular
Vandermonde matrix `vandermondeRect s p` equals $p + 1$. -/
theorem rank_vandermondeRect {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M) :
    (vandermondeRect s p).rank = p + 1 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (mulVec_vandermondeRect_injective hs hp),
    Module.finrank_fin_fun]

/-- The $(p + 1) \times (p + 1)$ Gram matrix $\Phi^T \Phi$ of the rectangular Vandermonde
matrix. -/
def gramVandermonde (s : Fin M → ℝ) (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (vandermondeRect s p)ᵀ * vandermondeRect s p

/-- Explicit formula for `gramVandermonde`. -/
theorem gramVandermonde_def (s : Fin M → ℝ) (p : ℕ) :
    gramVandermonde s p = (vandermondeRect s p)ᵀ * vandermondeRect s p := by rfl

@[simp, grind =]
theorem gramVandermonde_apply (s : Fin M → ℝ) (p : ℕ) (i j : Fin (p + 1)) :
    gramVandermonde s p i j = ∑ k : Fin M, (s k) ^ i.1 * (s k) ^ j.1 := by
  simp [gramVandermonde_def, Matrix.mul_apply]

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then $\Phi^T \Phi$ is positive
definite. -/
theorem posDef_transpose_vandermondeRect_mul_self {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : ((vandermondeRect s p)ᵀ * vandermondeRect s p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [Matrix.mul_apply, mul_comm])
    fun x hx ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial]
  have hne : (vandermondeRect s p).mulVec x ≠ 0 := fun h0 ↦
    hx (mulVec_vandermondeRect_injective hs hp (by simpa using h0))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

/-- If the key sequence $s$ is injective and $p + 1 \le M$, the Gram matrix `gramVandermonde s p`
is positive definite. -/
theorem posDef_gramVandermonde {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M) :
    (gramVandermonde s p).PosDef :=
  posDef_transpose_vandermondeRect_mul_self hs hp

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then $\Phi^T \Phi$ is an invertible
matrix. -/
theorem isUnit_transpose_vandermondeRect_mul_self {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : IsUnit ((vandermondeRect s p)ᵀ * vandermondeRect s p) :=
  (posDef_transpose_vandermondeRect_mul_self hs hp).isUnit

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then `gramVandermonde s p` is an
invertible matrix. -/
theorem isUnit_gramVandermonde {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M) :
    IsUnit (gramVandermonde s p) :=
  isUnit_transpose_vandermondeRect_mul_self hs hp

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then $\det(\Phi^T \Phi)$ is a unit in
$\mathbb{R}$. -/
theorem isUnit_det_transpose_vandermondeRect_mul_self {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : IsUnit ((vandermondeRect s p)ᵀ * vandermondeRect s p).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_vandermondeRect_mul_self hs hp)

/-- If the key sequence $s$ is injective and $p + 1 \le M$, then $\det(\mathrm{gramVandermonde})$
is a unit in $\mathbb{R}$. -/
theorem isUnit_det_gramVandermonde {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M) :
    IsUnit (gramVandermonde s p).det :=
  isUnit_det_transpose_vandermondeRect_mul_self hs hp

/-- The least-squares coefficient projection matrix
$T = (\Phi^T \Phi)^{-1} \Phi^T \in \mathbb{R}^{(p + 1) \times M}$. -/
noncomputable def projCoeffMatrix (s : Fin M → ℝ) (p : ℕ) :
    Matrix (Fin (p + 1)) (Fin M) ℝ :=
  ((vandermondeRect s p)ᵀ * vandermondeRect s p)⁻¹ * (vandermondeRect s p)ᵀ

/-- Explicit formula for `projCoeffMatrix`. -/
theorem projCoeffMatrix_def (s : Fin M → ℝ) (p : ℕ) :
    projCoeffMatrix s p =
      ((vandermondeRect s p)ᵀ * vandermondeRect s p)⁻¹ * (vandermondeRect s p)ᵀ := by rfl

/-- The encoded-state orthogonal projection matrix
$\overline{T} = \Phi T = \Phi (\Phi^T \Phi)^{-1} \Phi^T$
in $\mathbb{R}^{M \times M}$ onto the column space of $\Phi$. -/
noncomputable def projEncodedMatrix (s : Fin M → ℝ) (p : ℕ) :
    Matrix (Fin M) (Fin M) ℝ :=
  vandermondeRect s p * projCoeffMatrix s p

/-- Explicit formula for `projEncodedMatrix`. -/
theorem projEncodedMatrix_def (s : Fin M → ℝ) (p : ℕ) :
    projEncodedMatrix s p = vandermondeRect s p * projCoeffMatrix s p := by rfl

/-- The matrix $T$ is a left inverse of the Vandermonde matrix $\Phi$:
$T \Phi = I_{p+1}$. -/
theorem projCoeffMatrix_mul_vandermondeRect {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : projCoeffMatrix s p * vandermondeRect s p = 1 := by
  rw [projCoeffMatrix_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_transpose_vandermondeRect_mul_self hs hp)]

/-- The projection matrix $\overline{T}$ fixes the Vandermonde matrix $\Phi$:
$\overline{T} \Phi = \Phi$. -/
theorem projEncodedMatrix_mul_vandermondeRect {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) : projEncodedMatrix s p * vandermondeRect s p = vandermondeRect s p := by
  rw [projEncodedMatrix_def, Matrix.mul_assoc, projCoeffMatrix_mul_vandermondeRect hs hp,
    Matrix.mul_one]

/-- The projection matrix $\overline{T}$ fixes every monomial column vector
$v_m = ((s_1)^m, \dots, (s_M)^m)$ of degree $m \le p$: $\overline{T} v_m = v_m$. -/
theorem projEncodedMatrix_mulVec_vandermondeCol {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) {m : ℕ} (hm : m ≤ p) :
    (projEncodedMatrix s p).mulVec (vandermondeCol s m) = vandermondeCol s m := by
  let ℓ : Fin (p + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  rw [← vandermondeRect_mulVec_single s p ℓ, Matrix.mulVec_mulVec,
    projEncodedMatrix_mul_vandermondeRect hs hp]

/-- The projection matrix $\overline{T}$ fixes every encoded state vector generated by a
polynomial of degree at most $p$. -/
theorem projEncodedMatrix_mulVec_encodeState {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (x : ℝ) (a : Fin p → ℝ) :
    (projEncodedMatrix s p).mulVec (encodeState s x a) = encodeState s x a := by
  rw [← vandermondeRect_mulVec_cons, Matrix.mulVec_mulVec,
    projEncodedMatrix_mul_vandermondeRect hs hp]

/-- Applying the coefficient projection matrix $T$ to an encoded state vector recovers the exact
state and polynomial coefficient vector $\mathrm{cons}(x, a)$. -/
theorem projCoeffMatrix_mulVec_encodeState {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (x : ℝ) (a : Fin p → ℝ) :
    (projCoeffMatrix s p).mulVec (encodeState s x a) = Fin.cons x a := by
  rw [← vandermondeRect_mulVec_cons, Matrix.mulVec_mulVec,
    projCoeffMatrix_mul_vandermondeRect hs hp, Matrix.one_mulVec]

/-- Applying the coefficient projection matrix $T$ to the $\ell$-th monomial column $v_\ell$
($\ell \in \mathrm{Fin}\,(p + 1)$) returns the standard basis vector $e_\ell$. -/
theorem projCoeffMatrix_mulVec_vandermondeCol {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (ℓ : Fin (p + 1)) :
    (projCoeffMatrix s p).mulVec (vandermondeCol s ℓ.1) = Pi.single ℓ 1 := by
  rw [← vandermondeRect_mulVec_single s p ℓ, Matrix.mulVec_mulVec,
    projCoeffMatrix_mul_vandermondeRect hs hp, Matrix.one_mulVec]

/-- Applying the coefficient projection matrix $T$ to the constant-one column $v_0$ yields the
first standard basis vector $e_0 = (1, 0, \dots, 0)^T$. -/
theorem projCoeffMatrix_mulVec_vandermondeCol_zero {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) :
    (projCoeffMatrix s p).mulVec (vandermondeCol s 0) = Pi.single 0 1 :=
  projCoeffMatrix_mulVec_vandermondeCol hs hp 0

/-- For every monomial degree $1 \le m \le p$, the initial (constant-term) coordinate of
$T v_m$ vanishes. -/
theorem projCoeffMatrix_mulVec_vandermondeCol_apply_zero {s : Fin M → ℝ}
    (hs : Function.Injective s) (hp : p + 1 ≤ M) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    (projCoeffMatrix s p).mulVec (vandermondeCol s m) 0 = 0 := by
  let ℓ : Fin (p + 1) := ⟨m, Nat.lt_succ_of_le hmp⟩
  have h0ℓ : (0 : Fin (p + 1)) ≠ ℓ := by
    intro h
    have hv : (0 : ℕ) = m := congrArg Fin.val h
    omega
  change (projCoeffMatrix s p).mulVec (vandermondeCol s ℓ.1) 0 = 0
  rw [projCoeffMatrix_mulVec_vandermondeCol hs hp ℓ, Pi.single_eq_of_ne h0ℓ]

/-- The projection matrix $\overline{T}$ is symmetric: $\overline{T}^T = \overline{T}$. -/
@[simp]
theorem transpose_projEncodedMatrix (s : Fin M → ℝ) (p : ℕ) :
    (projEncodedMatrix s p)ᵀ = projEncodedMatrix s p := by
  simp only [projEncodedMatrix_def, projCoeffMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- The projection matrix $\overline{T}$ is idempotent:
$\overline{T} \overline{T} = \overline{T}$. -/
theorem projEncodedMatrix_mul_self {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M) :
    projEncodedMatrix s p * projEncodedMatrix s p = projEncodedMatrix s p := by
  calc
    projEncodedMatrix s p * projEncodedMatrix s p =
        (projEncodedMatrix s p * vandermondeRect s p) * projCoeffMatrix s p := by
      nth_rw 2 [projEncodedMatrix_def]
      rw [← Matrix.mul_assoc]
    _ = projEncodedMatrix s p := by
      rw [projEncodedMatrix_mul_vandermondeRect hs hp, projEncodedMatrix_def]

/-- For every positive integer $\ell \ge 1$, $(\overline{T})^\ell = \overline{T}$. -/
theorem projEncodedMatrix_pow {s : Fin M → ℝ} (hs : Function.Injective s) (hp : p + 1 ≤ M)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (projEncodedMatrix s p) ^ ℓ = projEncodedMatrix s p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ, ih (Nat.le_add_right 1 k), projEncodedMatrix_mul_self hs hp]

/-- Any eigenvalue $\mu$ of the idempotent projection matrix $\overline{T}$ is either $0$ or
$1$. -/
theorem eigenvalue_projEncodedMatrix_eq_zero_or_one {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) {μ : ℝ} {v : Fin M → ℝ} (hv : v ≠ 0)
    (heig : (projEncodedMatrix s p).mulVec v = μ • v) : μ = 0 ∨ μ = 1 := by
  have h2 : (projEncodedMatrix s p).mulVec v = (μ * μ) • v := by
    calc
      (projEncodedMatrix s p).mulVec v =
          (projEncodedMatrix s p * projEncodedMatrix s p).mulVec v := by
        rw [projEncodedMatrix_mul_self hs hp]
      _ = (projEncodedMatrix s p).mulVec ((projEncodedMatrix s p).mulVec v) := by
        rw [Matrix.mulVec_mulVec]
      _ = (μ * μ) • v := by rw [heig, Matrix.mulVec_smul, heig, smul_smul]
  rw [heig] at h2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hsub : (μ * μ - μ) * v k = 0 := by
    have hk_eq := congr_fun h2 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
    linarith
  rcases mul_eq_zero.mp hsub with hμ | hvk
  · rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact (hk hvk).elim

/-- Orthogonal decomposition property of $\overline{T}$: the projected vector $\overline{T} w$
is orthogonal to the residual $w - \overline{T} w$. -/
theorem dotProduct_projEncodedMatrix_sub {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (w : Fin M → ℝ) :
    dotProduct ((projEncodedMatrix s p).mulVec w) (w - (projEncodedMatrix s p).mulVec w) = 0 := by
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_projEncodedMatrix, Matrix.mulVec_mulVec, projEncodedMatrix_mul_self hs hp, sub_self]

/-- Pythagorean identity for the orthogonal projection $\overline{T}$:
$\|w\|_2^2 = \|\overline{T} w\|_2^2 + \|w - \overline{T} w\|_2^2$. -/
theorem sum_sq_eq_sum_sq_projEncodedMatrix_add_sub {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (w : Fin M → ℝ) :
    (∑ k : Fin M, (w k) ^ 2) =
      (∑ k : Fin M, ((projEncodedMatrix s p).mulVec w k) ^ 2) +
        ∑ k : Fin M, (w k - (projEncodedMatrix s p).mulVec w k) ^ 2 := by
  have horth := dotProduct_projEncodedMatrix_sub hs hp w
  simp only [dotProduct, Pi.sub_apply] at horth
  have hpoint : ∀ k : Fin M, (w k) ^ 2 =
      ((projEncodedMatrix s p).mulVec w k) ^ 2 + (w k - (projEncodedMatrix s p).mulVec w k) ^ 2 +
        2 * ((projEncodedMatrix s p).mulVec w k * (w k - (projEncodedMatrix s p).mulVec w k)) :=
    fun k ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

/-- Euclidean norm contraction of the orthogonal projection $\overline{T}$:
$\|\overline{T} w\|_2^2 \le \|w\|_2^2$. -/
theorem sum_sq_projEncodedMatrix_mulVec_le {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (w : Fin M → ℝ) :
    (∑ k : Fin M, ((projEncodedMatrix s p).mulVec w k) ^ 2) ≤ ∑ k : Fin M, (w k) ^ 2 := by
  rw [sum_sq_eq_sum_sq_projEncodedMatrix_add_sub hs hp w]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- If $u \in \mathbb{R}^M$ is orthogonal to every monomial column $v_m$ for $0 \le m \le p$,
then $\Phi^T u = 0$. -/
theorem transpose_vandermondeRect_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero
    {s : Fin M → ℝ} {u : Fin M → ℝ}
    (hu : ∀ m : Fin (p + 1), dotProduct (vandermondeCol s m.1) u = 0) :
    (vandermondeRect s p)ᵀ.mulVec u = 0 := by
  ext m
  simpa [Matrix.mulVec, dotProduct] using hu m

/-- If $u \in \mathbb{R}^M$ is orthogonal to every monomial column $v_m$ for $0 \le m \le p$,
then $T u = 0$. -/
theorem projCoeffMatrix_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero
    {s : Fin M → ℝ} {u : Fin M → ℝ}
    (hu : ∀ m : Fin (p + 1), dotProduct (vandermondeCol s m.1) u = 0) :
    (projCoeffMatrix s p).mulVec u = 0 := by
  rw [projCoeffMatrix_def, ← Matrix.mulVec_mulVec,
    transpose_vandermondeRect_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero hu,
    Matrix.mulVec_zero]

/-- If $u \in \mathbb{R}^M$ is orthogonal to every monomial column $v_m$ for $0 \le m \le p$,
then the projection $\overline{T} u$ vanishes. -/
theorem projEncodedMatrix_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero
    {s : Fin M → ℝ} {u : Fin M → ℝ}
    (hu : ∀ m : Fin (p + 1), dotProduct (vandermondeCol s m.1) u = 0) :
    (projEncodedMatrix s p).mulVec u = 0 := by
  rw [projEncodedMatrix_def, ← Matrix.mulVec_mulVec,
    projCoeffMatrix_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero hu, Matrix.mulVec_zero]

/-- Subspace nesting for Vandermonde matrices: if $p_1 \le p_2$ and $p_2 + 1 \le M$, then
$\overline{T}_{p_2} \Phi_{p_1} = \Phi_{p_1}$. -/
theorem projEncodedMatrix_mul_vandermondeRect_of_le {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₁ p₂ : ℕ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ + 1 ≤ M) :
    projEncodedMatrix s p₂ * vandermondeRect s p₁ = vandermondeRect s p₁ := by
  ext k ℓ
  exact congr_fun (projEncodedMatrix_mulVec_vandermondeCol hs hp₂
    (Nat.le_trans (Nat.le_of_lt_succ ℓ.2) hp₁₂)) k

/-- Subspace nesting for projection matrices: if $p_1 \le p_2$ and $p_2 + 1 \le M$, then
$\overline{T}_{p_2} \overline{T}_{p_1} = \overline{T}_{p_1}$. -/
theorem projEncodedMatrix_mul_projEncodedMatrix_of_le {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₁ p₂ : ℕ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ + 1 ≤ M) :
    projEncodedMatrix s p₂ * projEncodedMatrix s p₁ = projEncodedMatrix s p₁ := by
  rw [projEncodedMatrix_def s p₁, ← Matrix.mul_assoc,
    projEncodedMatrix_mul_vandermondeRect_of_le hs hp₁₂ hp₂]

/-- Dual subspace nesting for projection matrices: if $p_1 \le p_2$ and $p_2 + 1 \le M$, then
$\overline{T}_{p_1} \overline{T}_{p_2} = \overline{T}_{p_1}$. -/
theorem projEncodedMatrix_mul_projEncodedMatrix_of_ge {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₁ p₂ : ℕ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ + 1 ≤ M) :
    projEncodedMatrix s p₁ * projEncodedMatrix s p₂ = projEncodedMatrix s p₁ := by
  calc
    projEncodedMatrix s p₁ * projEncodedMatrix s p₂ =
        (projEncodedMatrix s p₂ * projEncodedMatrix s p₁)ᵀ := by
      rw [Matrix.transpose_mul, transpose_projEncodedMatrix, transpose_projEncodedMatrix]
    _ = projEncodedMatrix s p₁ := by
      rw [projEncodedMatrix_mul_projEncodedMatrix_of_le hs hp₁₂ hp₂, transpose_projEncodedMatrix]

/-- Exact least-squares Pythagorean decomposition: for any intermediate vector
$\widetilde{r} \in \mathbb{R}^M$ and candidate coefficient vector $v \in \mathbb{R}^{p+1}$,
$\|\widetilde{r} - \Phi v\|_2^2 = \|\widetilde{r} - \Phi (T \widetilde{r})\|_2^2 +
\|\Phi (T \widetilde{r} - v)\|_2^2$. -/
theorem sum_sq_sub_vandermondeRect_mulVec_eq {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (rTilde : Fin M → ℝ) (v : Fin (p + 1) → ℝ) :
    (∑ k : Fin M, (rTilde k - (vandermondeRect s p).mulVec v k) ^ 2) =
      (∑ k : Fin M,
        (rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k) ^ 2) +
      ∑ k : Fin M,
        ((vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde - v) k) ^ 2 := by
  have hproj : (projEncodedMatrix s p).mulVec (rTilde - (vandermondeRect s p).mulVec v) =
      (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde - v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, projEncodedMatrix_mul_vandermondeRect hs hp,
      Matrix.mulVec_sub, projEncodedMatrix_def, Matrix.mulVec_mulVec]
  have hres : ∀ k : Fin M,
      (rTilde - (vandermondeRect s p).mulVec v) k -
        (projEncodedMatrix s p).mulVec (rTilde - (vandermondeRect s p).mulVec v) k =
      rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k := by
    intro k
    rw [hproj, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  have hpyth := sum_sq_eq_sum_sq_projEncodedMatrix_add_sub hs hp
    (rTilde - (vandermondeRect s p).mulVec v)
  simp only [Pi.sub_apply] at hpyth
  rw [hpyth, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) (hres k)
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun u ↦ (u k) ^ 2) hproj

/-- Least-squares optimality of the coefficient projection $T \widetilde{r}$: the vector
$v = T \widetilde{r}$ minimizes $\sum_k (\widetilde{r}_k - (\Phi v)_k)^2$ over all
$v \in \mathbb{R}^{p + 1}$. -/
theorem least_squares_projCoeffMatrix {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (rTilde : Fin M → ℝ) (v : Fin (p + 1) → ℝ) :
    (∑ k : Fin M,
      (rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k) ^ 2) ≤
      ∑ k : Fin M, (rTilde k - (vandermondeRect s p).mulVec v k) ^ 2 := by
  rw [sum_sq_sub_vandermondeRect_mulVec_eq hs hp rTilde v]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Unique minimizer characterization for the least-squares projection: when $s$ is injective
and $p + 1 \le M$, the squared residual $\sum_k (\widetilde{r}_k - (\Phi v)_k)^2$ achieves its
minimum if and only if $v = T \widetilde{r}$. -/
theorem least_squares_projCoeffMatrix_eq_iff {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (rTilde : Fin M → ℝ) (v : Fin (p + 1) → ℝ) :
    (∑ k : Fin M, (rTilde k - (vandermondeRect s p).mulVec v k) ^ 2) =
      (∑ k : Fin M,
        (rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k) ^ 2) ↔
      v = (projCoeffMatrix s p).mulVec rTilde := by
  rw [sum_sq_sub_vandermondeRect_mulVec_eq hs hp rTilde v, add_eq_left]
  constructor
  · intro hsum
    have hzero : ∀ k : Fin M,
        (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde - v) k = 0 := fun k ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum k
        (Finset.mem_univ k))
    have hvec : (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde - v) =
        (vandermondeRect s p).mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact funext hzero
    exact (sub_eq_zero.mp (mulVec_vandermondeRect_injective hs hp hvec)).symm
  · rintro rfl
    simp [Matrix.mulVec_zero]

/-- Euclidean $\ell_2$-norm least-squares optimality of the coefficient projection
$T \widetilde{r}$: the vector $v = T \widetilde{r}$ minimizes
$\|\widetilde{r} - \Phi v\|_2 = \sqrt{\sum_k (\widetilde{r}_k - (\Phi v)_k)^2}$ over all
$v \in \mathbb{R}^{p + 1}$. -/
theorem least_squares_projCoeffMatrix_norm {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (rTilde : Fin M → ℝ) (v : Fin (p + 1) → ℝ) :
    Real.sqrt (∑ k : Fin M,
      (rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k) ^ 2) ≤
      Real.sqrt (∑ k : Fin M, (rTilde k - (vandermondeRect s p).mulVec v k) ^ 2) :=
  Real.sqrt_le_sqrt (least_squares_projCoeffMatrix hs hp rTilde v)

/-- Unique minimizer characterization in Euclidean $\ell_2$ norm for the least-squares
projection: when $s$ is injective and $p + 1 \le M$, the Euclidean residual norm
$\|\widetilde{r} - \Phi v\|_2 = \sqrt{\sum_k (\widetilde{r}_k - (\Phi v)_k)^2}$ achieves its
minimum if and only if $v = T \widetilde{r}$. -/
theorem least_squares_projCoeffMatrix_norm_eq_iff {s : Fin M → ℝ} (hs : Function.Injective s)
    (hp : p + 1 ≤ M) (rTilde : Fin M → ℝ) (v : Fin (p + 1) → ℝ) :
    Real.sqrt (∑ k : Fin M, (rTilde k - (vandermondeRect s p).mulVec v k) ^ 2) =
      Real.sqrt (∑ k : Fin M,
        (rTilde k - (vandermondeRect s p).mulVec ((projCoeffMatrix s p).mulVec rTilde) k) ^ 2) ↔
      v = (projCoeffMatrix s p).mulVec rTilde := by
  rw [Real.sqrt_inj (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  exact least_squares_projCoeffMatrix_eq_iff hs hp rTilde v

end VandermondeAndProjections

end Papers.arxiv_2103_03432
