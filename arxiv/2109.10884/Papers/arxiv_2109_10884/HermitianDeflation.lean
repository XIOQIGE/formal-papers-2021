module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congzhou M Sha, Nikolay V Dokholyan,
   "Simple exponential acceleration of the power iteration algorithm", arXiv:2109.10884 (v1),
   https://arxiv.org/abs/2109.10884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Hermitian Rank-One Deflation and Spectral Preservation

This module formalizes rank-one Hotelling deflation (referred to in the source paper as a matrix
form of Gram-Schmidt orthonormalization) for self-adjoint (Hermitian) matrices over real or complex
scalars (`RCLike 𝕜`), together with multi-step iterative deflation and its exact unitary spectral
diagonalization, proved under standard Lean axioms.

Given a square matrix $A \in \mathbb{K}^{n \times n}$, a scalar $\mu \in \mathbb{K}$, and a vector
$e \in \mathbb{K}^n$, single-step rank-one deflation forms $A - \mu e e^\dagger$. When $e$ is a
unit-norm eigenvector of $A$ with eigenvalue $\mu$, deflation annihilates $e$, leaves every vector
orthogonal to $e$ unchanged under $A$, preserves self-adjointness when $A$ is Hermitian and
$\mu \in \mathbb{R}$, and preserves the span of any family of remaining eigenvectors orthogonal to
$e$. Iterating this process along $k$ orthonormal eigenmodes of a unitarily diagonalized matrix
$A = U \mathrm{diag}(d) U^{-1}$ (with $U^{-1} = U^\dagger$) produces at every stage $i$ the
unitarily diagonalized matrix $U \mathrm{diag}(d^{(i)}) U^{-1}$ whose diagonal zeroes out precisely
the extracted indices $j < i$ while leaving all remaining eigenvalues intact.

## Main declarations

* `Papers.arxiv_2109_10884.outerSelf`: the Hermitian rank-one matrix $e e^\dagger$ associated to
  a vector $e : n \to \mathbb{K}$, together with `mul_single_one_mul_conjTranspose` identifying
  $M E_{r,r} M^\dagger$ with $\mathrm{outerSelf}(M^\top_r)$.
* `Papers.arxiv_2109_10884.unitNormalize`: Euclidean normalization
  $(\sqrt{\mathrm{Re}(v^\dagger v)})^{-1} v$ over `RCLike 𝕜`, with unit inner product and phase
  invariance of `outerSelf (unitNormalize (c • e))`.
* `Papers.arxiv_2109_10884.deflate`: single-step rank-one deflation $A - \mu e e^\dagger$, with
  eigenvector annihilation (`deflate_mulVec_self_eq_zero`,
  `deflate_unitNormalize_mulVec_unitNormalize_eq_zero`,
  `deflate_unitNormalize_mulVec_self_eq_zero`), Hermitian preservation (`isHermitian_deflate`),
  distinct-eigenvalue orthogonality (`dotProduct_star_eq_zero_of_isHermitian_of_ne`), and
  invariance of the orthogonal eigenvector span (`deflate_mulVec_eq_of_mem_span_orthog`,
  `deflate_mulVec_mem_span_of_orthog_eigenvectors`).
* `Papers.arxiv_2109_10884.iteratedDeflate`: multi-step recursive deflation
  $A_{i+1} = A_i - \mu_i e_i e_i^\dagger$.
* `Papers.arxiv_2109_10884.hermitianUnitaryUnit`: the unitary matrix of orthonormal eigenvectors
  of a Hermitian matrix packaged as a matrix unit $U \in \mathrm{GL}_n(\mathbb{K})$ satisfying
  $U^{-1} = U^\dagger$ (`coe_inv_hermitianUnitaryUnit`) and $A = U \mathrm{diag}(\lambda) U^{-1}$
  (`isHermitian_eq_unitary_conj_diagonal`).
* `Papers.arxiv_2109_10884.deflatedDiag`, `Papers.arxiv_2109_10884.scheduleEigval`,
  `Papers.arxiv_2109_10884.scheduleEigvec`: scheduled diagonal entries and eigenpairs for $k$-step
  extraction along `idx : Fin k ↪ n`, culminating in `iteratedDeflate_eq_mul_diagonal_deflatedDiag`,
  strict dominant-modulus preservation (`norm_deflatedDiag_lt_dominant`), and the nonnegative /
  positive-semidefinite signed-order specialization (`norm_deflatedDiag_lt_dominant_of_nonneg`,
  `norm_algebraMap_eigenvalues_of_posSemidef`, `posSemidef_iteratedDeflate_hermitian`).
* `Papers.arxiv_2109_10884.indefSymmMatrix`: concrete $2 \times 2$ indefinite real symmetric
  matrix $\mathrm{diag}(1, -2)$ illustrating signed-versus-modulus ordering under deflation.

## Source correspondence

* `arXiv:2109.10884v1`, Section 2.1, Algorithm 4 (``, `sd_xxx21.tex` lines 105–127)
  and Section 3 (`sd_xxx21.tex` line 196): `unitNormalize`, `deflate`, `iteratedDeflate`,
  `scheduleEigval`, `scheduleEigvec`, `iteratedDeflate_eq_mul_diagonal_deflatedDiag`, and
  `norm_deflatedDiag_lt_dominant`.
* `arXiv:2109.10884v1`, Section 2.1, Equation (4) (``, `sd_xxx21.tex` lines 128–131):
  `deflate_mulVec_self_eq_zero`, `deflate_unitNormalize_mulVec_unitNormalize_eq_zero`, and
  `deflate_unitNormalize_mulVec_self_eq_zero`.
* `arXiv:2109.10884v1`, Section 2.1 (`sd_xxx21.tex` line 132, unitary spectral decomposition and
  preservation of the span of the remaining eigenvectors): `hermitianUnitaryUnit`,
  `isHermitian_eq_unitary_conj_diagonal`, `dotProduct_star_eq_zero_of_isHermitian_of_ne`,
  `deflate_mulVec_eq_of_mem_span_orthog`, and `deflate_mulVec_mem_span_of_orthog_eigenvectors`.

## Formalization Notes

* Algorithm 4 (`sd_xxx21.tex` lines 105–127) describes extracting the "largest $k$ eigenvalues" of
  a general self-adjoint matrix via power iteration and rank-one deflation. Because power iteration
  selects eigenvalues of strictly largest modulus $|\lambda|$ rather than largest signed value
  $\lambda$, the extracted modes of an indefinite Hermitian matrix follow strict modulus ordering
  (`norm_deflatedDiag_lt_dominant`); signed and modulus orderings coincide when the matrix is
  positive semidefinite (`norm_deflatedDiag_lt_dominant_of_nonneg`). The $2 \times 2$ real
  symmetric witness `indefSymmMatrix` ($\mathrm{diag}(1, -2)$) has largest signed eigenvalue $1$
  ($-2 < 1$) while its unique dominant-modulus eigenvalue is $-2$ ($|1| < |-2|$).
* On line 132 of `sd_xxx21.tex`, the prose writes $A - \lambda_1 v_1 v_1^T$ immediately after
  writing $A - \lambda_1 v_1 v_1^\dagger$ in Equation (4); over $\mathbb{C}$, Hermitian preservation
  requires the conjugate transpose $v_1 v_1^\dagger$ (`outerSelf`), which agrees with $v_1 v_1^\top$
  on $\mathbb{R}$.
-/

public section

namespace Papers.arxiv_2109_10884

open scoped Matrix ComplexConjugate

/-! ### Rank-One Self-Outer Product -/

section OuterSelfBasic

variable {n 𝕜 : Type*}

/-- The rank-one self-outer-product matrix $e e^\dagger$ of a vector $e : n \to \mathbb{K}$, with
$(r, c)$-entry $e_r \overline{e_c}$. -/
def outerSelf [Mul 𝕜] [Star 𝕜] (e : n → 𝕜) : Matrix n n 𝕜 :=
  Matrix.vecMulVec e (star e)

/-- Unfolding identity for `outerSelf` in terms of `Matrix.vecMulVec`. -/
theorem outerSelf_def [Mul 𝕜] [Star 𝕜] (e : n → 𝕜) :
    outerSelf e = Matrix.vecMulVec e (star e) := by
  rfl

@[simp, grind =]
theorem outerSelf_apply [Mul 𝕜] [Star 𝕜] (e : n → 𝕜) (r c : n) :
    outerSelf e r c = e r * star (e c) := by
  rfl

@[simp, grind =]
theorem outerSelf_zero [MulZeroClass 𝕜] [Star 𝕜] :
    outerSelf (0 : n → 𝕜) = 0 :=
  Matrix.ext fun _ _ ↦ zero_mul _

@[simp, grind =]
theorem conjTranspose_outerSelf [Mul 𝕜] [StarMul 𝕜] (e : n → 𝕜) :
    (outerSelf e)ᴴ = outerSelf e := by
  rw [outerSelf_def, Matrix.conjTranspose_vecMulVec, star_star]

/-- Every self-outer-product matrix $e e^\dagger$ is Hermitian. -/
theorem isHermitian_outerSelf [Mul 𝕜] [StarMul 𝕜] (e : n → 𝕜) :
    (outerSelf e).IsHermitian :=
  conjTranspose_outerSelf e

/-- Scalar-vector multiplication rule $(c e)(c e)^\dagger = (c \overline{c}) (e e^\dagger)$ over a
commutative semiring with involution. -/
theorem outerSelf_smul [CommSemiring 𝕜] [StarRing 𝕜] (c : 𝕜) (e : n → 𝕜) :
    outerSelf (c • e) = (c * star c) • outerSelf e := by
  ext r d
  simp only [outerSelf_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  ring

/-- Action of the rank-one matrix $e e^\dagger$ on a column vector $x$:
$(e e^\dagger) x = (e^\dagger x) e$. -/
theorem outerSelf_mulVec [Fintype n] [NonUnitalCommSemiring 𝕜] [Star 𝕜]
    (e x : n → 𝕜) :
    outerSelf e *ᵥ x = (dotProduct (star e) x) • e := by
  ext r
  simp only [Matrix.mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, mul_comm (e r)]

/-- Conjugating the $(r, r)$ elementary matrix $E_{r,r}$ by any square matrix $M$ yields the
rank-one self-outer product of the $r$-th column $M^\top r$ of $M$:
$M E_{r,r} M^\dagger = (M^\top r)(M^\top r)^\dagger$. -/
theorem mul_single_one_mul_conjTranspose [Fintype n] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜]
    (M : Matrix n n 𝕜) (r : n) :
    M * Matrix.single r r 1 * Mᴴ = outerSelf (Mᵀ r) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, outerSelf_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      rw [Matrix.single_apply_of_col_ne r r hbr.symm, zero_mul]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
  · intro k _ hkr
    have hzero : (Matrix.single r r (1 : 𝕜) * Mᴴ) k j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne hkr.symm, zero_mul]
    rw [hzero, mul_zero]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

end OuterSelfBasic

/-! ### Euclidean Unit Normalization -/

section UnitNormalize

variable {n 𝕜 : Type*} [RCLike 𝕜]

private lemma star_real_smul_vec (r : ℝ) (v : n → 𝕜) :
    star (r • v) = r • star v := by
  ext i
  simp [RCLike.real_smul_eq_coe_mul, ← starRingEnd_apply]

variable [Fintype n]

/-- Euclidean unit normalization $v \mapsto (\sqrt{\mathrm{Re}(v^\dagger v)})^{-1} v$ of a vector
$v : n \to \mathbb{K}$ over $\mathbb{R}$ or $\mathbb{C}$ (mapping $0$ to $0$). -/
noncomputable def unitNormalize (v : n → 𝕜) : n → 𝕜 :=
  ((Real.sqrt (RCLike.re (dotProduct (star v) v)))⁻¹ : ℝ) • v

/-- Unfolding identity for `unitNormalize`. -/
theorem unitNormalize_def (v : n → 𝕜) :
    unitNormalize v = ((Real.sqrt (RCLike.re (dotProduct (star v) v)))⁻¹ : ℝ) • v := by
  rfl

@[simp, grind =]
theorem unitNormalize_zero : unitNormalize (0 : n → 𝕜) = 0 := by
  rw [unitNormalize_def, smul_zero]

private lemma dotProduct_star_self_eq_ofReal_sum_norm_sq (v : n → 𝕜) :
    dotProduct (star v) v = (algebraMap ℝ 𝕜) (∑ i : n, ‖v i‖ ^ 2) := by
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, ← starRingEnd_apply, RCLike.conj_mul, RCLike.algebraMap_eq_ofReal,
    RCLike.ofReal_pow]

private lemma re_dotProduct_star_self (v : n → 𝕜) :
    RCLike.re (dotProduct (star v) v) = ∑ i : n, ‖v i‖ ^ 2 := by
  rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]

private lemma re_dotProduct_star_self_pos {v : n → 𝕜} (hv : v ≠ 0) :
    0 < RCLike.re (dotProduct (star v) v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [re_dotProduct_star_self]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖v j‖)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

private lemma dotProduct_star_self_ne_zero {v : n → 𝕜} (hv : v ≠ 0) :
    dotProduct (star v) v ≠ 0 := by
  intro h
  have hpos := re_dotProduct_star_self_pos hv
  rw [h, map_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma sqrt_re_dotProduct_pos {v : n → 𝕜} (hv : v ≠ 0) :
    0 < Real.sqrt (RCLike.re (dotProduct (star v) v)) :=
  Real.sqrt_pos.mpr (re_dotProduct_star_self_pos hv)

/-- Euclidean normalization preserves nonzeroness: if $v \ne 0$, then $\mathrm{unitNormalize}(v)$ is
nonzero. -/
theorem unitNormalize_ne_zero {v : n → 𝕜} (hv : v ≠ 0) :
    unitNormalize v ≠ 0 := by
  rw [unitNormalize_def]
  exact smul_ne_zero (inv_ne_zero (sqrt_re_dotProduct_pos hv).ne') hv

/-- Reconstructing a nonzero vector $v$ from its Euclidean normalization:
$v = \sqrt{\mathrm{Re}(v^\dagger v)} \cdot \mathrm{unitNormalize}(v)$. -/
theorem eq_sqrt_smul_unitNormalize {v : n → 𝕜} (hv : v ≠ 0) :
    v = Real.sqrt (RCLike.re (dotProduct (star v) v)) • unitNormalize v := by
  rw [unitNormalize_def, smul_smul, mul_inv_cancel₀ (sqrt_re_dotProduct_pos hv).ne', one_smul]

/-- Every nonzero vector $v$ normalizes to unit Euclidean inner product:
$\mathrm{unitNormalize}(v)^\dagger \mathrm{unitNormalize}(v) = 1$. -/
theorem dotProduct_star_unitNormalize_self {v : n → 𝕜} (hv : v ≠ 0) :
    dotProduct (star (unitNormalize v)) (unitNormalize v) = 1 := by
  set s : ℝ := RCLike.re (dotProduct (star v) v) with hs_def
  have hs_pos : 0 < s := re_dotProduct_star_self_pos hv
  rw [unitNormalize_def, ← hs_def, star_real_smul_vec]
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_star_self_eq_ofReal_sum_norm_sq, ← re_dotProduct_star_self, ← hs_def,
    RCLike.algebraMap_eq_ofReal]
  have hreal : ((Real.sqrt s)⁻¹ : ℝ) * (((Real.sqrt s)⁻¹ : ℝ) * s) = 1 := by
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  exact_mod_cast hreal

/-- If $e$ already has unit inner product $e^\dagger e = 1$, then $\mathrm{unitNormalize}(e) = e$.
-/
theorem unitNormalize_eq_self_of_dotProduct_eq_one {e : n → 𝕜}
    (he : dotProduct (star e) e = 1) :
    unitNormalize e = e := by
  rw [unitNormalize_def, he, RCLike.one_re, Real.sqrt_one, inv_one, one_smul]

/-- Euclidean normalization preserves the eigenvector relation $A v = \mu v$. -/
theorem mulVec_unitNormalize_of_eigenvector {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (h_eig : A *ᵥ v = μ • v) :
    A *ᵥ unitNormalize v = μ • unitNormalize v := by
  rw [unitNormalize_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.mulVec_smul, h_eig,
    smul_comm]

/-- Phase invariance of the normalized rank-one projector: for any unit vector $e$ ($e^\dagger e=1$)
and any nonzero scalar $c \in \mathbb{K}^\times$, normalizing $c \cdot e$ produces the exact same
self-outer product $\mathrm{outerSelf}(\mathrm{unitNormalize}(c \cdot e)) = \mathrm{outerSelf}(e)$.
-/
theorem outerSelf_unitNormalize_smul {e : n → 𝕜} (he : dotProduct (star e) e = 1)
    {c : 𝕜} (hc : c ≠ 0) :
    outerSelf (unitNormalize (c • e)) = outerSelf e := by
  have hdot : dotProduct (star (c • e)) (c • e) = (‖c‖ ^ 2 : ℝ) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul, mul_one,
      ← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_pow]
  have hre : RCLike.re (dotProduct (star (c • e)) (c • e)) = ‖c‖ ^ 2 := by
    rw [hdot, RCLike.ofReal_re]
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hunit : unitNormalize (c • e) = (((‖c‖⁻¹ : ℝ) : 𝕜) * c) • e := by
    rw [unitNormalize_def, hre, Real.sqrt_sq hnorm_pos.le, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      smul_smul]
  rw [hunit, outerSelf_smul]
  have hphase : (((‖c‖⁻¹ : ℝ) : 𝕜) * c) * star (((‖c‖⁻¹ : ℝ) : 𝕜) * c) = 1 := by
    rw [star_mul, ← starRingEnd_apply, ← starRingEnd_apply, RCLike.conj_ofReal]
    have hmul : ((‖c‖⁻¹ : ℝ) : 𝕜) * c * (conj c * ((‖c‖⁻¹ : ℝ) : 𝕜)) =
        ((‖c‖⁻¹ : ℝ) : 𝕜) * (c * conj c) * ((‖c‖⁻¹ : ℝ) : 𝕜) := by
      ring
    rw [hmul, RCLike.mul_conj]
    have hreal : (‖c‖⁻¹ : ℝ) * ‖c‖ ^ 2 * ‖c‖⁻¹ = 1 := by
      field_simp [hnorm_pos.ne']
    exact_mod_cast hreal
  rw [hphase, one_smul]

end UnitNormalize

/-! ### Single-Step Hotelling Rank-One Deflation -/

section DeflateRing

variable {n 𝕜 : Type*} [Ring 𝕜] [Star 𝕜]

/-- Single-step rank-one Hotelling deflation $A - \mu e e^\dagger$ of a square matrix $A$. -/
def deflate (A : Matrix n n 𝕜) (μ : 𝕜) (e : n → 𝕜) : Matrix n n 𝕜 :=
  A - μ • outerSelf e

/-- Unfolding identity for `deflate`. -/
theorem deflate_def (A : Matrix n n 𝕜) (μ : 𝕜) (e : n → 𝕜) :
    deflate A μ e = A - μ • outerSelf e := by
  rfl

@[simp, grind =]
theorem deflate_apply (A : Matrix n n 𝕜) (μ : 𝕜) (e : n → 𝕜) (r c : n) :
    deflate A μ e r c = A r c - μ * (e r * star (e c)) := by
  rfl

@[simp, grind =]
theorem deflate_zero_smul (A : Matrix n n 𝕜) (e : n → 𝕜) :
    deflate A 0 e = A := by
  simp [deflate_def]

@[simp, grind =]
theorem deflate_zero_vec (A : Matrix n n 𝕜) (μ : 𝕜) :
    deflate A μ 0 = A := by
  simp [deflate_def]

end DeflateRing

section DeflateCommRing

variable {n 𝕜 ι : Type*} [Fintype n] [CommRing 𝕜] [Star 𝕜]

/-- Matrix-vector action of a rank-one deflated matrix:
$(A - \mu e e^\dagger) x = A x - (\mu (e^\dagger x)) e$. -/
theorem deflate_mulVec (A : Matrix n n 𝕜) (μ : 𝕜) (e x : n → 𝕜) :
    deflate A μ e *ᵥ x = A *ᵥ x - (μ * dotProduct (star e) x) • e := by
  rw [deflate_def, sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    outerSelf_mulVec, smul_smul, ← sub_eq_add_neg]

/-- Annihilation of a unit-norm eigenvector under rank-one deflation: if $A v_1 = \mu v_1$ and
$v_1^\dagger v_1 = 1$, then $(A - \mu v_1 v_1^\dagger) v_1 = 0$. -/
theorem deflate_mulVec_self_eq_zero {A : Matrix n n 𝕜} {μ : 𝕜} {v₁ : n → 𝕜}
    (h_eig : A *ᵥ v₁ = μ • v₁) (h_norm : dotProduct (star v₁) v₁ = 1) :
    deflate A μ v₁ *ᵥ v₁ = 0 := by
  rw [deflate_mulVec, h_eig, h_norm, mul_one, sub_self]

/-- Rank-one deflation leaves unchanged the action of $A$ on any vector $w$ satisfying
$e^\dagger w = 0$. -/
theorem deflate_mulVec_of_orthog (A : Matrix n n 𝕜) (μ : 𝕜) {e w : n → 𝕜}
    (h_orth : dotProduct (star e) w = 0) :
    deflate A μ e *ᵥ w = A *ᵥ w := by
  rw [deflate_mulVec, h_orth, mul_zero, zero_smul, sub_zero]

/-- Any eigenvector $w$ of $A$ with eigenvalue $\nu$ that is orthogonal to $e$ ($e^\dagger w = 0$)
remains an eigenvector of $A - \mu e e^\dagger$ with the same eigenvalue $\nu$. -/
theorem deflate_mulVec_eigenvector_of_orthog {A : Matrix n n 𝕜} (μ : 𝕜) {ν : 𝕜} {e w : n → 𝕜}
    (h_orth : dotProduct (star e) w = 0) (h_eig : A *ᵥ w = ν • w) :
    deflate A μ e *ᵥ w = ν • w := by
  rw [deflate_mulVec_of_orthog A μ h_orth, h_eig]

/-- Rank-one deflation agrees with $A$ on the entire $\mathbb{K}$-linear span of any family of
vectors $\{b_j\}_{j \in \iota}$ orthogonal to $e$. -/
theorem deflate_mulVec_eq_of_mem_span_orthog (A : Matrix n n 𝕜) (μ : 𝕜) (e : n → 𝕜)
    {b : ι → n → 𝕜} (h_orth : ∀ j, dotProduct (star e) (b j) = 0) {w : n → 𝕜}
    (hw : w ∈ Submodule.span 𝕜 (Set.range b)) :
    deflate A μ e *ᵥ w = A *ᵥ w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact deflate_mulVec_of_orthog A μ (h_orth j)
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.mulVec_add, Matrix.mulVec_add, ihx, ihy]
  | smul c x _ ihx => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ihx]

/-- If $\{b_j\}_{j \in \iota}$ is a family of eigenvectors of $A$ orthogonal to $e$, then their
linear span $\mathrm{span}_{\mathbb{K}}\{b_j\}$ is invariant under the deflated matrix
$A - \mu e e^\dagger$. -/
theorem deflate_mulVec_mem_span_of_orthog_eigenvectors {A : Matrix n n 𝕜} (μ : 𝕜) (e : n → 𝕜)
    {b : ι → n → 𝕜} {ν : ι → 𝕜} (h_orth : ∀ j, dotProduct (star e) (b j) = 0)
    (h_eig : ∀ j, A *ᵥ b j = ν j • b j) {w : n → 𝕜}
    (hw : w ∈ Submodule.span 𝕜 (Set.range b)) :
    deflate A μ e *ᵥ w ∈ Submodule.span 𝕜 (Set.range b) := by
  rw [deflate_mulVec_eq_of_mem_span_orthog A μ e h_orth hw]
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [h_eig j]
    exact Submodule.smul_mem _ (ν j) (Submodule.subset_span ⟨j, rfl⟩)
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c ihx

/-- When $\{b_j\}_{j \in \iota}$ is a family of eigenvectors of $A$ orthogonal to $e$ with unit
eigenvalues $\nu_j \in \mathbb{K}^\times$ (in particular, nonzero eigenvalues over a field), the
image of $\mathrm{span}_{\mathbb{K}}\{b_j\}$ under $A - \mu e e^\dagger$ equals
$\mathrm{span}_{\mathbb{K}}\{b_j\}$. -/
theorem map_span_deflate_eq_of_orthog_eigenvectors {A : Matrix n n 𝕜} (μ : 𝕜) (e : n → 𝕜)
    {b : ι → n → 𝕜} {ν : ι → 𝕜} (h_orth : ∀ j, dotProduct (star e) (b j) = 0)
    (h_eig : ∀ j, A *ᵥ b j = ν j • b j) (h_unit : ∀ j, IsUnit (ν j)) :
    Submodule.map (Matrix.mulVecLin (deflate A μ e)) (Submodule.span 𝕜 (Set.range b)) =
      Submodule.span 𝕜 (Set.range b) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact deflate_mulVec_mem_span_of_orthog_eigenvectors μ e h_orth h_eig hw
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu⟩ := h_unit j
    refine ⟨(↑u⁻¹ : 𝕜) • b j,
      Submodule.smul_mem _ (↑u⁻¹ : 𝕜) (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul,
      deflate_mulVec_eigenvector_of_orthog μ (h_orth j) (h_eig j), smul_smul, ← hu,
      Units.inv_mul, one_smul]

end DeflateCommRing

section DeflateRCLike

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- Deflating a Hermitian matrix $A$ by a real scalar $\mu \in \mathbb{R}$ along any vector $e$
produces a Hermitian matrix. -/
theorem isHermitian_deflate {A : Matrix n n 𝕜} (hA : A.IsHermitian) (μ : ℝ) (e : n → 𝕜) :
    (deflate A (algebraMap ℝ 𝕜 μ) e).IsHermitian := by
  rw [deflate_def]
  refine hA.sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_outerSelf,
    RCLike.algebraMap_eq_ofReal, ← starRingEnd_apply, RCLike.conj_ofReal]

section Fintype

variable [Fintype n]

/-- Deflating $A$ along the Euclidean normalization of a nonzero eigenvector $v$ ($A v = \mu v$)
annihilates $\mathrm{unitNormalize}(v)$. -/
theorem deflate_unitNormalize_mulVec_unitNormalize_eq_zero {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (hv : v ≠ 0) (h_eig : A *ᵥ v = μ • v) :
    deflate A μ (unitNormalize v) *ᵥ unitNormalize v = 0 :=
  deflate_mulVec_self_eq_zero (mulVec_unitNormalize_of_eigenvector h_eig)
    (dotProduct_star_unitNormalize_self hv)

/-- Deflating $A$ along the Euclidean normalization of a nonzero eigenvector $v$ ($A v = \mu v$)
annihilates the unnormalized eigenvector $v$ itself. -/
theorem deflate_unitNormalize_mulVec_self_eq_zero {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (hv : v ≠ 0) (h_eig : A *ᵥ v = μ • v) :
    deflate A μ (unitNormalize v) *ᵥ v = 0 := by
  have hv_eq := eq_sqrt_smul_unitNormalize hv
  calc
    deflate A μ (unitNormalize v) *ᵥ v
        = deflate A μ (unitNormalize v) *ᵥ
            (Real.sqrt (RCLike.re (dotProduct (star v) v)) • unitNormalize v) :=
          congrArg (deflate A μ (unitNormalize v) *ᵥ ·) hv_eq
    _ = Real.sqrt (RCLike.re (dotProduct (star v) v)) •
          (deflate A μ (unitNormalize v) *ᵥ unitNormalize v) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.mulVec_smul,
            ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    _ = 0 := by
          rw [deflate_unitNormalize_mulVec_unitNormalize_eq_zero hv h_eig, smul_zero]

/-- Deflation along a normalized unit eigenmode is invariant under scaling the eigenvector by any
nonzero scalar $c \in \mathbb{K}^\times$. -/
theorem deflate_unitNormalize_smul (A : Matrix n n 𝕜) (μ : 𝕜) {e : n → 𝕜}
    (he : dotProduct (star e) e = 1) {c : 𝕜} (hc : c ≠ 0) :
    deflate A μ (unitNormalize (c • e)) = deflate A μ e := by
  rw [deflate_def, deflate_def, outerSelf_unitNormalize_smul he hc]

private lemma star_dotProduct_comm (x y : n → 𝕜) :
    star (dotProduct x y) = dotProduct (star y) (star x) := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul]

private lemma star_eq_self_of_isHermitian_eigenvector {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0) (h_eig : A *ᵥ v = μ • v) :
    star μ = μ := by
  have h_quad_self : star (dotProduct (star v) (A *ᵥ v)) = dotProduct (star v) (A *ᵥ v) := by
    rw [star_dotProduct_comm, Matrix.star_mulVec, star_star, hA.eq, ← Matrix.dotProduct_mulVec]
  have h_norm_self : star (dotProduct (star v) v) = dotProduct (star v) v := by
    rw [star_dotProduct_comm, star_star]
  have h1 : dotProduct (star v) (A *ᵥ v) = μ * dotProduct (star v) v := by
    rw [h_eig, dotProduct_smul, smul_eq_mul]
  rw [h1, star_mul', h_norm_self] at h_quad_self
  exact mul_right_cancel₀ (dotProduct_star_self_ne_zero hv) h_quad_self

/-- Eigenvectors of a Hermitian matrix $A$ corresponding to distinct eigenvalues $\mu_1 \ne \mu_2$
are mutually orthogonal ($v_1^\dagger v_2 = 0$). -/
theorem dotProduct_star_eq_zero_of_isHermitian_of_ne {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v₁ v₂ : n → 𝕜} {μ₁ μ₂ : 𝕜} (hv₁ : A *ᵥ v₁ = μ₁ • v₁) (hv₂ : A *ᵥ v₂ = μ₂ • v₂)
    (hμ : μ₁ ≠ μ₂) :
    dotProduct (star v₁) v₂ = 0 := by
  by_cases hv₁_zero : v₁ = 0
  · simp [hv₁_zero]
  have hμ₁_real : star μ₁ = μ₁ := star_eq_self_of_isHermitian_eigenvector hA hv₁_zero hv₁
  have h_right : dotProduct (star v₁) (A *ᵥ v₂) = μ₂ * dotProduct (star v₁) v₂ := by
    rw [hv₂, dotProduct_smul, smul_eq_mul]
  have h_left : dotProduct (star v₁) (A *ᵥ v₂) = μ₁ * dotProduct (star v₁) v₂ := by
    rw [Matrix.dotProduct_mulVec, ← hA.eq, ← Matrix.star_mulVec, hv₁, star_smul, smul_dotProduct,
      smul_eq_mul, hμ₁_real]
  have h_sub : (μ₁ - μ₂) * dotProduct (star v₁) v₂ = 0 := by
    rw [sub_mul, ← h_left, ← h_right, sub_self]
  exact (mul_eq_zero.mp h_sub).resolve_left (sub_ne_zero.mpr hμ)

end Fintype

end DeflateRCLike

/-! ### Multi-Step Iterative Deflation -/

section IteratedDeflate

variable {n 𝕜 : Type*}

/-- Recursive $i$-step rank-one deflation starting from $A_0 = A$ with step update
$A_{i+1} = \mathrm{deflate}(A_i, \mu_i, e_i) = A_i - \mu_i e_i e_i^\dagger$. -/
def iteratedDeflate [Ring 𝕜] [Star 𝕜] (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (e : ℕ → n → 𝕜) :
    ℕ → Matrix n n 𝕜
  | 0 => A
  | i + 1 => deflate (iteratedDeflate A μ e i) (μ i) (e i)

/-- Unfolding identity for `iteratedDeflate` via `Nat.rec`. -/
theorem iteratedDeflate_def [Ring 𝕜] [Star 𝕜] (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (e : ℕ → n → 𝕜)
    (i : ℕ) :
    iteratedDeflate A μ e i =
      Nat.rec A (fun j M ↦ deflate M (μ j) (e j)) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun M ↦ deflate M (μ i) (e i)) ih

@[simp, grind =]
theorem iteratedDeflate_zero [Ring 𝕜] [Star 𝕜] (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (e : ℕ → n → 𝕜) :
    iteratedDeflate A μ e 0 = A := by
  rfl

@[simp, grind =]
theorem iteratedDeflate_succ [Ring 𝕜] [Star 𝕜] (A : Matrix n n 𝕜) (μ : ℕ → 𝕜) (e : ℕ → n → 𝕜)
    (i : ℕ) :
    iteratedDeflate A μ e (i + 1) = deflate (iteratedDeflate A μ e i) (μ i) (e i) := by
  rfl

/-- Closed-form cumulative sum representation of $i$-step rank-one deflation:
$A_i = A - \sum_{j < i} \mu_j e_j e_j^\dagger$. -/
theorem iteratedDeflate_eq_sub_sum [Ring 𝕜] [Star 𝕜] (A : Matrix n n 𝕜) (μ : ℕ → 𝕜)
    (e : ℕ → n → 𝕜) (i : ℕ) :
    iteratedDeflate A μ e i = A - ∑ j ∈ Finset.range i, μ j • outerSelf (e j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeflate_succ, ih, deflate_def, sub_sub, Finset.sum_range_succ]

/-- Multi-step rank-one deflation preserves the Hermitian property whenever $A$ is Hermitian and all
deflation scalars $\mu_j \in \mathbb{R}$ are real. -/
theorem isHermitian_iteratedDeflate [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (μ : ℕ → ℝ) (e : ℕ → n → 𝕜) (i : ℕ) :
    (iteratedDeflate A (fun j ↦ algebraMap ℝ 𝕜 (μ j)) e i).IsHermitian := by
  induction i with
  | zero => exact hA
  | succ i ih => exact isHermitian_deflate ih (μ i) (e i)

end IteratedDeflate

/-! ### Unitary Spectral Theorem Bridge -/

section UnitarySpectralBridge

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

private lemma orthonormal_col_of_inv_eq_conjTranspose [Semiring 𝕜] [StarRing 𝕜]
    {u : (Matrix n n 𝕜)ˣ} (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) (r s : n) :
    dotProduct (star ((u : Matrix n n 𝕜)ᵀ r)) ((u : Matrix n n 𝕜)ᵀ s) =
      if r = s then 1 else 0 := by
  have hmul : (u : Matrix n n 𝕜)ᴴ * (u : Matrix n n 𝕜) = 1 := by
    rw [← hu, Units.inv_mul]
  have hentry := congr($hmul r s)
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hentry

private lemma mul_diagonal_mul_inv_mulVec_col [CommRing 𝕜] (u : (Matrix n n 𝕜)ˣ) (d : n → 𝕜)
    (r : n) :
    ((u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜)) *ᵥ
        (u : Matrix n n 𝕜)ᵀ r =
      d r • (u : Matrix n n 𝕜)ᵀ r := by
  have hcol : (u : Matrix n n 𝕜)ᵀ r = (u : Matrix n n 𝕜) *ᵥ Pi.single r 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hinv : (↑u⁻¹ : Matrix n n 𝕜) *ᵥ ((u : Matrix n n 𝕜)ᵀ r) = Pi.single r 1 := by
    rw [hcol, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  calc
    ((u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜)) *ᵥ (u : Matrix n n 𝕜)ᵀ r
        = ((u : Matrix n n 𝕜) * Matrix.diagonal d) *ᵥ
            ((↑u⁻¹ : Matrix n n 𝕜) *ᵥ (u : Matrix n n 𝕜)ᵀ r) := by
          rw [Matrix.mulVec_mulVec]
    _ = (u : Matrix n n 𝕜) *ᵥ (Matrix.diagonal d *ᵥ Pi.single r 1) := by
          rw [hinv, Matrix.mulVec_mulVec]
    _ = d r • (u : Matrix n n 𝕜)ᵀ r := by
          rw [Matrix.diagonal_mulVec_single, mul_one]
          ext i
          simp [Matrix.mulVec_single, mul_comm]

section RCLike

variable [RCLike 𝕜]

/-- The unitary matrix of orthonormal eigenvectors of a Hermitian matrix $A$, packaged as an
invertible matrix unit $u \in (\mathrm{Matrix}\ n\ n\ \mathbb{K})^\times$ with inverse $u^\dagger$.
-/
noncomputable def hermitianUnitaryUnit {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (Matrix n n 𝕜)ˣ where
  val := hA.eigenvectorUnitary
  inv := (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ
  val_inv := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  inv_val := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop

/-- Explicit structure identity for `hermitianUnitaryUnit`. -/
theorem hermitianUnitaryUnit_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hermitianUnitaryUnit hA =
      ⟨hA.eigenvectorUnitary, (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ,
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop,
        Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop⟩ := by
  rfl

@[simp, grind =]
theorem coe_hermitianUnitaryUnit {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (hermitianUnitaryUnit hA : Matrix n n 𝕜) = (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  rfl

/-- The inverse of `hermitianUnitaryUnit hA` as a matrix is the conjugate transpose of
`hA.eigenvectorUnitary`. -/
@[grind =]
theorem coe_inv_hermitianUnitaryUnit {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) = (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rfl

/-- Unitary inverse relation $U^{-1} = U^\dagger$ for `hermitianUnitaryUnit`. -/
theorem inv_hermitianUnitaryUnit_eq_conjTranspose {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) =
      (hermitianUnitaryUnit hA : Matrix n n 𝕜)ᴴ := by
  rfl

/-- Unitary spectral diagonalization $A = U \mathrm{diag}(\lambda) U^{-1}$ of a Hermitian matrix
$A$ in terms of `hermitianUnitaryUnit` and `Matrix.IsHermitian.eigenvalues`. -/
theorem isHermitian_eq_unitary_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (hermitianUnitaryUnit hA : Matrix n n 𝕜) *
      Matrix.diagonal (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) *
      (↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, coe_hermitianUnitaryUnit, coe_inv_hermitianUnitaryUnit,
    RCLike.algebraMap_eq_ofReal, Matrix.star_eq_conjTranspose]

/-- The columns of `hermitianUnitaryUnit hA` form an orthonormal basis of $\mathbb{K}^n$ with
respect to the standard Hermitian inner product. -/
theorem orthonormal_col_hermitianUnitaryUnit {A : Matrix n n 𝕜} (hA : A.IsHermitian) (r s : n) :
    dotProduct (star ((hermitianUnitaryUnit hA : Matrix n n 𝕜)ᵀ r))
        ((hermitianUnitaryUnit hA : Matrix n n 𝕜)ᵀ s) =
      if r = s then 1 else 0 :=
  orthonormal_col_of_inv_eq_conjTranspose (inv_hermitianUnitaryUnit_eq_conjTranspose hA) r s

end RCLike

end UnitarySpectralBridge

/-! ### Exact Unitary Diagonalization of Multi-Step Deflation -/

section DeflatedDiag

variable {n 𝕜 : Type*} [DecidableEq n]

/-- Diagonal profile after $i$ steps of scheduled deflation along `idx : Fin k ↪ n`: entries at
indices `idx j` with $j < i$ are zeroed out, while all remaining diagonal entries retain their
original values $d_r$. -/
def deflatedDiag [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) (i : ℕ) : n → 𝕜 :=
  fun r ↦ if ∃ j : Fin k, j.val < i ∧ idx j = r then 0 else d r

/-- Unfolding identity for `deflatedDiag` at coordinate $r$. -/
theorem deflatedDiag_def [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) (i : ℕ) (r : n) :
    deflatedDiag d idx i r = if ∃ j : Fin k, j.val < i ∧ idx j = r then 0 else d r := by
  rfl

@[simp, grind =]
theorem deflatedDiag_zero [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) :
    deflatedDiag d idx 0 = d := by
  ext r
  simp [deflatedDiag_def]

/-- Any mode `idx j` extracted before step $i$ ($j < i$) has diagonal entry $0$ in
`deflatedDiag d idx i`. -/
theorem deflatedDiag_of_lt [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {i : ℕ} {j : Fin k}
    (hj : j.val < i) :
    deflatedDiag d idx i (idx j) = 0 := by
  rw [deflatedDiag_def]
  exact ite_eq_left ⟨j, hj, rfl⟩

/-- Any coordinate $r$ distinct from all `idx j` with $j < i$ retains its original entry $d_r$ in
`deflatedDiag d idx i`. -/
theorem deflatedDiag_of_forall_ne [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {i : ℕ} {r : n}
    (hr : ∀ j : Fin k, j.val < i → idx j ≠ r) :
    deflatedDiag d idx i r = d r := by
  rw [deflatedDiag_def]
  split_ifs with h
  · obtain ⟨j, hj, hjr⟩ := h
    exact False.elim (hr j hj hjr)
  · rfl

/-- At stage $j$, the $j$-th scheduled mode `idx j` has not yet been deflated, so its diagonal
entry in `deflatedDiag d idx j.val` equals $d(\mathrm{idx}(j))$. -/
@[simp, grind =]
theorem deflatedDiag_idx_self [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) (j : Fin k) :
    deflatedDiag d idx j.val (idx j) = d (idx j) := by
  refine deflatedDiag_of_forall_ne d idx fun a ha h_eq ↦ ?_
  have haj : a = j := idx.injective h_eq
  subst haj
  exact Nat.lt_irrefl a.val ha

/-- Single-step update of `deflatedDiag` for $i < k$: advancing from stage $i$ to $i + 1$ subtracts
the single coordinate spike $d(\mathrm{idx}(i)) e_{\mathrm{idx}(i)}$. -/
theorem deflatedDiag_succ_of_lt [AddGroup 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {i : ℕ}
    (hi : i < k) :
    deflatedDiag d idx (i + 1) =
      deflatedDiag d idx i - Pi.single (idx ⟨i, hi⟩) (d (idx ⟨i, hi⟩)) := by
  ext r
  by_cases hr : r = idx ⟨i, hi⟩
  · subst hr
    have hlt : (⟨i, hi⟩ : Fin k).val < i + 1 := Nat.lt_succ_self i
    have hself : deflatedDiag d idx i (idx ⟨i, hi⟩) = d (idx ⟨i, hi⟩) :=
      deflatedDiag_idx_self d idx ⟨i, hi⟩
    rw [deflatedDiag_of_lt d idx hlt, Pi.sub_apply, hself, Pi.single_eq_same, sub_self]
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hr, sub_zero, deflatedDiag_def, deflatedDiag_def]
    have hiff : (∃ j : Fin k, j.val < i + 1 ∧ idx j = r) ↔
        (∃ j : Fin k, j.val < i ∧ idx j = r) := by
      refine ⟨fun ⟨j, hj, hjr⟩ ↦ ⟨j, ?_, hjr⟩, fun ⟨j, hj, hjr⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hjr⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hlt
      · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
        subst hj_eq
        exact False.elim (hr hjr.symm)
    simp only [hiff]

/-- Beyond $k$ steps ($k \le i$), `deflatedDiag` stabilizes: `deflatedDiag d idx (i + 1)` equals
`deflatedDiag d idx i`. -/
theorem deflatedDiag_succ_of_ge [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {i : ℕ}
    (hi : k ≤ i) :
    deflatedDiag d idx (i + 1) = deflatedDiag d idx i := by
  ext r
  rw [deflatedDiag_def, deflatedDiag_def]
  have hiff : (∃ j : Fin k, j.val < i + 1 ∧ idx j = r) ↔
      (∃ j : Fin k, j.val < i ∧ idx j = r) :=
    ⟨fun ⟨j, _, hjr⟩ ↦ ⟨j, lt_of_lt_of_le j.isLt hi, hjr⟩,
      fun ⟨j, hj, hjr⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hjr⟩⟩
  simp only [hiff]

end DeflatedDiag

section ScheduleAndDiagonalization

variable {n 𝕜 : Type*}

/-- Scheduled eigenvalue sequence for $k$-step deflation along `idx : Fin k ↪ n`, padded by $0$
for $j \ge k$. -/
def scheduleEigval [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) : ℕ → 𝕜 :=
  fun j ↦ if h : j < k then d (idx ⟨j, h⟩) else 0

/-- Unfolding identity for `scheduleEigval`. -/
theorem scheduleEigval_def [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) (j : ℕ) :
    scheduleEigval d idx j = if h : j < k then d (idx ⟨j, h⟩) else 0 := by
  rfl

@[simp, grind =]
theorem scheduleEigval_of_lt [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {j : ℕ}
    (hj : j < k) :
    scheduleEigval d idx j = d (idx ⟨j, hj⟩) := by
  rw [scheduleEigval_def, dite_eq_left]

@[simp, grind =]
theorem scheduleEigval_of_ge [Zero 𝕜] {k : ℕ} (d : n → 𝕜) (idx : Fin k ↪ n) {j : ℕ}
    (hj : k ≤ j) :
    scheduleEigval d idx j = 0 := by
  rw [scheduleEigval_def]
  split_ifs with h
  · exact False.elim (not_lt_of_ge hj h)
  · rfl

/-- Scheduled eigenvector sequence for $k$-step deflation along columns of $u$ indexed by
`idx : Fin k ↪ n`, padded by $0$ for $j \ge k$. -/
def scheduleEigvec [Zero 𝕜] {k : ℕ} (u : Matrix n n 𝕜) (idx : Fin k ↪ n) : ℕ → n → 𝕜 :=
  fun j ↦ if h : j < k then uᵀ (idx ⟨j, h⟩) else 0

/-- Unfolding identity for `scheduleEigvec`. -/
theorem scheduleEigvec_def [Zero 𝕜] {k : ℕ} (u : Matrix n n 𝕜) (idx : Fin k ↪ n) (j : ℕ) :
    scheduleEigvec u idx j = if h : j < k then uᵀ (idx ⟨j, h⟩) else 0 := by
  rfl

@[simp, grind =]
theorem scheduleEigvec_of_lt [Zero 𝕜] {k : ℕ} (u : Matrix n n 𝕜) (idx : Fin k ↪ n) {j : ℕ}
    (hj : j < k) :
    scheduleEigvec u idx j = uᵀ (idx ⟨j, hj⟩) := by
  rw [scheduleEigvec_def, dite_eq_left]

@[simp, grind =]
theorem scheduleEigvec_of_ge [Zero 𝕜] {k : ℕ} (u : Matrix n n 𝕜) (idx : Fin k ↪ n) {j : ℕ}
    (hj : k ≤ j) :
    scheduleEigvec u idx j = 0 := by
  rw [scheduleEigvec_def]
  split_ifs with h
  · exact False.elim (not_lt_of_ge hj h)
  · rfl

section UnitaryConj

variable [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- **Exact Unitary Diagonalization of Multi-Step Deflation**: if $A = U \mathrm{diag}(d) U^{-1}$
for a unitary matrix unit $U$ ($U^{-1} = U^\dagger$), then for every step $i \in \mathbb{N}$ (in
particular for every $i \le k$), $i$-step rank-one deflation along `scheduleEigval d idx` and
`scheduleEigvec U idx` equals $U \mathrm{diag}(\mathrm{deflatedDiag}\ d\ \mathrm{idx}\ i) U^{-1}$.
-/
theorem iteratedDeflate_eq_mul_diagonal_deflatedDiag {A : Matrix n n 𝕜} {u : (Matrix n n 𝕜)ˣ}
    (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {d : n → 𝕜}
    (hA : A = (u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜))
    {k : ℕ} (idx : Fin k ↪ n) (i : ℕ) :
    iteratedDeflate A (scheduleEigval d idx) (scheduleEigvec (u : Matrix n n 𝕜) idx) i =
      (u : Matrix n n 𝕜) * Matrix.diagonal (deflatedDiag d idx i) *
        (↑u⁻¹ : Matrix n n 𝕜) := by
  induction i with
  | zero =>
    rw [iteratedDeflate_zero, deflatedDiag_zero, hA]
  | succ i ih =>
    by_cases hi : i < k
    · have hstep : Matrix.diagonal (deflatedDiag d idx (i + 1)) =
          Matrix.diagonal (deflatedDiag d idx i) -
            d (idx ⟨i, hi⟩) • Matrix.single (idx ⟨i, hi⟩) (idx ⟨i, hi⟩) (1 : 𝕜) := by
        rw [deflatedDiag_succ_of_lt d idx hi, Pi.sub_def, ← Matrix.diagonal_sub,
          Matrix.diagonal_single, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [iteratedDeflate_succ, ih, scheduleEigval_of_lt d idx hi,
        scheduleEigvec_of_lt (u : Matrix n n 𝕜) idx hi, deflate_def, hstep, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hu, mul_single_one_mul_conjTranspose]
    · have hge : k ≤ i := Nat.le_of_not_lt hi
      rw [iteratedDeflate_succ, ih, scheduleEigval_of_ge d idx hge, deflate_zero_smul,
        deflatedDiag_succ_of_ge d idx hge]

/-- Action of the $i$-step deflated matrix on any eigenvector column $U^\top r$: the eigenvalue is
scaled by $\mathrm{deflatedDiag}\ d\ \mathrm{idx}\ i\ r$. -/
theorem iteratedDeflate_mulVec_col_eq_smul {A : Matrix n n 𝕜} {u : (Matrix n n 𝕜)ˣ}
    (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {d : n → 𝕜}
    (hA : A = (u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜))
    {k : ℕ} (idx : Fin k ↪ n) (i : ℕ) (r : n) :
    iteratedDeflate A (scheduleEigval d idx) (scheduleEigvec (u : Matrix n n 𝕜) idx) i *ᵥ
        (u : Matrix n n 𝕜)ᵀ r =
      deflatedDiag d idx i r • (u : Matrix n n 𝕜)ᵀ r := by
  rw [iteratedDeflate_eq_mul_diagonal_deflatedDiag hu hA idx i,
    mul_diagonal_mul_inv_mulVec_col u (deflatedDiag d idx i) r]

/-- Every eigenmode `idx j` extracted before stage $i$ ($j < i$) lies in the kernel of the $i$-step
deflated matrix. -/
theorem iteratedDeflate_mulVec_extracted_eq_zero {A : Matrix n n 𝕜} {u : (Matrix n n 𝕜)ˣ}
    (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {d : n → 𝕜}
    (hA : A = (u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜))
    {k : ℕ} (idx : Fin k ↪ n) {i : ℕ} {j : Fin k} (hj : j.val < i) :
    iteratedDeflate A (scheduleEigval d idx) (scheduleEigvec (u : Matrix n n 𝕜) idx) i *ᵥ
        (u : Matrix n n 𝕜)ᵀ (idx j) = 0 := by
  rw [iteratedDeflate_mulVec_col_eq_smul hu hA idx i (idx j), deflatedDiag_of_lt d idx hj,
    zero_smul]

/-- Every remaining eigenmode $U^\top r$ not among the modes extracted before stage $i$ retains its
exact eigenvalue $d_r$ under the $i$-step deflated matrix. -/
theorem iteratedDeflate_mulVec_remaining_eq_smul {A : Matrix n n 𝕜} {u : (Matrix n n 𝕜)ˣ}
    (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {d : n → 𝕜}
    (hA : A = (u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜))
    {k : ℕ} (idx : Fin k ↪ n) {i : ℕ} {r : n} (hr : ∀ j : Fin k, j.val < i → idx j ≠ r) :
    iteratedDeflate A (scheduleEigval d idx) (scheduleEigvec (u : Matrix n n 𝕜) idx) i *ᵥ
        (u : Matrix n n 𝕜)ᵀ r =
      d r • (u : Matrix n n 𝕜)ᵀ r := by
  rw [iteratedDeflate_mulVec_col_eq_smul hu hA idx i r, deflatedDiag_of_forall_ne d idx hr]

/-- When `idx : Fin k ↪ n` exhausts all indices ($k = |n|$), $k$-step deflation reduces $A$ to $0$.
-/
theorem iteratedDeflate_full_eq_zero {A : Matrix n n 𝕜} {u : (Matrix n n 𝕜)ˣ}
    (hu : (↑u⁻¹ : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {d : n → 𝕜}
    (hA : A = (u : Matrix n n 𝕜) * Matrix.diagonal d * (↑u⁻¹ : Matrix n n 𝕜))
    {k : ℕ} (idx : Fin k ↪ n) (hk : Fintype.card n = k) :
    iteratedDeflate A (scheduleEigval d idx) (scheduleEigvec (u : Matrix n n 𝕜) idx) k = 0 := by
  have hsurj : Function.Surjective idx := by
    have hcard : Fintype.card (Fin k) = Fintype.card n := by rw [Fintype.card_fin, hk]
    exact (Fintype.bijective_iff_injective_and_card idx).mpr ⟨idx.injective, hcard⟩ |>.2
  have hdiag : deflatedDiag d idx k = 0 := by
    ext r
    obtain ⟨j, rfl⟩ := hsurj r
    exact deflatedDiag_of_lt d idx j.isLt
  rw [iteratedDeflate_eq_mul_diagonal_deflatedDiag hu hA idx k, hdiag]
  simp

end UnitaryConj

/-- Unitary spectral diagonalization of $i$-step scheduled deflation directly for a Hermitian matrix
$A$ over `RCLike 𝕜`. -/
theorem isHermitian_iteratedDeflate_eq_conj_diagonal [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : ℕ} (idx : Fin k ↪ n) (i : ℕ) :
    iteratedDeflate A (scheduleEigval (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) idx)
        (scheduleEigvec (hermitianUnitaryUnit hA : Matrix n n 𝕜) idx) i =
      (hermitianUnitaryUnit hA : Matrix n n 𝕜) *
        Matrix.diagonal (deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) idx i) *
        (↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) :=
  iteratedDeflate_eq_mul_diagonal_deflatedDiag (inv_hermitianUnitaryUnit_eq_conjTranspose hA)
    (isHermitian_eq_unitary_conj_diagonal hA) idx i

/-! ### Dominant-Modulus Preservation and Positive-Semidefinite Specialization -/

section DominantModulus

variable [DecidableEq n]

/-- **Strict Dominant-Modulus Preservation at Every Stage**: if the scheduled modes
`idx : Fin k ↪ n` have nonzero eigenvalues strictly decreasing in modulus and strictly dominating
all unscheduled eigenvalues in modulus, then at every stage $j \in \mathrm{Fin}\ k$ the active mode
`idx j` has nonzero eigenvalue $d(\mathrm{idx}(j))$ strictly dominating every other entry of
`deflatedDiag d idx j.val` in modulus. -/
theorem norm_deflatedDiag_lt_dominant [NormedAddCommGroup 𝕜] {k : ℕ} {d : n → 𝕜}
    {idx : Fin k ↪ n}
    (h_top_order : ∀ a b : Fin k, a < b → ‖d (idx b)‖ < ‖d (idx a)‖)
    (h_rest : ∀ (a : Fin k) (r : n), r ∉ Set.range idx → ‖d r‖ < ‖d (idx a)‖)
    (h_nz : ∀ a : Fin k, d (idx a) ≠ 0)
    (j : Fin k) {r : n} (hr : r ≠ idx j) :
    ‖deflatedDiag d idx j.val r‖ < ‖deflatedDiag d idx j.val (idx j)‖ := by
  rw [deflatedDiag_idx_self]
  by_cases h_ext : ∃ a : Fin k, a.val < j.val ∧ idx a = r
  · rw [deflatedDiag_def, ite_eq_left h_ext, norm_zero]
    exact norm_pos_iff.mpr (h_nz j)
  · have h_forall : ∀ a : Fin k, a.val < j.val → idx a ≠ r :=
      fun a ha h_eq ↦ h_ext ⟨a, ha, h_eq⟩
    rw [deflatedDiag_of_forall_ne d idx h_forall]
    by_cases h_mem : r ∈ Set.range idx
    · obtain ⟨b, rfl⟩ := h_mem
      have hjb : j < b := by
        rcases lt_trichotomy b j with hlt | rfl | hgt
        · exact False.elim (h_forall b hlt rfl)
        · exact False.elim (hr rfl)
        · exact hgt
      exact h_top_order j b hjb
    · exact h_rest j r h_mem

/-- Bundled stage-$j$ dominance certificate: at stage $j \in \mathrm{Fin}\ k$, the scheduled entry
`deflatedDiag d idx j.val (idx j)` equals $d(\mathrm{idx}(j)) \ne 0$ and strictly dominates every
other diagonal entry in norm. -/
theorem dominant_mode_deflatedDiag_stage [NormedAddCommGroup 𝕜] {k : ℕ} {d : n → 𝕜}
    {idx : Fin k ↪ n}
    (h_top_order : ∀ a b : Fin k, a < b → ‖d (idx b)‖ < ‖d (idx a)‖)
    (h_rest : ∀ (a : Fin k) (r : n), r ∉ Set.range idx → ‖d r‖ < ‖d (idx a)‖)
    (h_nz : ∀ a : Fin k, d (idx a) ≠ 0)
    (j : Fin k) :
    deflatedDiag d idx j.val (idx j) = d (idx j) ∧
      deflatedDiag d idx j.val (idx j) ≠ 0 ∧
      ∀ r : n, r ≠ idx j →
        ‖deflatedDiag d idx j.val r‖ < ‖deflatedDiag d idx j.val (idx j)‖ :=
  ⟨deflatedDiag_idx_self d idx j,
    by rw [deflatedDiag_idx_self]; exact h_nz j,
    fun _ hr ↦ norm_deflatedDiag_lt_dominant h_top_order h_rest h_nz j hr⟩

/-- **Nonnegative Signed-Order Specialization**: when $d = \mathrm{algebraMap}\ \mathbb{R}\
\mathbb{K} \circ d_0$ has nonnegative real profile $d_0 \ge 0$, strict signed ordering on the top
$k$ positive entries implies strict modulus dominance at every deflation stage $j \in
\mathrm{Fin}\ k$. -/
theorem norm_deflatedDiag_lt_dominant_of_nonneg [RCLike 𝕜] {k : ℕ} {d₀ : n → ℝ}
    {idx : Fin k ↪ n} (h_nonneg : ∀ r : n, 0 ≤ d₀ r)
    (h_top_order : ∀ a b : Fin k, a < b → d₀ (idx b) < d₀ (idx a))
    (h_rest : ∀ (a : Fin k) (r : n), r ∉ Set.range idx → d₀ r < d₀ (idx a))
    (h_pos : ∀ a : Fin k, 0 < d₀ (idx a))
    (j : Fin k) {r : n} (hr : r ≠ idx j) :
    ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ d₀) idx j.val r‖ <
      ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ d₀) idx j.val (idx j)‖ := by
  have hnorm : ∀ x : n, ‖(algebraMap ℝ 𝕜 ∘ d₀) x‖ = d₀ x := fun x ↦ by
    rw [Function.comp_apply, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (h_nonneg x)]
  refine norm_deflatedDiag_lt_dominant ?_ ?_ ?_ j hr
  · intro a b hab
    rw [hnorm, hnorm]
    exact h_top_order a b hab
  · intro a s hs
    rw [hnorm, hnorm]
    exact h_rest a s hs
  · intro a
    rw [Function.comp_apply, RCLike.algebraMap_eq_ofReal, ne_eq, RCLike.ofReal_eq_zero]
    exact (h_pos a).ne'

section PosSemidef

open scoped ComplexOrder

/-- **Positive-Semidefinite Preservation Under Scheduled Deflation**: for a positive-semidefinite
matrix $A$, every stage $i$ of scheduled rank-one deflation along its unitary spectral basis remains
positive semidefinite. -/
theorem posSemidef_iteratedDeflate_hermitian [Fintype n] [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {k : ℕ} (idx : Fin k ↪ n) (i : ℕ) :
    (iteratedDeflate A (scheduleEigval (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx)
      (scheduleEigvec (hermitianUnitaryUnit hA.isHermitian : Matrix n n 𝕜) idx) i).PosSemidef := by
  rw [isHermitian_iteratedDeflate_eq_conj_diagonal hA.isHermitian idx i,
    inv_hermitianUnitaryUnit_eq_conjTranspose]
  have hdiag : (Matrix.diagonal
      (deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx i)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro r
    rw [deflatedDiag_def]
    split_ifs
    · exact le_rfl
    · simp only [Function.comp_apply, RCLike.algebraMap_eq_ofReal]
      exact RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg r)
  exact hdiag.mul_mul_conjTranspose_same (hermitianUnitaryUnit hA.isHermitian : Matrix n n 𝕜)

/-- Every eigenvalue in `hA.isHermitian.eigenvalues` of a positive-semidefinite matrix $A$ is
nonnegative (`Matrix.PosSemidef.eigenvalues_nonneg`), and hence its coercion to $\mathbb{K}$ has
norm equal to its signed real value. -/
theorem norm_algebraMap_eigenvalues_of_posSemidef [Fintype n] [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (r : n) :
    0 ≤ hA.isHermitian.eigenvalues r ∧
      ‖algebraMap ℝ 𝕜 (hA.isHermitian.eigenvalues r)‖ = hA.isHermitian.eigenvalues r := by
  refine ⟨hA.eigenvalues_nonneg r, ?_⟩
  rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg (hA.eigenvalues_nonneg r)]

/-- **Positive-Semidefinite Signed-Order Deflation Dominance**: for a positive-semidefinite matrix
$A$, strict signed ordering on the top $k$ positive eigenvalues `hA.isHermitian.eigenvalues`
guarantees strict modulus dominance of `idx j` at every deflation stage $j \in \mathrm{Fin}\ k$. -/
theorem norm_deflatedDiag_eigenvalues_lt_dominant_of_posSemidef [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {k : ℕ} {idx : Fin k ↪ n}
    (h_top_order : ∀ a b : Fin k, a < b →
      hA.isHermitian.eigenvalues (idx b) < hA.isHermitian.eigenvalues (idx a))
    (h_rest : ∀ (a : Fin k) (r : n), r ∉ Set.range idx →
      hA.isHermitian.eigenvalues r < hA.isHermitian.eigenvalues (idx a))
    (h_pos : ∀ a : Fin k, 0 < hA.isHermitian.eigenvalues (idx a))
    (j : Fin k) {r : n} (hr : r ≠ idx j) :
    ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx j.val r‖ <
      ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx j.val (idx j)‖ :=
  norm_deflatedDiag_lt_dominant_of_nonneg hA.eigenvalues_nonneg h_top_order h_rest h_pos j hr

end PosSemidef

end DominantModulus

end ScheduleAndDiagonalization

/-! ### Indefinite Signed-vs-Modulus Discrepancy Witness -/

section IndefiniteWitness

/-- Concrete $2 \times 2$ indefinite real symmetric matrix $\mathrm{diag}(1, -2)$ witnessing the
distinction between signed eigenvalue ordering ($-2 < 1$) and modulus ordering ($|1| < |-2|$) under
rank-one deflation. -/
def indefSymmMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -2]

/-- Unfolding identity for `indefSymmMatrix`. -/
theorem indefSymmMatrix_def : indefSymmMatrix = Matrix.diagonal ![1, -2] := by
  rfl

@[simp, grind =]
theorem indefSymmMatrix_apply (r c : Fin 2) :
    indefSymmMatrix r c = if r = c then ![(1 : ℝ), -2] r else 0 :=
  Matrix.diagonal_apply ![(1 : ℝ), -2] r c

/-- `indefSymmMatrix` is symmetric. -/
theorem isSymm_indefSymmMatrix : indefSymmMatrix.IsSymm :=
  Matrix.isSymm_diagonal ![(1 : ℝ), -2]

/-- `indefSymmMatrix` is Hermitian. -/
theorem isHermitian_indefSymmMatrix : indefSymmMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal ![(1 : ℝ), -2]

/-- The first standard basis vector $(1, 0)^\top$ is an eigenvector of `indefSymmMatrix` with
eigenvalue $1$. -/
theorem indefSymmMatrix_mulVec_ebasis_zero :
    indefSymmMatrix *ᵥ ![(1 : ℝ), 0] = (1 : ℝ) • ![(1 : ℝ), 0] := by
  ext i
  rw [indefSymmMatrix_def, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- The second standard basis vector $(0, 1)^\top$ is an eigenvector of `indefSymmMatrix` with
eigenvalue $-2$. -/
theorem indefSymmMatrix_mulVec_ebasis_one :
    indefSymmMatrix *ᵥ ![(0 : ℝ), 1] = (-2 : ℝ) • ![(0 : ℝ), 1] := by
  ext i
  rw [indefSymmMatrix_def, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- `indefSymmMatrix` is not positive semidefinite, since its quadratic form takes the negative
value $-2$ at $e_1 = (0, 1)^\top$. -/
theorem not_posSemidef_indefSymmMatrix : ¬ indefSymmMatrix.PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.re_dotProduct_nonneg ![(0 : ℝ), 1]
  have hval : star ![(0 : ℝ), 1] ⬝ᵥ (indefSymmMatrix *ᵥ ![(0 : ℝ), 1]) = (-2 : ℝ) := by
    rw [indefSymmMatrix_mulVec_ebasis_one]
    simp
  rw [hval, RCLike.re_to_real] at hnonneg
  linarith

/-- Signed-versus-modulus discrepancy on the diagonal spectrum $(1, -2)$ of `indefSymmMatrix`:
$-2 < 1$ in signed order, whereas $\|-2\| > \|1\|$ makes $-2$ the unique strictly dominant-modulus
eigenvalue. -/
theorem indefSymmMatrix_signed_lt_and_norm_gt :
    (-2 : ℝ) < 1 ∧ ‖![(1 : ℝ), -2] 0‖ < ‖![(1 : ℝ), -2] 1‖ ∧
      ∀ r : Fin 2, r ≠ 1 → ‖![(1 : ℝ), -2] r‖ < ‖![(1 : ℝ), -2] 1‖ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr
  fin_cases r
  · norm_num
  · exact False.elim (hr rfl)

/-- Deflating `indefSymmMatrix` along its dominant-modulus unit eigenmode $(-2, (0, 1)^\top)$ yields
$\mathrm{diag}(1, 0)$. -/
theorem deflate_indefSymmMatrix_dominant_mode :
    deflate indefSymmMatrix (-2) ![(0 : ℝ), 1] = Matrix.diagonal ![(1 : ℝ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deflate_apply]

/-- After deflating the dominant-modulus mode $(-2, (0, 1)^\top)$ from `indefSymmMatrix`, $(1, 0)$
has eigenvalue $1$, $(0, 1)$ lies in the kernel, and $1$ is the unique nonzero eigenvalue of the
deflated matrix. -/
theorem unique_nonzero_eigenvalue_deflate_indefSymmMatrix :
    deflate indefSymmMatrix (-2) ![(0 : ℝ), 1] *ᵥ ![(1 : ℝ), 0] = (1 : ℝ) • ![(1 : ℝ), 0] ∧
      deflate indefSymmMatrix (-2) ![(0 : ℝ), 1] *ᵥ ![(0 : ℝ), 1] = 0 ∧
      ∀ (μ : ℝ) (v : Fin 2 → ℝ), v ≠ 0 →
        deflate indefSymmMatrix (-2) ![(0 : ℝ), 1] *ᵥ v = μ • v → μ ≠ 0 → μ = 1 := by
  rw [deflate_indefSymmMatrix_dominant_mode]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp
  · ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp
  · intro μ v hv h_eig hμ
    have h0 := congr($h_eig 0)
    have h1 := congr($h_eig 1)
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, one_mul, Pi.smul_apply,
      smul_eq_mul] at h0
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
      Pi.smul_apply, smul_eq_mul] at h1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ
    have hv0 : v 0 ≠ 0 := by
      intro hv0
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    have h0' : μ * v 0 = 1 * v 0 := by rw [one_mul, ← h0]
    exact mul_right_cancel₀ hv0 h0'

end IndefiniteWitness

end Papers.arxiv_2109_10884
