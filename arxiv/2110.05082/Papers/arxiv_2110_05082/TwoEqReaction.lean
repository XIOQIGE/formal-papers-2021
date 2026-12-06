module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Papers.arxiv_2110_05082.DispersionMatrix

/-!
# Two-Equation Reaction Matrix, Nullvectors, and Generalized Inverses

Formalizes the $2 \times 2$ reaction matrix (8) from Section 3 of Krasikov and
Nesterov (`arXiv:2110.05082v1`, `210111_CMMF_LLNCS_eng_preprint.tex`,
lines 160–175) and bridges it to the general `IsBiorthogonalNullPair` and `IsHyperplaneInverse`
framework:

1. **Spectrum and rank ((8))**: characteristic polynomial $X (X + (a + b k))$,
   simple zero eigenvalue, simple negative eigenvalue $-(a + b k) < 0$, rank $1$, and the Metzler
   property for $a, b, k > 0$.
2. **Biorthogonal nullvectors and canonical generalized inverses**: explicit right and left
   nullvectors $h_1 = (b, a)^{\mathsf{T}}$ and
   $h_1^* = \bigl(\frac{k}{a + b k}, \frac{1}{a + b k}\bigr)^{\mathsf{T}}$ forming an
   `IsBiorthogonalNullPair`, explicit closed-form group/Drazin inverse $(a + b k)^{-2} A$ and
   Moore–Penrose pseudoinverse $((1 + k^2)(a^2 + b^2))^{-1} A^{\mathsf{T}}$, and proof that
   every inner `{1}`-inverse (and in particular both `twoEqGroupInverse` and `twoEqMoorePenrose`)
   satisfies `IsHyperplaneInverse`.

## Main declarations

* `Papers.arxiv_2110_05082.twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.charpoly_twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.twoEqReactionMatrix_spectrum_and_rank`,
  `Papers.arxiv_2110_05082.isMetzler_twoEqReactionMatrix_iff`.
* `Papers.arxiv_2110_05082.twoEqRightNullvec`,
  `Papers.arxiv_2110_05082.twoEqLeftNullvec`,
  `Papers.arxiv_2110_05082.isBiorthogonalNullPair_twoEqReactionMatrix`.
* `Papers.arxiv_2110_05082.twoEqGroupInverse`,
  `Papers.arxiv_2110_05082.twoEqGroupInverse_eq_drazinInverse`,
  `Papers.arxiv_2110_05082.isHyperplaneInverse_twoEqGroupInverse`,
  `Papers.arxiv_2110_05082.twoEqMoorePenrose`,
  `Papers.arxiv_2110_05082.twoEqMoorePenrose_eq_pinv`,
  `Papers.arxiv_2110_05082.isHyperplaneInverse_twoEqMoorePenrose`,
  `Papers.arxiv_2110_05082.twoEqGroupInverse_hyperplane_solution`,
  `Papers.arxiv_2110_05082.twoEqMoorePenrose_hyperplane_solution`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex`
(`arXiv:2110.05082v1`):
* Section 1 (lines 91–94, 121) specialized to $n = 2$:
  `Papers.arxiv_2110_05082.isBiorthogonalNullPair_twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.isHyperplaneInverse_twoEqGroupInverse`,
  `Papers.arxiv_2110_05082.isHyperplaneInverse_twoEqMoorePenrose`,
  `Papers.arxiv_2110_05082.twoEqGroupInverse_hyperplane_solution`,
  `Papers.arxiv_2110_05082.twoEqMoorePenrose_hyperplane_solution`.
* Section 3, (8) (lines 162–175):
  `Papers.arxiv_2110_05082.twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.charpoly_twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.twoEqReactionMatrix_spectrum_and_rank`.

## Formalization Notes

None in this module (see `TwoEqDispersion.lean` and `README.md#formalization-notes` for Section 3
dispersion errata).
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix Polynomial

/-! ### 1. Two-equation reaction matrix, spectrum, and rank -/

section TwoEqReaction

/-- The $2 \times 2$ reaction matrix
$A = \begin{pmatrix} -a & b \\ k a & -k b \end{pmatrix}$ of a two-component mass-transfer
system ((8) of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
def twoEqReactionMatrix (a b k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-a, b], ![k * a, -(k * b)]]

theorem twoEqReactionMatrix_def (a b k : ℝ) :
    twoEqReactionMatrix a b k = Matrix.of ![![-a, b], ![k * a, -(k * b)]] := rfl

@[simp, grind =]
theorem twoEqReactionMatrix_zero_zero (a b k : ℝ) :
    twoEqReactionMatrix a b k 0 0 = -a := rfl

@[simp, grind =]
theorem twoEqReactionMatrix_zero_one (a b k : ℝ) :
    twoEqReactionMatrix a b k 0 1 = b := rfl

@[simp, grind =]
theorem twoEqReactionMatrix_one_zero (a b k : ℝ) :
    twoEqReactionMatrix a b k 1 0 = k * a := rfl

@[simp, grind =]
theorem twoEqReactionMatrix_one_one (a b k : ℝ) :
    twoEqReactionMatrix a b k 1 1 = -(k * b) := rfl

/-- Characterization of when `twoEqReactionMatrix a b k` is Metzler (`0 ≤ b ∧ 0 ≤ k * a`). -/
theorem isMetzler_twoEqReactionMatrix_iff (a b k : ℝ) :
    (twoEqReactionMatrix a b k).IsMetzler ↔ 0 ≤ b ∧ 0 ≤ k * a := by
  rw [Matrix.isMetzler_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 1 (by decide), by simpa using h 1 0 (by decide)⟩
  · rintro ⟨hb, hka⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [hb, hka]

/-- Rank-one outer-product factorization of `twoEqReactionMatrix a b k` as
`![-1, k] ⊗ ![a, -b]`. -/
theorem twoEqReactionMatrix_eq_vecMulVec (a b k : ℝ) :
    twoEqReactionMatrix a b k = Matrix.vecMulVec ![-1, k] ![a, -b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

@[simp, grind =]
theorem trace_twoEqReactionMatrix (a b k : ℝ) :
    (twoEqReactionMatrix a b k).trace = -(a + b * k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, twoEqReactionMatrix_zero_zero,
    twoEqReactionMatrix_one_one]
  ring

@[simp, grind =]
theorem det_twoEqReactionMatrix (a b k : ℝ) :
    (twoEqReactionMatrix a b k).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [twoEqReactionMatrix_zero_zero, twoEqReactionMatrix_zero_one,
    twoEqReactionMatrix_one_zero, twoEqReactionMatrix_one_one]
  ring

/-- Quadratic scaling relation $A^2 = -(a + b k) A$ for `twoEqReactionMatrix a b k`. -/
theorem twoEqReactionMatrix_mul_self (a b k : ℝ) :
    twoEqReactionMatrix a b k * twoEqReactionMatrix a b k =
      (-(a + b * k)) • twoEqReactionMatrix a b k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Characteristic polynomial $X (X + (a + b k))$ of `twoEqReactionMatrix a b k`. -/
theorem charpoly_twoEqReactionMatrix (a b k : ℝ) :
    (twoEqReactionMatrix a b k).charpoly = X * (X + C (a + b * k)) := by
  rw [twoEqReactionMatrix_eq_vecMulVec, Matrix.charpoly_vecMulVec]
  simp only [Fintype.card_fin, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_C_mul]
  rw [show -1 * a + k * -b = -(a + b * k) by ring, map_neg]
  ring

@[simp, grind =]
theorem eval_charpoly_twoEqReactionMatrix_eq_zero_iff {a b k μ : ℝ} :
    (twoEqReactionMatrix a b k).charpoly.eval μ = 0 ↔ μ = 0 ∨ μ = -(a + b * k) := by
  rw [charpoly_twoEqReactionMatrix, eval_mul, eval_X, eval_add, eval_X, eval_C, mul_eq_zero,
    add_eq_zero_iff_eq_neg]

@[grind =]
theorem isRoot_charpoly_twoEqReactionMatrix_iff {a b k μ : ℝ} :
    (twoEqReactionMatrix a b k).charpoly.IsRoot μ ↔ μ = 0 ∨ μ = -(a + b * k) := by
  rw [Polynomial.IsRoot.def, eval_charpoly_twoEqReactionMatrix_eq_zero_iff]

/-- Root multiplicity of `0` in `X^m * (X + C s)` for `s ≠ 0`. -/
theorem rootMultiplicity_zero_X_pow_mul_add_C {m : ℕ} {s : ℝ} (hs : s ≠ 0) :
    (X ^ m * (X + C s)).rootMultiplicity 0 = m := by
  have hpoly : X ^ m * (X + C s) = (X + C s) * (X - C 0) ^ m := by
    simp [mul_comm]
  have hne : (X + C s : ℝ[X]) ≠ 0 := by
    rw [show X + C s = X - C (-s) by simp]
    exact Polynomial.X_sub_C_ne_zero (-s)
  have hnotroot : ¬ (X + C s).IsRoot 0 := by
    simpa [Polynomial.IsRoot.def] using hs
  rw [hpoly, Polynomial.rootMultiplicity_mul_X_sub_C_pow hne,
    Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]

/-- Root multiplicity of `-s` in `X^m * (X + C s)` for `s ≠ 0`. -/
theorem rootMultiplicity_neg_X_pow_mul_add_C {m : ℕ} {s : ℝ} (hs : s ≠ 0) :
    (X ^ m * (X + C s)).rootMultiplicity (-s) = 1 := by
  have hpoly : X ^ m * (X + C s) = X ^ m * (X - C (-s)) ^ 1 := by
    simp [sub_neg_eq_add]
  have hne : (X ^ m : ℝ[X]) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hnotroot : ¬ (X ^ m : ℝ[X]).IsRoot (-s) := by
    rw [Polynomial.IsRoot.def, eval_pow, eval_X]
    exact pow_ne_zero m (neg_ne_zero.mpr hs)
  rw [hpoly, Polynomial.rootMultiplicity_mul_X_sub_C_pow hne,
    Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]

/-- For $a, b, k > 0$, the eigenvalue $0$ of `twoEqReactionMatrix a b k` has algebraic multiplicity
$1$. -/
theorem rootMultiplicity_zero_charpoly_twoEqReactionMatrix {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (twoEqReactionMatrix a b k).charpoly.rootMultiplicity 0 = 1 := by
  have hs : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  rw [charpoly_twoEqReactionMatrix]
  simpa only [pow_one] using rootMultiplicity_zero_X_pow_mul_add_C (m := 1) hs

/-- For $a, b, k > 0$, the second root $-(a + b k)$ of `(twoEqReactionMatrix a b k).charpoly` has
algebraic multiplicity $1$ and is strictly negative. -/
theorem rootMultiplicity_neg_charpoly_twoEqReactionMatrix {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (twoEqReactionMatrix a b k).charpoly.rootMultiplicity (-(a + b * k)) = 1 ∧
      -(a + b * k) < 0 := by
  have hpos : 0 < a + b * k := add_pos ha (mul_pos hb hk)
  refine ⟨?_, neg_lt_zero.mpr hpos⟩
  rw [charpoly_twoEqReactionMatrix]
  simpa only [pow_one] using rootMultiplicity_neg_X_pow_mul_add_C (m := 1) hpos.ne'

/-- A matrix has rank `0` if and only if it is the zero matrix. -/
theorem matrix_rank_eq_zero_iff {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    M.rank = 0 ↔ M = 0 := by
  classical
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  simpa using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i

@[simp, grind =]
theorem rank_twoEqReactionMatrix_eq_one_iff {a b k : ℝ} :
    (twoEqReactionMatrix a b k).rank = 1 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro hr
    by_contra! h
    rcases h with ⟨rfl, rfl⟩
    have hzero : twoEqReactionMatrix 0 0 k = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hzero, Matrix.rank_zero] at hr
    exact zero_ne_one hr
  · intro h
    have hle : (twoEqReactionMatrix a b k).rank ≤ 1 := by
      rw [twoEqReactionMatrix_eq_vecMulVec]
      exact Matrix.rank_vecMulVec_le ![-1, k] ![a, -b]
    have hne : twoEqReactionMatrix a b k ≠ 0 := by
      intro h0
      rcases h with ha | hb
      · exact ha (neg_eq_zero.mp (by simpa using congrFun (congrFun h0 0) 0))
      · exact hb (by simpa using congrFun (congrFun h0 0) 1)
    have hpos : 0 < (twoEqReactionMatrix a b k).rank :=
      Nat.pos_of_ne_zero (mt (matrix_rank_eq_zero_iff _).mp hne)
    omega

/-- Combined spectral and rank properties of `twoEqReactionMatrix a b k` for $a, b, k > 0$:
$0$ is a simple eigenvalue, $-(a + b k) < 0$ is a simple negative eigenvalue, and
$\mathrm{rank}(A) = 1$. -/
theorem twoEqReactionMatrix_spectrum_and_rank {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (twoEqReactionMatrix a b k).charpoly.rootMultiplicity 0 = 1 ∧
      (twoEqReactionMatrix a b k).charpoly.rootMultiplicity (-(a + b * k)) = 1 ∧
      -(a + b * k) < 0 ∧
      (twoEqReactionMatrix a b k).rank = 1 := by
  rcases rootMultiplicity_neg_charpoly_twoEqReactionMatrix ha hb hk with ⟨hmult, hneg⟩
  exact ⟨rootMultiplicity_zero_charpoly_twoEqReactionMatrix ha hb hk, hmult, hneg,
    rank_twoEqReactionMatrix_eq_one_iff.mpr (Or.inl ha.ne')⟩

end TwoEqReaction

/-! ### 2. Nullvectors, biorthogonality, and hyperplane pseudo-inverses -/

section NullvectorsAndInverses

/-- Right nullvector $h_1 = (b, a)^{\mathsf{T}}$ of `twoEqReactionMatrix a b k`. -/
@[expose, nolint defsWithUnderscore]
def twoEqRightNullvec (a b : ℝ) : Fin 2 → ℝ :=
  ![b, a]

theorem twoEqRightNullvec_def (a b : ℝ) :
    twoEqRightNullvec a b = ![b, a] := rfl

@[simp, grind =]
theorem twoEqRightNullvec_zero (a b : ℝ) :
    twoEqRightNullvec a b 0 = b := rfl

@[simp, grind =]
theorem twoEqRightNullvec_one (a b : ℝ) :
    twoEqRightNullvec a b 1 = a := rfl

theorem twoEqRightNullvec_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : Fin 2) :
    0 < twoEqRightNullvec a b r := by
  fin_cases r <;> simp [ha, hb]

/-- Left nullvector $h_1^* = \bigl(\frac{k}{a + b k}, \frac{1}{a + b k}\bigr)^{\mathsf{T}}$ of
`twoEqReactionMatrix a b k`, normalized so that $h_1 \cdot h_1^* = 1$ whenever $a + b k \neq 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoEqLeftNullvec (a b k : ℝ) : Fin 2 → ℝ :=
  ![k / (a + b * k), 1 / (a + b * k)]

theorem twoEqLeftNullvec_def (a b k : ℝ) :
    twoEqLeftNullvec a b k = ![k / (a + b * k), 1 / (a + b * k)] := rfl

@[simp, grind =]
theorem twoEqLeftNullvec_zero (a b k : ℝ) :
    twoEqLeftNullvec a b k 0 = k / (a + b * k) := rfl

@[simp, grind =]
theorem twoEqLeftNullvec_one (a b k : ℝ) :
    twoEqLeftNullvec a b k 1 = 1 / (a + b * k) := rfl

theorem twoEqLeftNullvec_pos {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (r : Fin 2) :
    0 < twoEqLeftNullvec a b k r := by
  have habk : 0 < a + b * k := add_pos ha (mul_pos hb hk)
  fin_cases r <;> simp [hk, habk]

@[simp, grind =]
theorem twoEqReactionMatrix_mulVec_twoEqRightNullvec (a b k : ℝ) :
    twoEqReactionMatrix a b k *ᵥ twoEqRightNullvec a b = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

@[simp, grind =]
theorem transpose_twoEqReactionMatrix_mulVec_twoEqLeftNullvec (a b k : ℝ) :
    (twoEqReactionMatrix a b k)ᵀ *ᵥ twoEqLeftNullvec a b k = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Biorthogonality normalization $h_1 \cdot h_1^* = 1$ whenever $a + b k \neq 0$. -/
theorem twoEqRightNullvec_dotProduct_twoEqLeftNullvec {a b k : ℝ} (habk : a + b * k ≠ 0) :
    twoEqRightNullvec a b ⬝ᵥ twoEqLeftNullvec a b k = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, twoEqRightNullvec_zero, twoEqLeftNullvec_zero,
    twoEqRightNullvec_one, twoEqLeftNullvec_one]
  field_simp
  ring

/-- Whenever $a + b k \neq 0$, `(twoEqRightNullvec a b, twoEqLeftNullvec a b k)` is a biorthogonal
null pair of `twoEqReactionMatrix a b k`. -/
theorem isBiorthogonalNullPair_twoEqReactionMatrix {a b k : ℝ} (habk : a + b * k ≠ 0) :
    IsBiorthogonalNullPair (twoEqReactionMatrix a b k)
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) :=
  ⟨twoEqReactionMatrix_mulVec_twoEqRightNullvec a b k,
    transpose_twoEqReactionMatrix_mulVec_twoEqLeftNullvec a b k,
    twoEqRightNullvec_dotProduct_twoEqLeftNullvec habk⟩

/-- Explicit closed-form Drazin/group inverse $(a + b k)^{-2} A$ of `twoEqReactionMatrix a b k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoEqGroupInverse (a b k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (a + b * k)⁻¹ ^ 2 • twoEqReactionMatrix a b k

theorem twoEqGroupInverse_def (a b k : ℝ) :
    twoEqGroupInverse a b k = (a + b * k)⁻¹ ^ 2 • twoEqReactionMatrix a b k := rfl

/-- When $a + b k \neq 0$, `twoEqGroupInverse a b k` is an index-$1$ Drazin (group) inverse of
`twoEqReactionMatrix a b k`. -/
theorem isDrazinInverseOf_one_twoEqGroupInverse {a b k : ℝ} (habk : a + b * k ≠ 0) :
    IsDrazinInverseOf (twoEqReactionMatrix a b k) (twoEqGroupInverse a b k) 1 := by
  rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
  let A := twoEqReactionMatrix a b k
  let s := a + b * k
  have hAA : A * A = (-s) • A := twoEqReactionMatrix_mul_self a b k
  have hAX : A * twoEqGroupInverse a b k = (-s⁻¹) • A := by
    change A * (s⁻¹ ^ 2 • A) = (-s⁻¹) • A
    rw [Matrix.mul_smul, hAA, smul_smul]
    congr 1
    field_simp [habk]
  have hXA : twoEqGroupInverse a b k * A = (-s⁻¹) • A := by
    change (s⁻¹ ^ 2 • A) * A = (-s⁻¹) • A
    rw [Matrix.smul_mul, hAA, smul_smul]
    congr 1
    field_simp [habk]
  refine ⟨?_, ?_, hAX.trans hXA.symm⟩
  · change A * twoEqGroupInverse a b k * A = A
    rw [hAX, Matrix.smul_mul, hAA, smul_smul]
    have hs1 : -s⁻¹ * -s = 1 := by dsimp [s]; field_simp
    rw [hs1, one_smul]
  · change twoEqGroupInverse a b k * A * (s⁻¹ ^ 2 • A) = s⁻¹ ^ 2 • A
    rw [hXA, Matrix.smul_mul, Matrix.mul_smul, hAA, smul_smul, smul_smul]
    congr 1
    field_simp [habk]

/-- Whenever $a + b k \neq 0$, `twoEqReactionMatrix a b k` is group invertible. -/
theorem isGroupInvertible_twoEqReactionMatrix {a b k : ℝ} (habk : a + b * k ≠ 0) :
    IsGroupInvertible (twoEqReactionMatrix a b k) :=
  ⟨twoEqGroupInverse a b k, isDrazinInverseOf_one_twoEqGroupInverse habk⟩

/-- `twoEqGroupInverse a b k` agrees identically with the canonical `drazinInverse` of
`twoEqReactionMatrix a b k` for all $a, b, k \in \mathbb{R}$. -/
theorem twoEqGroupInverse_eq_drazinInverse (a b k : ℝ) :
    twoEqGroupInverse a b k = drazinInverse (twoEqReactionMatrix a b k) := by
  by_cases habk : a + b * k = 0
  · have hX : twoEqGroupInverse a b k = 0 := by
      simp [twoEqGroupInverse_def, habk]
    have hnil : IsNilpotent (twoEqReactionMatrix a b k) := by
      refine ⟨2, ?_⟩
      rw [sq, twoEqReactionMatrix_mul_self, habk, neg_zero, zero_smul]
    rw [hX, drazinInverse_of_isNilpotent hnil]
  · exact (isDrazinInverseOf_one_twoEqGroupInverse habk).eq_drazinInverse

/-- Explicit closed-form Moore–Penrose pseudoinverse
$((1 + k^2)(a^2 + b^2))^{-1} A^{\mathsf{T}}$ of `twoEqReactionMatrix a b k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoEqMoorePenrose (a b k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 + k ^ 2) * (a ^ 2 + b ^ 2))⁻¹ • (twoEqReactionMatrix a b k)ᵀ

theorem twoEqMoorePenrose_def (a b k : ℝ) :
    twoEqMoorePenrose a b k =
      ((1 + k ^ 2) * (a ^ 2 + b ^ 2))⁻¹ • (twoEqReactionMatrix a b k)ᵀ := rfl

private lemma twoEqReactionMatrix_mul_transpose_mul_self (a b k : ℝ) :
    twoEqReactionMatrix a b k * (twoEqReactionMatrix a b k)ᵀ * twoEqReactionMatrix a b k =
      ((1 + k ^ 2) * (a ^ 2 + b ^ 2)) • twoEqReactionMatrix a b k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `twoEqMoorePenrose a b k` agrees identically with the canonical Moore–Penrose pseudoinverse
`(twoEqReactionMatrix a b k).pinv` for all $a, b, k \in \mathbb{R}$. -/
theorem twoEqMoorePenrose_eq_pinv (a b k : ℝ) :
    twoEqMoorePenrose a b k = (twoEqReactionMatrix a b k).pinv := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    have hA : twoEqReactionMatrix 0 0 k = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hG : twoEqMoorePenrose 0 0 k = 0 := by
      simp [twoEqMoorePenrose_def, hA]
    rw [hA, hG, Matrix.pinv_zero]
  · rw [Matrix.eq_pinv_iff_isMoorePenroseInverse]
    have hkpos : 0 < 1 + k ^ 2 := by positivity
    have hden : (1 + k ^ 2) * (a ^ 2 + b ^ 2) ≠ 0 := mul_ne_zero hkpos.ne' hab
    let A := twoEqReactionMatrix a b k
    let c := ((1 + k ^ 2) * (a ^ 2 + b ^ 2))⁻¹
    have hc : c * ((1 + k ^ 2) * (a ^ 2 + b ^ 2)) = 1 := inv_mul_cancel₀ hden
    have hATA : A * Aᵀ * A = ((1 + k ^ 2) * (a ^ 2 + b ^ 2)) • A :=
      twoEqReactionMatrix_mul_transpose_mul_self a b k
    rw [Matrix.isMoorePenroseInverse_iff]
    change A * (c • Aᵀ) * A = A ∧ (c • Aᵀ) * A * (c • Aᵀ) = c • Aᵀ ∧
      (A * (c • Aᵀ)).IsHermitian ∧ ((c • Aᵀ) * A).IsHermitian
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hATA, smul_smul, hc, one_smul]
    · have hTAT : Aᵀ * A * Aᵀ = ((1 + k ^ 2) * (a ^ 2 + b ^ 2)) • Aᵀ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          Matrix.transpose_smul] using congrArg Matrix.transpose hATA
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hTAT, smul_smul, smul_smul]
      congr 1
      calc c * c * ((1 + k ^ 2) * (a ^ 2 + b ^ 2))
          = c * (c * ((1 + k ^ 2) * (a ^ 2 + b ^ 2))) := mul_assoc c c _
        _ = c * 1 := by rw [hc]
        _ = c := mul_one c
    · rw [Matrix.mul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    · rw [Matrix.smul_mul, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Every inner `{1}`-inverse `G` of `twoEqReactionMatrix a b k` (for `a + b * k ≠ 0`) satisfies
`IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G`. -/
theorem isHyperplaneInverse_twoEq_of_isInnerInverse {a b k : ℝ} {G : Matrix (Fin 2) (Fin 2) ℝ}
    (habk : a + b * k ≠ 0) (hG : (twoEqReactionMatrix a b k).IsInnerInverse G) :
    IsHyperplaneInverse (twoEqReactionMatrix a b k) (twoEqLeftNullvec a b k) G := by
  intro y hy
  have hy_rel : k * y 0 + y 1 = 0 := by
    have hdiv : (k * y 0 + y 1) / (a + b * k) = 0 := by
      simp only [dotProduct, Fin.sum_univ_two, twoEqLeftNullvec_zero, twoEqLeftNullvec_one] at hy
      convert hy using 1
      ring
    exact (div_eq_zero_iff.mp hdiv).resolve_right habk
  have habk' : a + k * b ≠ 0 := by rwa [mul_comm k b]
  have hy_range : twoEqReactionMatrix a b k *ᵥ ((y 0 / (a + b * k)) • ![-1, k]) = y := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoEqReactionMatrix_zero_zero,
        twoEqReactionMatrix_zero_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [habk']
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoEqReactionMatrix_one_zero,
        twoEqReactionMatrix_one_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [habk']
      linear_combination -(a + k * b) * hy_rel
  nth_rw 1 [← hy_range]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG.mul_mul_eq_self, hy_range]

/-- Whenever $a + b k \neq 0$, `twoEqGroupInverse a b k` is a hyperplane pseudo-inverse of
`twoEqReactionMatrix a b k` relative to `twoEqLeftNullvec a b k`. -/
theorem isHyperplaneInverse_twoEqGroupInverse {a b k : ℝ} (habk : a + b * k ≠ 0) :
    IsHyperplaneInverse (twoEqReactionMatrix a b k)
      (twoEqLeftNullvec a b k) (twoEqGroupInverse a b k) := by
  have hinner : (twoEqReactionMatrix a b k).IsInnerInverse (twoEqGroupInverse a b k) := by
    rw [twoEqGroupInverse_eq_drazinInverse]
    have hinv := (isGroupInvertible_twoEqReactionMatrix habk).isReflexiveInverse_drazinInverse
    exact hinv.isInnerInverse
  exact isHyperplaneInverse_twoEq_of_isInnerInverse habk hinner

/-- Whenever $a + b k \neq 0$, `twoEqMoorePenrose a b k` is a hyperplane pseudo-inverse of
`twoEqReactionMatrix a b k` relative to `twoEqLeftNullvec a b k`. -/
theorem isHyperplaneInverse_twoEqMoorePenrose {a b k : ℝ} (habk : a + b * k ≠ 0) :
    IsHyperplaneInverse (twoEqReactionMatrix a b k)
      (twoEqLeftNullvec a b k) (twoEqMoorePenrose a b k) := by
  have hinner : (twoEqReactionMatrix a b k).IsInnerInverse (twoEqMoorePenrose a b k) := by
    rw [twoEqMoorePenrose_eq_pinv]
    exact (Matrix.isMoorePenroseInverse_pinv _).isInnerInverse
  exact isHyperplaneInverse_twoEq_of_isInnerInverse habk hinner

/-- For any inner `{1}`-inverse $G$ of `twoEqReactionMatrix a b k` with $a + b k \neq 0$, the
linear system $A x = y$ (for $y \cdot h_1^* = 0$) has general solution $x = G y + c \, h_1$. -/
theorem twoEqReactionMatrix_mulVec_eq_iff_of_isInnerInverse {a b k : ℝ}
    {G : Matrix (Fin 2) (Fin 2) ℝ} (habk : a + b * k ≠ 0)
    (hG : (twoEqReactionMatrix a b k).IsInnerInverse G) {x y : Fin 2 → ℝ}
    (hy : y ⬝ᵥ twoEqLeftNullvec a b k = 0) :
    twoEqReactionMatrix a b k *ᵥ x = y ↔
      ∃ c : ℝ, x = G *ᵥ y + c • twoEqRightNullvec a b :=
  mulVec_eq_iff_of_isHyperplaneInverse (isBiorthogonalNullPair_twoEqReactionMatrix habk)
    (isHyperplaneInverse_twoEq_of_isInnerInverse habk hG) hy

/-- For $a, b, k > 0$ and any $y$ orthogonal to `twoEqLeftNullvec a b k`, `twoEqGroupInverse a b k`
solves the singular system $A x = y$ via $x = G y + c \, h_1$. -/
theorem twoEqGroupInverse_hyperplane_solution {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {x y : Fin 2 → ℝ}
    (hy : y ⬝ᵥ twoEqLeftNullvec a b k = 0) :
    twoEqReactionMatrix a b k *ᵥ x = y ↔
      ∃ c : ℝ, x = twoEqGroupInverse a b k *ᵥ y + c • twoEqRightNullvec a b := by
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  exact mulVec_eq_iff_of_isHyperplaneInverse (isBiorthogonalNullPair_twoEqReactionMatrix habk)
    (isHyperplaneInverse_twoEqGroupInverse habk) hy

/-- For $a, b, k > 0$ and any $y$ orthogonal to `twoEqLeftNullvec a b k`, `twoEqMoorePenrose a b k`
solves the singular system $A x = y$ via $x = G y + c \, h_1$. -/
theorem twoEqMoorePenrose_hyperplane_solution {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) {x y : Fin 2 → ℝ}
    (hy : y ⬝ᵥ twoEqLeftNullvec a b k = 0) :
    twoEqReactionMatrix a b k *ᵥ x = y ↔
      ∃ c : ℝ, x = twoEqMoorePenrose a b k *ᵥ y + c • twoEqRightNullvec a b := by
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  exact mulVec_eq_iff_of_isHyperplaneInverse (isBiorthogonalNullPair_twoEqReactionMatrix habk)
    (isHyperplaneInverse_twoEqMoorePenrose habk) hy

end NullvectorsAndInverses

end Papers.arxiv_2110_05082
