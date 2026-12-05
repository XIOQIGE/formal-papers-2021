module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.Defs
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletInverseBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped-Clamped Pentadiagonal Matrix: Rank-2 Decomposition and Woodbury Factorizations

Formalizes the rank-2 decomposition, M-matrix and discrete Green's inverse properties,
Sherman–Morrison–Woodbury capacitance matrix, middle factor `M`, and inverse factorizations of the
clamped-clamped fourth-order finite-difference pentadiagonal matrix under standard Lean axioms.

Corresponds to Section `` (``, ``, ``,
``, ``, ``, ``) of
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex`
(`arXiv:2104.02280v1`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_02280

/-! ### 1. Rank-2 decomposition, symmetry, centrosymmetry, and positive definiteness -/

/-- The `n × 2` boundary rank-2 matrix `U` with `√2` at `(0, 0)` and `(n - 1, 1)`. -/
noncomputable def clampedClampedU (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i c ↦
    if c.1 = 0 then (if i.1 = 0 then Real.sqrt 2 else 0)
    else (if i.1 + 1 = n then Real.sqrt 2 else 0)
/-- Definitional unfolding of `clampedClampedU`. -/
theorem clampedClampedU_def (n : ℕ) : clampedClampedU n = Matrix.of fun i c ↦
    if c.1 = 0 then (if i.1 = 0 then Real.sqrt 2 else 0)
    else (if i.1 + 1 = n then Real.sqrt 2 else 0) := by rfl
/-- Entry formula for `clampedClampedU`. -/
@[simp, grind =] theorem clampedClampedU_apply (n : ℕ) (i : Fin n) (c : Fin 2) :
    clampedClampedU n i c =
      if c.1 = 0 then (if i.1 = 0 then Real.sqrt 2 else 0)
      else (if i.1 + 1 = n then Real.sqrt 2 else 0) := by rfl

/-- For `2 ≤ n`, the diagonal of `clampedClampedMat n` equals `7` at boundary rows and `6` at
interior rows. -/
theorem clampedClampedMat_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    clampedClampedMat n i j =
      if i.1 = j.1 then if i.1 = 0 ∨ i.1 + 1 = n then 7 else 6
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0 := by
  rw [clampedClampedMat_apply]; simp [show ¬ (i.1 = 0 ∧ i.1 + 1 = n) by omega]

/-- Pentadiagonal sparsity of `clampedClampedMat n`: entries with `|i - j| > 2` vanish. -/
theorem clampedClampedMat_apply_eq_zero_of_dist_gt_two {n : ℕ} {i j : Fin n}
    (h : i.1 + 2 < j.1 ∨ j.1 + 2 < i.1) : clampedClampedMat n i j = 0 := by
  rw [clampedClampedMat_apply]
  simp [show i.1 ≠ j.1 by omega, show ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) by omega,
    show ¬ (i.1 + 2 = j.1 ∨ j.1 + 2 = i.1) by omega]

/-- `clampedClampedMat n` is symmetric. -/
theorem isSymm_clampedClampedMat (n : ℕ) : (clampedClampedMat n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [clampedClampedMat_apply]; split_ifs <;> first | rfl | omega

/-- `Matrix.poissonTridiag n` is centrosymmetric. -/
theorem isCentrosymmetric_poissonTridiag (n : ℕ) :
    (Matrix.poissonTridiag n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  simp only [Matrix.poissonTridiag_apply, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt; split_ifs <;> first | rfl | omega

/-- `clampedClampedMat n` is centrosymmetric. -/
theorem isCentrosymmetric_clampedClampedMat (n : ℕ) :
    (clampedClampedMat n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  simp only [clampedClampedMat_apply, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt; split_ifs <;> first | rfl | omega

/-- Entrywise centrosymmetry of `clampedClampedMat n`. -/
theorem clampedClampedMat_rev (n : ℕ) (i j : Fin n) :
    clampedClampedMat n i.rev j.rev = clampedClampedMat n i j :=
  ((isCentrosymmetric_clampedClampedMat n).apply i j).symm

private lemma sum_fin_val_eq {n : ℕ} (r : ℕ) (g : Fin n → ℝ) :
    (∑ k : Fin n, if k.1 = r then g k else 0) = if h : r < n then g ⟨r, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩] <;> simp +contextual [Fin.ext_iff]
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ r by omega]

private lemma clampedClampedU_mul_transpose_apply (n : ℕ) (i j : Fin n) :
    (clampedClampedU n * (clampedClampedU n)ᵀ) i j =
      if i.1 = j.1 then (if i.1 = 0 then 2 else 0) + (if i.1 + 1 = n then 2 else 0) else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, clampedClampedU_apply, Fin.val_zero, Fin.val_one, one_ne_zero,
    ↓reduceIte]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  split_ifs <;> first | omega | (simp only [mul_zero, zero_mul, add_zero, zero_add, hsq])

private lemma poissonTridiag_sq_apply (n : ℕ) (i j : Fin n) :
    ((Matrix.poissonTridiag n) ^ 2) i j =
      if i.1 = j.1 then 4 + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < n then 1 else 0)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0 := by
  rw [sq, Matrix.mul_apply]; have hi := i.isLt; have hj := j.isLt
  have hsplit : ∀ k : Fin n, Matrix.poissonTridiag n i k * Matrix.poissonTridiag n k j =
      (if k.1 = i.1 then 2 * Matrix.poissonTridiag n k j else 0) +
      (if k.1 = i.1 + 1 then -Matrix.poissonTridiag n k j else 0) +
      (if 0 < i.1 then if k.1 = i.1 - 1 then -Matrix.poissonTridiag n k j else 0 else 0) :=
    fun k ↦ by rw [Matrix.poissonTridiag_apply]; split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_val_eq]
  have hsub : (∑ k : Fin n, if 0 < i.1 then
      if k.1 = i.1 - 1 then -Matrix.poissonTridiag n k j else 0 else 0) =
      if h : 0 < i.1 then -Matrix.poissonTridiag n ⟨i.1 - 1, by omega⟩ j else 0 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceIte, ↓reduceDIte, sum_fin_val_eq, show i.1 - 1 < n by omega]
    · simp [h0]
  rw [hsub]; simp only [hi, ↓reduceDIte, Matrix.poissonTridiag_apply]
  split_ifs <;> first | omega | norm_num

/-- Rank-2 decomposition `clampedClampedMat n = T ^ 2 + U * Uᵀ` for `T = Matrix.poissonTridiag n`
and `U = clampedClampedU n`. -/
theorem clampedClampedMat_eq_poissonTridiag_sq_add (n : ℕ) :
    clampedClampedMat n =
      (Matrix.poissonTridiag n) ^ 2 + clampedClampedU n * (clampedClampedU n)ᵀ := by
  ext i j; have hi := i.isLt
  rw [Matrix.add_apply, poissonTridiag_sq_apply, clampedClampedU_mul_transpose_apply,
    clampedClampedMat_apply]
  split_ifs <;> first | omega | norm_num

/-- `(Matrix.poissonTridiag n) ^ 2` is positive definite for every `n : ℕ`. -/
theorem posDef_poissonTridiag_sq (n : ℕ) : ((Matrix.poissonTridiag n) ^ 2).PosDef := by
  have hT := Matrix.posDef_poissonTridiag n
  rw [show (Matrix.poissonTridiag n) ^ 2 = (Matrix.poissonTridiag n)ᴴ * Matrix.poissonTridiag n by
    rw [Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_poissonTridiag n), sq]]
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit hT.isUnit)

/-- `clampedClampedMat n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_clampedClampedMat (n : ℕ) : (clampedClampedMat n).PosDef := by
  rw [clampedClampedMat_eq_poissonTridiag_sq_add]
  have hU : (clampedClampedU n * (clampedClampedU n)ᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose (clampedClampedU n)
  exact (posDef_poissonTridiag_sq n).add_posSemidef hU

/-- `clampedClampedMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_clampedClampedMat (n : ℕ) : IsUnit (clampedClampedMat n) :=
  (posDef_clampedClampedMat n).isUnit

/-! ### 2. M-matrix and discrete Green's inverse properties of `Matrix.poissonTridiag` -/

/-- `Matrix.poissonTridiag n` is a Z-matrix (all off-diagonal entries are nonpositive). -/
theorem isZMatrix_poissonTridiag (n : ℕ) : (Matrix.poissonTridiag n).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij; rw [Matrix.poissonTridiag_apply]
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [hne, h1]

/-- `Matrix.poissonTridiag n` is a nonsingular M-matrix for every `n : ℕ`. -/
theorem isNonsingularMMatrix_poissonTridiag (n : ℕ) :
    (Matrix.poissonTridiag n).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_poissonTridiag n, Matrix.isPMatrix_of_posDef (Matrix.posDef_poissonTridiag n)⟩

/-- `Matrix.poissonTridiag n` is an M-matrix for every `n : ℕ`. -/
theorem isMMatrix_poissonTridiag (n : ℕ) : (Matrix.poissonTridiag n).IsMMatrix :=
  (isNonsingularMMatrix_poissonTridiag n).isMMatrix

/-- `Matrix.poissonTridiag n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_poissonTridiag (n : ℕ) : IsUnit (Matrix.poissonTridiag n) :=
  (Matrix.posDef_poissonTridiag n).isUnit

/-- `(Matrix.poissonTridiag n)⁻¹` is symmetric. -/
theorem isSymm_poissonTridiag_inv (n : ℕ) : (Matrix.poissonTridiag n)⁻¹.IsSymm := by
  rw [Matrix.inv_poissonTridiag_eq_green]; exact Matrix.isSymm_poissonTridiagGreen n

/-- `Matrix.poissonTridiagGreen n` is centrosymmetric. -/
theorem isCentrosymmetric_poissonTridiagGreen (n : ℕ) :
    (Matrix.poissonTridiagGreen n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  simp only [Matrix.poissonTridiagGreen_apply, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  have hmin : min ((n - (i.1 + 1) : ℕ) + 1 : ℝ) ((n - (j.1 + 1) : ℕ) + 1 : ℝ) =
      ((n - max i.1 j.1 : ℕ) : ℝ) := by
    rw [← show min (n - (i.1 + 1) + 1) (n - (j.1 + 1) + 1) = n - max i.1 j.1 by omega]
    push_cast; rfl
  have hmax : ((n - max (n - (i.1 + 1)) (n - (j.1 + 1)) : ℕ) : ℝ) =
      min ((i.1 : ℝ) + 1) ((j.1 : ℝ) + 1) := by
    rw [show n - max (n - (i.1 + 1)) (n - (j.1 + 1)) = min (i.1 + 1) (j.1 + 1) by omega]
    push_cast; rfl
  rw [hmin, hmax, mul_comm]

/-- Entrywise centrosymmetry of `Matrix.poissonTridiagGreen n`. -/
theorem poissonTridiagGreen_rev (n : ℕ) (i j : Fin n) :
    Matrix.poissonTridiagGreen n i.rev j.rev = Matrix.poissonTridiagGreen n i j :=
  ((isCentrosymmetric_poissonTridiagGreen n).apply i j).symm

/-! ### 3. Sherman–Morrison–Woodbury capacitance matrix and middle factor `M` -/

/-- Explicit entries of `(Matrix.poissonTridiag n)⁻¹ * clampedClampedU n`: column `0` equals
`√2 / (n + 1) * (n - i)` and column `1` equals `√2 / (n + 1) * (i + 1)`. -/
theorem poissonTridiag_inv_mul_clampedClampedU (n : ℕ) (i : Fin n) (c : Fin 2) :
    ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) i c =
      if c.1 = 0 then Real.sqrt 2 / ((n : ℝ) + 1) * ((n - i.1 : ℕ) : ℝ)
      else Real.sqrt 2 / ((n : ℝ) + 1) * ((i.1 + 1 : ℕ) : ℝ) := by
  rw [Matrix.inv_poissonTridiag_eq_green, Matrix.mul_apply]
  have hi := i.isLt
  fin_cases c
  · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte, clampedClampedU_apply]
    simp_rw [show ∀ k : Fin n, Matrix.poissonTridiagGreen n i k *
        (if k.1 = 0 then Real.sqrt 2 else 0) =
        if k.1 = 0 then Matrix.poissonTridiagGreen n i k * Real.sqrt 2 else 0 from
      fun k ↦ by split_ifs <;> simp]
    rw [sum_fin_val_eq 0]
    simp only [show 0 < n by omega, ↓reduceDIte, Matrix.poissonTridiagGreen_apply,
      Nat.cast_zero, zero_add, Nat.max_zero]
    rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i.1]), one_mul]; ring
  · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte, clampedClampedU_apply]
    simp_rw [show ∀ k : Fin n, Matrix.poissonTridiagGreen n i k *
        (if k.1 + 1 = n then Real.sqrt 2 else 0) =
        if k.1 = n - 1 then Matrix.poissonTridiagGreen n i k * Real.sqrt 2 else 0 from
      fun k ↦ by have := k.isLt; split_ifs <;> first | omega | simp]
    rw [sum_fin_val_eq (n - 1)]
    simp only [show n - 1 < n by omega, ↓reduceDIte, Matrix.poissonTridiagGreen_apply]
    have hle : (i.1 : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show i.1 + 1 ≤ n - 1 + 1 by omega)
    rw [min_eq_left hle, show n - max i.1 (n - 1) = 1 by omega, Nat.cast_one, mul_one]
    push_cast; ring

/-- Cubic Faulhaber parameter `τ(n) = (2 n³ + 3 n² + n) / 6 = ∑_{k=1}^n k²`. -/
noncomputable def clampedClampedTau (n : ℕ) : ℝ :=
  (2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6
/-- Definitional unfolding of `clampedClampedTau`. -/
theorem clampedClampedTau_def (n : ℕ) :
    clampedClampedTau n = (2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6 := by rfl

/-- Mesh-square parameter `γ(n) = (n + 1)² / 2`. -/
noncomputable def clampedClampedGamma (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 / 2
/-- Definitional unfolding of `clampedClampedGamma`. -/
theorem clampedClampedGamma_def (n : ℕ) :
    clampedClampedGamma n = ((n : ℝ) + 1) ^ 2 / 2 := by rfl

/-- Scaled capacitance determinant parameter `δ(n) = (n + 1)² (n² + 2 n + 3) / 6`. -/
noncomputable def clampedClampedDelta (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) / 6
/-- Definitional unfolding of `clampedClampedDelta`. -/
theorem clampedClampedDelta_def (n : ℕ) :
    clampedClampedDelta n = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) / 6 := by rfl

/-- Strict positivity of `clampedClampedGamma n` for all `n : ℕ`. -/
theorem clampedClampedGamma_pos (n : ℕ) : 0 < clampedClampedGamma n := by
  rw [clampedClampedGamma_def]; positivity

/-- Strict positivity of `clampedClampedDelta n` for all `n : ℕ`. -/
theorem clampedClampedDelta_pos (n : ℕ) : 0 < clampedClampedDelta n := by
  rw [clampedClampedDelta_def]; positivity

/-- Algebraic identity `(n + 1) * (2 * τ(n) + γ(n) * (1 - n)) = δ(n)`. -/
theorem clampedClampedDelta_eq_mul_tau_gamma (n : ℕ) :
    ((n : ℝ) + 1) * (2 * clampedClampedTau n + clampedClampedGamma n * (1 - (n : ℝ))) =
      clampedClampedDelta n := by
  rw [clampedClampedTau_def, clampedClampedGamma_def, clampedClampedDelta_def]; ring

private lemma sum_fin_succ_eq (n : ℕ) :
    (∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; push_cast; ring

private lemma sum_fin_sq_succ_eq_tau (n : ℕ) :
    (∑ i : Fin n, ((i.1 + 1 : ℕ) : ℝ) ^ 2) = clampedClampedTau n := by
  induction n with
  | zero => simp [clampedClampedTau_def]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, clampedClampedTau_def]; push_cast; ring

private lemma sum_fin_sq_rev_eq_tau (n : ℕ) :
    (∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) ^ 2) = clampedClampedTau n := by
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ) ^ 2)]
  simp_rw [show ∀ i : Fin n, n - (Fin.revPerm i).1 = i.1 + 1 from
    fun i ↦ by have := i.isLt; simp [Fin.revPerm, Fin.val_rev]; omega]
  exact sum_fin_sq_succ_eq_tau n

private lemma sum_fin_rev_mul_succ_eq (n : ℕ) :
    (∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ)) =
      clampedClampedGamma n * (n : ℝ) - clampedClampedTau n := by
  simp_rw [show ∀ i : Fin n, ((n - i.1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) =
      ((n : ℝ) + 1) * ((i.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) ^ 2 from
    fun i ↦ by rw [Nat.cast_sub i.isLt.le]; push_cast; ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_succ_eq, sum_fin_sq_succ_eq_tau,
    clampedClampedGamma_def]; ring

/-- The `2 × 2` Sherman–Morrison–Woodbury capacitance matrix `I₂ + Uᵀ T⁻² U`. -/
noncomputable def clampedClampedCap (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (clampedClampedU n)ᵀ * ((Matrix.poissonTridiag n)⁻¹ ^ 2) * clampedClampedU n
/-- Definitional unfolding of `clampedClampedCap`. -/
theorem clampedClampedCap_def (n : ℕ) : clampedClampedCap n =
    1 + (clampedClampedU n)ᵀ * ((Matrix.poissonTridiag n)⁻¹ ^ 2) * clampedClampedU n := by rfl

/-- Gram-form rewriting `clampedClampedCap n = 1 + (T⁻¹ U)ᵀ (T⁻¹ U)`. -/
theorem clampedClampedCap_eq_one_add_gram (n : ℕ) :
    clampedClampedCap n =
      1 + ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n)ᵀ *
        ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) := by
  rw [clampedClampedCap_def, Matrix.transpose_mul, (isSymm_poissonTridiag_inv n).eq, sq]
  simp only [Matrix.mul_assoc]

private lemma sqrt_two_div_mul (d a b : ℝ) :
    (Real.sqrt 2 / d * a) * (Real.sqrt 2 / d * b) = 2 * d⁻¹ ^ 2 * (a * b) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 / d * a) * (Real.sqrt 2 / d * b)
      = (Real.sqrt 2 * Real.sqrt 2) * (d⁻¹ ^ 2 * (a * b)) := by ring
    _ = 2 * d⁻¹ ^ 2 * (a * b) := by rw [hsq]; ring

/-- Exact `(γ, τ)` entry formula for `clampedClampedCap n`. -/
@[simp, grind =] theorem clampedClampedCap_apply (n : ℕ) (r c : Fin 2) :
    clampedClampedCap n r c =
      if r = c then (clampedClampedGamma n + clampedClampedTau n) / clampedClampedGamma n
      else (clampedClampedGamma n * (n : ℝ) - clampedClampedTau n) / clampedClampedGamma n := by
  rw [clampedClampedCap_eq_one_add_gram, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, poissonTridiag_inv_mul_clampedClampedU]
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, ↓reduceIte]
    simp_rw [sqrt_two_div_mul, ← sq, ← Finset.mul_sum, sum_fin_sq_rev_eq_tau,
      clampedClampedGamma_def]; field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, show ¬ ((0 : Fin 2) = 1) by decide, one_ne_zero,
      ↓reduceIte, zero_add]
    simp_rw [sqrt_two_div_mul, ← Finset.mul_sum, sum_fin_rev_mul_succ_eq, clampedClampedGamma_def]
    field_simp
  · simp only [Fin.mk_one, Fin.zero_eta, show ¬ ((1 : Fin 2) = 0) by decide, one_ne_zero,
      ↓reduceIte, zero_add]
    simp_rw [sqrt_two_div_mul, mul_comm (((_ + 1 : ℕ) : ℝ)) (((n - _ : ℕ) : ℝ)),
      ← Finset.mul_sum, sum_fin_rev_mul_succ_eq, clampedClampedGamma_def]; field_simp
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    simp_rw [sqrt_two_div_mul, ← sq, ← Finset.mul_sum, sum_fin_sq_succ_eq_tau,
      clampedClampedGamma_def]; field_simp

/-- Exact determinant `det(I₂ + Uᵀ T⁻² U) = (n² + 2 n + 3) / 3`. -/
theorem det_clampedClampedCap (n : ℕ) :
    (clampedClampedCap n).det = ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) / 3 := by
  rw [Matrix.det_fin_two]
  simp only [clampedClampedCap_apply, show ¬ ((0 : Fin 2) = 1) by decide,
    show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, clampedClampedGamma_def, clampedClampedTau_def]
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity of `det (clampedClampedCap n)`. -/
theorem det_clampedClampedCap_pos (n : ℕ) : 0 < (clampedClampedCap n).det := by
  rw [det_clampedClampedCap]; positivity

/-- `clampedClampedCap n` is invertible (`IsUnit`) for all `n : ℕ`. -/
theorem isUnit_clampedClampedCap (n : ℕ) : IsUnit (clampedClampedCap n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_clampedClampedCap_pos n).ne'.isUnit

/-- Explicit `2 × 2` inverse of `clampedClampedCap n`. -/
@[simp, grind =] theorem clampedClampedCap_inv_apply (n : ℕ) (r c : Fin 2) :
    (clampedClampedCap n)⁻¹ r c =
      if r = c then (clampedClampedGamma n + clampedClampedTau n) / clampedClampedDelta n
      else (-clampedClampedGamma n * (n : ℝ) + clampedClampedTau n) / clampedClampedDelta n := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
    if r = c then (clampedClampedGamma n + clampedClampedTau n) / clampedClampedDelta n
    else (-clampedClampedGamma n * (n : ℝ) + clampedClampedTau n) / clampedClampedDelta n
  suffices hinv : (clampedClampedCap n)⁻¹ = B by rw [hinv]; rfl
  refine Matrix.inv_eq_right_inv ?_; ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp only [clampedClampedCap_apply, B, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      show ¬ ((0 : Fin 2) = 1) by decide, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte,
      clampedClampedGamma_def, clampedClampedTau_def, clampedClampedDelta_def] <;>
    field_simp <;> ring

/-- Constant coefficient `q₀(n)` in the bilinear expansion of `clampedClampedM`. -/
noncomputable def clampedClampedQ0 (n : ℕ) : ℝ :=
  -(4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 6) / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))
/-- Definitional unfolding of `clampedClampedQ0`. -/
theorem clampedClampedQ0_def (n : ℕ) : clampedClampedQ0 n =
    -(4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 6) / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rfl

/-- Linear coefficient `q₁(n)` in the bilinear expansion of `clampedClampedM`. -/
noncomputable def clampedClampedQ1 (n : ℕ) : ℝ := 6 / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)
/-- Definitional unfolding of `clampedClampedQ1`. -/
theorem clampedClampedQ1_def (n : ℕ) :
    clampedClampedQ1 n = 6 / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by rfl

/-- Bilinear coefficient `q₂(n)` in the expansion of `clampedClampedM`. -/
noncomputable def clampedClampedQ2 (n : ℕ) : ℝ :=
  -12 / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))
/-- Definitional unfolding of `clampedClampedQ2`. -/
theorem clampedClampedQ2_def (n : ℕ) :
    clampedClampedQ2 n = -12 / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by rfl

/-- Smooth rank-2 perturbation matrix `M̃ = [m̃_{ij}]` with entries
`q₀(n) + q₁(n)(i + j) + q₂(n) i j` in `1`-based indices. -/
noncomputable def clampedClampedTildeM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    clampedClampedQ0 n + clampedClampedQ1 n * (((i.1 + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) +
      clampedClampedQ2 n * (((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ))
/-- Definitional unfolding of `clampedClampedTildeM`. -/
theorem clampedClampedTildeM_def (n : ℕ) : clampedClampedTildeM n = Matrix.of fun i j ↦
    clampedClampedQ0 n + clampedClampedQ1 n * (((i.1 + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) +
      clampedClampedQ2 n * (((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ)) := by rfl
/-- Entry formula for `clampedClampedTildeM`. -/
@[simp, grind =] theorem clampedClampedTildeM_apply (n : ℕ) (i j : Fin n) :
    clampedClampedTildeM n i j =
      clampedClampedQ0 n + clampedClampedQ1 n * (((i.1 + 1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) +
        clampedClampedQ2 n * (((i.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ)) := by rfl

/-- Symmetry of `clampedClampedTildeM n`. -/
theorem isSymm_clampedClampedTildeM (n : ℕ) : (clampedClampedTildeM n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_; simp only [clampedClampedTildeM_apply]; ring

/-- `clampedClampedTildeM n` is centrosymmetric. -/
theorem isCentrosymmetric_clampedClampedTildeM (n : ℕ) :
    (clampedClampedTildeM n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  simp only [clampedClampedTildeM_apply, clampedClampedQ0_def, clampedClampedQ1_def,
    clampedClampedQ2_def, Fin.val_rev]
  have hrev : ∀ k : Fin n, ((n - (k.1 + 1) + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) - ((k.1 + 1 : ℕ) : ℝ) :=
    fun k ↦ by
      have := k.isLt
      rw [show n - (k.1 + 1) + 1 = n - k.1 by omega, Nat.cast_sub this.le]; push_cast; ring
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  rw [hrev i, hrev j]; field_simp; ring

/-- Entrywise centrosymmetry of `clampedClampedTildeM n`. -/
theorem clampedClampedTildeM_rev (n : ℕ) (i j : Fin n) :
    clampedClampedTildeM n i.rev j.rev = clampedClampedTildeM n i j :=
  ((isCentrosymmetric_clampedClampedTildeM n).apply i j).symm

/-- Persymmetry `clampedClampedTildeM n j.rev i.rev = clampedClampedTildeM n i j`. -/
theorem clampedClampedTildeM_persymm (n : ℕ) (i j : Fin n) :
    clampedClampedTildeM n j.rev i.rev = clampedClampedTildeM n i j := by
  rw [clampedClampedTildeM_rev, (isSymm_clampedClampedTildeM n).apply]

/-- The Sherman–Morrison–Woodbury middle factor
`M = I - (T⁻¹ U) (I₂ + Uᵀ T⁻² U)⁻¹ (T⁻¹ U)ᵀ`. -/
noncomputable def clampedClampedM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) * (clampedClampedCap n)⁻¹ *
    ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n)ᵀ
/-- Definitional unfolding of `clampedClampedM`. -/
theorem clampedClampedM_def (n : ℕ) : clampedClampedM n =
    1 - ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) * (clampedClampedCap n)⁻¹ *
      ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n)ᵀ := by rfl

/-- Decomposition `clampedClampedM n = 1 + clampedClampedTildeM n` entrywise. -/
theorem clampedClampedM_apply_eq_ite_tildeM (n : ℕ) (i j : Fin n) :
    clampedClampedM n i j = (if i = j then 1 else 0) + clampedClampedTildeM n i j := by
  let V : Matrix (Fin n) (Fin 2) ℝ := (Matrix.poissonTridiag n)⁻¹ * clampedClampedU n
  change (1 : Matrix (Fin n) (Fin n) ℝ) i j - (V * (clampedClampedCap n)⁻¹ * Vᵀ) i j = _
  rw [Matrix.one_apply, sub_eq_add_neg, clampedClampedTildeM_apply]; congr 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp only [V, Matrix.transpose_apply, poissonTridiag_inv_mul_clampedClampedU,
    clampedClampedCap_inv_apply, Fin.val_zero, Fin.val_one, one_ne_zero,
    show ¬ ((0 : Fin 2) = 1) by decide, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
  have hsub : ∀ k : Fin n, ((n - k.1 : ℕ) : ℝ) = ((n : ℝ) + 1) - ((k.1 + 1 : ℕ) : ℝ) := fun k ↦ by
    rw [Nat.cast_sub k.isLt.le]; push_cast; ring
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  rw [hsub i, hsub j, clampedClampedGamma_def, clampedClampedTau_def, clampedClampedDelta_def,
    clampedClampedQ0_def, clampedClampedQ1_def, clampedClampedQ2_def]
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Matrix equality `clampedClampedM n = 1 + clampedClampedTildeM n`. -/
theorem clampedClampedM_eq_one_add_tildeM (n : ℕ) :
    clampedClampedM n = 1 + clampedClampedTildeM n := by
  ext i j; rw [clampedClampedM_apply_eq_ite_tildeM, Matrix.add_apply, Matrix.one_apply]

/-- Off-diagonal entries (`i ≠ j`) of `clampedClampedM n` equal `clampedClampedTildeM n i j`. -/
theorem clampedClampedM_apply_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    clampedClampedM n i j = clampedClampedTildeM n i j := by
  rw [clampedClampedM_apply_eq_ite_tildeM, ite_eq_right_iff.mpr fun h ↦ (hij h).elim, zero_add]

/-- Symmetry of `clampedClampedM n`. -/
theorem isSymm_clampedClampedM (n : ℕ) : (clampedClampedM n).IsSymm := by
  rw [clampedClampedM_eq_one_add_tildeM]
  exact Matrix.isSymm_one.add (isSymm_clampedClampedTildeM n)

/-- `clampedClampedM n` is centrosymmetric. -/
theorem isCentrosymmetric_clampedClampedM (n : ℕ) :
    (clampedClampedM n).IsCentrosymmetric := by
  rw [clampedClampedM_eq_one_add_tildeM]
  exact Matrix.isCentrosymmetric_one.add (isCentrosymmetric_clampedClampedTildeM n)

/-- Entrywise centrosymmetry of `clampedClampedM n`. -/
theorem clampedClampedM_rev (n : ℕ) (i j : Fin n) :
    clampedClampedM n i.rev j.rev = clampedClampedM n i j :=
  ((isCentrosymmetric_clampedClampedM n).apply i j).symm

/-- Closed-form diagonal entries of `clampedClampedM n`. -/
theorem clampedClampedM_diag_eq (n : ℕ) (i : Fin n) :
    clampedClampedM n i i =
      ((n : ℝ) ^ 3 - (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) /
          (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) +
        12 / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * ((i.1 + 1 : ℕ) : ℝ) -
        12 / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) * ((i.1 + 1 : ℕ) : ℝ) ^ 2 := by
  rw [clampedClampedM_apply_eq_ite_tildeM]
  simp only [↓reduceIte, clampedClampedTildeM_apply, clampedClampedQ0_def, clampedClampedQ1_def,
    clampedClampedQ2_def]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring

/-- Every diagonal entry of `clampedClampedM n` is strictly positive (`n ≥ 1` via `i : Fin n`). -/
theorem clampedClampedM_diag_pos (n : ℕ) (i : Fin n) : 0 < clampedClampedM n i i := by
  rw [clampedClampedM_diag_eq]
  have hI_lo : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.1)
  have hI_hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hn_lo : (1 : ℝ) ≤ (n : ℝ) := le_trans hI_lo hI_hi
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  set I : ℝ := ((i.1 + 1 : ℕ) : ℝ)
  suffices h : 0 < (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 9) + 6 + 12 * (I - 1) * ((n : ℝ) - I)) /
      (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) by convert h using 1; field_simp; ring
  exact div_pos (by nlinarith) hden

/-- For `5 ≤ n`, off-diagonal entries of `clampedClampedM n` change sign: `M 0 1 < 0` while
`M 0 (n - 1) > 0`. -/
theorem clampedClampedM_offDiag_sign_change {n : ℕ} (hn : 5 ≤ n) :
    (∃ i j : Fin n, i ≠ j ∧ clampedClampedM n i j < 0) ∧
      (∃ i j : Fin n, i ≠ j ∧ 0 < clampedClampedM n i j) := by
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hne, ?_⟩
    rw [clampedClampedM_apply_of_ne n hne, clampedClampedTildeM_apply, clampedClampedQ0_def,
      clampedClampedQ1_def, clampedClampedQ2_def]
    simp only [zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
    suffices h : (-4 * (n : ℝ) ^ 2 + 10 * (n : ℝ) - 12) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) < 0 by convert h using 1; field_simp; ring
    exact div_neg_of_neg_of_pos (by nlinarith) hden
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    refine ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, hne, ?_⟩
    rw [clampedClampedM_apply_of_ne n hne, clampedClampedTildeM_apply, clampedClampedQ0_def,
      clampedClampedQ1_def, clampedClampedQ2_def]
    have hn_sub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by congr 1; omega
    simp only [zero_add, Nat.cast_one, hn_sub]
    suffices h : 0 < (2 * (n : ℝ) * ((n : ℝ) - 4)) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) by convert h using 1; field_simp; ring
    exact div_pos (by nlinarith) hden

/-- For `5 ≤ n`, `clampedClampedM n` is not an M-matrix (not even a Z-matrix). -/
theorem not_isMMatrix_clampedClampedM {n : ℕ} (hn : 5 ≤ n) :
    ¬ (clampedClampedM n).IsMMatrix := fun hM ↦ by
  obtain ⟨i, j, hij, hpos⟩ := (clampedClampedM_offDiag_sign_change hn).2
  exact (not_lt_of_ge (hM.isZMatrix.offDiag_nonpos hij)) hpos

/-- Inverse identity `(I + (T⁻¹ U)(T⁻¹ U)ᵀ)⁻¹ = clampedClampedM n`. -/
theorem inv_one_add_poissonTridiag_inv_mul_U_eq_M (n : ℕ) :
    (1 + ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) *
        ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n)ᵀ)⁻¹ = clampedClampedM n := by
  let V : Matrix (Fin n) (Fin 2) ℝ := (Matrix.poissonTridiag n)⁻¹ * clampedClampedU n
  have h1 := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).woodbury_inv_eq_sub'
    (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) V
  rw [show Vᴴ = Vᵀ by ext r c; simp, inv_one, inv_one] at h1
  simpa only [V, Matrix.mul_one, Matrix.one_mul, ← clampedClampedCap_eq_one_add_gram,
    clampedClampedM_def] using h1

/-- `clampedClampedM n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_clampedClampedM (n : ℕ) : (clampedClampedM n).PosDef := by
  rw [← inv_one_add_poissonTridiag_inv_mul_U_eq_M]
  let V : Matrix (Fin n) (Fin 2) ℝ := (Matrix.poissonTridiag n)⁻¹ * clampedClampedU n
  have hV : (V * Vᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose V
  exact ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef hV).inv

/-- Factored form `A = Tᵀ (I + (T⁻¹ U)(T⁻¹ U)ᵀ) T` of the clamped-clamped matrix. -/
theorem clampedClampedMat_eq_mul_one_add_mul (n : ℕ) :
    clampedClampedMat n =
      (Matrix.poissonTridiag n)ᵀ *
        (1 + ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n) *
          ((Matrix.poissonTridiag n)⁻¹ * clampedClampedU n)ᵀ) * Matrix.poissonTridiag n := by
  have hT_inv : Matrix.poissonTridiag n * (Matrix.poissonTridiag n)⁻¹ = 1 := by
    rw [Matrix.inv_poissonTridiag_eq_green]; exact Matrix.poissonTridiag_mul_green n
  have hinv_T : (Matrix.poissonTridiag n)⁻¹ * Matrix.poissonTridiag n = 1 := by
    rw [Matrix.inv_poissonTridiag_eq_green]; exact Matrix.poissonTridiagGreen_mul_poissonTridiag n
  rw [clampedClampedMat_eq_poissonTridiag_sq_add, (Matrix.isSymm_poissonTridiag n).eq,
    Matrix.transpose_mul, (isSymm_poissonTridiag_inv n).eq, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, ← sq]
  congr 1
  calc clampedClampedU n * (clampedClampedU n)ᵀ
      = (Matrix.poissonTridiag n * (Matrix.poissonTridiag n)⁻¹) * clampedClampedU n *
          (clampedClampedU n)ᵀ * ((Matrix.poissonTridiag n)⁻¹ * Matrix.poissonTridiag n) := by
        rw [hT_inv, hinv_T, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Sherman–Morrison–Woodbury factorization `A⁻¹ = T⁻¹ M T⁻¹` of `(clampedClampedMat n)⁻¹`. -/
theorem clampedClampedMat_inv_eq_woodbury_fac (n : ℕ) :
    (clampedClampedMat n)⁻¹ =
      (Matrix.poissonTridiag n)⁻¹ * clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ := by
  let V : Matrix (Fin n) (Fin 2) ℝ := (Matrix.poissonTridiag n)⁻¹ * clampedClampedU n
  let W : Matrix (Fin n) (Fin n) ℝ := 1 + V * Vᵀ
  have hT_inv : Matrix.poissonTridiag n * (Matrix.poissonTridiag n)⁻¹ = 1 := by
    rw [Matrix.inv_poissonTridiag_eq_green]; exact Matrix.poissonTridiag_mul_green n
  have hWM : W * clampedClampedM n = 1 := by
    have hV : (V * Vᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose V
    have hW_unit : IsUnit W := ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef hV).isUnit
    rw [← inv_one_add_poissonTridiag_inv_mul_U_eq_M]
    exact Matrix.mul_nonsing_inv W (Matrix.isUnit_iff_isUnit_det _ |>.mp hW_unit)
  refine Matrix.inv_eq_right_inv ?_
  calc clampedClampedMat n *
        ((Matrix.poissonTridiag n)⁻¹ * clampedClampedM n * (Matrix.poissonTridiag n)⁻¹)
      = Matrix.poissonTridiag n * W * (Matrix.poissonTridiag n * (Matrix.poissonTridiag n)⁻¹) *
          clampedClampedM n * (Matrix.poissonTridiag n)⁻¹ := by
        rw [clampedClampedMat_eq_mul_one_add_mul, (Matrix.isSymm_poissonTridiag n).eq]
        simp only [W, V, Matrix.mul_assoc]
    _ = Matrix.poissonTridiag n * (W * clampedClampedM n) * (Matrix.poissonTridiag n)⁻¹ := by
        rw [hT_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hWM, Matrix.mul_one, hT_inv]

/-- Sherman–Morrison–Woodbury expanded form
`A⁻¹ = T⁻² - T⁻² U (I₂ + Uᵀ T⁻² U)⁻¹ Uᵀ T⁻²`. -/
theorem clampedClampedMat_inv_eq_woodbury_sq (n : ℕ) :
    (clampedClampedMat n)⁻¹ =
      (Matrix.poissonTridiag n)⁻¹ ^ 2 -
        (Matrix.poissonTridiag n)⁻¹ ^ 2 * clampedClampedU n * (clampedClampedCap n)⁻¹ *
          (clampedClampedU n)ᵀ * (Matrix.poissonTridiag n)⁻¹ ^ 2 := by
  rw [clampedClampedMat_inv_eq_woodbury_fac, clampedClampedM_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.transpose_mul, (isSymm_poissonTridiag_inv n).eq, sq]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2104_02280
