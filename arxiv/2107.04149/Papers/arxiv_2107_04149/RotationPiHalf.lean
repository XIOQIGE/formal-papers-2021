module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2107_04149.FractionalPowers
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Powers of the Three-Dimensional $\pi/2$ Rotation Matrix

This module formalizes Lemma 2.3, Remark 2.4, Remark 2.5, Theorem 2.6, and Corollary 2.7 of
Bezerra and Santos (*Euler-Rodrigues formula for three-dimensional rotation via fractional powers
of matrices*, `arXiv:2107.04149`):

- **Lemma 2.3** (``, ``): `rotPiHalfMatrix` represents rotation by
  $\pi/2$ counterclockwise about a unit axis $\hat{n} = (n_1, n_2, n_3) \in \mathbb{R}^3$, lies in
  $\mathrm{SO}(3)$, and has all complex eigenvalues in `Complex.slitPlane`.
- **Remark 2.4**: `exp_smul_rotPiHalfMatrix` gives the closed-form matrix exponential semigroup
  $T(t) = e^{t A(\hat{n}, \pi/2)}$ for all $t \in \mathbb{R}$ (in particular $t \ge 0$).
- **Remark 2.5** (``): `kroneckerDelta3`, `leviCivita3`, `rodriguesEntry`, and
  `rodriguesMatrix` formalize the Rodrigues angle-and-axis parameterization $R(\hat{n}, \theta)$.
- **Theorem 2.6** (``) & **Corollary 2.7**: `realMatrixRpow_rotPiHalfMatrix` and
  `realMatrixRpow_rotPiHalfMatrix_eq_rodrigues` evaluate $A^\alpha(\hat{n}, \pi/2)$ for
  $0 \le \alpha \le 1$ via Balakrishnan's integral formula (`\eqref{fracpos}`) and identify it
  with $R(\hat{n}, \alpha\pi/2)$.

## Source correspondence

- `main.tex` (`arXiv:2107.04149`):
  - Lemma 2.3 (`main.tex:104-136`, ``, ``): `rotPiHalfMatrix`,
    `rotPiHalfMatrix_mulVec_eq`, `rotPiHalfMatrix_rightHanded_basis`,
    `rotPiHalfMatrix_mem_specialOrthogonalGroup`, `rotPiHalfMatrix_hasNoNonposRealEigenvalues`.
  - Remark 2.4 (`main.tex:138-150`): `expRotPiHalfMatrix`, `exp_smul_rotPiHalfMatrix`.
  - Remark 2.5 (`main.tex:152-175`, ``): `kroneckerDelta3`, `leviCivita3`,
    `rodriguesEntry`, `rodriguesMatrix`.
  - Theorem 2.6 (`main.tex:179-233`, ``): `realMatrixRpow_rotPiHalfMatrix`.
  - Corollary 2.7 (`main.tex:235-237`): `realMatrixRpow_rotPiHalfMatrix_eq_rodrigues`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Metric NormedSpace Set Topology

namespace Papers.arxiv_2107_04149

open scoped Matrix.Norms.Operator

/-! ### 1. Rotation matrix by $\pi/2$ about a unit axis (Lemma 2.3) -/

section RotationPiHalf

/-- Matrix representing rotation by $\pi/2$ counterclockwise about the axis
$\hat{n} = (n_1, n_2, n_3) \in \mathbb{R}^3$ (`\eqref{e-Rot}` of `arXiv:2107.04149`). -/
@[expose] def rotPiHalfMatrix (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![n 0 ^ 2, n 0 * n 1 - n 2, n 0 * n 2 + n 1;
     n 0 * n 1 + n 2, n 1 ^ 2, n 1 * n 2 - n 0;
     n 0 * n 2 - n 1, n 1 * n 2 + n 0, n 2 ^ 2]

/-- Decomposition `A(n, π/2) = n nᵀ + [n]ₓ` into rank-one axis projection and skew cross-product
matrix. -/
theorem rotPiHalfMatrix_eq_vecMulVec_add_crossProductMatrix (n : Fin 3 → ℝ) :
    rotPiHalfMatrix n = Matrix.vecMulVec n n + TauCeti.crossProductMatrix ℝ n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotPiHalfMatrix, Matrix.vecMulVec, TauCeti.crossProductMatrix_apply] <;> ring

/-- Coordinate action `A(n, π/2) u = n × u + ⟨u, n⟩ n` (`main.tex:116`). -/
theorem rotPiHalfMatrix_mulVec_eq (n u : Fin 3 → ℝ) :
    rotPiHalfMatrix n *ᵥ u = n ⨯₃ u + (u ⬝ᵥ n) • n := by
  ext i
  fin_cases i <;>
    simp [rotPiHalfMatrix, Matrix.mulVec, crossProduct, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **Lemma 2.3** (`` of `arXiv:2107.04149`): relative to any right-handed
orthonormal basis `{l, m, n}` of `ℝ³`, `rotPiHalfMatrix n` maps `a l + b m + c n` to
`-b l + a m + c n`. -/
theorem rotPiHalfMatrix_rightHanded_basis {l m n : Fin 3 → ℝ}
    (_hl : l ⬝ᵥ l = 1) (_hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1)
    (_hlm : l ⬝ᵥ m = 0) (hmn : m ⬝ᵥ n = 0) (hnl : n ⬝ᵥ l = 0)
    (hnl_cross : n ⨯₃ l = m) (hnm_cross : n ⨯₃ m = -l) (a b c : ℝ) :
    rotPiHalfMatrix n *ᵥ (a • l + b • m + c • n) = (-b) • l + a • m + c • n := by
  have hln : l ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnl]
  rw [rotPiHalfMatrix_mulVec_eq, map_add, map_add, map_smul, map_smul, map_smul,
    hnl_cross, hnm_cross, cross_self, smul_zero, add_zero,
    add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    hln, hmn, hn]
  module

/-- For any unit vector `n`, `rotPiHalfMatrix n` belongs to the special orthogonal group
`SO(3)`. -/
theorem rotPiHalfMatrix_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    rotPiHalfMatrix n ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (1 + n 0 ^ 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 0 * n 1) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 0 * n 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 0 * n 1) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (1 + n 1 ^ 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 1 * n 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 0 * n 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (n 1 * n 2) * hn_sq
    · simp [rotPiHalfMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
      linear_combination (1 + n 2 ^ 2) * hn_sq
  · simp [rotPiHalfMatrix, Matrix.det_fin_three]
    linear_combination (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + 1) * hn_sq

/-- Minimal annihilating polynomial `(A - 1)(A² + 1) = 0` for `A = rotPiHalfMatrix n`. -/
theorem rotPiHalfMatrix_poly_annihilates {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    (rotPiHalfMatrix n - 1) * (rotPiHalfMatrix n ^ 2 + 1) = 0 := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hn2_sq : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have hn2_cube : n 2 ^ 3 = n 2 * (1 - n 0 ^ 2 - n 1 ^ 2) := by
    linear_combination n 2 * hn2_sq
  have hn2_fourth : n 2 ^ 4 = (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2 := by
    linear_combination (n 2 ^ 2 + 1 - n 0 ^ 2 - n 1 ^ 2) * hn2_sq
  have hn2_fifth : n 2 ^ 5 = n 2 * (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2 := by
    linear_combination n 2 * hn2_fourth
  have hn2_sixth : n 2 ^ 6 = (1 - n 0 ^ 2 - n 1 ^ 2) ^ 3 := by
    linear_combination (n 2 ^ 4 + n 2 ^ 2 * (1 - n 0 ^ 2 - n 1 ^ 2) +
      (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2) * hn2_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [rotPiHalfMatrix, sq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      ring_nf
      try rw [hn2_sixth]
      try rw [hn2_fifth]
      try rw [hn2_fourth]
      try rw [hn2_cube]
      rw [hn2_sq]
      ring

/-- For any unit vector `n`, `(rotPiHalfMatrix n).map Complex.ofReal` has eigenvalues only in
`{1, i, -i} ⊂ Complex.slitPlane`, so its principal fractional powers are well-defined. -/
theorem rotPiHalfMatrix_hasNoNonposRealEigenvalues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    HasNoNonposRealEigenvalues ((rotPiHalfMatrix n).map Complex.ofReal) := by
  intro μ hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  set A_C : Matrix (Fin 3) (Fin 3) ℂ := (rotPiHalfMatrix n).map Complex.ofReal
  have hAv : A_C *ᵥ v = μ • v := hv_eig
  have hpoly_real :
      ((rotPiHalfMatrix n - 1) * (rotPiHalfMatrix n ^ 2 + 1)).map Complex.ofReal = 0 := by
    rw [rotPiHalfMatrix_poly_annihilates hn]
    ext i j
    simp
  have hpoly_C : (A_C - 1) * (A_C ^ 2 + 1) = 0 := by
    have hmap : ((rotPiHalfMatrix n - 1) * (rotPiHalfMatrix n ^ 2 + 1)).map Complex.ofReal =
        (A_C - 1) * (A_C ^ 2 + 1) := by
      ext i j
      simp [A_C, sq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        apply_ite Complex.ofReal]
    rwa [hmap] at hpoly_real
  have hA2v : (A_C ^ 2) *ᵥ v = (μ ^ 2) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul, sq]
  have hvec0 : (((μ - 1) * (μ ^ 2 + 1)) • v) = 0 := by
    have h1 : ((A_C - 1) * (A_C ^ 2 + 1)) *ᵥ v = 0 := by rw [hpoly_C, Matrix.zero_mulVec]
    have h2 : (A_C ^ 2 + 1) *ᵥ v = (μ ^ 2 + 1) • v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hA2v, add_smul, one_smul]
    have h3 : (A_C - 1) *ᵥ v = (μ - 1) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAv, sub_smul, one_smul]
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h3, smul_smul, mul_comm] at h1
    exact h1
  have hroot : (μ - 1) * (μ ^ 2 + 1) = 0 :=
    (smul_eq_zero.mp hvec0).resolve_right hv_ne
  rw [Complex.mem_slitPlane_iff]
  rcases mul_eq_zero.mp hroot with h1 | h2
  · left
    have hμ1 : μ = 1 := sub_eq_zero.mp h1
    rw [hμ1]
    norm_num
  · right
    intro him
    have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl him
    have hsq : μ.re ^ 2 + 1 = 0 := by
      have h2' := congrArg Complex.re h2
      rw [hμ_real] at h2'
      simpa [sq] using h2'
    nlinarith [sq_nonneg μ.re]

end RotationPiHalf

/-! ### 2. Matrix exponential semigroup generated by $A(\hat{n}, \pi/2)$ (Remark 2.4) -/

section ExponentialSemigroup

/-- Explicit closed-form matrix exponential `exp(t A(n, π/2))` (`main.tex:143-147`). -/
@[expose] noncomputable def expRotPiHalfMatrix (n : Fin 3 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![n 0 ^ 2 * (Real.exp t - Real.cos t) + Real.cos t,
     n 0 * n 1 * (Real.exp t - Real.cos t) - n 2 * Real.sin t,
     n 0 * n 2 * (Real.exp t - Real.cos t) + n 1 * Real.sin t;
     n 0 * n 1 * (Real.exp t - Real.cos t) + n 2 * Real.sin t,
     n 1 ^ 2 * (Real.exp t - Real.cos t) + Real.cos t,
     n 1 * n 2 * (Real.exp t - Real.cos t) - n 0 * Real.sin t;
     n 0 * n 2 * (Real.exp t - Real.cos t) - n 1 * Real.sin t,
     n 1 * n 2 * (Real.exp t - Real.cos t) + n 0 * Real.sin t,
     n 2 ^ 2 * (Real.exp t - Real.cos t) + Real.cos t]

@[simp]
theorem expRotPiHalfMatrix_zero (n : Fin 3 → ℝ) : expRotPiHalfMatrix n 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expRotPiHalfMatrix]

private lemma expRotPiHalfMatrix_commute_rotPiHalfMatrix (n : Fin 3 → ℝ) (t : ℝ) :
    Commute (rotPiHalfMatrix n) (expRotPiHalfMatrix n t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotPiHalfMatrix, expRotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

private lemma hasDerivAt_expRotPiHalfMatrix_entry {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (s : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ ↦ expRotPiHalfMatrix n u i j)
      ((expRotPiHalfMatrix n s * rotPiHalfMatrix n) i j) s := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hexp := Real.hasDerivAt_exp s
  have hcos := Real.hasDerivAt_cos s
  have hsin := Real.hasDerivAt_sin s
  fin_cases i <;> fin_cases j
  · refine (((hexp.sub hcos).const_mul (n 0 ^ 2)).add hcos).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 ^ 2 * Real.exp s - n 0 ^ 2 * Real.cos s - Real.sin s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 0 * n 1)).sub (hsin.const_mul (n 2))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 1 * Real.exp s - n 0 * n 1 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 0 * n 2)).add (hsin.const_mul (n 1))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 2 * Real.exp s - n 0 * n 2 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 0 * n 1)).add (hsin.const_mul (n 2))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 1 * Real.exp s - n 0 * n 1 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 1 ^ 2)).add hcos).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 ^ 2 * Real.exp s - n 1 ^ 2 * Real.cos s - Real.sin s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 1 * n 2)).sub (hsin.const_mul (n 0))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 * n 2 * Real.exp s - n 1 * n 2 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 0 * n 2)).sub (hsin.const_mul (n 1))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 2 * Real.exp s - n 0 * n 2 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 1 * n 2)).add (hsin.const_mul (n 0))).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 * n 2 * Real.exp s - n 1 * n 2 * Real.cos s) * hn_sq
  · refine (((hexp.sub hcos).const_mul (n 2 ^ 2)).add hcos).congr_deriv ?_
    simp [expRotPiHalfMatrix, rotPiHalfMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 2 ^ 2 * Real.exp s - n 2 ^ 2 * Real.cos s - Real.sin s) * hn_sq

/-- **Remark 2.4** of `arXiv:2107.04149`: the uniformly continuous group/semigroup generated by
`A(n, π/2)` has the explicit closed-form representation `exp(t A(n, π/2)) = expRotPiHalfMatrix n t`
for all `t : ℝ` (in particular for all `t ≥ 0`). -/
theorem exp_smul_rotPiHalfMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (t : ℝ) :
    NormedSpace.exp (t • rotPiHalfMatrix n) = expRotPiHalfMatrix n t := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := rotPiHalfMatrix n
  have hcomm_A : ∀ u : ℝ, A * expRotPiHalfMatrix n u = expRotPiHalfMatrix n u * A := fun u ↦
    expRotPiHalfMatrix_commute_rotPiHalfMatrix n u
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ NormedSpace.exp (s • (-A)) * expRotPiHalfMatrix n s
  have hg_const : ∀ s : ℝ, g s = g 0 := by
    intro s
    ext i j
    have hderiv : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ g r i j) 0 u := by
      intro u
      have hE_left : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A)))
          ((-A) * NormedSpace.exp (u • (-A))) u :=
        hasDerivAt_exp_smul_const' (-A) u
      have hE_entry : ∀ a b : Fin 3, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A)) a b)
          (((-A) * NormedSpace.exp (u • (-A))) a b) u := by
        intro a b
        let hproj : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
          { toFun := fun M ↦ M a b
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := (continuous_apply b).comp (continuous_apply a) }
        exact hproj.hasFDerivAt.comp_hasDerivAt u hE_left
      have hR_entry : ∀ a b : Fin 3, HasDerivAt (fun r : ℝ ↦ expRotPiHalfMatrix n r a b)
          ((expRotPiHalfMatrix n u * A) a b) u := fun a b ↦
        hasDerivAt_expRotPiHalfMatrix_entry hn u a b
      have hprod : HasDerivAt (fun r : ℝ ↦ ∑ k : Fin 3,
          NormedSpace.exp (r • (-A)) i k * expRotPiHalfMatrix n r k j)
          (∑ k : Fin 3, (((-A) * NormedSpace.exp (u • (-A))) i k * expRotPiHalfMatrix n u k j +
            NormedSpace.exp (u • (-A)) i k * (expRotPiHalfMatrix n u * A) k j)) u :=
        HasDerivAt.fun_sum fun k _ ↦ (hE_entry i k).mul (hR_entry k j)
      have hcomm_exp : Commute A (NormedSpace.exp (u • (-A))) :=
        ((Commute.refl A).neg_right.smul_right u).exp_right
      have hsum0 : (∑ k : Fin 3,
          (((-A) * NormedSpace.exp (u • (-A))) i k * expRotPiHalfMatrix n u k j +
            NormedSpace.exp (u • (-A)) i k * (expRotPiHalfMatrix n u * A) k j)) = 0 := by
        rw [Finset.sum_add_distrib]
        change (((-A) * NormedSpace.exp (u • (-A)) * expRotPiHalfMatrix n u) +
          (NormedSpace.exp (u • (-A)) * (expRotPiHalfMatrix n u * A))) i j = 0
        rw [← hcomm_A u, ← Matrix.mul_assoc (NormedSpace.exp (u • (-A))) A, ← hcomm_exp.eq,
          neg_mul, neg_mul, neg_add_cancel, Matrix.zero_apply]
      exact hprod.congr_deriv hsum0
    exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) s 0
  have hgt := hg_const t
  have hg0 : g 0 = 1 := by simp [g, NormedSpace.exp_zero]
  rw [hg0] at hgt
  have hcomm_neg : Commute (t • A) (t • (-A)) :=
    ((Commute.refl A).neg_right.smul_left t).smul_right t
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm_neg, ← smul_add, add_neg_cancel, smul_zero,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp (t • (-A)) * expRotPiHalfMatrix n t) := by
          rw [← hgt]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) * expRotPiHalfMatrix n t :=
          (Matrix.mul_assoc _ _ _).symm
    _ = expRotPiHalfMatrix n t := by rw [hcancel, Matrix.one_mul]

end ExponentialSemigroup

/-! ### 3. Rodrigues angle-and-axis parameterization (Remark 2.5) -/

section RodriguesFormula

/-- Three-dimensional Kronecker delta `δᵢⱼ` (`main.tex:159-163`). -/
@[expose] def kroneckerDelta3 (i j : Fin 3) : ℝ :=
  if i = j then 1 else 0

/-- Three-dimensional Levi-Civita symbol `εᵢⱼₖ` (`main.tex:167-172`, 0-indexed on `Fin 3`). -/
@[expose] def leviCivita3 (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

/-- Entry `(i, j)` of the Rodrigues rotation matrix `R(n, θ)` (`\eqref{e-FR}` of
`arXiv:2107.04149`): `cos(θ) δᵢⱼ + (1 - cos(θ)) nᵢ nⱼ - sin(θ) ∑ₖ εᵢⱼₖ nₖ`. -/
@[expose] noncomputable def rodriguesEntry (n : Fin 3 → ℝ) (θ : ℝ) (i j : Fin 3) : ℝ :=
  Real.cos θ * kroneckerDelta3 i j + (1 - Real.cos θ) * (n i * n j) -
    Real.sin θ * ∑ k : Fin 3, leviCivita3 i j k * n k

/-- Three-dimensional Rodrigues rotation matrix `R(n, θ)` (`\eqref{e-FR}` of `arXiv:2107.04149`). -/
@[expose] noncomputable def rodriguesMatrix (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (rodriguesEntry n θ)

/-- Explicit `3 × 3` matrix expansion of `rodriguesMatrix n θ` (`main.tex:185-187`,
`main.tex:304-306`). -/
theorem rodriguesMatrix_eq_matrix (n : Fin 3 → ℝ) (θ : ℝ) :
    rodriguesMatrix n θ =
      !![n 0 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
         n 0 * n 1 * (1 - Real.cos θ) - n 2 * Real.sin θ,
         n 0 * n 2 * (1 - Real.cos θ) + n 1 * Real.sin θ;
         n 0 * n 1 * (1 - Real.cos θ) + n 2 * Real.sin θ,
         n 1 ^ 2 * (1 - Real.cos θ) + Real.cos θ,
         n 1 * n 2 * (1 - Real.cos θ) - n 0 * Real.sin θ;
         n 0 * n 2 * (1 - Real.cos θ) - n 1 * Real.sin θ,
         n 1 * n 2 * (1 - Real.cos θ) + n 0 * Real.sin θ,
         n 2 ^ 2 * (1 - Real.cos θ) + Real.cos θ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rodriguesMatrix, rodriguesEntry, kroneckerDelta3, leviCivita3] <;>
    ring

@[simp]
theorem rodriguesMatrix_zero (n : Fin 3 → ℝ) : rodriguesMatrix n 0 = 1 := by
  rw [rodriguesMatrix_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rodriguesMatrix_pi_div_two (n : Fin 3 → ℝ) :
    rodriguesMatrix n (Real.pi / 2) = rotPiHalfMatrix n := by
  rw [rodriguesMatrix_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPiHalfMatrix]

/-- Angle-addition group law `R(n, θ₁ + θ₂) = R(n, θ₁) * R(n, θ₂)` for unit axes `n`. -/
theorem rodriguesMatrix_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ₁ θ₂ : ℝ) :
    rodriguesMatrix n (θ₁ + θ₂) = rodriguesMatrix n θ₁ * rodriguesMatrix n θ₂ := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  rw [rodriguesMatrix_eq_matrix, rodriguesMatrix_eq_matrix, rodriguesMatrix_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 ^ 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂) -
      Real.sin θ₁ * Real.sin θ₂) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 1 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 1 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 ^ 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂) -
      Real.sin θ₁ * Real.sin θ₂) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 * n 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 0 * n 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 1 * n 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) * hn_sq
  · simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -(n 2 ^ 2 * (1 - Real.cos θ₁) * (1 - Real.cos θ₂) -
      Real.sin θ₁ * Real.sin θ₂) * hn_sq

/-- Inverse law `R(n, -θ) = (R(n, θ))⁻¹` for unit axes `n`. -/
theorem rodriguesMatrix_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodriguesMatrix n (-θ) = (rodriguesMatrix n θ)⁻¹ := by
  have h1 : rodriguesMatrix n θ * rodriguesMatrix n (-θ) = 1 := by
    rw [← rodriguesMatrix_add hn, add_neg_cancel, rodriguesMatrix_zero]
  exact (Matrix.inv_eq_right_inv h1).symm

/-- For every unit axis `n` and angle `θ : ℝ`, `rodriguesMatrix n θ ∈ SO(3)`. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodriguesMatrix n θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hn2_sq : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have hn2_cube : n 2 ^ 3 = n 2 * (1 - n 0 ^ 2 - n 1 ^ 2) := by
    linear_combination n 2 * hn2_sq
  have hn2_fourth : n 2 ^ 4 = (1 - n 0 ^ 2 - n 1 ^ 2) ^ 2 := by
    linear_combination (n 2 ^ 2 + 1 - n 0 ^ 2 - n 1 ^ 2) * hn2_sq
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  rw [rodriguesMatrix_eq_matrix, Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
        ring_nf
        try rw [hn2_fourth]
        try rw [hn2_cube]
        try rw [hn2_sq]
        rw [hsin_sq]
        ring
  · simp [Matrix.det_fin_three]
    ring_nf
    rw [hn2_fourth, hn2_sq, hsin_sq]
    ring

end RodriguesFormula

/-! ### 4. Fractional powers of $A(\hat{n}, \pi/2)$ for $0 \le \alpha \le 1$ (Theorem 2.6) -/

section FractionalPowerPiHalf

private noncomputable def rotPiHalfResolventNumer (n : Fin 3 → ℝ) (lam : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![n 0 ^ 2 * lam * (lam - 1) + 1 + lam,
     n 0 * n 1 * lam * (lam - 1) - n 2 * lam * (1 + lam),
     n 0 * n 2 * lam * (lam - 1) + n 1 * lam * (1 + lam);
     n 0 * n 1 * lam * (lam - 1) + n 2 * lam * (1 + lam),
     n 1 ^ 2 * lam * (lam - 1) + 1 + lam,
     n 1 * n 2 * lam * (lam - 1) - n 0 * lam * (1 + lam);
     n 0 * n 2 * lam * (lam - 1) - n 1 * lam * (1 + lam),
     n 1 * n 2 * lam * (lam - 1) + n 0 * lam * (1 + lam),
     n 2 ^ 2 * lam * (lam - 1) + 1 + lam]

private lemma add_smul_rotPiHalfMatrix_mul_numer {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + rotPiHalfMatrix n) * rotPiHalfResolventNumer n lam =
      ((lam + 1) * (lam ^ 2 + 1)) • rotPiHalfMatrix n := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 0 ^ 2 * lam * (lam - 1) - lam * (lam + 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 0 * n 1 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 0 * n 2 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 0 * n 1 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 1 ^ 2 * lam * (lam - 1) - lam * (lam + 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 1 * n 2 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 0 * n 2 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 1 * n 2 * lam * (lam - 1)) * hn_sq
  · simp [rotPiHalfMatrix, rotPiHalfResolventNumer, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (n 2 ^ 2 * lam * (lam - 1) - lam * (lam + 1)) * hn_sq

private lemma rotPiHalfMatrix_mul_add_smul_inv_eq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    let A_C : Matrix (Fin 3) (Fin 3) ℂ := (rotPiHalfMatrix n).map Complex.ofReal
    A_C * ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A_C)⁻¹ =
      (((lam + 1) * (lam ^ 2 + 1))⁻¹ • rotPiHalfResolventNumer n lam).map Complex.ofReal := by
  intro A_C
  have hunit : IsUnit ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A_C) :=
    (rotPiHalfMatrix_hasNoNonposRealEigenvalues hn).add_ofReal_isUnit hlam.le
  have hcomm : Commute A_C ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A_C) :=
    ((Commute.one_right A_C).smul_right (lam : ℂ)).add_right (Commute.refl A_C)
  have hdenom_ne : (lam + 1) * (lam ^ 2 + 1) ≠ 0 := by positivity
  have hid_C : ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + A_C) *
      ((((lam + 1) * (lam ^ 2 + 1))⁻¹ • rotPiHalfResolventNumer n lam).map Complex.ofReal) =
      A_C := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
      (add_smul_rotPiHalfMatrix_mul_numer hn lam)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, A_C, smul_eq_mul] at hij ⊢
    have hij_C := congrArg Complex.ofReal hij
    push_cast at hij_C ⊢
    have hdenom_C : ((lam : ℂ) + 1) * ((lam : ℂ) ^ 2 + 1) ≠ 0 := by
      have h' : (((lam + 1) * (lam ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_ne
      simpa using h'
    calc ∑ x : Fin 3,
          ((lam : ℂ) * (if i = x then 1 else 0) + (rotPiHalfMatrix n i x : ℂ)) *
            (((lam + 1 : ℂ) * ((lam : ℂ) ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam x j : ℂ)) =
        (((lam + 1 : ℂ) * ((lam : ℂ) ^ 2 + 1))⁻¹) *
          ∑ x : Fin 3,
            ((lam : ℂ) * (if i = x then 1 else 0) + (rotPiHalfMatrix n i x : ℂ)) *
              (rotPiHalfResolventNumer n lam x j : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (((lam + 1 : ℂ) * ((lam : ℂ) ^ 2 + 1))⁻¹) *
            (((lam + 1 : ℂ) * ((lam : ℂ) ^ 2 + 1)) * (rotPiHalfMatrix n i j : ℂ)) := by
          congr 1
          convert hij_C using 2
          split_ifs <;> simp
      _ = (rotPiHalfMatrix n i j : ℂ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hdenom_C, one_mul]
  obtain ⟨u, hu⟩ := hunit
  rw [← hu]
  have hcomm_u : Commute A_C (u : Matrix (Fin 3) (Fin 3) ℂ) := by rwa [hu]
  calc A_C * ((u : Matrix (Fin 3) (Fin 3) ℂ)⁻¹) =
        A_C * ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [Matrix.coe_units_inv]
    _ = ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) * A_C :=
          (hcomm_u.units_inv_right).eq
    _ = ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) *
          ((u : Matrix (Fin 3) (Fin 3) ℂ) *
            (((lam + 1) * (lam ^ 2 + 1))⁻¹ •
              rotPiHalfResolventNumer n lam).map Complex.ofReal) := by
          rw [hu, hid_C]
    _ = (((u⁻¹ * u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ)) *
          (((lam + 1) * (lam ^ 2 + 1))⁻¹ • rotPiHalfResolventNumer n lam).map Complex.ofReal := by
          rw [← Matrix.mul_assoc, Units.val_mul]
    _ = (((lam + 1) * (lam ^ 2 + 1))⁻¹ • rotPiHalfResolventNumer n lam).map Complex.ofReal := by
          rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma partial_fraction_basis_integrals {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) / (lam + 1)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) / (1 + lam ^ 2)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun lam : ℝ ↦ lam ^ α / (1 + lam ^ 2)) (Set.Ioi (0 : ℝ)) ∧
    (Real.sin (α * Real.pi) / Real.pi) *
        (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (lam + 1)) = 1 ∧
    (Real.sin (α * Real.pi) / Real.pi) *
        (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (1 + lam ^ 2)) =
      Real.cos (α * Real.pi / 2) ∧
    (Real.sin (α * Real.pi) / Real.pi) *
        (∫ lam in Set.Ioi (0 : ℝ), lam ^ α / (1 + lam ^ 2)) =
      Real.sin (α * Real.pi / 2) := by
  have hint1 : IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) / (lam + 1)) (Set.Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_div_add α 1 hα₀ hα₁ zero_lt_one
  have hint2 : IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) / (1 + lam ^ 2)) (Set.Ioi (0 : ℝ)) := by
    refine (TauCeti.integrableOn_rpow_div_sq_add_sq hα₀ (by linarith : α < 2) one_ne_zero).congr_fun
      (fun lam _ ↦ ?_) measurableSet_Ioi
    ring
  have hint3 : IntegrableOn (fun lam : ℝ ↦ lam ^ α / (1 + lam ^ 2)) (Set.Ioi (0 : ℝ)) := by
    refine (TauCeti.integrableOn_rpow_div_sq_add_sq (by linarith : 0 < α + 1)
      (by linarith : α + 1 < 2) one_ne_zero).congr_fun (fun lam _ ↦ ?_) measurableSet_Ioi
    simp only [one_pow, add_comm, add_sub_cancel_right]
  have hval1 : ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (lam + 1) =
      Real.pi / Real.sin (Real.pi * α) := by
    simpa using TauCeti.integral_rpow_div_add α 1 hα₀ hα₁ zero_lt_one
  have hval2 : ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (1 + lam ^ 2) =
      Real.pi / (2 * Real.sin (Real.pi * α / 2)) :=
    TauCeti.integral_rpow_div_one_add_sq hα₀ (by linarith : α < 2)
  have hval3 : ∫ lam in Set.Ioi (0 : ℝ), lam ^ α / (1 + lam ^ 2) =
      Real.pi / (2 * Real.cos (Real.pi * α / 2)) := by
    have hraw := TauCeti.integral_rpow_div_one_add_sq (by linarith : 0 < α + 1)
      (by linarith : α + 1 < 2)
    have hsin_shift : Real.sin (Real.pi * (α + 1) / 2) = Real.cos (Real.pi * α / 2) := by
      have harg : Real.pi * (α + 1) / 2 = Real.pi * α / 2 + Real.pi / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two]
    simpa [hsin_shift] using hraw
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul_comm1 : Real.pi * α = α * Real.pi := mul_comm _ _
  have hmul_comm2 : Real.pi * α / 2 = α * Real.pi / 2 := by ring
  have hsin_half_ne : Real.sin (α * Real.pi / 2) ≠ 0 := by
    refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    nlinarith [Real.pi_pos]
  have hcos_half_ne : Real.cos (α * Real.pi / 2) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hdouble : Real.sin (α * Real.pi) =
      2 * Real.sin (α * Real.pi / 2) * Real.cos (α * Real.pi / 2) := by
    have harg : α * Real.pi = 2 * (α * Real.pi / 2) := by ring
    conv_lhs => rw [harg]
    rw [Real.sin_two_mul]
  refine ⟨hint1, hint2, hint3, ?_, ?_, ?_⟩
  · rw [hval1, hmul_comm1, hdouble]
    field_simp [hpi_ne, hsin_half_ne, hcos_half_ne]
  · rw [hval2, hdouble, hmul_comm2]
    field_simp [hpi_ne, hsin_half_ne]
  · rw [hval3, hdouble, hmul_comm2]
    field_simp [hpi_ne, hcos_half_ne]

/-- **Theorem 2.6** (`` of `arXiv:2107.04149`): for any unit axis
`n = (n₁, n₂, n₃)` and `0 ≤ α ≤ 1`, the fractional power `A^α(n, π/2)` equals the Rodrigues
rotation matrix at angle `α π / 2`. -/
theorem realMatrixRpow_rotPiHalfMatrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    realMatrixRpow (rotPiHalfMatrix n) α =
      !![n 0 ^ 2 * (1 - Real.cos (α * Real.pi / 2)) + Real.cos (α * Real.pi / 2),
         n 0 * n 1 * (1 - Real.cos (α * Real.pi / 2)) - n 2 * Real.sin (α * Real.pi / 2),
         n 0 * n 2 * (1 - Real.cos (α * Real.pi / 2)) + n 1 * Real.sin (α * Real.pi / 2);
         n 0 * n 1 * (1 - Real.cos (α * Real.pi / 2)) + n 2 * Real.sin (α * Real.pi / 2),
         n 1 ^ 2 * (1 - Real.cos (α * Real.pi / 2)) + Real.cos (α * Real.pi / 2),
         n 1 * n 2 * (1 - Real.cos (α * Real.pi / 2)) - n 0 * Real.sin (α * Real.pi / 2);
         n 0 * n 2 * (1 - Real.cos (α * Real.pi / 2)) - n 1 * Real.sin (α * Real.pi / 2),
         n 1 * n 2 * (1 - Real.cos (α * Real.pi / 2)) + n 0 * Real.sin (α * Real.pi / 2),
         n 2 ^ 2 * (1 - Real.cos (α * Real.pi / 2)) + Real.cos (α * Real.pi / 2)] := by
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · rw [realMatrixRpow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt1
  · rw [realMatrixRpow_def, complexMatrixRpow_one
      (rotPiHalfMatrix_hasNoNonposRealEigenvalues hn).isUnit]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotPiHalfMatrix, sq]
  obtain ⟨hint1, hint2, hint3, heval1, heval2, heval3⟩ :=
    partial_fraction_basis_integrals hα_pos hα_lt1
  have hA_slit := rotPiHalfMatrix_hasNoNonposRealEigenvalues hn
  ext i j
  rw [realMatrixRpow_def, Matrix.map_apply,
    balakrishnan_integral_entry hA_slit hα_pos hα_lt1 i j, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hreal_entry :
      (∫ lam in Set.Ioi (0 : ℝ),
        ((lam ^ (α - 1) : ℝ) : ℂ) *
          ((rotPiHalfMatrix n).map Complex.ofReal *
            ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
              (rotPiHalfMatrix n).map Complex.ofReal)⁻¹) i j).re =
      ∫ lam in Set.Ioi (0 : ℝ),
        lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j) := by
    have hcongr : EqOn
        (fun lam : ℝ ↦
          ((lam ^ (α - 1) : ℝ) : ℂ) *
            ((rotPiHalfMatrix n).map Complex.ofReal *
              ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
                (rotPiHalfMatrix n).map Complex.ofReal)⁻¹) i j)
        (fun lam : ℝ ↦
          ((lam ^ (α - 1) *
            (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := by
      intro lam hlam
      dsimp only
      rw [rotPiHalfMatrix_mul_add_smul_inv_eq hn hlam]
      simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint_C : Integrable (fun lam : ℝ ↦
        ((lam ^ (α - 1) *
          (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hdom : IntegrableOn (fun lam : ℝ ↦
          (1 : ℝ) * (lam ^ (α - 1) / (1 + lam ^ 2)) +
          (2 : ℝ) * (lam ^ α / (1 + lam ^ 2))) (Set.Ioi (0 : ℝ)) :=
        (hint2.const_mul 1).add (hint3.const_mul 2)
      refine (hdom.mono' ?_ ?_).ofReal
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.mul
          (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)) ?_
        refine ContinuousOn.mul
          (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by
            have hx_pos : 0 < x := hx; positivity) ?_
        fin_cases i <;> fin_cases j <;> dsimp [rotPiHalfResolventNumer] <;> fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        have hlam_pos : 0 < lam := hlam
        have hdenom1 : lam + 1 ≠ 0 := by positivity
        have hdenom2 : 1 + lam ^ 2 ≠ 0 := by positivity
        have hrm : lam ^ (α - 1) * lam = lam ^ α := by
          rw [Real.rpow_sub_one hlam_pos.ne' α, div_mul_cancel₀ _ hlam_pos.ne']
        have hdenom_pos : 0 < (lam + 1) * (lam ^ 2 + 1) :=
          mul_pos (by linarith) (by positivity)
        have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hn
        have hn0 : |n 0| ≤ 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)],
           by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]⟩
        have hn1 : |n 1| ≤ 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)],
           by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)]⟩
        have hn2 : |n 2| ≤ 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)],
           by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]⟩
        have hlam_sub : |lam - 1| ≤ lam + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiag_bound : ∀ k : Fin 3,
            |n k ^ 2 * lam * (lam - 1) + 1 + lam| ≤
              lam * (lam + 1) + (1 + lam) + lam * (1 + lam) := by
          intro k
          have hnk_sq : n k ^ 2 ≤ 1 := by
            fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
          calc |n k ^ 2 * lam * (lam - 1) + 1 + lam|
              ≤ |n k ^ 2 * lam * (lam - 1)| + |1 + lam| := by
                  rw [add_assoc]; exact abs_add_le _ _
            _ = n k ^ 2 * lam * |lam - 1| + (1 + lam) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hlam_pos,
                    abs_of_pos (by linarith : 0 < 1 + lam)]
            _ ≤ 1 * lam * (lam + 1) + (1 + lam) := by gcongr
            _ ≤ lam * (lam + 1) + (1 + lam) + lam * (1 + lam) := by nlinarith
        have hoff_bound : ∀ a b c : Fin 3, ∀ sgn : ℝ, |sgn| = 1 →
            |n a * n b * lam * (lam - 1) + sgn * (n c * lam * (1 + lam))| ≤
              lam * (lam + 1) + (1 + lam) + lam * (1 + lam) := by
          intro a b c sgn hsgn
          have ha : |n a| ≤ 1 := by fin_cases a <;> assumption
          have hb : |n b| ≤ 1 := by fin_cases b <;> assumption
          have hc : |n c| ≤ 1 := by fin_cases c <;> assumption
          calc |n a * n b * lam * (lam - 1) + sgn * (n c * lam * (1 + lam))|
              ≤ |n a * n b * lam * (lam - 1)| + |sgn * (n c * lam * (1 + lam))| := abs_add_le _ _
            _ = |n a| * |n b| * lam * |lam - 1| + |n c| * lam * (1 + lam) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam_pos,
                    abs_mul, hsgn, one_mul, abs_mul, abs_mul,
                    abs_of_pos hlam_pos, abs_of_pos (by linarith : 0 < 1 + lam)]
            _ ≤ 1 * 1 * lam * (lam + 1) + 1 * lam * (1 + lam) := by gcongr
            _ ≤ lam * (lam + 1) + (1 + lam) + lam * (1 + lam) := by linarith
        have hnum_le : |(rotPiHalfResolventNumer n lam) i j| ≤
            lam * (lam + 1) + (1 + lam) + lam * (1 + lam) := by
          fin_cases i <;> fin_cases j <;> simp only [rotPiHalfResolventNumer, Matrix.of_apply]
          · exact hdiag_bound 0
          · simpa [sub_eq_add_neg, mul_assoc] using hoff_bound 0 1 2 (-1) (by norm_num)
          · simpa [mul_assoc] using hoff_bound 0 2 1 1 (by norm_num)
          · simpa [mul_assoc] using hoff_bound 0 1 2 1 (by norm_num)
          · exact hdiag_bound 1
          · simpa [sub_eq_add_neg, mul_assoc] using hoff_bound 1 2 0 (-1) (by norm_num)
          · simpa [sub_eq_add_neg, mul_assoc] using hoff_bound 0 2 1 (-1) (by norm_num)
          · simpa [mul_assoc] using hoff_bound 1 2 0 1 (by norm_num)
          · exact hdiag_bound 2
        change |lam ^ (α - 1) *
            (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j)| ≤ _
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _),
          abs_of_pos (inv_pos.mpr hdenom_pos)]
        calc lam ^ (α - 1) *
              (((lam + 1) * (lam ^ 2 + 1))⁻¹ * |(rotPiHalfResolventNumer n lam) i j|) ≤
              lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ *
                (lam * (lam + 1) + (1 + lam) + lam * (1 + lam))) := by gcongr
          _ = (1 : ℝ) * (lam ^ (α - 1) / (1 + lam ^ 2)) +
                (2 : ℝ) * (lam ^ α / (1 + lam ^ 2)) := by
              have h1 : lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (lam * (lam + 1))) =
                  lam ^ α / (1 + lam ^ 2) := by
                rw [← hrm]; field_simp [hdenom1, hdenom2]; ring
              have h2 : lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (1 + lam)) =
                  lam ^ (α - 1) / (1 + lam ^ 2) := by
                field_simp [hdenom1, hdenom2]; ring
              have h3 : lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (lam * (1 + lam))) =
                  lam ^ α / (1 + lam ^ 2) := by
                rw [← hrm]; field_simp [hdenom1, hdenom2]; ring
              calc lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ *
                    (lam * (lam + 1) + (1 + lam) + lam * (1 + lam))) =
                  lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (lam * (lam + 1))) +
                  lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (1 + lam)) +
                  lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (lam * (1 + lam))) := by ring
                _ = lam ^ α / (1 + lam ^ 2) + lam ^ (α - 1) / (1 + lam ^ 2) +
                      lam ^ α / (1 + lam ^ 2) := by rw [h1, h2, h3]
                _ = (1 : ℝ) * (lam ^ (α - 1) / (1 + lam ^ 2)) +
                      (2 : ℝ) * (lam ^ α / (1 + lam ^ 2)) := by ring
    exact (Complex.reCLM.integral_comp_comm hint_C).symm
  rw [hreal_entry]
  have hlin_comb : ∀ (c₁ c₂ c₃ : ℝ),
      (∀ lam : ℝ, 0 < lam →
        lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j) =
          c₁ * (lam ^ (α - 1) / (lam + 1)) +
          c₂ * (lam ^ (α - 1) / (1 + lam ^ 2)) +
          c₃ * (lam ^ α / (1 + lam ^ 2))) →
      (Real.sin (α * Real.pi) / Real.pi) *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * (((lam + 1) * (lam ^ 2 + 1))⁻¹ * (rotPiHalfResolventNumer n lam) i j)) =
      c₁ + c₂ * Real.cos (α * Real.pi / 2) + c₃ * Real.sin (α * Real.pi / 2) := by
    intro c₁ c₂ c₃ hpt
    rw [setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ hpt lam hlam,
      integral_add (f := fun lam : ℝ ↦ c₁ * (lam ^ (α - 1) / (lam + 1)) +
        c₂ * (lam ^ (α - 1) / (1 + lam ^ 2)))
        (g := fun lam : ℝ ↦ c₃ * (lam ^ α / (1 + lam ^ 2)))
        ((hint1.const_mul c₁).add (hint2.const_mul c₂)) (hint3.const_mul c₃),
      integral_add (f := fun lam : ℝ ↦ c₁ * (lam ^ (α - 1) / (lam + 1)))
        (g := fun lam : ℝ ↦ c₂ * (lam ^ (α - 1) / (1 + lam ^ 2)))
        (hint1.const_mul c₁) (hint2.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul]
    calc (Real.sin (α * Real.pi) / Real.pi) *
          (c₁ * (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (lam + 1)) +
           c₂ * (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (1 + lam ^ 2)) +
           c₃ * (∫ lam in Set.Ioi (0 : ℝ), lam ^ α / (1 + lam ^ 2))) =
        c₁ * ((Real.sin (α * Real.pi) / Real.pi) *
            (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (lam + 1))) +
        c₂ * ((Real.sin (α * Real.pi) / Real.pi) *
            (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) / (1 + lam ^ 2))) +
        c₃ * ((Real.sin (α * Real.pi) / Real.pi) *
            (∫ lam in Set.Ioi (0 : ℝ), lam ^ α / (1 + lam ^ 2))) := by ring
      _ = c₁ + c₂ * Real.cos (α * Real.pi / 2) + c₃ * Real.sin (α * Real.pi / 2) := by
          rw [heval1, heval2, heval3]; ring
  have hpf_entry : ∀ (a b c : ℝ) {lam : ℝ}, 0 < lam →
      lam ^ (α - 1) *
          (((lam + 1) * (lam ^ 2 + 1))⁻¹ *
            (a * lam * (lam - 1) + b * (1 + lam) + c * lam * (1 + lam))) =
        a * (lam ^ (α - 1) / (lam + 1)) +
        (-a + b) * (lam ^ (α - 1) / (1 + lam ^ 2)) +
        c * (lam ^ α / (1 + lam ^ 2)) := by
    intro a b c lam hlam
    have hdenom1 : lam + 1 ≠ 0 := by positivity
    have hdenom2 : 1 + lam ^ 2 ≠ 0 := by positivity
    have hrm : lam ^ (α - 1) * lam = lam ^ α := by
      rw [Real.rpow_sub_one hlam.ne' α, div_mul_cancel₀ _ hlam.ne']
    have hpf1 : lam * (lam - 1) / ((lam + 1) * (lam ^ 2 + 1)) =
        1 / (lam + 1) - 1 / (1 + lam ^ 2) := by field_simp [hdenom1, hdenom2]; ring
    have hpf2 : (1 + lam) / ((lam + 1) * (lam ^ 2 + 1)) =
        1 / (1 + lam ^ 2) := by field_simp [hdenom1, hdenom2]; ring
    have hpf3 : lam * (1 + lam) / ((lam + 1) * (lam ^ 2 + 1)) =
        lam / (1 + lam ^ 2) := by field_simp [hdenom1, hdenom2]; ring
    calc lam ^ (α - 1) *
          (((lam + 1) * (lam ^ 2 + 1))⁻¹ *
            (a * lam * (lam - 1) + b * (1 + lam) + c * lam * (1 + lam))) =
        a * lam ^ (α - 1) * (lam * (lam - 1) / ((lam + 1) * (lam ^ 2 + 1))) +
        b * lam ^ (α - 1) * ((1 + lam) / ((lam + 1) * (lam ^ 2 + 1))) +
        c * lam ^ (α - 1) * (lam * (1 + lam) / ((lam + 1) * (lam ^ 2 + 1))) := by ring
      _ = a * lam ^ (α - 1) * (1 / (lam + 1) - 1 / (1 + lam ^ 2)) +
          b * lam ^ (α - 1) * (1 / (1 + lam ^ 2)) +
          c * (lam ^ (α - 1) * lam) / (1 + lam ^ 2) := by rw [hpf1, hpf2, hpf3]; ring
      _ = a * (lam ^ (α - 1) / (lam + 1)) +
          (-a + b) * (lam ^ (α - 1) / (1 + lam ^ 2)) +
          c * (lam ^ α / (1 + lam ^ 2)) := by rw [hrm]; ring
  fin_cases i <;> fin_cases j
  · refine (hlin_comb (n 0 ^ 2) (1 - n 0 ^ 2) 0 fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, add_assoc, sub_eq_neg_add] using hpf_entry (n 0 ^ 2) 1 0 hlam
  · refine (hlin_comb (n 0 * n 1) (-(n 0 * n 1)) (-n 2) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, sub_eq_add_neg] using hpf_entry (n 0 * n 1) 0 (-n 2) hlam
  · refine (hlin_comb (n 0 * n 2) (-(n 0 * n 2)) (n 1) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer] using hpf_entry (n 0 * n 2) 0 (n 1) hlam
  · refine (hlin_comb (n 0 * n 1) (-(n 0 * n 1)) (n 2) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer] using hpf_entry (n 0 * n 1) 0 (n 2) hlam
  · refine (hlin_comb (n 1 ^ 2) (1 - n 1 ^ 2) 0 fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, add_assoc, sub_eq_neg_add] using hpf_entry (n 1 ^ 2) 1 0 hlam
  · refine (hlin_comb (n 1 * n 2) (-(n 1 * n 2)) (-n 0) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, sub_eq_add_neg] using hpf_entry (n 1 * n 2) 0 (-n 0) hlam
  · refine (hlin_comb (n 0 * n 2) (-(n 0 * n 2)) (-n 1) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, sub_eq_add_neg] using hpf_entry (n 0 * n 2) 0 (-n 1) hlam
  · refine (hlin_comb (n 1 * n 2) (-(n 1 * n 2)) (n 0) fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer] using hpf_entry (n 1 * n 2) 0 (n 0) hlam
  · refine (hlin_comb (n 2 ^ 2) (1 - n 2 ^ 2) 0 fun lam hlam ↦ ?_).trans (by simp; ring)
    simpa [rotPiHalfResolventNumer, add_assoc, sub_eq_neg_add] using hpf_entry (n 2 ^ 2) 1 0 hlam

/-- **Corollary 2.7** of `arXiv:2107.04149`: for `0 ≤ α ≤ 1`, `A^α(n, π/2) = R(n, απ/2)`. -/
theorem realMatrixRpow_rotPiHalfMatrix_eq_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    realMatrixRpow (rotPiHalfMatrix n) α = rodriguesMatrix n (α * Real.pi / 2) := by
  rw [realMatrixRpow_rotPiHalfMatrix hn hα₀ hα₁, rodriguesMatrix_eq_matrix]

end FractionalPowerPiHalf

end Papers.arxiv_2107_04149
