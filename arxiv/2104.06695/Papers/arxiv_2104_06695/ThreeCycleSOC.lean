module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth and James Foster,
   "Improving Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695 (UnbalancedSDPSOC.tex), https://arxiv.org/abs/2104.06695.
   Original paper copyright (c) 2021 Frederik Geth and James Foster, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2104_06695.KimKojima
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Three-Bus Voltage Matrix, Principal-Minor SOCs, and Parameterized Kim–Kojima 3-Cycle SOCs

This module formalizes Section 3 of Geth and Foster (`arXiv:2104.06695`, `UnbalancedSDPSOC.tex`)
inside `namespace Papers.arxiv_2104_06695`, applying the complex Kim–Kojima–Yamashita relaxation
(`Papers.arxiv_2104_06695.KimKojima`) to a $3 \times 3$ Hermitian positive semidefinite lifted
voltage matrix
$$M = \begin{bmatrix}
  W_{11}^{\mathrm{re}} & W_{12}^{\mathrm{re}} + i W_{12}^{\mathrm{im}} &
    W_{13}^{\mathrm{re}} + i W_{13}^{\mathrm{im}} \\
  W_{12}^{\mathrm{re}} - i W_{12}^{\mathrm{im}} & W_{22}^{\mathrm{re}} &
    W_{23}^{\mathrm{re}} + i W_{23}^{\mathrm{im}} \\
  W_{13}^{\mathrm{re}} - i W_{13}^{\mathrm{im}} & W_{23}^{\mathrm{re}} - i W_{23}^{\mathrm{im}} &
    W_{33}^{\mathrm{re}}
\end{bmatrix} \succeq 0$$
on `Matrix (Fin 3) (Fin 3) ℂ` (using the shared definitions `voltageOuter3`, `pmSoc01`–`pmSoc12`,
`frobFormPivot0`–`frobFormPivot2`, `kimSocPivot0`–`kimSocPivot2`, and `polarDirVec` from
`Papers.arxiv_2104_06695.Defs`):

1. **Lifted 3-bus voltage matrix**: `voltageOuter3 U` is the exact rank-1 outer product
   `vecMulVec U (star U)` of a bus-voltage vector `U : Fin 3 → ℂ`, automatically Hermitian and
   positive semidefinite (`posSemidef_voltageOuter3`), matching the paper's `W`-variable
   parameterization `M 0 1 = W₁₂`, `M 0 2 = W₁₃`, `M 1 2 = W₂₃`, and real diagonal entries
   `W₁₁, W₂₂, W₃₃`.
2. **2×2 principal-minor SOC constraints** (Section 3.1,
   `\eqref{eq_pm_aabb_leq}`–`\eqref{eq_pm_ccbb_leq}`): derived directly by specializing
   `kimKojima_ineq_diag` to one-hot vectors `c = [1, 0]ᵀ` and `[0, 1]ᵀ`, yielding the three
   principal-minor rotated SOC inequalities
   $(W_{ij}^{\mathrm{re}})^2 + (W_{ij}^{\mathrm{im}})^2
     \le W_{ii}^{\mathrm{re}} W_{jj}^{\mathrm{re}}$.
3. **Parameterized Kim–Kojima 3-cycle SOC families** (Section 3.2,
   `\eqref{eq_kk_aa_relax}`–`\eqref{eq_kk_cc_relax}` and
   `\eqref{eq_kk_aa_frob}`–`\eqref{eq_kk_cc_frob}`): using the normalized complex direction vector
   `polarDirVec r θ = [1, r e^{iθ}]ᵀ` for each of the three diagonal pivots `0, 1, 2`, we prove
   all three linear Frobenius nonnegativity inequalities `\eqref{eq_kk_aa_frob}`–
   `\eqref{eq_kk_cc_frob}` (`frobFormPivot0_nonneg`–`frobFormPivot2_nonneg`) together with all
   three parameterized SOC inequalities `\eqref{eq_kk_aa_relax}`–`\eqref{eq_kk_cc_relax}`
   (`kimSocPivot0_of_posSemidef`–`kimSocPivot2_of_posSemidef`) for every positive semidefinite
   `M : Matrix (Fin 3) (Fin 3) ℂ` and arbitrary `r θ : ℝ` (as well as every 3-bus principal
   submatrix of an arbitrary $N$-bus PSD matrix in `kimSoc_submatrix3_of_posSemidef`).
4. **Conic membership and $r = 0$ reduction**: we verify that each of the three parameterized
   inequalities defines membership in `ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))`
   via `kimSocPivot0Vec`–`kimSocPivot2Vec`, and that setting `r = 0` recovers the $2 \times 2$
   principal minor SOC constraints `\eqref{eq_pm_aabb_leq}`–`\eqref{eq_pm_ccbb_leq}` both for the
   first-element-normalized parameterization (`kimSocPivot0_zero_iff_pmSoc01`–
   `kimSocPivot2_zero_iff_pmSoc02`) and for the second-element-normalized parameterization
   (`kimSoc_second_scaled_zero_iff_pmSoc`, `kimSoc_second_scaled_of_posSemidef`).
5. **Strict tightening over PM SOC**: `exists_hermitian_pmSoc_not_kimSoc` proves that the
   Kim–Kojima 3-cycle SOC family strictly tightens the $2 \times 2$ PM SOC relaxation by
   exhibiting a concrete $3 \times 3$ Hermitian matrix `M` satisfying all three PM SOCs
   `\eqref{eq_pm_aabb_leq}`–`\eqref{eq_pm_ccbb_leq}` (with equality, positive diagonals, and
   nonnegative linear Frobenius forms) while violating `\eqref{eq_kk_aa_relax}` at `r = 1, θ = 0`.

## Main declarations

- `posSemidef_voltageOuter3`, `voltageOuter3_diag_re`, `voltageOuter3_diag_im`.
- `pmSoc01_of_posSemidef`, `pmSoc02_of_posSemidef`, `pmSoc12_of_posSemidef`.
- `frobFormPivot0_nonneg`, `frobFormPivot1_nonneg`, `frobFormPivot2_nonneg`.
- `kimSocPivot0_of_posSemidef`, `kimSocPivot1_of_posSemidef`, `kimSocPivot2_of_posSemidef`,
  `kimSoc_submatrix3_of_posSemidef`.
- `kimSocPivot0_zero_iff_pmSoc01`, `kimSocPivot1_zero_iff_pmSoc01`,
  `kimSocPivot2_zero_iff_pmSoc02`, `kimSoc_second_scaled_zero_iff_pmSoc`,
  `kimSoc_second_scaled_of_posSemidef`.
- `kimSocPivot0Vec`, `kimSocPivot1Vec`, `kimSocPivot2Vec`,
  `kimSocPivot0_mem_rotatedSecondOrderCone_iff`,
  `kimSocPivot1_mem_rotatedSecondOrderCone_iff`,
  `kimSocPivot2_mem_rotatedSecondOrderCone_iff`,
  `kimSocPivot0Vec_mem_rotatedSecondOrderCone`,
  `kimSocPivot1Vec_mem_rotatedSecondOrderCone`,
  `kimSocPivot2Vec_mem_rotatedSecondOrderCone`.
- `exists_hermitian_pmSoc_not_kimSoc`.

## Source correspondence

- `UnbalancedSDPSOC.tex`, Section 3:
  - Voltage outer product (lines 402–418): `posSemidef_voltageOuter3`, `voltageOuter3_diag_re`,
    `voltageOuter3_diag_im`.
  - Section 3.1, `\eqref{eq_pm_aabb_leq}`, `\eqref{eq_pm_ccaa_leq}`, `\eqref{eq_pm_ccbb_leq}`
    (lines 438–445): `pmSoc01_of_posSemidef`, `pmSoc02_of_posSemidef`, `pmSoc12_of_posSemidef`.
  - Section 3.2, `\eqref{eq_kk_aa_relax}`, `\eqref{eq_kk_bb_relax}`, `\eqref{eq_kk_cc_relax}`
    (lines 479–500): `kimSocPivot0_of_posSemidef`, `kimSocPivot1_of_posSemidef`,
    `kimSocPivot2_of_posSemidef`.
  - Section 3.2, `\eqref{eq_kk_aa_frob}`, `\eqref{eq_kk_bb_frob}`, `\eqref{eq_kk_cc_frob}`
    (lines 502–506): `frobFormPivot0_nonneg`, `frobFormPivot1_nonneg`, `frobFormPivot2_nonneg`.
  - Section 3.2, $r = 0$ recovery remark (line 510): `kimSocPivot0_zero_iff_pmSoc01`,
    `kimSocPivot1_zero_iff_pmSoc01`, `kimSocPivot2_zero_iff_pmSoc02`,
    `kimSoc_second_scaled_zero_iff_pmSoc`, `kimSoc_second_scaled_of_posSemidef`.
  - Section 6, 3-cycle decomposition of meshed networks (lines 669–671):
    `kimSoc_submatrix3_of_posSemidef`.

## Source notes

None. Note that in `\eqref{eq_kk_bb_relax}` and `\eqref{eq_kk_cc_relax}`, the paper's off-diagonal
parameterization uses $\mathbf{c} = [1, r e^{i\theta}]^{\mathrm{T}}$ on the ordered complementary
pair $(1, 3)$ and $(1, 2)$ respectively; every sign in
`\eqref{eq_kk_aa_relax}`–`\eqref{eq_kk_cc_relax}` and
`\eqref{eq_kk_aa_frob}`–`\eqref{eq_kk_cc_frob}` matches the complex Hermitian matrix convention
$M_{ij} = W_{ij}^{\mathrm{re}} + i W_{ij}^{\mathrm{im}}$ for $i < j$ identically.
-/

public section

namespace Papers.arxiv_2104_06695

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder

section VoltageMatrix

/-- The lifted 3-bus voltage matrix `voltageOuter3 U` is Hermitian positive semidefinite. -/
theorem posSemidef_voltageOuter3 (U : Fin 3 → ℂ) : (voltageOuter3 U).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star U

/-- Diagonal entries of `voltageOuter3 U` are real and equal to `|U i|^2`. -/
theorem voltageOuter3_diag_re (U : Fin 3 → ℂ) (i : Fin 3) :
    (voltageOuter3 U i i).re = (U i).re ^ 2 + (U i).im ^ 2 := by
  simp only [voltageOuter3_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add, sq]

/-- Imaginary parts of the diagonal entries of `voltageOuter3 U` vanish. -/
theorem voltageOuter3_diag_im (U : Fin 3 → ℂ) (i : Fin 3) :
    (voltageOuter3 U i i).im = 0 := by
  simp [voltageOuter3_apply, RCLike.star_def, mul_comm]

end VoltageMatrix

section PrincipalMinorSOC

private lemma herm_entry_re_im {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i j : Fin 3) : M j i = star (M i j) := by
  simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm

private lemma herm_diag_im_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i : Fin 3) : (M i i).im = 0 := by
  have h := congrArg Complex.im (herm_entry_re_im hH i i)
  simp only [RCLike.star_def, Complex.conj_im] at h
  linarith

private lemma posSemidef_pair_normSq {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef)
    (i j : Fin 3) (hij : i ≠ j) :
    (M i j).re ^ 2 + (M i j).im ^ 2 ≤ (M i i).re * (M j j).re := by
  let c : Matrix {k : Fin 3 // k ≠ i} Unit ℂ :=
    Matrix.of fun k _ ↦ if k.1 = j then 1 else 0
  have hineq := kimKojima_ineq_diag hM i c
  have hlhs : ∑ l : Unit, Complex.normSq ((cᴴ *ᵥ fun k : {k : Fin 3 // k ≠ i} ↦ M k.1 i) l) =
      (M i j).re ^ 2 + (M i j).im ^ 2 := by
    rw [Fintype.sum_unique]
    have hmul : (cᴴ *ᵥ fun k : {k : Fin 3 // k ≠ i} ↦ M k.1 i) () = M j i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, c, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨j, hij.symm⟩]
      · simp
      · intro k _ hk
        have hkj : k.1 ≠ j := fun h ↦ hk (Subtype.ext h)
        simp [hkj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hmul, herm_entry_re_im hM.isHermitian i j, RCLike.star_def, Complex.normSq_conj,
      Complex.normSq_apply, sq, sq]
  have hrhs :
      Matrix.hermTraceInner (c * cᴴ) (M.submatrix Subtype.val Subtype.val) = (M j j).re := by
    let A : Matrix {k : Fin 3 // k ≠ i} {k : Fin 3 // k ≠ i} ℂ :=
      M.submatrix Subtype.val Subtype.val
    rw [Matrix.hermTraceInner_def, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle,
      Matrix.trace, Fintype.sum_unique]
    have hdiag : (cᴴ * A * c) () () = M j j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.submatrix_apply, c,
        Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨j, hij.symm⟩]
      · rw [Finset.sum_eq_single ⟨j, hij.symm⟩]
        · simp
        · intro k _ hk
          have hkj : k.1 ≠ j := fun h ↦ hk (Subtype.ext h)
          simp [hkj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro k _ hk
        have hkj : k.1 ≠ j := fun h ↦ hk (Subtype.ext h)
        simp [hkj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [Matrix.diag_apply]
    change ((cᴴ * A * c) () ()).re = (M j j).re
    rw [hdiag]
  rw [hlhs, hrhs] at hineq
  exact hineq

/-- Any $3 \times 3$ complex Hermitian PSD matrix satisfies `pmSoc01 M`. -/
theorem pmSoc01_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) : pmSoc01 M :=
  posSemidef_pair_normSq hM 0 1 (by decide)

/-- Any $3 \times 3$ complex Hermitian PSD matrix satisfies `pmSoc02 M`. -/
theorem pmSoc02_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) : pmSoc02 M :=
  posSemidef_pair_normSq hM 0 2 (by decide)

/-- Any $3 \times 3$ complex Hermitian PSD matrix satisfies `pmSoc12 M`. -/
theorem pmSoc12_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) : pmSoc12 M :=
  posSemidef_pair_normSq hM 1 2 (by decide)

end PrincipalMinorSOC

section ParameterizedKimSOC

private lemma herm_quadForm_2x2 {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i j : Fin 3) (r θ : ℝ) :
    let v : Fin 2 → ℂ := polarDirVec r θ
    let A : Matrix (Fin 2) (Fin 2) ℂ := M.submatrix ![i, j] ![i, j]
    (star v ⬝ᵥ (A *ᵥ v)).re =
      (M i i).re + r ^ 2 * (M j j).re +
        2 * r * (Real.cos θ * (M i j).re - Real.sin θ * (M i j).im) := by
  intro v A
  have hji := herm_entry_re_im hH i j
  have hjj_im := herm_diag_im_zero hH j
  have hcs := Real.sin_sq_add_cos_sq θ
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, v, polarDirVec_zero,
    polarDirVec_one, Matrix.cons_val_zero, Matrix.cons_val_one, A, Matrix.submatrix_apply]
  rw [hji]
  simp only [star_one, one_mul, mul_one, RCLike.star_def, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, hjj_im]
  linear_combination r ^ 2 * (M j j).re * hcs

private lemma posSemidef_partition_2x2 {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef)
    (k i j : Fin 3) :
    (hermBlockPartition (M k k).re ![M i k, M j k] (M.submatrix ![i, j] ![i, j])).PosSemidef := by
  let e : Unit ⊕ Fin 2 → Fin 3 := Sum.elim (fun _ ↦ k) ![i, j]
  have hsub : (M.submatrix e e).PosSemidef := hM.submatrix e
  have heq : M.submatrix e e =
      hermBlockPartition (M k k).re ![M i k, M j k] (M.submatrix ![i, j] ![i, j]) := by
    ext x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [Matrix.submatrix_apply, e, Sum.elim_inl, hermBlockPartition_inl_inl]
        exact Complex.ext rfl (by simp [herm_diag_im_zero hM.isHermitian k])
      | inr b =>
        rw [hermBlockPartition_inl_inr]
        fin_cases b
        · simp [Matrix.submatrix_apply, e, herm_entry_re_im hM.isHermitian i k]
        · simp [Matrix.submatrix_apply, e, herm_entry_re_im hM.isHermitian j k]
    | inr a =>
      cases y with
      | inl v =>
        rw [hermBlockPartition_inr_inl]
        fin_cases a <;> simp [Matrix.submatrix_apply, e]
      | inr b =>
        rw [hermBlockPartition_inr_inr]
        fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply, e]
  rwa [← heq]

/-- Frobenius linear inequality `0 ≤ frobFormPivot0 M r θ` for every $3 \times 3$ PSD matrix. -/
theorem frobFormPivot0_nonneg {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    0 ≤ frobFormPivot0 M r θ := by
  have hA : (M.submatrix ![1, 2] ![1, 2]).PosSemidef := hM.submatrix ![1, 2]
  have hnn :
      0 ≤ (star (polarDirVec r θ) ⬝ᵥ ((M.submatrix ![1, 2] ![1, 2]) *ᵥ polarDirVec r θ)).re :=
    (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (polarDirVec r θ))).1
  rwa [herm_quadForm_2x2 hM.isHermitian 1 2 r θ] at hnn

/-- Frobenius linear inequality `0 ≤ frobFormPivot1 M r θ` for every $3 \times 3$ PSD matrix. -/
theorem frobFormPivot1_nonneg {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    0 ≤ frobFormPivot1 M r θ := by
  have hA : (M.submatrix ![0, 2] ![0, 2]).PosSemidef := hM.submatrix ![0, 2]
  have hnn :
      0 ≤ (star (polarDirVec r θ) ⬝ᵥ ((M.submatrix ![0, 2] ![0, 2]) *ᵥ polarDirVec r θ)).re :=
    (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (polarDirVec r θ))).1
  rwa [herm_quadForm_2x2 hM.isHermitian 0 2 r θ] at hnn

/-- Frobenius linear inequality `0 ≤ frobFormPivot2 M r θ` for every $3 \times 3$ PSD matrix. -/
theorem frobFormPivot2_nonneg {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    0 ≤ frobFormPivot2 M r θ := by
  have hA : (M.submatrix ![0, 1] ![0, 1]).PosSemidef := hM.submatrix ![0, 1]
  have hnn :
      0 ≤ (star (polarDirVec r θ) ⬝ᵥ ((M.submatrix ![0, 1] ![0, 1]) *ᵥ polarDirVec r θ)).re :=
    (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (polarDirVec r θ))).1
  rwa [herm_quadForm_2x2 hM.isHermitian 0 1 r θ] at hnn

/-- Parameterized Kim–Kojima 3-cycle SOC inequality `kimSocPivot0 M r θ` for every $3 \times 3$
Hermitian positive semidefinite matrix `M` and all `r θ : ℝ`. -/
theorem kimSocPivot0_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot0 M r θ := by
  have hpart := posSemidef_partition_2x2 hM 0 1 2
  have hineq := normSq_dotProduct_le_of_posSemidef_hermBlockPartition hpart (polarDirVec r θ)
  rw [herm_quadForm_2x2 hM.isHermitian 1 2 r θ] at hineq
  have h10 := herm_entry_re_im hM.isHermitian 0 1
  have h20 := herm_entry_re_im hM.isHermitian 0 2
  have hlhs : Complex.normSq (star (polarDirVec r θ) ⬝ᵥ ![M 1 0, M 2 0]) =
      ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
        ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 := by
    simp only [Complex.normSq_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      polarDirVec_zero, polarDirVec_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
      one_mul]
    rw [h10, h20]
    simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hlhs] at hineq
  exact hineq

/-- Parameterized Kim–Kojima 3-cycle SOC inequality `kimSocPivot1 M r θ` for every $3 \times 3$
Hermitian positive semidefinite matrix `M` and all `r θ : ℝ`. -/
theorem kimSocPivot1_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot1 M r θ := by
  have hpart := posSemidef_partition_2x2 hM 1 0 2
  have hineq := normSq_dotProduct_le_of_posSemidef_hermBlockPartition hpart (polarDirVec r θ)
  rw [herm_quadForm_2x2 hM.isHermitian 0 2 r θ] at hineq
  have h21 := herm_entry_re_im hM.isHermitian 1 2
  have hlhs : Complex.normSq (star (polarDirVec r θ) ⬝ᵥ ![M 0 1, M 2 1]) =
      ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 := by
    simp only [Complex.normSq_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      polarDirVec_zero, polarDirVec_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
      one_mul]
    rw [h21]
    simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hlhs] at hineq
  exact hineq

/-- Parameterized Kim–Kojima 3-cycle SOC inequality `kimSocPivot2 M r θ` for every $3 \times 3$
Hermitian positive semidefinite matrix `M` and all `r θ : ℝ`. -/
theorem kimSocPivot2_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot2 M r θ := by
  have hpart := posSemidef_partition_2x2 hM 2 0 1
  have hineq := normSq_dotProduct_le_of_posSemidef_hermBlockPartition hpart (polarDirVec r θ)
  rw [herm_quadForm_2x2 hM.isHermitian 0 1 r θ] at hineq
  have hlhs : Complex.normSq (star (polarDirVec r θ) ⬝ᵥ ![M 0 2, M 1 2]) =
      ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 := by
    simp only [Complex.normSq_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      polarDirVec_zero, polarDirVec_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
      one_mul]
    simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hlhs] at hineq
  exact hineq

/-- For any positive semidefinite matrix `M : Matrix ι ι ℂ` and any 3-cycle triple `i j k : ι`,
the $3 \times 3$ principal submatrix `M.submatrix ![i, j, k] ![i, j, k]` satisfies all three
principal-minor SOCs, all three linear Frobenius bounds, and all three parameterized Kim–Kojima
3-cycle SOC inequalities. -/
theorem kimSoc_submatrix3_of_posSemidef {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (i j k : ι) (r θ : ℝ) :
    let S := M.submatrix ![i, j, k] ![i, j, k]
    pmSoc01 S ∧ pmSoc02 S ∧ pmSoc12 S ∧
      0 ≤ frobFormPivot0 S r θ ∧ 0 ≤ frobFormPivot1 S r θ ∧ 0 ≤ frobFormPivot2 S r θ ∧
      kimSocPivot0 S r θ ∧ kimSocPivot1 S r θ ∧ kimSocPivot2 S r θ := by
  intro S
  have hS : S.PosSemidef := hM.submatrix ![i, j, k]
  exact ⟨pmSoc01_of_posSemidef hS, pmSoc02_of_posSemidef hS, pmSoc12_of_posSemidef hS,
    frobFormPivot0_nonneg hS r θ, frobFormPivot1_nonneg hS r θ, frobFormPivot2_nonneg hS r θ,
    kimSocPivot0_of_posSemidef hS r θ, kimSocPivot1_of_posSemidef hS r θ,
    kimSocPivot2_of_posSemidef hS r θ⟩

/-- Setting `r = 0` in `kimSocPivot0 M r θ` recovers `pmSoc01 M`. -/
theorem kimSocPivot0_zero_iff_pmSoc01 (M : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    kimSocPivot0 M 0 θ ↔ pmSoc01 M := by
  simp [kimSocPivot0_def, frobFormPivot0_def, pmSoc01_def]

/-- Setting `r = 0` in `kimSocPivot1 M r θ` recovers `pmSoc01 M`. -/
theorem kimSocPivot1_zero_iff_pmSoc01 (M : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    kimSocPivot1 M 0 θ ↔ pmSoc01 M := by
  simp [kimSocPivot1_def, frobFormPivot1_def, pmSoc01_def, mul_comm]

/-- Setting `r = 0` in `kimSocPivot2 M r θ` recovers `pmSoc02 M`. -/
theorem kimSocPivot2_zero_iff_pmSoc02 (M : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    kimSocPivot2 M 0 θ ↔ pmSoc02 M := by
  simp [kimSocPivot2_def, frobFormPivot2_def, pmSoc02_def, mul_comm]

/-- Evaluating the second-element-normalized Kim–Kojima 3-cycle SOC inequalities (with direction
`c₂(r, θ) = [r e^{iθ}, 1]ᵀ`) at `r = 0` recovers `pmSoc02 M` (pivot 0) and `pmSoc12 M`
(pivots 1 and 2) (`UnbalancedSDPSOC.tex`, line 510). -/
theorem kimSoc_second_scaled_zero_iff_pmSoc {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian) (θ : ℝ) :
    let c₂ : ℝ → ℝ → Fin 2 → ℂ := fun r θ ↦ ![⟨r * Real.cos θ, r * Real.sin θ⟩, 1]
    (Complex.normSq (star (c₂ 0 θ) ⬝ᵥ ![M 1 0, M 2 0]) ≤
        (M 0 0).re * (star (c₂ 0 θ) ⬝ᵥ ((M.submatrix ![1, 2] ![1, 2]) *ᵥ c₂ 0 θ)).re ↔
      pmSoc02 M) ∧
    (Complex.normSq (star (c₂ 0 θ) ⬝ᵥ ![M 0 1, M 2 1]) ≤
        (M 1 1).re * (star (c₂ 0 θ) ⬝ᵥ ((M.submatrix ![0, 2] ![0, 2]) *ᵥ c₂ 0 θ)).re ↔
      pmSoc12 M) ∧
    (Complex.normSq (star (c₂ 0 θ) ⬝ᵥ ![M 0 2, M 1 2]) ≤
        (M 2 2).re * (star (c₂ 0 θ) ⬝ᵥ ((M.submatrix ![0, 1] ![0, 1]) *ᵥ c₂ 0 θ)).re ↔
      pmSoc12 M) := by
  intro c₂
  have hc0 : c₂ 0 θ = ![0, 1] := by
    ext i
    fin_cases i
    · simp [c₂]; rfl
    · simp [c₂]
  have h20 : M 2 0 = star (M 0 2) := herm_entry_re_im hH 0 2
  have h21 : M 2 1 = star (M 1 2) := herm_entry_re_im hH 1 2
  rw [hc0]
  refine ⟨?_, ?_, ?_⟩
  · simp [pmSoc02_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h20,
      Complex.normSq_apply, sq]
  · simp [pmSoc12_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h21,
      Complex.normSq_apply, sq]
  · simp [pmSoc12_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.normSq_apply, sq, mul_comm]

/-- For any $3 \times 3$ PSD matrix `M`, the Kim–Kojima 3-cycle SOC inequalities with
second-element-normalized direction `c₂(r, θ) = [r e^{iθ}, 1]ᵀ` hold across all three pivots
(`UnbalancedSDPSOC.tex`, line 510). -/
theorem kimSoc_second_scaled_of_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (r θ : ℝ) :
    let c₂ : ℝ → ℝ → Fin 2 → ℂ := fun r θ ↦ ![⟨r * Real.cos θ, r * Real.sin θ⟩, 1]
    Complex.normSq (star (c₂ r θ) ⬝ᵥ ![M 1 0, M 2 0]) ≤
        (M 0 0).re * (star (c₂ r θ) ⬝ᵥ ((M.submatrix ![1, 2] ![1, 2]) *ᵥ c₂ r θ)).re ∧
      Complex.normSq (star (c₂ r θ) ⬝ᵥ ![M 0 1, M 2 1]) ≤
        (M 1 1).re * (star (c₂ r θ) ⬝ᵥ ((M.submatrix ![0, 2] ![0, 2]) *ᵥ c₂ r θ)).re ∧
      Complex.normSq (star (c₂ r θ) ⬝ᵥ ![M 0 2, M 1 2]) ≤
        (M 2 2).re * (star (c₂ r θ) ⬝ᵥ ((M.submatrix ![0, 1] ![0, 1]) *ᵥ c₂ r θ)).re :=
  ⟨normSq_dotProduct_le_of_posSemidef_hermBlockPartition (posSemidef_partition_2x2 hM 0 1 2) _,
   normSq_dotProduct_le_of_posSemidef_hermBlockPartition (posSemidef_partition_2x2 hM 1 0 2) _,
   normSq_dotProduct_le_of_posSemidef_hermBlockPartition (posSemidef_partition_2x2 hM 2 0 1) _⟩

/-- Rotated SOC vector for pivot 0. -/
@[expose] noncomputable def kimSocPivot0Vec (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 ((M 0 0).re, frobFormPivot0 M r θ / 2),
      WithLp.toLp 2
        ![(M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im,
          (M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re])

lemma kimSocPivot0Vec_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot0Vec M r θ =
      WithLp.toLp 2
        (WithLp.toLp 2 ((M 0 0).re, frobFormPivot0 M r θ / 2),
          WithLp.toLp 2
            ![(M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im,
              (M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re]) := rfl

/-- Rotated SOC vector for pivot 1. -/
@[expose] noncomputable def kimSocPivot1Vec (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 ((M 1 1).re, frobFormPivot1 M r θ / 2),
      WithLp.toLp 2
        ![(M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im,
          (M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re])

lemma kimSocPivot1Vec_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot1Vec M r θ =
      WithLp.toLp 2
        (WithLp.toLp 2 ((M 1 1).re, frobFormPivot1 M r θ / 2),
          WithLp.toLp 2
            ![(M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im,
              (M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re]) := rfl

/-- Rotated SOC vector for pivot 2. -/
@[expose] noncomputable def kimSocPivot2Vec (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 ((M 2 2).re, frobFormPivot2 M r θ / 2),
      WithLp.toLp 2
        ![(M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im,
          (M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re])

lemma kimSocPivot2Vec_def (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot2Vec M r θ =
      WithLp.toLp 2
        (WithLp.toLp 2 ((M 2 2).re, frobFormPivot2 M r θ / 2),
          WithLp.toLp 2
            ![(M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im,
              (M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re]) := rfl

/-- Rotated second-order cone membership characterization for pivot 0. -/
theorem kimSocPivot0_mem_rotatedSecondOrderCone_iff (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot0Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ (M 0 0).re ∧ 0 ≤ frobFormPivot0 M r θ ∧ kimSocPivot0 M r θ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, kimSocPivot0_def]
  have hnorm : ‖(kimSocPivot0Vec M r θ).snd‖ ^ 2 =
      ((M 0 1).re + r * Real.cos θ * (M 0 2).re - r * Real.sin θ * (M 0 2).im) ^ 2 +
        ((M 0 1).im + r * Real.cos θ * (M 0 2).im + r * Real.sin θ * (M 0 2).re) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [kimSocPivot0Vec_def, Fin.sum_univ_two]
  have hfst : (kimSocPivot0Vec M r θ).fst.fst = (M 0 0).re := rfl
  have hsnd : (kimSocPivot0Vec M r θ).fst.snd = frobFormPivot0 M r θ / 2 := rfl
  rw [hnorm, hfst, hsnd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Rotated second-order cone membership characterization for pivot 1. -/
theorem kimSocPivot1_mem_rotatedSecondOrderCone_iff (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot1Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ (M 1 1).re ∧ 0 ≤ frobFormPivot1 M r θ ∧ kimSocPivot1 M r θ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, kimSocPivot1_def]
  have hnorm : ‖(kimSocPivot1Vec M r θ).snd‖ ^ 2 =
      ((M 0 1).re + r * Real.cos θ * (M 1 2).re - r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 1).im - r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [kimSocPivot1Vec_def, Fin.sum_univ_two]
  have hfst : (kimSocPivot1Vec M r θ).fst.fst = (M 1 1).re := rfl
  have hsnd : (kimSocPivot1Vec M r θ).fst.snd = frobFormPivot1 M r θ / 2 := rfl
  rw [hnorm, hfst, hsnd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Rotated second-order cone membership characterization for pivot 2. -/
theorem kimSocPivot2_mem_rotatedSecondOrderCone_iff (M : Matrix (Fin 3) (Fin 3) ℂ) (r θ : ℝ) :
    kimSocPivot2Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ (M 2 2).re ∧ 0 ≤ frobFormPivot2 M r θ ∧ kimSocPivot2 M r θ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, kimSocPivot2_def]
  have hnorm : ‖(kimSocPivot2Vec M r θ).snd‖ ^ 2 =
      ((M 0 2).re + r * Real.cos θ * (M 1 2).re + r * Real.sin θ * (M 1 2).im) ^ 2 +
        ((M 0 2).im + r * Real.cos θ * (M 1 2).im - r * Real.sin θ * (M 1 2).re) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [kimSocPivot2Vec_def, Fin.sum_univ_two]
  have hfst : (kimSocPivot2Vec M r θ).fst.fst = (M 2 2).re := rfl
  have hsnd : (kimSocPivot2Vec M r θ).fst.snd = frobFormPivot2 M r θ / 2 := rfl
  rw [hnorm, hfst, hsnd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Every $3 \times 3$ PSD matrix maps into `ProperCone.rotatedSecondOrderCone` via
`kimSocPivot0Vec`. -/
theorem kimSocPivot0Vec_mem_rotatedSecondOrderCone {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot0Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
  (kimSocPivot0_mem_rotatedSecondOrderCone_iff M r θ).mpr
    ⟨(RCLike.nonneg_iff.mp (hM.diag_nonneg (i := 0))).1, frobFormPivot0_nonneg hM r θ,
      kimSocPivot0_of_posSemidef hM r θ⟩

/-- Every $3 \times 3$ PSD matrix maps into `ProperCone.rotatedSecondOrderCone` via
`kimSocPivot1Vec`. -/
theorem kimSocPivot1Vec_mem_rotatedSecondOrderCone {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot1Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
  (kimSocPivot1_mem_rotatedSecondOrderCone_iff M r θ).mpr
    ⟨(RCLike.nonneg_iff.mp (hM.diag_nonneg (i := 1))).1, frobFormPivot1_nonneg hM r θ,
      kimSocPivot1_of_posSemidef hM r θ⟩

/-- Every $3 \times 3$ PSD matrix maps into `ProperCone.rotatedSecondOrderCone` via
`kimSocPivot2Vec`. -/
theorem kimSocPivot2Vec_mem_rotatedSecondOrderCone {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (r θ : ℝ) :
    kimSocPivot2Vec M r θ ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) :=
  (kimSocPivot2_mem_rotatedSecondOrderCone_iff M r θ).mpr
    ⟨(RCLike.nonneg_iff.mp (hM.diag_nonneg (i := 2))).1, frobFormPivot2_nonneg hM r θ,
      kimSocPivot2_of_posSemidef hM r θ⟩

/-- Strict tightening over $2 \times 2$ PM SOCs: there exists a $3 \times 3$ Hermitian matrix with
strictly positive diagonal entries satisfying all three $2 \times 2$ principal minor SOCs (with
equality) and all three linear Frobenius bounds at `r = 1, θ = 0`, yet violating `kimSocPivot0`
at `r = 1, θ = 0`. -/
theorem exists_hermitian_pmSoc_not_kimSoc :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.IsHermitian ∧ (∀ i, 0 < (M i i).re) ∧
        pmSoc01 M ∧ pmSoc02 M ∧ pmSoc12 M ∧
        0 ≤ frobFormPivot0 M 1 0 ∧ 0 ≤ frobFormPivot1 M 1 0 ∧ 0 ≤ frobFormPivot2 M 1 0 ∧
        ¬ kimSocPivot0 M 1 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = j then (1 : ℂ)
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (-1 : ℂ)
    else (1 : ℂ)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply]
  · intro i
    fin_cases i <;> simp [M]
  · simp [pmSoc01_def, M]
  · simp [pmSoc02_def, M]
  · simp [pmSoc12_def, M]
  · simp [frobFormPivot0_def, M]; norm_num
  · simp [frobFormPivot1_def, M]; norm_num
  · simp [frobFormPivot2_def, M]; norm_num
  · simp [kimSocPivot0_def, frobFormPivot0_def, M]
    norm_num

end ParameterizedKimSOC

end Papers.arxiv_2104_06695
