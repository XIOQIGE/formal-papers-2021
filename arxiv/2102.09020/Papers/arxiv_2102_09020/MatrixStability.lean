module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Matrix Stability for Symmetric-Laplacian Linear Flocks and Tridiagonal Continuants

Formalization of Section 3 (weighted matrix stability and second-order damped block stability) and
Proposition 4.4 (tridiagonal continuant determinant) of R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`,
`Symm-Lapl-distinct-Gs-Body.tex`), including compiling
counterexamples to the unamended source statements and their sharp repaired forms.

## Main declarations

- **Left-half-plane stability of `G * M`**:
  - Counterexamples:
    `Papers.arxiv_2102_09020.exists_posDef_diagonalizable_lhp_mul_eigenvalue_pos`,
    `Papers.arxiv_2102_09020.exists_diagPosDef_diagonalizable_lhp_mul_eigenvalue_re_pos`.
  - Repaired theorems:
    `Papers.arxiv_2102_09020.eigenvalue_real_nonpos_of_posDef_negPosSemidef_of_mulVec`,
    `Papers.arxiv_2102_09020.eigenvalue_real_nonpos_of_posDef_negPosSemidef`,
    `Papers.arxiv_2102_09020.eigenvalue_re_nonpos_of_posDef_isDissipative_of_mulVec`,
    `Papers.arxiv_2102_09020.eigenvalue_re_nonpos_of_posDef_isDissipative`.
- **Second-order damped block matrices `[[0, I], [G * L, α • (G * L)]]`**:
  - Counterexamples:
    `Papers.arxiv_2102_09020.exists_rowSumZero_diagonalizable_lhp_diagPos_pencil_unstable`,
    `Papers.arxiv_2102_09020.not_rootMultiplicity_two_zero_of_symm_zero_and_neg_one`.
  - Block operator & API: `Papers.arxiv_2102_09020.dampedSecondOrderBlock`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_def`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_apply_inl_inl`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_apply_inl_inr`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_apply_inr_inl`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_apply_inr_inr`,
    `Papers.arxiv_2102_09020.trace_dampedSecondOrderBlock`.
  - Spectral stability & commutation:
    `Papers.arxiv_2102_09020.exists_sim_diagonal_of_posDef_isSymm`,
    `Papers.arxiv_2102_09020.exists_sim_diagonal_nonpos_of_posDef_negPosSemidef`,
    `Papers.arxiv_2102_09020.charpoly_dampedSecondOrderBlock_eq_prod`,
    `Papers.arxiv_2102_09020.re_nonpos_of_isRoot_dampedSecondOrderBlock`,
    `Papers.arxiv_2102_09020.re_eq_zero_iff_eq_zero_of_isRoot_dampedSecondOrderBlock`,
    `Papers.arxiv_2102_09020.rootMultiplicity_zero_dampedSecondOrderBlock`,
    `Papers.arxiv_2102_09020.dampedSecondOrderBlock_stable_of_ker_finrank_one`,
    `Papers.arxiv_2102_09020.exists_dampedSecondOrderBlock_stable_fin_two`,
    `Papers.arxiv_2102_09020.commute_mul_smul_mul`.
- **Tridiagonal continuant determinant**:
  - Counterexample: `Papers.arxiv_2102_09020.literalProp44_finTwo_ne`.
  - Definition & determinant: `Papers.arxiv_2102_09020.tridiagonalContinuant`,
    `Papers.arxiv_2102_09020.tridiagonalContinuant_def`,
    `Papers.arxiv_2102_09020.tridiagonalContinuant_apply`,
    `Papers.arxiv_2102_09020.det_tridiagonalContinuant`.

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`):
- `\label{symlap!prop_Mstab_GMStab}` (lines 609–635):
  `Papers.arxiv_2102_09020.exists_posDef_diagonalizable_lhp_mul_eigenvalue_pos`,
  `Papers.arxiv_2102_09020.exists_diagPosDef_diagonalizable_lhp_mul_eigenvalue_re_pos`,
  `Papers.arxiv_2102_09020.eigenvalue_real_nonpos_of_posDef_negPosSemidef_of_mulVec`,
  `Papers.arxiv_2102_09020.eigenvalue_real_nonpos_of_posDef_negPosSemidef`,
  `Papers.arxiv_2102_09020.eigenvalue_re_nonpos_of_posDef_isDissipative_of_mulVec`,
  `Papers.arxiv_2102_09020.eigenvalue_re_nonpos_of_posDef_isDissipative`.
- `\label{symlap!thm_LvLx_stable}` and Remark (lines 639–700):
  `Papers.arxiv_2102_09020.exists_rowSumZero_diagonalizable_lhp_diagPos_pencil_unstable`,
  `Papers.arxiv_2102_09020.not_rootMultiplicity_two_zero_of_symm_zero_and_neg_one`,
  `Papers.arxiv_2102_09020.dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.exists_sim_diagonal_of_posDef_isSymm`,
  `Papers.arxiv_2102_09020.exists_sim_diagonal_nonpos_of_posDef_negPosSemidef`,
  `Papers.arxiv_2102_09020.charpoly_dampedSecondOrderBlock_eq_prod`,
  `Papers.arxiv_2102_09020.re_nonpos_of_isRoot_dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.re_eq_zero_iff_eq_zero_of_isRoot_dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.rootMultiplicity_zero_dampedSecondOrderBlock`,
  `Papers.arxiv_2102_09020.dampedSecondOrderBlock_stable_of_ker_finrank_one`,
  `Papers.arxiv_2102_09020.exists_dampedSecondOrderBlock_stable_fin_two`,
  `Papers.arxiv_2102_09020.commute_mul_smul_mul`.
- `\label{prop_trimat_det}` (lines 962–1008):
  `Papers.arxiv_2102_09020.literalProp44_finTwo_ne`,
  `Papers.arxiv_2102_09020.tridiagonalContinuant`,
  `Papers.arxiv_2102_09020.det_tridiagonalContinuant`.

## Formalization Notes

1. `\label{symlap!prop_Mstab_GMStab}` (`arXiv:2102.09020v1`, lines 609–635): statement discrepancy
   in the diagonalizable-only hypothesis. Even for real `2 × 2` matrices `M` with strictly
   negative eigenvalues and positive-definite (or diagonal positive) `G`, `G * M` can have
   positive trace and eigenvalues with positive real part. Replacing diagonalizability with
   `(-M).PosSemidef` yields real nonpositive eigenvalues, while `M.IsDissipative` yields closed
   left-half-plane eigenvalues.
2. `\label{symlap!thm_LvLx_stable}` (`arXiv:2102.09020v1`, lines 639–693): (a) assuming only that
   `L` is row-sum-zero and diagonalizable with simple `0` eigenvalue and strictly negative
   remaining eigenvalues, with diagonal positive `G` and any `α > 0`, does not prevent
   eigenvalues with positive real part
   (`exists_rowSumZero_diagonalizable_lhp_diagPos_pencil_unstable`);
   (b) even when `L` is symmetric with `(-L).PosSemidef`, the algebraic multiplicity of `0` is
   `2 * Module.finrank ℝ (LinearMap.ker L.mulVecLin)`, which differs from `2` when the nullity
   of `L` is not `1` — including the row-sum-zero `L₀ = 0` branch (`rootMultiplicity = 4`) as
   well as the invertible `L₁ = -1` branch (`rootMultiplicity = 0`) in
   `not_rootMultiplicity_two_zero_of_symm_zero_and_neg_one`.
3. `\label{prop_trimat_det}` (`arXiv:2102.09020v1`, lines 962–1008): typographical discrepancy in
   the displayed determinant and recurrence. The `(2, 2)` diagonal entry prints `(d₂ + c₁)`
   instead of `(d₂ + c₂)` (disproved at `n = 2` by `literalProp44_finTwo_ne`), and the proof
   recurrence writes `(d₁ + d₁)` instead of `(c₁ + d₁)`. With `(i, i)` entry `c i + d i`,
   `det_tridiagonalContinuant` holds unconditionally over any commutative ring.
-/

public section

open Matrix Polynomial
open scoped ComplexOrder

namespace Papers.arxiv_2102_09020

/-! ### Helper Lemmas -/

section Helpers

private lemma charpoly_eq_of_sim_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P) (hsim : P⁻¹ * M * P = diagonal d) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (d i)) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hM : M = P * (diagonal d * P⁻¹) := by
    calc
      M = (P * P⁻¹) * M * (P * P⁻¹) := by
            rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul, Matrix.mul_one]
      _ = P * (P⁻¹ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (diagonal d * P⁻¹) := by rw [hsim, Matrix.mul_assoc]
  rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc (diagonal d),
    Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one, Matrix.charpoly_diagonal]

private lemma iSup_eigenspace_toLin'_eq_top_of_sim_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P) (hsim : P⁻¹ * M * P = diagonal d) :
    ⨆ μ : ℝ, Module.End.eigenspace M.toLin' μ = ⊤ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hMP : M * P = P * diagonal d := by
    calc
      M * P = (P * P⁻¹) * M * P := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mul]
      _ = P * (P⁻¹ * M * P) := by simp only [Matrix.mul_assoc]
      _ = P * diagonal d := by rw [hsim]
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hmul : P *ᵥ (P⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
  have hv : v = ∑ i : ι, (P⁻¹ *ᵥ v) i • P.col i := by
    conv_lhs => rw [← hmul]
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (d i) (Module.End.mem_eigenspace_iff.mpr ?_)
  ext j
  have hcol := congrFun (congrFun hMP j) i
  rw [Matrix.mul_apply] at hcol
  simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
    Matrix.diagonal_apply, mul_comm] using hcol

private lemma forall_re_lt_zero_of_sim_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P) (hsim : P⁻¹ * M * P = diagonal d)
    (hd : ∀ i, d i < 0) :
    ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0 := by
  intro μ hμ
  rw [charpoly_eq_of_sim_diagonal hP hsim, map_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  have hmu : μ = d i := sub_eq_zero.mp (by simpa using hi)
  rw [hmu, Complex.ofReal_re]
  exact hd i

private lemma multiset_re_sum_nonpos {s : Multiset ℂ} (hs : ∀ μ ∈ s, μ.re ≤ 0) :
    (s.map Complex.re).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonpos (hs a (Multiset.mem_cons_self a t))
      (ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ))

private lemma exists_root_charpoly_re_pos_of_trace_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (htr : 0 < A.trace) :
    ∃ μ : ℂ, 0 < μ.re ∧ Polynomial.aeval μ A.charpoly = 0 := by
  let AC : Matrix ι ι ℂ := A.map Complex.ofReal
  have hsum : AC.trace = AC.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly AC
  have htre : (AC.charpoly.roots.map Complex.re).sum = A.trace := by
    have h1 : (AC.charpoly.roots.map Complex.re).sum = (AC.charpoly.roots.sum).re := by
      induction AC.charpoly.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [h1, ← hsum]
    simp [AC, Matrix.trace]
  by_contra hall
  push Not at hall
  have hnonpos : (AC.charpoly.roots.map Complex.re).sum ≤ 0 := by
    refine multiset_re_sum_nonpos fun μ hμ_mem ↦ ?_
    have hroot : AC.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ_mem
    have haeval : Polynomial.aeval μ A.charpoly = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      have hmap : A.charpoly.map (algebraMap ℝ ℂ) = AC.charpoly := by
        simpa [AC] using (Matrix.charpoly_map A (algebraMap ℝ ℂ)).symm
      rw [hmap]
      exact hroot
    by_contra hlt
    push Not at hlt
    exact hall μ hlt haeval
  linarith

private lemma exists_mulVec_eq_smul_of_aeval_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} (hμ : Polynomial.aeval μ A.charpoly = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = μ • v := by
  have hroot : (A.map Complex.ofReal).charpoly.IsRoot μ := by
    rw [show (A.map Complex.ofReal) = A.map Complex.ofRealHom from rfl,
      Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hμ
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)

private lemma mul_star_dotProduct_posDef_eq_star_dotProduct_mulVec
    {ι : Type*} [Fintype ι] {G M : Matrix ι ι ℝ}
    (hG : G.PosDef) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hvec : ((G * M).map Complex.ofReal) *ᵥ v = μ • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧
      0 < (star w ⬝ᵥ (G.map Complex.ofReal *ᵥ w)).re ∧
      (star w ⬝ᵥ (G.map Complex.ofReal *ᵥ w)).im = 0 ∧
      μ * (star w ⬝ᵥ (G.map Complex.ofReal *ᵥ w)) =
        star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v) := by
  classical
  let GC : Matrix ι ι ℂ := G.map Complex.ofReal
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  have hGC : GC.PosDef := hG.map_ofReal
  have hGC_unit : IsUnit GC := hG.isUnit_map_ofReal
  have hGC_det : IsUnit GC.det := (Matrix.isUnit_iff_isUnit_det GC).mp hGC_unit
  let w : ι → ℂ := GC⁻¹ *ᵥ v
  have hGw : GC *ᵥ w = v := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv GC hGC_det, Matrix.one_mulVec]
  have hw : w ≠ 0 := fun hw0 ↦ hv (by rw [← hGw, hw0, Matrix.mulVec_zero])
  have hpos : 0 < star w ⬝ᵥ (GC *ᵥ w) := hGC.dotProduct_mulVec_pos hw
  have hGM : (G * M).map Complex.ofReal = GC * MC := by
    change Complex.ofRealHom.mapMatrix (G * M) =
      Complex.ofRealHom.mapMatrix G * Complex.ofRealHom.mapMatrix M
    exact map_mul Complex.ofRealHom.mapMatrix G M
  have heq : μ * (star w ⬝ᵥ (GC *ᵥ w)) = star v ⬝ᵥ (MC *ᵥ v) := by
    calc
      μ * (star w ⬝ᵥ (GC *ᵥ w))
          = star w ⬝ᵥ (μ • (GC *ᵥ w)) := by rw [dotProduct_smul, smul_eq_mul]
      _ = star w ⬝ᵥ ((GC * MC) *ᵥ v) := by rw [hGw, ← hGM, hvec]
      _ = (star w ᵥ* GC) ⬝ᵥ (MC *ᵥ v) := by
            rw [← Matrix.mulVec_mulVec]; exact Matrix.dotProduct_mulVec _ _ _
      _ = star (GC *ᵥ w) ⬝ᵥ (MC *ᵥ v) := by
            conv_lhs => rw [← hGC.isHermitian.eq, ← Matrix.star_mulVec]
      _ = star v ⬝ᵥ (MC *ᵥ v) := by rw [hGw]
  exact ⟨w, hw, (Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm, heq⟩

private lemma rootMultiplicity_finset_prod {ι R : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → R[X]} (hf : ∀ i ∈ s, f i ≠ 0) (a : R) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert his, Finset.sum_insert his,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hi (Finset.prod_ne_zero_iff.mpr hs)), ih hs]

end Helpers

/-! ### 1. Stability of `G * M`: Counterexamples and Sharp Theorems -/

section Prop31

/-- Counterexample showing that if `M` is merely diagonalizable over `ℝ` with strictly negative
eigenvalues and `G` is positive definite, then `G * M` need not have eigenvalues in the closed
left half-plane: here `G = [[1, 1], [1, 2]]` is positive definite and `M = [[-1, 10], [0, -2]]` is
diagonalizable over `ℝ` with eigenvalues `-1` and `-2`, yet `0 < (G * M).trace` and `G * M` has a
strictly positive real eigenvalue. -/
theorem exists_posDef_diagonalizable_lhp_mul_eigenvalue_pos :
    ∃ (G M : Matrix (Fin 2) (Fin 2) ℝ),
      G.PosDef ∧
      (∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        IsUnit P ∧ P⁻¹ * M * P = diagonal d ∧ ∀ i, d i < 0) ∧
      (⨆ μ : ℝ, Module.End.eigenspace M.toLin' μ = ⊤) ∧
      (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0) ∧
      0 < (G * M).trace ∧
      ∃ μ : ℝ, 0 < μ ∧ Polynomial.aeval μ (G * M).charpoly = 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => -1 | 0, 1 => 10 | 1, 0 => 0 | 1, 1 => -2
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 10 | 1, 0 => 0 | 1, 1 => -1
  let d : Fin 2 → ℝ := ![-1, -2]
  have hG : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    · have hquad : star x ⬝ᵥ (G *ᵥ x) = (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, G]; ring
      rw [hquad]
      by_contra hle
      push Not at hle
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hPP : P * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPunit : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have hPinv : P⁻¹ = P := Matrix.inv_eq_right_inv hPP
  have hsim : P⁻¹ * M * P = diagonal d := by
    rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, M, d, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdiag_neg : ∀ i, d i < 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have htr : 0 < (G * M).trace := by
    have hval : (G * M).trace = 5 := by
      simp [G, M, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    linarith
  let μ₀ : ℝ := (5 + Real.sqrt 17) / 2
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hμ₀_root : Polynomial.aeval μ₀ (G * M).charpoly = 0 := by
    change (G * M).charpoly.eval μ₀ = 0
    rw [Matrix.eval_charpoly]
    have hdet : (Matrix.scalar (Fin 2) μ₀ - G * M).det = μ₀ ^ 2 - 5 * μ₀ + 2 := by
      rw [Matrix.det_fin_two]; simp [G, M, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hdet]
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    simp only [μ₀]; nlinarith
  exact ⟨G, M, hG, ⟨P, d, hPunit, hsim, hdiag_neg⟩,
    iSup_eigenspace_toLin'_eq_top_of_sim_diagonal hPunit hsim,
    forall_re_lt_zero_of_sim_diagonal hPunit hsim hdiag_neg, htr, μ₀, hμ₀_pos, hμ₀_root⟩

/-- Counterexample showing that even when `G = \mathrm{diag}(10, 1)` is diagonal with strictly
positive entries and `M = [[1, 3], [-2, -4]]` is diagonalizable over `ℝ` with eigenvalues `-1` and
`-2`, the product `G * M` can have strictly positive trace and complex eigenvalues with strictly
positive real part. -/
theorem exists_diagPosDef_diagonalizable_lhp_mul_eigenvalue_re_pos :
    ∃ (G M : Matrix (Fin 2) (Fin 2) ℝ),
      G.PosDef ∧
      (∃ g : Fin 2 → ℝ, (∀ i, 0 < g i) ∧ G = diagonal g) ∧
      (∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        IsUnit P ∧ P⁻¹ * M * P = diagonal d ∧ ∀ i, d i < 0) ∧
      (⨆ μ : ℝ, Module.End.eigenspace M.toLin' μ = ⊤) ∧
      (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0) ∧
      0 < (G * M).trace ∧
      ∃ μ : ℂ, 0 < μ.re ∧ Polynomial.aeval μ (G * M).charpoly = 0 := by
  let g : Fin 2 → ℝ := ![10, 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal g
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 3 | 1, 0 => -2 | 1, 1 => -4
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => -1
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => -3
  let d : Fin 2 → ℝ := ![-1, -2]
  have hg : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have hG : G.PosDef := Matrix.posDef_diagonal_iff.mpr hg
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hsim : P⁻¹ * M * P = diagonal d := by
    rw [Matrix.inv_eq_left_inv hQP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, M, d, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiag_neg : ∀ i, d i < 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have htr : 0 < (G * M).trace := by
    have hval : (G * M).trace = 6 := by
      simp [G, g, M, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    linarith
  exact ⟨G, M, hG, ⟨g, hg, rfl⟩, ⟨P, d, hPunit, hsim, hdiag_neg⟩,
    iSup_eigenspace_toLin'_eq_top_of_sim_diagonal hPunit hsim,
    forall_re_lt_zero_of_sim_diagonal hPunit hsim hdiag_neg, htr,
    exists_root_charpoly_re_pos_of_trace_pos htr⟩

/-- Eigenvector form: if `G` is positive definite and `-M` is positive semidefinite over `ℝ`, then
every complex eigenvalue `μ` associated to a nonzero eigenvector `v` of `(G * M).map Complex.ofReal`
is real and nonpositive (`μ.im = 0 ∧ μ.re ≤ 0`). -/
theorem eigenvalue_real_nonpos_of_posDef_negPosSemidef_of_mulVec
    {ι : Type*} [Fintype ι] {G M : Matrix ι ι ℝ}
    (hG : G.PosDef) (hM : (-M).PosSemidef) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hvec : ((G * M).map Complex.ofReal) *ᵥ v = μ • v) :
    μ.im = 0 ∧ μ.re ≤ 0 := by
  obtain ⟨w, _, ha_re, ha_im, heq⟩ :=
    mul_star_dotProduct_posDef_eq_star_dotProduct_mulVec hG hv hvec
  have hb_nonneg : 0 ≤ star v ⬝ᵥ ((-M).map Complex.ofReal *ᵥ v) :=
    hM.map_ofReal.dotProduct_mulVec_nonneg v
  have hb_re : 0 ≤ (star v ⬝ᵥ ((-M).map Complex.ofReal *ᵥ v)).re :=
    (Complex.nonneg_iff.mp hb_nonneg).1
  have hb_im : (star v ⬝ᵥ ((-M).map Complex.ofReal *ᵥ v)).im = 0 :=
    (Complex.nonneg_iff.mp hb_nonneg).2.symm
  have hneg_map : (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by ext i j; simp
  rw [hneg_map, Matrix.neg_mulVec, dotProduct_neg] at hb_re hb_im
  rw [Complex.neg_re] at hb_re
  rw [Complex.neg_im] at hb_im
  let a : ℂ := star w ⬝ᵥ (G.map Complex.ofReal *ᵥ w)
  let c : ℂ := star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)
  have hc_re : c.re ≤ 0 := by linarith
  have hc_im : c.im = 0 := by linarith
  have him : (μ * a).im = c.im := congrArg Complex.im heq
  have hre : (μ * a).re = c.re := congrArg Complex.re heq
  rw [Complex.mul_im, ha_im, mul_zero, zero_add, hc_im] at him
  rw [Complex.mul_re, ha_im, mul_zero, sub_zero] at hre
  refine ⟨(mul_eq_zero.mp him).resolve_right ha_re.ne', ?_⟩
  by_contra hgt; push Not at hgt
  linarith [mul_pos hgt ha_re]

/-- Characteristic-polynomial form: if `G` is positive definite and `-M` is positive semidefinite
over `ℝ`, then every complex root `μ` of `(G * M).charpoly` is real and nonpositive
(`μ.im = 0 ∧ μ.re ≤ 0`). -/
theorem eigenvalue_real_nonpos_of_posDef_negPosSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G M : Matrix ι ι ℝ}
    (hG : G.PosDef) (hM : (-M).PosSemidef) {μ : ℂ}
    (hμ : Polynomial.aeval μ (G * M).charpoly = 0) :
    μ.im = 0 ∧ μ.re ≤ 0 := by
  obtain ⟨v, hv, hvec⟩ := exists_mulVec_eq_smul_of_aeval_charpoly hμ
  exact eigenvalue_real_nonpos_of_posDef_negPosSemidef_of_mulVec hG hM hv hvec

/-- Eigenvector form: if `G` is positive definite and `M` is dissipative over `ℝ`, then every
complex eigenvalue `μ` associated to a nonzero eigenvector `v` of `(G * M).map Complex.ofReal` lies
in the closed left half-plane (`μ.re ≤ 0`). -/
theorem eigenvalue_re_nonpos_of_posDef_isDissipative_of_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G M : Matrix ι ι ℝ}
    (hG : G.PosDef) (hM : M.IsDissipative) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hvec : ((G * M).map Complex.ofReal) *ᵥ v = μ • v) :
    μ.re ≤ 0 := by
  obtain ⟨w, _, ha_re, ha_im, heq⟩ :=
    mul_star_dotProduct_posDef_eq_star_dotProduct_mulVec hG hv hvec
  let vx : ι → ℝ := fun i ↦ (v i).re
  let vy : ι → ℝ := fun i ↦ (v i).im
  have hre_split :
      (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re = vx ⬝ᵥ (M *ᵥ vx) + vy ⬝ᵥ (M *ᵥ vy) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [vx, vy]
  have hdiss := Matrix.isDissipative_iff_dotProduct.mp hM
  have hle : (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re ≤ 0 := by
    rw [hre_split]
    exact add_nonpos (hdiss vx) (hdiss vy)
  have hre := congrArg Complex.re heq
  rw [Complex.mul_re, ha_im, mul_zero, sub_zero] at hre
  by_contra hgt
  push Not at hgt
  have hprod : 0 < μ.re * (star w ⬝ᵥ (G.map Complex.ofReal *ᵥ w)).re := mul_pos hgt ha_re
  linarith

/-- Characteristic-polynomial form: if `G` is positive definite and `M` is dissipative over `ℝ`,
then every complex root `μ` of `(G * M).charpoly` lies in the closed left half-plane
(`μ.re ≤ 0`). -/
theorem eigenvalue_re_nonpos_of_posDef_isDissipative
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G M : Matrix ι ι ℝ}
    (hG : G.PosDef) (hM : M.IsDissipative) {μ : ℂ}
    (hμ : Polynomial.aeval μ (G * M).charpoly = 0) :
    μ.re ≤ 0 := by
  obtain ⟨v, hv, hvec⟩ := exists_mulVec_eq_smul_of_aeval_charpoly hμ
  exact eigenvalue_re_nonpos_of_posDef_isDissipative_of_mulVec hG hM hv hvec

end Prop31

/-! ### 2. Second-Order Damped Block Matrices: Counterexamples and Sharp Stability -/

section Thm32

/-- The `2n × 2n` first-order block companion matrix `fromBlocks 0 1 (G * L) (α • (G * L))`
associated to a second-order linear system with position-velocity matrix `G * L` and damping ratio
`α`. -/
noncomputable def dampedSecondOrderBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 1 (G * L) (α • (G * L))

/-- Definitional expansion of `Papers.arxiv_2102_09020.dampedSecondOrderBlock`. -/
theorem dampedSecondOrderBlock_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) :
    dampedSecondOrderBlock G L α = fromBlocks 0 1 (G * L) (α • (G * L)) := by rfl

@[simp, grind =]
theorem dampedSecondOrderBlock_apply_inl_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    dampedSecondOrderBlock G L α (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem dampedSecondOrderBlock_apply_inl_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    dampedSecondOrderBlock G L α (Sum.inl i) (Sum.inr j) = (1 : Matrix ι ι ℝ) i j := by rfl

@[simp, grind =]
theorem dampedSecondOrderBlock_apply_inr_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    dampedSecondOrderBlock G L α (Sum.inr i) (Sum.inl j) = (G * L) i j := by rfl

@[simp, grind =]
theorem dampedSecondOrderBlock_apply_inr_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) (i j : ι) :
    dampedSecondOrderBlock G L α (Sum.inr i) (Sum.inr j) = α * (G * L) i j := by rfl

/-- The trace of `dampedSecondOrderBlock G L α` equals `α * (G * L).trace`. -/
@[simp, grind =]
theorem trace_dampedSecondOrderBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G L : Matrix ι ι ℝ) (α : ℝ) :
    (dampedSecondOrderBlock G L α).trace = α * (G * L).trace := by
  rw [dampedSecondOrderBlock_def, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag, Matrix.trace, Finset.mul_sum]

/-- Counterexample showing that if `L` is only assumed to be a row-sum-zero diagonalizable matrix
with simple eigenvalue `0` and strictly negative remaining eigenvalues (without symmetry or negative
semidefiniteness) and `G` is diagonal with strictly positive entries, then for every `α > 0` the
block pencil `fromBlocks 0 1 (G * L) (α • (G * L))` can still have strictly positive trace and an
eigenvalue with strictly positive real part. -/
theorem exists_rowSumZero_diagonalizable_lhp_diagPos_pencil_unstable :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 3 → ℝ),
      (∀ i, ∑ j, L i j = 0) ∧
      L.charpoly = Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) ∧
      (∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        IsUnit P ∧ P⁻¹ * L * P = diagonal d ∧
          (∀ i, d i ≤ 0) ∧ L.charpoly.rootMultiplicity 0 = 1) ∧
      (⨆ μ : ℝ, Module.End.eigenspace L.toLin' μ = ⊤) ∧
      (∀ i, 0 < g i) ∧
      let G := diagonal g
      G.PosDef ∧
      ∀ α : ℝ, 0 < α →
        0 < (fromBlocks 0 1 (G * L) (α • (G * L))).trace ∧
        ∃ ν : ℂ, 0 < ν.re ∧
          Polynomial.aeval ν (fromBlocks 0 1 (G * L) (α • (G * L))).charpoly = 0 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => -5
    | 1, 0 => -2 | 1, 1 => -3 | 1, 2 => 5
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1
  let g : Fin 3 → ℝ := ![10, 1, 1]
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 5 | 0, 2 => -3
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => -1
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => -1 | 0, 1 => -1 / 2 | 0, 2 => 5 / 2
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -2
    | 2, 0 => 1 | 2, 1 => 3 / 2 | 2, 2 => -5 / 2
  let d : Fin 3 → ℝ := ![0, -1, -2]
  have hrow : ∀ i, ∑ j, L i j = 0 :=
    fun i ↦ by fin_cases i <;> simp [L, Fin.sum_univ_three] <;> norm_num
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hPunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hsim : P⁻¹ * L * P = diagonal d := by
    rw [Matrix.inv_eq_left_inv hQP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, L, d, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hd_le : ∀ i, d i ≤ 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hLchar : L.charpoly = Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) := by
    rw [charpoly_eq_of_sim_diagonal hPunit hsim, Fin.prod_univ_three]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_neg, map_one, map_ofNat]
    ring
  have hmult : L.charpoly.rootMultiplicity 0 = 1 := by
    have hne : ((Polynomial.X + 1) * (Polynomial.X + 2) : ℝ[X]) ≠ 0 := by
      intro h0; have hev := congrArg (Polynomial.eval 0) h0; simp at hev
    rw [hLchar, mul_assoc,
      Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hne)]
    have hx : (Polynomial.X : ℝ[X]).rootMultiplicity 0 = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
    rw [hx, Polynomial.rootMultiplicity_eq_zero (by simp)]
  have hg : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have hG : (diagonal g).PosDef := Matrix.posDef_diagonal_iff.mpr hg
  refine ⟨L, g, hrow, hLchar, ⟨P, d, hPunit, hsim, hd_le, hmult⟩,
    iSup_eigenspace_toLin'_eq_top_of_sim_diagonal hPunit hsim, hg, hG, fun α hα ↦ ?_⟩
  have hGLtr : (diagonal g * L).trace = 6 := by
    simp [g, L, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hBtr : 0 < (fromBlocks 0 1 (diagonal g * L) (α • (diagonal g * L))).trace := by
    rw [← dampedSecondOrderBlock_def, trace_dampedSecondOrderBlock, hGLtr]; nlinarith
  exact ⟨hBtr, exists_root_charpoly_re_pos_of_trace_pos hBtr⟩

/-- Counterexample showing that even when `L` is symmetric and `-L` is positive semidefinite
(with `G = 1` positive definite and `α = 1 > 0`), the multiplicity of `0` as a root of
`(fromBlocks 0 1 (G * L) (α • (G * L))).charpoly` need not be `2`: for `L = 0` on `Fin 2` (which
also has zero row sums) the multiplicity is `4`, while for `L = -1` on `Fin 2` the multiplicity is
`0`. -/
theorem not_rootMultiplicity_two_zero_of_symm_zero_and_neg_one :
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := -1
    L₀.IsSymm ∧ (-L₀).PosSemidef ∧ (∀ i, ∑ j, L₀ i j = 0) ∧
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₀)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₀))).charpoly.rootMultiplicity 0 = 4 ∧
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₀)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₀))).charpoly.rootMultiplicity 0 ≠ 2 ∧
    L₁.IsSymm ∧ (-L₁).PosSemidef ∧
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₁)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₁))).charpoly.rootMultiplicity 0 = 0 ∧
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₁)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * L₁))).charpoly.rootMultiplicity 0 ≠ 2 := by
  dsimp only
  have h0_psd : (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [neg_zero]; exact Matrix.PosSemidef.zero
  have h0_char :
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 0)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 0))).charpoly = Polynomial.X ^ 4 := by
    simp [Matrix.charpoly_fromBlocks_zero₂₁]; ring
  have h0_mult :
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 0)
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 0))).charpoly.rootMultiplicity 0 = 4 := by
    rw [h0_char]; simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 4
  have h1_symm : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    Matrix.isSymm_neg_iff.mpr Matrix.isSymm_one
  have h1_psd : (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [neg_neg]; exact Matrix.PosSemidef.one
  have h1_eval :
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1))
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1)))).charpoly.eval 0 = 1 := by
    rw [Matrix.eval_charpoly]
    have hmat :
        Matrix.scalar (Fin 2 ⊕ Fin 2) 0 -
          fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1))
            ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1))) =
          fromBlocks 0 (-1) 1 1 := by ext (i | i) (j | j) <;> simp
    rw [hmat, Matrix.det_fromBlocks_of_commute_top (Commute.zero_left _)]; simp
  have h1_mult :
      (fromBlocks 0 1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1))
        ((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1)))).charpoly.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot.def, h1_eval]; exact one_ne_zero)
  exact ⟨Matrix.isSymm_zero, h0_psd, fun _ ↦ by simp, h0_mult, by omega,
    h1_symm, h1_psd, h1_mult, by omega⟩

/-- Simultaneous diagonalization of `G * L` by similarity and `L` by congruence: if `G` is
positive definite and `L` is symmetric, there exist an invertible matrix `P` and real entries `d`
such that `P⁻¹ * (G * L) * P = diagonal d` and `Pᵀ * L * P = diagonal d`. -/
theorem exists_sim_diagonal_of_posDef_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G L : Matrix ι ι ℝ} (hG : G.PosDef) (hL : L.IsSymm) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ),
      IsUnit P ∧ P⁻¹ * (G * L) * P = diagonal d ∧ Pᵀ * L * P = diagonal d := by
  obtain ⟨P, d, hP, hPGinvP, hPLP⟩ := hG.inv.exists_simultaneous_congruence_diag hL
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hPt_eq : Pᵀ = P⁻¹ * G := by
    calc
      Pᵀ = Pᵀ * (G⁻¹ * G) := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
      _ = (Pᵀ * G⁻¹ * (P * P⁻¹)) * G := by
            rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Pᵀ * G⁻¹ * P) * (P⁻¹ * G) := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * G := by rw [hPGinvP, Matrix.one_mul]
  refine ⟨P, d, hP, ?_, hPLP⟩
  calc
    P⁻¹ * (G * L) * P = (P⁻¹ * G) * L * P := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * L * P := by rw [← hPt_eq]
    _ = diagonal d := hPLP

/-- When `G` is positive definite and `-L` is positive semidefinite, simultaneous diagonalization of
`G * L` by similarity and `L` by congruence yields nonpositive diagonal entries `∀ i, d i ≤ 0`. -/
theorem exists_sim_diagonal_nonpos_of_posDef_negPosSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G L : Matrix ι ι ℝ}
    (hG : G.PosDef) (hL : (-L).PosSemidef) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ),
      IsUnit P ∧ P⁻¹ * (G * L) * P = diagonal d ∧ Pᵀ * L * P = diagonal d ∧ ∀ i, d i ≤ 0 := by
  have hL_symm : L.IsSymm := Matrix.isSymm_neg_iff.mp hL.isHermitian.isSymm
  obtain ⟨P, d, hP, hsim, hcong⟩ := exists_sim_diagonal_of_posDef_isSymm hG hL_symm
  have hneg : Pᵀ * (-L) * P = diagonal (fun i ↦ -d i) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hcong, ← diagonal_neg]
  have hnonneg := (Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag hP hneg).mp hL
  exact ⟨P, d, hP, hsim, hcong, fun i ↦ neg_nonneg.mp (hnonneg i)⟩

/-- Characteristic polynomial factorization of `dampedSecondOrderBlock G L α` under a similarity
`P⁻¹ * (G * L) * P = diagonal d` with invertible `P`. -/
theorem charpoly_dampedSecondOrderBlock_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G L P : Matrix ι ι ℝ} {d : ι → ℝ} (α : ℝ) (hP : IsUnit P)
    (hsim : P⁻¹ * (G * L) * P = diagonal d) :
    (dampedSecondOrderBlock G L α).charpoly = ∏ i : ι,
      (Polynomial.X ^ 2 - Polynomial.C (α * d i) * Polynomial.X - Polynomial.C (d i)) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks P 0 0 P
  let Qinv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks P⁻¹ 0 0 P⁻¹
  have hQQinv : Q * Qinv = 1 := by
    rw [fromBlocks_multiply]; simp [Matrix.mul_nonsing_inv P hPdet]
  have hconj_21 : P⁻¹ * ((G * L) * P) = diagonal d := by rw [← Matrix.mul_assoc, hsim]
  have hconj_22 : P⁻¹ * ((α • (G * L)) * P) = α • diagonal d := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hconj_21]
  have hconj :
      Qinv * (dampedSecondOrderBlock G L α * Q) = fromBlocks 0 1 (diagonal d) (α • diagonal d) := by
    rw [dampedSecondOrderBlock_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.nonsing_inv_mul P hPdet, hconj_21, hconj_22]
  have hchar_eq : (dampedSecondOrderBlock G L α).charpoly =
      (fromBlocks 0 1 (diagonal d) (α • diagonal d)).charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQQinv, Matrix.mul_one]
  rw [hchar_eq, Matrix.charpoly, Matrix.charmatrix_fromBlocks]
  have hA : Matrix.charmatrix (0 : Matrix ι ι ℝ) = diagonal (fun _ : ι ↦ Polynomial.X) := by
    rw [Matrix.charmatrix_zero, Matrix.scalar_apply]
  have hB : (-(1 : Matrix ι ι ℝ).map Polynomial.C) = diagonal (fun _ : ι ↦ (-1 : ℝ[X])) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hC : (-(diagonal d).map Polynomial.C) = diagonal (fun i : ι ↦ -Polynomial.C (d i)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hD : Matrix.charmatrix (α • diagonal d) =
      diagonal (fun i : ι ↦ Polynomial.X - Polynomial.C (α * d i)) := by
    have hsm : α • diagonal d = diagonal (fun i ↦ α * d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsm, Matrix.charmatrix_diagonal]
  have hcomm :
      Commute (Matrix.charmatrix (0 : Matrix ι ι ℝ)) (-(1 : Matrix ι ι ℝ).map Polynomial.C) := by
    rw [hA, hB, Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have hmat :
      Matrix.charmatrix (α • diagonal d) * Matrix.charmatrix (0 : Matrix ι ι ℝ) -
          (-(diagonal d).map Polynomial.C) * (-(1 : Matrix ι ι ℝ).map Polynomial.C) =
        diagonal (fun i ↦ Polynomial.X ^ 2 - Polynomial.C (α * d i) * Polynomial.X -
          Polynomial.C (d i)) := by
    rw [hA, hB, hC, hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte]; ring_nf
    · simp [hij]
  rw [Matrix.det_fromBlocks_of_commute_top hcomm, hmat, Matrix.det_diagonal]

private lemma re_nonpos_and_eq_zero_iff_of_quadratic_root {α r : ℝ} (hα : 0 < α) (hr : r ≤ 0)
    {ν : ℂ} (hν : ν ^ 2 - ((α * r : ℝ) : ℂ) * ν - (r : ℂ) = 0) :
    ν.re ≤ 0 ∧ (ν.re = 0 ↔ ν = 0) := by
  let s : ℝ := -r
  have hs : 0 ≤ s := neg_nonneg.mpr hr
  have hν' : ν ^ 2 + ((α * s : ℝ) : ℂ) * ν + (s : ℂ) = 0 := by
    have hr_eq : (r : ℂ) = -(s : ℂ) := by simp [s]
    have har_eq : ((α * r : ℝ) : ℂ) = -((α * s : ℝ) : ℂ) := by
      rw [show α * r = -(α * s) by simp [s], Complex.ofReal_neg]
    rw [← hν, hr_eq, har_eq]
    ring
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · have hν0 : ν = 0 := sq_eq_zero_iff.mp (by simpa [← hs0] using hν')
    simp [hν0]
  · have hre_lt : ν.re < 0 := by
      have him := congrArg Complex.im hν'
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.zero_im, sq] at him
      rcases mul_eq_zero.mp (by linarith : (2 * ν.re + α * s) * ν.im = 0) with hlin | him0
      · linarith [mul_pos hα hs_pos]
      · have hre := congrArg Complex.re hν'
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.zero_re, sq] at hre
        rw [him0, mul_zero, sub_zero] at hre
        by_contra hnonneg; push Not at hnonneg
        linarith [mul_self_nonneg ν.re, mul_nonneg (mul_pos hα hs_pos).le hnonneg, hs_pos]
    exact ⟨hre_lt.le, ⟨fun h ↦ absurd h hre_lt.ne, fun h ↦ by simp [h]⟩⟩

private lemma exists_quadratic_factor_root_of_dampedSecondOrderBlock
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G L : Matrix ι ι ℝ}
    (hG : G.PosDef) (hL : (-L).PosSemidef) (α : ℝ) {ν : ℂ}
    (hν : Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0) :
    ∃ r : ℝ, r ≤ 0 ∧ ν ^ 2 - ((α * r : ℝ) : ℂ) * ν - (r : ℂ) = 0 := by
  obtain ⟨P, d, hP, hsim, _, hd⟩ := exists_sim_diagonal_nonpos_of_posDef_negPosSemidef hG hL
  rw [charpoly_dampedSecondOrderBlock_eq_prod α hP hsim, map_prod, Finset.prod_eq_zero_iff] at hν
  obtain ⟨i, _, hi⟩ := hν
  refine ⟨d i, hd i, ?_⟩
  simpa using hi

/-- When `G` is positive definite, `-L` is positive semidefinite, and `0 < α`, every complex root
`ν` of `(dampedSecondOrderBlock G L α).charpoly` lies in the closed left half-plane (`ν.re ≤ 0`).
-/
theorem re_nonpos_of_isRoot_dampedSecondOrderBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G L : Matrix ι ι ℝ} (hG : G.PosDef) (hL : (-L).PosSemidef) {α : ℝ} (hα : 0 < α)
    {ν : ℂ} (hν : Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0) :
    ν.re ≤ 0 := by
  obtain ⟨r, hr, hquad⟩ := exists_quadratic_factor_root_of_dampedSecondOrderBlock hG hL α hν
  exact (re_nonpos_and_eq_zero_iff_of_quadratic_root hα hr hquad).1

/-- When `G` is positive definite, `-L` is positive semidefinite, and `0 < α`, a complex root `ν`
of `(dampedSecondOrderBlock G L α).charpoly` lies on the imaginary axis (`ν.re = 0`) if and only
if `ν = 0`. -/
theorem re_eq_zero_iff_eq_zero_of_isRoot_dampedSecondOrderBlock
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G L : Matrix ι ι ℝ}
    (hG : G.PosDef) (hL : (-L).PosSemidef) {α : ℝ} (hα : 0 < α)
    {ν : ℂ} (hν : Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0) :
    ν.re = 0 ↔ ν = 0 := by
  obtain ⟨r, hr, hquad⟩ := exists_quadratic_factor_root_of_dampedSecondOrderBlock hG hL α hν
  exact (re_nonpos_and_eq_zero_iff_of_quadratic_root hα hr hquad).2

/-- For positive-definite `G`, symmetric `L`, and any real `α`, the multiplicity of `0` as a root
of `(dampedSecondOrderBlock G L α).charpoly` equals twice the nullity of `L`. -/
theorem rootMultiplicity_zero_dampedSecondOrderBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G L : Matrix ι ι ℝ} (hG : G.PosDef) (hL : L.IsSymm) (α : ℝ) :
    (dampedSecondOrderBlock G L α).charpoly.rootMultiplicity 0 =
      2 * Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
  obtain ⟨P, d, hP, hsim, hcong⟩ := exists_sim_diagonal_of_posDef_isSymm hG hL
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPtdet : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hPdet
  let q : ι → ℝ[X] := fun i ↦
    Polynomial.X ^ 2 - Polynomial.C (α * d i) * Polynomial.X - Polynomial.C (d i)
  have hq_ne : ∀ i : ι, q i ≠ 0 := by
    intro i h0
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
    simp [q, Polynomial.coeff_X_pow] at hcoeff
  rw [charpoly_dampedSecondOrderBlock_eq_prod α hP hsim,
    rootMultiplicity_finset_prod (fun i _ ↦ hq_ne i)]
  have hsum_mult :
      (∑ i : ι, (q i).rootMultiplicity 0) =
        2 * Fintype.card {i : ι // d i = 0} := by
    have hterm : ∀ i : ι, (q i).rootMultiplicity 0 = if d i = 0 then 2 else 0 := by
      intro i
      by_cases hdi : d i = 0
      · simp only [q, hdi, mul_zero, map_zero, zero_mul, sub_zero, ↓reduceIte]
        simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 2
      · simp only [hdi, ↓reduceIte]
        refine Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot.def]; simp [q, hdi])
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
    rw [Nat.mul_comm, Fintype.card_subtype]
  rw [hsum_mult]; congr 1
  let e1 : LinearMap.ker (diagonal d).mulVecLin ≃ₗ[ℝ] LinearMap.ker L.mulVecLin :=
    { toFun := fun v ↦ ⟨P *ᵥ v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hdiag : (diagonal d) *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
        have hPtL : Pᵀ *ᵥ (L *ᵥ (P *ᵥ v.1)) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcong, hdiag]
        calc
          L *ᵥ (P *ᵥ v.1) = (Pᵀ⁻¹ * Pᵀ) *ᵥ (L *ᵥ (P *ᵥ v.1)) := by
                rw [Matrix.nonsing_inv_mul Pᵀ hPtdet, Matrix.one_mulVec]
          _ = Pᵀ⁻¹ *ᵥ (Pᵀ *ᵥ (L *ᵥ (P *ᵥ v.1))) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hPtL, Matrix.mulVec_zero]⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add P u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul P c v.1)
      invFun := fun w ↦ ⟨P⁻¹ *ᵥ w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hLw : L *ᵥ w.1 = 0 := LinearMap.mem_ker.mp w.2
        calc
          diagonal d *ᵥ (P⁻¹ *ᵥ w.1) = (Pᵀ * L * P) *ᵥ (P⁻¹ *ᵥ w.1) := by rw [hcong]
          _ = Pᵀ *ᵥ (L *ᵥ ((P * P⁻¹) *ᵥ w.1)) := by
                simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = 0 := by
            rw [Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec, hLw, Matrix.mulVec_zero]⟩
      left_inv := fun v ↦ Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec])
      right_inv := fun w ↦ Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]) }
  let e2 : LinearMap.ker (diagonal d).mulVecLin ≃ₗ[ℝ] ({i : ι // d i = 0} → ℝ) :=
    { toFun := fun v i ↦ v.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun i ↦ if hi : d i = 0 then f ⟨i, hi⟩ else 0, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i; rw [Matrix.mulVec_diagonal]
        by_cases hi : d i = 0 <;> simp [hi]⟩
      left_inv := fun v ↦ by
        ext i; have hv : (diagonal d *ᵥ v.1) i = 0 := congrFun (LinearMap.mem_ker.mp v.2) i
        simp only [Matrix.mulVec_diagonal] at hv
        by_cases hi : d i = 0
        · simp [hi]
        · simp [hi, (mul_eq_zero.mp hv).resolve_left hi]
      right_inv := fun f ↦ by ext ⟨i, hi⟩; simp [hi] }
  rw [← e1.finrank_eq, e2.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Under the sharp hypotheses `G.PosDef`, `(-L).PosSemidef`, `0 < α`, and
`Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1`, `0` is a root of multiplicity `2` of
`(dampedSecondOrderBlock G L α).charpoly`, every root lies in the closed left half-plane, and every
nonzero root has strictly negative real part. -/
theorem dampedSecondOrderBlock_stable_of_ker_finrank_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G L : Matrix ι ι ℝ}
    (hG : G.PosDef) (hL : (-L).PosSemidef) {α : ℝ} (hα : 0 < α)
    (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1) :
    (dampedSecondOrderBlock G L α).charpoly.rootMultiplicity 0 = 2 ∧
      (∀ ν : ℂ, Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0 → ν.re ≤ 0) ∧
      (∀ ν : ℂ, Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0 →
        ν ≠ 0 → ν.re < 0) := by
  have hL_symm : L.IsSymm := Matrix.isSymm_neg_iff.mp hL.isHermitian.isSymm
  have hmult : (dampedSecondOrderBlock G L α).charpoly.rootMultiplicity 0 = 2 := by
    rw [rootMultiplicity_zero_dampedSecondOrderBlock hG hL_symm α, hker]
  refine ⟨hmult, fun ν hν ↦ re_nonpos_of_isRoot_dampedSecondOrderBlock hG hL hα hν,
    fun ν hν hne ↦ ?_⟩
  have hle := re_nonpos_of_isRoot_dampedSecondOrderBlock hG hL hα hν
  have hneq : ν.re ≠ 0 := fun h0 ↦
    hne ((re_eq_zero_iff_eq_zero_of_isRoot_dampedSecondOrderBlock hG hL hα hν).mp h0)
  exact lt_of_le_of_ne hle hneq

/-- Intended-domain non-vacuity witness on `Fin 2`: for `G = \mathrm{diag}(1, 2)`, the symmetric
graph Laplacian `L = [[-1, 1], [1, -1]]`, and `α = 1`, all stability hypotheses hold, `0` has
multiplicity `2`, and all nonzero roots have strictly negative real part. -/
theorem exists_dampedSecondOrderBlock_stable_fin_two :
    ∃ (G L : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ),
      G.PosDef ∧ (-L).PosSemidef ∧ 0 < α ∧
      Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1 ∧
      (dampedSecondOrderBlock G L α).charpoly.rootMultiplicity 0 = 2 ∧
      (∀ ν : ℂ, Polynomial.aeval ν (dampedSecondOrderBlock G L α).charpoly = 0 →
        ν ≠ 0 → ν.re < 0) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1
  have hG : G.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hL : (-L).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    · have hquad : star x ⬝ᵥ ((-L) *ᵥ x) = (x 0 - x 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, L]; ring
      rw [hquad]
      exact sq_nonneg _
  have hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1 := by
    let e : LinearMap.ker L.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.1 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun _ ↦ c, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext i; fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_two]⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          have hv : L *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
          have h0 := congrFun hv 0
          simp [L, mulVec, dotProduct, Fin.sum_univ_two] at h0
          ext i
          fin_cases i
          · rfl
          · change v.1 0 = v.1 1
            linarith
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hstab := dampedSecondOrderBlock_stable_of_ker_finrank_one hG hL zero_lt_one hker
  exact ⟨G, L, 1, hG, hL, zero_lt_one, hker, hstab.1, hstab.2.2⟩

/-- For any square matrices `G` and `L` over `ℝ` and any scalar `α : ℝ`, `G * L` and
`α • (G * L)` commute. -/
theorem commute_mul_smul_mul {ι : Type*} [Fintype ι] (G L : Matrix ι ι ℝ) (α : ℝ) :
    Commute (G * L) (α • (G * L)) :=
  (Commute.refl (G * L)).smul_right α

end Thm32

/-! ### 3. Tridiagonal Continuant Determinant -/

section Prop44

/-- Counterexample showing that replacing the `(1, 1)` entry `d 1 + c 1` by `d 1 + c 0` in the
`2 × 2` continuant matrix fails for `c = ![1, 2]` and `d = ![1, 1]`, yielding determinant `3 ≠ 5`.
-/
theorem literalProp44_finTwo_ne :
    let c : ℕ → ℤ := fun | 0 => 1 | _ => 2
    let d : ℕ → ℤ := fun _ => 1
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => c 0 + d 0 | 0, 1 => -c 0 | 1, 0 => -d 1 | 1, 1 => d 1 + c 0
    A.det = 3 ∧
      (∑ k ∈ Finset.range 3, (∏ i ∈ Finset.range k, d i) * (∏ i ∈ Finset.Ico k 2, c i)) = 5 ∧
      A.det ≠
        ∑ k ∈ Finset.range 3, (∏ i ∈ Finset.range k, d i) * (∏ i ∈ Finset.Ico k 2, c i) := by
  intro c d A
  have hdet : A.det = 3 := by dsimp only [A, c, d]; rw [Matrix.det_fin_two]; norm_num
  have hsum :
      (∑ k ∈ Finset.range 3, (∏ i ∈ Finset.range k, d i) * (∏ i ∈ Finset.Ico k 2, c i)) = 5 := by
    dsimp only [c, d]; decide
  refine ⟨hdet, hsum, ?_⟩; rw [hdet, hsum]; norm_num

/-- The `n × n` tridiagonal continuant matrix with diagonal `c i + d i`, superdiagonal `-c i` at
`(i, i + 1)`, and subdiagonal `-d (j + 1)` at `(j + 1, j)`. -/
def tridiagonalContinuant (R : Type*) [Ring R] (c d : ℕ → R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.tridiagonalMatrix (fun i ↦ -d (i + 1)) (fun i ↦ c i + d i) (fun i ↦ -c i) n

/-- Definitional expansion of `Papers.arxiv_2102_09020.tridiagonalContinuant`. -/
theorem tridiagonalContinuant_def (R : Type*) [Ring R] (c d : ℕ → R) (n : ℕ) :
    tridiagonalContinuant R c d n = Matrix.tridiagonalMatrix
      (fun i ↦ -d (i + 1)) (fun i ↦ c i + d i) (fun i ↦ -c i) n := by rfl

@[simp, grind =]
theorem tridiagonalContinuant_apply (R : Type*) [Ring R] (c d : ℕ → R) {n : ℕ} (i j : Fin n) :
    tridiagonalContinuant R c d n i j =
      if (i : ℕ) = j then c i + d i
      else if (i : ℕ) + 1 = j then -c i
      else if (i : ℕ) = (j : ℕ) + 1 then -d (j + 1)
      else 0 := by rfl

private def continuantSum {R : Type*} [CommRing R] (c d : ℕ → R) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m + 1), (∏ i ∈ Finset.range k, d i) * (∏ i ∈ Finset.Ico k m, c i)

private lemma continuantSum_succ {R : Type*} [CommRing R] (c d : ℕ → R) (m : ℕ) :
    continuantSum c d (m + 1) = c m * continuantSum c d m + ∏ i ∈ Finset.range (m + 1), d i := by
  rw [continuantSum, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one]
  congr 1; rw [continuantSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

/-- Determinant of the `n × n` tridiagonal continuant matrix over any commutative ring `R`:
`\det(T_n) = \sum_{k=0}^n (\prod_{i=0}^{k-1} d_i) (\prod_{i=k}^{n-1} c_i)`. -/
theorem det_tridiagonalContinuant {R : Type*} [CommRing R] (c d : ℕ → R) (n : ℕ) :
    (tridiagonalContinuant R c d n).det =
      ∑ k ∈ Finset.range (n + 1), (∏ i ∈ Finset.range k, d i) * (∏ i ∈ Finset.Ico k n, c i) := by
  rw [tridiagonalContinuant_def]
  change (Matrix.tridiagonalMatrix (fun i ↦ -d (i + 1)) (fun i ↦ c i + d i) (fun i ↦ -c i) n).det =
    continuantSum c d n
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := continuantSum c d) ?_ ?_ ?_
  · simp [continuantSum]
  · intro _; simp [continuantSum, Finset.sum_range_succ]
  · intro k _
    have hk1 := continuantSum_succ c d k
    have hk2 := continuantSum_succ c d (k + 1)
    rw [Finset.prod_range_succ] at hk2
    have hprod : ∏ i ∈ Finset.range (k + 1), d i =
        continuantSum c d (k + 1) - c k * continuantSum c d k := eq_sub_of_add_eq' hk1.symm
    rw [hprod] at hk2; rw [hk2]; ring

end Prop44

end Papers.arxiv_2102_09020
