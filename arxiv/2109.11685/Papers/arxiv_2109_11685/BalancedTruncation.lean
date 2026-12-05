module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azka Muji Burohman, Bart Besselink,
   Jacquelien M. A. Scherpen, M. Kanat Camlibel, "From data to reduced-order models via
   generalized balanced truncation", arXiv:2109.11685, https://arxiv.org/abs/2109.11685.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11685.BoundedReal

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generalized Lyapunov Balancing and Balanced Truncation

This module formalizes the balancing transformation and discrete-time generalized balanced
truncation results of Burohman, Besselink, Scherpen, and Camlibel (`arXiv:2109.11685`):

1. **Balancing transformation** (Section 2.2, eq. (3)-(4), citing Antoulas Lemma 7.3):
   `exists_balancing_transform` and `isBalancedGLB_similarityTransform_of_isBalancingTransform`.
2. **Discrete-time generalized balanced truncation** (Proposition 1, `prop:gen_bal`):
   unitary defect-operator bound for complex contractions (`contraction_defect_comm`,
   `contraction_defect_norm_le_two`), 1-step balanced truncation (`oneStep_balanced_truncation`),
   and the full multi-step theorem `generalized_balanced_truncation_props`.
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact mul_star_eq_one_of_norm_eq_one hz

/-! ### Section 1: Existence of Balancing Transformation (Antoulas Lemma 7.3) -/

/-- Existence of a balancing transformation `T` for positive-definite generalized Gramians
`P, Q ∈ ℝ^{n × n}` such that `T P Tᵀ = T⁻ᵀ Q T⁻¹ = diagonal σ` with `σ` positive and
nonincreasing (Section 2.2, eq. (3)-(4), `root.tex:412-429`). -/
theorem exists_balancing_transform {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ),
      Antitone σ ∧ IsBalancingTransform P Q T σ := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P
  have hL_sq : L * L = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hL_tr : Lᵀ = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hL_det : IsUnit L.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact hP.isStrictlyPositive.isUnit_cfcSqrt P
  let M : Matrix (Fin n) (Fin n) ℝ := L * Q * L
  have hM : M.PosDef := by
    rw [show M = Lᴴ * Q * L by simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, hL_tr]]
    exact posDef_conjTranspose_mul_mul_of_injective hQ (mulVec_injective_iff_isUnit_det.mpr hL_det)
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let f : Fin n ≃ Fin n := e₀.symm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let V : Matrix (Fin n) (Fin n) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
  let U : Matrix (Fin n) (Fin n) ℝ := V.submatrix id f
  let μ : Fin n → ℝ := fun i ↦ hM.isHermitian.eigenvalues₀ (e₀.symm i)
  have hμ_eq : ∀ i, hM.isHermitian.eigenvalues (f i) = μ i := fun i ↦ by
    dsimp only [Matrix.IsHermitian.eigenvalues, f, μ, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
  have hμ_anti : Antitone μ := fun i j hij ↦ hM.isHermitian.eigenvalues₀_antitone hij
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by rw [← hμ_eq i]; exact hM.eigenvalues_pos (f i)
  have hV_ort1 : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hU_ort1 : Uᵀ * U = 1 := by
    ext i j
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, f.injective.eq_iff] using
      congrFun (congrFun hV_ort1 (f i)) (f j)
  have hV_diag : Vᵀ * M * V = Matrix.diagonal hM.isHermitian.eigenvalues := by
    simpa [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hU_diag : Uᵀ * M * U = Matrix.diagonal μ := by
    ext i j
    simpa [U, hμ_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      f.injective.eq_iff] using congrFun (congrFun hV_diag (f i)) (f j)
  let σ : Fin n → ℝ := fun i ↦ Real.sqrt (μ i)
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hμ_pos i)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (σ i))
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  let T : Matrix (Fin n) (Fin n) ℝ := D * Uᵀ * L⁻¹
  let S : Matrix (Fin n) (Fin n) ℝ := L * U * Dinv
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [ne_of_gt (Real.sqrt_pos.mpr (hσ_pos i))]
    · simp [hij]
  have hTS : T * S = 1 := by
    calc T * S = D * Uᵀ * (L⁻¹ * L) * U * Dinv := by simp only [T, S, Matrix.mul_assoc]
      _ = D * (Uᵀ * U) * Dinv := by
        rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_ort1, Matrix.mul_one, hDDinv]
  have hT_det : IsUnit T.det := Matrix.isUnit_det_of_right_inverse hTS
  have hT_inv : T⁻¹ = S := Matrix.inv_eq_right_inv hTS
  have hLinv_tr : L⁻¹ᵀ = L⁻¹ := by rw [Matrix.transpose_nonsing_inv, hL_tr]
  have hTPT : T * P * Tᵀ = Matrix.diagonal σ := by
    calc T * P * Tᵀ
        = D * Uᵀ * ((L⁻¹ * L) * (L * L⁻¹)) * U * D := by
          simp only [T, ← hL_sq, Matrix.transpose_mul, Matrix.transpose_transpose,
            hLinv_tr, Matrix.diagonal_transpose, D, Matrix.mul_assoc]
      _ = D * D := by
          rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.mul_nonsing_inv _ hL_det,
            Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc, hU_ort1, Matrix.mul_one]
      _ = Matrix.diagonal σ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
          exact Real.mul_self_sqrt (le_of_lt (hσ_pos i))
  have hTQT : T⁻¹ᵀ * Q * T⁻¹ = Matrix.diagonal σ := by
    calc T⁻¹ᵀ * Q * T⁻¹
        = Dinv * (Uᵀ * M * U) * Dinv := by
          rw [hT_inv]; simp only [S, M, Matrix.transpose_mul, hL_tr, Matrix.diagonal_transpose,
            Dinv, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal μ * Dinv := by rw [hU_diag]
      _ = Matrix.diagonal σ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i
          have h1 : Real.sqrt (σ i) ^ 2 = σ i := Real.sq_sqrt (le_of_lt (hσ_pos i))
          have h2 : σ i * σ i = μ i := Real.mul_self_sqrt (le_of_lt (hμ_pos i))
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (hσ_pos i))]; rw [h1, h2]
  exact ⟨T, σ, fun i j hij ↦ Real.sqrt_le_sqrt (hμ_anti hij),
    (isBalancingTransform_iff P Q T σ).mpr ⟨hT_det, hσ_pos, hTPT, hTQT⟩⟩

/-- A similarity transformation with `IsUnit T.det` preserves the transfer function at every
regular point `z`. -/
theorem similarityTransform_transferFn_eq {n m p : Type*} [Fintype n] [DecidableEq n]
    {sys : DiscreteLTI n m p} {T : Matrix n n ℝ} (hT : IsUnit T.det)
    {z : ℂ} (hz : IsUnit (z • (1 : Matrix n n ℂ) - sys.A.map Complex.ofRealHom).det) :
    (sys.similarityTransform T).transferFn z = sys.transferFn z := by
  let Tc : Matrix n n ℂ := T.map Complex.ofRealHom
  let M : Matrix n n ℂ := z • 1 - sys.A.map Complex.ofRealHom
  have hTc_det : IsUnit Tc.det := by
    change IsUnit ((RingHom.mapMatrix Complex.ofRealHom) T).det
    rw [← RingHom.map_det]; exact hT.map Complex.ofRealHom
  have hTc_inv : (T⁻¹).map Complex.ofRealHom = Tc⁻¹ := by
    apply Eq.symm; apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hT,
      Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  have hM' : z • (1 : Matrix n n ℂ) - (sys.similarityTransform T).A.map Complex.ofRealHom =
      Tc * M * Tc⁻¹ := by
    simp only [DiscreteLTI.similarityTransform_A, Tc, M, Matrix.map_mul, hTc_inv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hTc_det]
  have hinv : (Tc * M * Tc⁻¹)⁻¹ = Tc * M⁻¹ * Tc⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (Tc * M * Tc⁻¹) * (Tc * M⁻¹ * Tc⁻¹)
        = Tc * M * (Tc⁻¹ * Tc) * M⁻¹ * Tc⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hTc_det, Matrix.mul_one, Matrix.mul_assoc Tc M M⁻¹,
          Matrix.mul_nonsing_inv _ hz, Matrix.mul_one, Matrix.mul_nonsing_inv _ hTc_det]
  rw [DiscreteLTI.transferFn_def, DiscreteLTI.transferFn_def, hM', hinv]
  simp only [DiscreteLTI.similarityTransform_C, DiscreteLTI.similarityTransform_B,
    DiscreteLTI.similarityTransform_D, Matrix.map_mul, hTc_inv]
  calc sys.C.map Complex.ofRealHom * Tc⁻¹ * (Tc * M⁻¹ * Tc⁻¹) * (Tc * sys.B.map Complex.ofRealHom) +
        sys.D.map Complex.ofRealHom
      = sys.C.map Complex.ofRealHom * (Tc⁻¹ * Tc) * M⁻¹ * (Tc⁻¹ * Tc) *
          sys.B.map Complex.ofRealHom + sys.D.map Complex.ofRealHom := by
        simp only [Matrix.mul_assoc]
    _ = sys.C.map Complex.ofRealHom * M⁻¹ * sys.B.map Complex.ofRealHom +
          sys.D.map Complex.ofRealHom := by
        rw [Matrix.nonsing_inv_mul _ hTc_det, Matrix.mul_one, Matrix.mul_one]

/-- Transforming a system with generalized Gramians `P, Q` by a balancing transformation `T`
produces a GLB-balanced realization with the same transfer function on the unit circle
(Section 2.2, eq. (4), `root.tex:424-429`). -/
theorem isBalancedGLB_similarityTransform_of_isBalancingTransform {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {sys : DiscreteLTI n m p} {P Q T : Matrix n n ℝ} {σ : n → ℝ}
    (hP : sys.IsGenCtrbGramian P) (hQ : sys.IsGenObsvGramian Q)
    (hbal : IsBalancingTransform P Q T σ) :
    (sys.similarityTransform T).IsBalancedGLB σ ∧
      ∀ z : ℂ, ‖z‖ = 1 → (sys.similarityTransform T).transferFn z = sys.transferFn z := by
  have hstab := isSchurStable_of_isGenCtrbGramian hP
  rw [isBalancingTransform_iff] at hbal
  rw [DiscreteLTI.isGenCtrbGramian_iff] at hP
  rw [DiscreteLTI.isGenObsvGramian_iff] at hQ
  rcases hbal with ⟨hT, hσ, hTPT, hTQT⟩
  have h1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ hT
  have h2 : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hTtr_inj : Function.Injective Tᵀ.mulVec :=
    mulVec_injective_iff_isUnit_det.mpr (by rw [Matrix.det_transpose]; exact hT)
  have hTinv_inj : Function.Injective T⁻¹.mulVec :=
    mulVec_injective_iff_isUnit_det.mpr (by rw [Matrix.det_nonsing_inv]; exact hT.ringInverse)
  have hCtrb : (sys.similarityTransform T).IsGenCtrbGramian (Matrix.diagonal σ) := by
    rw [DiscreteLTI.isGenCtrbGramian_iff]
    refine ⟨Matrix.PosDef.diagonal hσ, ?_⟩
    have hEq : Matrix.diagonal σ -
        (sys.similarityTransform T).A * Matrix.diagonal σ * (sys.similarityTransform T).Aᵀ -
        (sys.similarityTransform T).B * (sys.similarityTransform T).Bᵀ =
        T * (P - sys.A * P * sys.Aᵀ - sys.B * sys.Bᵀ) * Tᵀ := by
      rw [← hTPT]
      simp only [DiscreteLTI.similarityTransform_A, DiscreteLTI.similarityTransform_B,
        Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · congr 1
        calc T * sys.A * T⁻¹ * (T * P * Tᵀ) * (T⁻¹ᵀ * (sys.Aᵀ * Tᵀ))
            = T * sys.A * (T⁻¹ * T) * P * (Tᵀ * T⁻¹ᵀ) * sys.Aᵀ * Tᵀ := by
                simp only [Matrix.mul_assoc]
          _ = T * (sys.A * P * sys.Aᵀ) * Tᵀ := by
              rw [h1, h2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]
    rw [hEq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_conjTranspose_mul_mul_of_injective hP.2 (K := Tᵀ) hTtr_inj
  have hObsv : (sys.similarityTransform T).IsGenObsvGramian (Matrix.diagonal σ) := by
    rw [DiscreteLTI.isGenObsvGramian_iff]
    refine ⟨Matrix.PosDef.diagonal hσ, ?_⟩
    have hEq : Matrix.diagonal σ -
        (sys.similarityTransform T).Aᵀ * Matrix.diagonal σ * (sys.similarityTransform T).A -
        (sys.similarityTransform T).Cᵀ * (sys.similarityTransform T).C =
        T⁻¹ᵀ * (Q - sys.Aᵀ * Q * sys.A - sys.Cᵀ * sys.C) * T⁻¹ := by
      rw [← hTQT]
      simp only [DiscreteLTI.similarityTransform_A, DiscreteLTI.similarityTransform_C,
        Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · congr 1
        calc T⁻¹ᵀ * (sys.Aᵀ * Tᵀ) * (T⁻¹ᵀ * Q * T⁻¹) * (T * sys.A * T⁻¹)
            = T⁻¹ᵀ * sys.Aᵀ * (Tᵀ * T⁻¹ᵀ) * Q * (T⁻¹ * T) * sys.A * T⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = T⁻¹ᵀ * (sys.Aᵀ * Q * sys.A) * T⁻¹ := by
              rw [h1, h2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]
    rw [hEq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_conjTranspose_mul_mul_of_injective hQ.2 (K := T⁻¹) hTinv_inj
  exact ⟨(DiscreteLTI.isBalancedGLB_iff _ _).mpr ⟨hσ, hCtrb, hObsv⟩, fun z hz ↦
    similarityTransform_transferFn_eq hT (isUnit_det_unitCircle_sub_of_isSchurStable hstab z hz)⟩

/-! ### Section 3: Unitary Defect-Operator Lemma and Proposition 1 -/

private lemma aeval_mul_eq_mul_aeval_of_comm {k : Type*} [Fintype k] [DecidableEq k]
    {A B X : Matrix k k ℂ} (h : A * X = X * B) (p : Polynomial ℝ) :
    Polynomial.aeval A p * X = X * Polynomial.aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, Matrix.add_mul, Matrix.mul_add, ihp, ihq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul]
    congr 1
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private lemma aeval_eq_cfc_sqrt_of_eval_eigenvalues {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosDef) (p : Polynomial ℝ)
    (hp : ∀ i, p.eval (hA.isHermitian.eigenvalues i) =
      Real.sqrt (hA.isHermitian.eigenvalues i)) :
    Polynomial.aeval A p = CFC.sqrt A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d : k → ℂ := fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)
  let ds : k → ℂ := fun i ↦ (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  have hspec : A = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal d) := by
    simpa [U, d, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hdiag : ∀ q : Polynomial ℝ,
      Polynomial.aeval (Matrix.diagonal d) q =
        Matrix.diagonal (fun i ↦ ((q.eval (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, ← Matrix.diagonal_add, Polynomial.eval_add, Complex.ofReal_add]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
        Matrix.smul_mul, Matrix.one_mul]
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, Complex.real_smul]
      · simp [hij]
  have haeval_A : Polynomial.aeval A p = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal ds) := by
    let φ : Matrix k k ℂ →ₐ[ℝ] Matrix k k ℂ :=
      (Unitary.conjStarAlgAut ℂ (Matrix k k ℂ) U).toAlgEquiv.toAlgHom.restrictScalars ℝ
    rw [hspec]
    change Polynomial.aeval (φ (Matrix.diagonal d)) p = φ (Matrix.diagonal ds)
    rw [Polynomial.aeval_algHom_apply φ (Matrix.diagonal d) p, hdiag p]
    congr 2; ext i; simp [ds, hp i]
  let B : Matrix k k ℂ := Polynomial.aeval A p
  have hB_psd : B.PosSemidef := by
    rw [show B = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal ds) from haeval_A]
    have hds : (Matrix.diagonal ds).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      simp [ds, Complex.zero_le_real, Real.sqrt_nonneg]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hds.mul_mul_conjTranspose_same (U : Matrix k k ℂ)
  have hB_sq : B * B = A := by
    rw [show B = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal ds) from haeval_A,
      ← map_mul, Matrix.diagonal_mul_diagonal, hspec]
    congr 2; ext i
    simp only [ds, d, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos i))]
  calc B = CFC.sqrt (B * B) := (CFC.sqrt_mul_self B hB_psd.nonneg).symm
    _ = CFC.sqrt A := by rw [hB_sq]

/-- For a strict complex contraction `X`, the defect square roots intertwine `X`:
`CFC.sqrt (1 - X * Xᴴ) * X = X * CFC.sqrt (1 - Xᴴ * X)`. -/
theorem contraction_defect_comm {k : Type*} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℂ} (hX₁ : (1 - Xᴴ * X).PosDef) (hX₂ : (1 - X * Xᴴ).PosDef) :
    CFC.sqrt (1 - X * Xᴴ) * X = X * CFC.sqrt (1 - Xᴴ * X) := by
  let s : Finset ℝ :=
    Finset.univ.image hX₁.isHermitian.eigenvalues ∪
      Finset.univ.image hX₂.isHermitian.eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate s id Real.sqrt
  have hp₁ : ∀ i, p.eval (hX₁.isHermitian.eigenvalues i) =
      Real.sqrt (hX₁.isHermitian.eigenvalues i) := fun i ↦ by
    simpa [p] using Lagrange.eval_interpolate_at_node (v := id) Real.sqrt (Set.injOn_id _)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp₂ : ∀ i, p.eval (hX₂.isHermitian.eigenvalues i) =
      Real.sqrt (hX₂.isHermitian.eigenvalues i) := fun i ↦ by
    simpa [p] using Lagrange.eval_interpolate_at_node (v := id) Real.sqrt (Set.injOn_id _)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hcomm : (1 - X * Xᴴ) * X = X * (1 - Xᴴ * X) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← aeval_eq_cfc_sqrt_of_eval_eigenvalues hX₂ p hp₂,
    ← aeval_eq_cfc_sqrt_of_eval_eigenvalues hX₁ p hp₁]
  exact aeval_mul_eq_mul_aeval_of_comm hcomm p

/-- For a strict complex contraction `X`, `1 - X` is invertible and the defect-scaled resolvent
satisfies `‖CFC.sqrt (1 - Xᴴ * X) * (1 - X)⁻¹ * CFC.sqrt (1 - X * Xᴴ)‖ ≤ 2`. -/
theorem contraction_defect_norm_le_two {k : Type*} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℂ} (hX₁ : (1 - Xᴴ * X).PosDef) (hX₂ : (1 - X * Xᴴ).PosDef) :
    IsUnit (1 - X).det ∧
      ‖CFC.sqrt (1 - Xᴴ * X) * (1 - X)⁻¹ * CFC.sqrt (1 - X * Xᴴ)‖ ≤ 2 := by
  have hnorm_lt : ∀ x : EuclideanSpace ℂ k, x ≠ 0 → ‖X.toEuclideanLin x‖ < ‖x‖ := fun x hx ↦ by
    have hpos := hX₁.dotProduct_mulVec_pos (fun h ↦ hx (PiLp.ext fun i ↦ congrFun h i))
    have hq : star (x : k → ℂ) ⬝ᵥ ((1 - Xᴴ * X) *ᵥ (x : k → ℂ)) =
        ((‖x‖ ^ 2 - ‖X.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪x, (1 - Xᴴ * X).toEuclideanLin x⟫_ℂ =
          star (x : k → ℂ) ⬝ᵥ ((1 - Xᴴ * X) *ᵥ (x : k → ℂ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [← h1, map_sub, LinearMap.sub_apply, inner_sub_right]
      have hid : ⟪x, (1 : Matrix k k ℂ).toEuclideanLin x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [hid, Matrix.inner_conjTranspose_mul_self_toEuclideanLin]; push_cast; rfl
    rw [hq, Complex.zero_lt_real] at hpos
    nlinarith [norm_nonneg x, norm_nonneg (X.toEuclideanLin x)]
  have hX_norm_le : ‖X‖ ≤ 1 :=
    Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · simpa using le_of_lt (hnorm_lt x hx)
  have h1X_det : IsUnit (1 - X).det := by
    rw [← mulVec_injective_iff_isUnit_det]
    intro v₁ v₂ h
    have hv : (1 - X) *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hXv : X *ᵥ (v₁ - v₂) = v₁ - v₂ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv; exact hv.symm
    by_contra hne
    have hlt := hnorm_lt (WithLp.toLp 2 (v₁ - v₂)) (fun h0 ↦ hne (funext fun i ↦
      sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) i)))
    have heq : X.toEuclideanLin (WithLp.toLp 2 (v₁ - v₂)) = WithLp.toLp 2 (v₁ - v₂) :=
      PiLp.ext fun i ↦ congrFun hXv i
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have h1Xh_det : IsUnit (1 - Xᴴ).det := by
    rw [show (1 - Xᴴ) = (1 - X)ᴴ by simp, Matrix.det_conjTranspose]
    exact h1X_det.map (starRingEnd ℂ)
  let D₁ : Matrix k k ℂ := CFC.sqrt (1 - Xᴴ * X)
  let D₂ : Matrix k k ℂ := CFC.sqrt (1 - X * Xᴴ)
  have hD₁_sq : D₁ * D₁ = 1 - Xᴴ * X := CFC.sqrt_mul_sqrt_self _ hX₁.posSemidef.nonneg
  have hD₂_sq : D₂ * D₂ = 1 - X * Xᴴ := CFC.sqrt_mul_sqrt_self _ hX₂.posSemidef.nonneg
  have hD₁_herm : D₁ᴴ = D₁ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hD₂_herm : D₂ᴴ = D₂ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hcomm : D₂ * X = X * D₁ := contraction_defect_comm hX₁ hX₂
  have hcommH : Xᴴ * D₂ = D₁ * Xᴴ := by
    simpa [Matrix.conjTranspose_mul, hD₁_herm, hD₂_herm] using congrArg Matrix.conjTranspose hcomm
  let U : Matrix k k ℂ := D₁ * (1 - X)⁻¹ * D₂ - Xᴴ
  have hU_unitary : Uᴴ * U = 1 := by
    have hinv_conj : ((1 - X)⁻¹)ᴴ = (1 - Xᴴ)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv]; simp
    have hUh : Uᴴ = D₂ * (1 - Xᴴ)⁻¹ * D₁ - X := by
      simp [U, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hD₁_herm, hD₂_herm,
        hinv_conj, Matrix.mul_assoc]
    have hmid : (1 - Xᴴ)⁻¹ * (1 - Xᴴ * X) * (1 - X)⁻¹ - (1 - Xᴴ)⁻¹ * Xᴴ - X * (1 - X)⁻¹ = 1 := by
      have hL : (1 - Xᴴ)⁻¹ * (1 - Xᴴ) = 1 := Matrix.nonsing_inv_mul _ h1Xh_det
      have hR : (1 - X) * (1 - X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h1X_det
      have h1 : (1 - Xᴴ)⁻¹ * (Xᴴ * (1 - X)) * (1 - X)⁻¹ = (1 - Xᴴ)⁻¹ * Xᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one]
      have h2 : (1 - Xᴴ)⁻¹ * ((1 - Xᴴ) * X) * (1 - X)⁻¹ = X * (1 - X)⁻¹ := by
        rw [← Matrix.mul_assoc (1 - Xᴴ)⁻¹ (1 - Xᴴ), hL, Matrix.one_mul]
      have hpoly : (1 - Xᴴ * X) - Xᴴ * (1 - X) - (1 - Xᴴ) * X = (1 - Xᴴ) * (1 - X) := by
        noncomm_ring
      calc (1 - Xᴴ)⁻¹ * (1 - Xᴴ * X) * (1 - X)⁻¹ - (1 - Xᴴ)⁻¹ * Xᴴ - X * (1 - X)⁻¹
          = (1 - Xᴴ)⁻¹ * ((1 - Xᴴ * X) - Xᴴ * (1 - X) - (1 - Xᴴ) * X) * (1 - X)⁻¹ := by
            rw [← h1, ← h2]; simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = ((1 - Xᴴ)⁻¹ * (1 - Xᴴ)) * ((1 - X) * (1 - X)⁻¹) := by
            rw [hpoly]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL, hR, Matrix.one_mul]
    rw [hUh]
    calc (D₂ * (1 - Xᴴ)⁻¹ * D₁ - X) * (D₁ * (1 - X)⁻¹ * D₂ - Xᴴ)
        = D₂ * (1 - Xᴴ)⁻¹ * (D₁ * D₁) * (1 - X)⁻¹ * D₂ -
            D₂ * (1 - Xᴴ)⁻¹ * (D₁ * Xᴴ) - (X * D₁) * (1 - X)⁻¹ * D₂ + X * Xᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = D₂ * ((1 - Xᴴ)⁻¹ * (1 - Xᴴ * X) * (1 - X)⁻¹ - (1 - Xᴴ)⁻¹ * Xᴴ - X * (1 - X)⁻¹) * D₂ +
            X * Xᴴ := by
          rw [hD₁_sq, ← hcommH, ← hcomm]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = 1 := by rw [hmid, Matrix.mul_one, hD₂_sq, sub_add_cancel]
  have hU_norm : ‖U‖ ≤ 1 :=
    Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ by
      have hsq : ((‖U.toEuclideanLin x‖ : ℝ) : ℂ) ^ 2 = ((‖x‖ : ℝ) : ℂ) ^ 2 := by
        have h1 := Matrix.inner_conjTranspose_mul_self_toEuclideanLin U x
        rw [hU_unitary] at h1
        simpa [inner_self_eq_norm_sq_to_K] using h1.symm
      have hsq' : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hsq
      nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]
  refine ⟨h1X_det, ?_⟩
  rw [show D₁ * (1 - X)⁻¹ * D₂ = U + Xᴴ by simp [U]]
  calc ‖U + Xᴴ‖ ≤ ‖U‖ + ‖Xᴴ‖ := norm_add_le U Xᴴ
    _ = ‖U‖ + ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ 1 + 1 := add_le_add hU_norm hX_norm_le
    _ = 2 := by norm_num

private lemma l2_opNorm_mul_inv_sqrt_le {p k : Type*} [Fintype p] [Fintype k] [DecidableEq k]
    {M : Matrix p k ℂ} {A : Matrix k k ℂ} {s : ℝ} (hs : 0 < s) (hA : A.PosDef)
    (hdom : (s • A - Mᴴ * M).PosDef) :
    ‖M * (CFC.sqrt A)⁻¹‖ ≤ Real.sqrt s := by
  let D : Matrix k k ℂ := CFC.sqrt A
  have hD_sq : D * D = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hD_herm : Dᴴ = D := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hD_det : IsUnit D.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hDinv_herm : (D⁻¹)ᴴ = D⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hD_herm]
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg s) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · let y : EuclideanSpace ℂ k := D⁻¹.toEuclideanLin x
    have hy : (y : k → ℂ) ≠ 0 := fun h0 ↦ hx (by
      have hx0 : (x : k → ℂ) = 0 := by
        simpa [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hD_det] using congrArg (D *ᵥ ·) h0
      exact PiLp.ext fun i ↦ congrFun hx0 i)
    have hpos := hdom.dotProduct_mulVec_pos hy
    have hq : star (y : k → ℂ) ⬝ᵥ ((s • A - Mᴴ * M) *ᵥ (y : k → ℂ)) =
        ((s * ‖x‖ ^ 2 - ‖(M * D⁻¹).toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪y, (s • A - Mᴴ * M).toEuclideanLin y⟫_ℂ =
          star (y : k → ℂ) ⬝ᵥ ((s • A - Mᴴ * M) *ᵥ (y : k → ℂ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [← h1, map_sub, LinearMap.sub_apply, inner_sub_right]
      have hA_term : ⟪y, (s • A).toEuclideanLin y⟫_ℂ = ((s * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        have hDA : D⁻¹ᴴ * A * D⁻¹ = 1 := by
          rw [hDinv_herm, ← hD_sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD_det,
            Matrix.one_mul, Matrix.mul_nonsing_inv _ hD_det]
        calc ⟪y, (s • A).toEuclideanLin y⟫_ℂ
            = (s : ℂ) * ⟪y, A.toEuclideanLin y⟫_ℂ := by
              rw [show (s • A).toEuclideanLin y = (s : ℂ) • A.toEuclideanLin y by
                ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul],
                inner_smul_right]
          _ = (s : ℂ) * ⟪x, (D⁻¹ᴴ * A * D⁻¹).toEuclideanLin x⟫_ℂ := by
              simp [y, Matrix.inner_toEuclideanLin_eq_inner_conjTranspose, Matrix.mul_assoc]
          _ = ((s * ‖x‖ ^ 2 : ℝ) : ℂ) := by rw [hDA]; simp [inner_self_eq_norm_sq_to_K]
      have hM_term : ⟪y, (Mᴴ * M).toEuclideanLin y⟫_ℂ =
          ((‖(M * D⁻¹).toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.inner_conjTranspose_mul_self_toEuclideanLin]; simp [y]
      rw [hA_term, hM_term]; push_cast; rfl
    rw [hq, Complex.zero_lt_real] at hpos
    change ‖(M * D⁻¹).toEuclideanLin x‖ ≤ Real.sqrt s * ‖x‖
    have hsq : ‖(M * D⁻¹).toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt s * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hs)]; linarith
    have hrhs : 0 ≤ Real.sqrt s * ‖x‖ := mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg x)
    nlinarith [norm_nonneg ((M * D⁻¹).toEuclideanLin x), hrhs]

private lemma stackCols_mul_fromBlocks_diag_mul_conjTranspose {k r m : Type*}
    [Fintype r] [Fintype m] [DecidableEq m]
    (X : Matrix k r ℂ) (Y : Matrix k m ℂ) (S₁ : Matrix r r ℂ) (s : ℝ) :
    stackCols X Y * Matrix.fromBlocks S₁ 0 0 (s • (1 : Matrix m m ℂ)) * (stackCols X Y)ᴴ =
      X * S₁ * Xᴴ + s • (Y * Yᴴ) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, stackCols_apply_inl, stackCols_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.add_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.real_smul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma schur_projected_lyapunov_posDef {r k m : Type*}
    [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k] [Fintype m]
    {A : Matrix (r ⊕ k) (r ⊕ k) ℝ} {B : Matrix (r ⊕ k) m ℝ} {σ₁ : r → ℝ} {s : ℝ} {z : ℂ}
    (hz : ‖z‖ = 1)
    (hLyap : (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) -
      A * Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) * Aᵀ - B * Bᵀ).PosDef)
    (hU₁ : IsUnit (z • (1 : Matrix r r ℂ) - A.toBlocks₁₁.map Complex.ofRealHom).det) :
    let R₁ : Matrix r r ℂ := (z • (1 : Matrix r r ℂ) - A.toBlocks₁₁.map Complex.ofRealHom)⁻¹
    let Atilde : Matrix k k ℂ :=
      A.toBlocks₂₂.map Complex.ofRealHom +
        A.toBlocks₂₁.map Complex.ofRealHom * R₁ * A.toBlocks₁₂.map Complex.ofRealHom
    let Btilde : Matrix k m ℂ :=
      (Matrix.of fun i j ↦ B (Sum.inr i) j).map Complex.ofRealHom +
        A.toBlocks₂₁.map Complex.ofRealHom * R₁ *
          (Matrix.of fun i j ↦ B (Sum.inl i) j).map Complex.ofRealHom
    (s • (1 - Atilde * Atildeᴴ) - Btilde * Btildeᴴ).PosDef := by
  intro R₁ Atilde Btilde
  have hzz' : star z * z = 1 := star_mul_eq_one_of_norm_eq_one hz
  have hR₁L : R₁ * (z • 1 - A.toBlocks₁₁.map Complex.ofRealHom) = 1 :=
    Matrix.nonsing_inv_mul _ hU₁
  let Ac₁₁ := A.toBlocks₁₁.map Complex.ofRealHom
  let Ac₂₁ := A.toBlocks₂₁.map Complex.ofRealHom
  let Sc₁ : Matrix r r ℂ := (Matrix.diagonal σ₁).map Complex.ofRealHom
  let L : Matrix k (r ⊕ k) ℂ := stackCols (Ac₂₁ * R₁) (1 : Matrix k k ℂ)
  have hLh_inj : Function.Injective Lᴴ.mulVec := fun v₁ v₂ h ↦ funext fun i ↦ by
    simpa [L, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, stackCols_apply_inr,
      Matrix.one_apply] using congrFun h (Sum.inr i)
  have hPos : (L * (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) -
      A * Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) * Aᵀ - B * Bᵀ).map Complex.ofRealHom *
      Lᴴ).PosDef := by
    simpa using posDef_conjTranspose_mul_mul_of_injective (posDef_map_ofReal hLyap) (K := Lᴴ)
      hLh_inj
  have hLA : L * A.map Complex.ofRealHom = stackCols (z • (Ac₂₁ * R₁)) Atilde := by
    have hR1A : Ac₂₁ * R₁ * Ac₁₁ + Ac₂₁ = z • (Ac₂₁ * R₁) := by
      have h1 : R₁ * Ac₁₁ = z • R₁ - 1 := by
        have := hR₁L; rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
        exact eq_sub_of_add_eq' (by rw [← this, sub_add_cancel])
      rw [Matrix.mul_assoc, h1, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
    ext i j; cases j with
    | inl j =>
      simpa [L, Ac₁₁, Ac₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.toBlocks₂₁, Matrix.one_apply, stackCols_apply_inl] using
        congrFun (congrFun hR1A i) j
    | inr j =>
      simp [L, Atilde, Ac₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply, stackCols_apply_inr, add_comm]
  have hLB : L * B.map Complex.ofRealHom = Btilde := by
    ext i j
    simp [L, Btilde, Ac₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
      Matrix.one_apply, add_comm]
  have hEq : L * (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) -
      A * Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) * Aᵀ - B * Bᵀ).map Complex.ofRealHom * Lᴴ =
      s • (1 - Atilde * Atildeᴴ) - Btilde * Btildeᴴ := by
    have hS_c : (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s))).map Complex.ofRealHom =
        Matrix.fromBlocks Sc₁ 0 0 (s • (1 : Matrix k k ℂ)) := by
      ext i j; rcases i with i | i <;> rcases j with j | j
      · by_cases h : i = j <;> simp [Sc₁, h]
      · simp
      · simp
      · by_cases h : i = j <;> simp [Complex.real_smul, h]
    have hAtr : Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hBtr : Bᵀ.map Complex.ofRealHom = (B.map Complex.ofRealHom)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, hS_c, hAtr, hBtr, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul]
    have hB_t : L * (B.map Complex.ofRealHom * (B.map Complex.ofRealHom)ᴴ) * Lᴴ =
        Btilde * Btildeᴴ := by rw [← hLB]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hS_t : L * Matrix.fromBlocks Sc₁ 0 0 (s • (1 : Matrix k k ℂ)) * Lᴴ =
        (Ac₂₁ * R₁) * Sc₁ * (Ac₂₁ * R₁)ᴴ + s • (1 : Matrix k k ℂ) := by
      simpa [L] using stackCols_mul_fromBlocks_diag_mul_conjTranspose
        (Ac₂₁ * R₁) (1 : Matrix k k ℂ) Sc₁ s
    have hA_t : L * (A.map Complex.ofRealHom *
        Matrix.fromBlocks Sc₁ 0 0 (s • (1 : Matrix k k ℂ)) *
        (A.map Complex.ofRealHom)ᴴ) * Lᴴ =
        (Ac₂₁ * R₁) * Sc₁ * (Ac₂₁ * R₁)ᴴ + s • (Atilde * Atildeᴴ) := by
      have h1 : L * (A.map Complex.ofRealHom *
          Matrix.fromBlocks Sc₁ 0 0 (s • (1 : Matrix k k ℂ)) *
          (A.map Complex.ofRealHom)ᴴ) * Lᴴ =
          (L * A.map Complex.ofRealHom) *
          Matrix.fromBlocks Sc₁ 0 0 (s • (1 : Matrix k k ℂ)) *
          (L * A.map Complex.ofRealHom)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hLA, stackCols_mul_fromBlocks_diag_mul_conjTranspose]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz',
        one_smul]
    rw [hB_t, hS_t, hA_t, smul_sub]; abel
  rwa [hEq] at hPos

private lemma submatrix_inl_genLyap_posDef {r k m : Type*}
    [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k] [Fintype m]
    {A : Matrix (r ⊕ k) (r ⊕ k) ℝ} {B : Matrix (r ⊕ k) m ℝ} {σ₁ : r → ℝ} {s : ℝ}
    (hs : 0 < s)
    (hLyap : (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) -
      A * Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) * Aᵀ - B * Bᵀ).PosDef) :
    (Matrix.diagonal σ₁ - A.toBlocks₁₁ * Matrix.diagonal σ₁ * A.toBlocks₁₁ᵀ -
      (Matrix.of fun i j ↦ B (Sum.inl i) j) * (Matrix.of fun i j ↦ B (Sum.inl i) j)ᵀ).PosDef := by
  have htl := hLyap.submatrix Sum.inl_injective
  have hEq : (Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) -
      A * Matrix.diagonal (Sum.elim σ₁ (fun _ ↦ s)) * Aᵀ - B * Bᵀ).submatrix Sum.inl Sum.inl =
      (Matrix.diagonal σ₁ - A.toBlocks₁₁ * Matrix.diagonal σ₁ * A.toBlocks₁₁ᵀ -
        (Matrix.of fun i j ↦ B (Sum.inl i) j) * (Matrix.of fun i j ↦ B (Sum.inl i) j)ᵀ) -
      s • (A.toBlocks₁₂ * A.toBlocks₁₂ᵀ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
    simp [Finset.mul_sum, mul_assoc, mul_left_comm]; ring
  rw [hEq] at htl
  have hpsd : (A.toBlocks₁₂ * A.toBlocks₁₂ᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A.toBlocks₁₂
  rw [show Matrix.diagonal σ₁ - A.toBlocks₁₁ * Matrix.diagonal σ₁ * A.toBlocks₁₁ᵀ -
      (Matrix.of fun i j ↦ B (Sum.inl i) j) * (Matrix.of fun i j ↦ B (Sum.inl i) j)ᵀ =
    ((Matrix.diagonal σ₁ - A.toBlocks₁₁ * Matrix.diagonal σ₁ * A.toBlocks₁₁ᵀ -
        (Matrix.of fun i j ↦ B (Sum.inl i) j) * (Matrix.of fun i j ↦ B (Sum.inl i) j)ᵀ) -
      s • (A.toBlocks₁₂ * A.toBlocks₁₂ᵀ)) + s • (A.toBlocks₁₂ * A.toBlocks₁₂ᵀ) by abel]
  exact htl.add_posSemidef (hpsd.smul (le_of_lt hs))

/-- One-step generalized balanced truncation on a block-partitioned state space `r ⊕ k` where
the truncated block has constant generalized Hankel singular value `s > 0`. -/
theorem oneStep_balanced_truncation {r k m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] [Fintype p]
    {sys : DiscreteLTI (r ⊕ k) m p} {σ₁ : r → ℝ} {s : ℝ}
    (hs : 0 < s) (hbal : sys.IsBalancedGLB (Sum.elim σ₁ (fun _ ↦ s))) :
    let sys₁ : DiscreteLTI r m p :=
      ⟨sys.A.toBlocks₁₁, Matrix.of fun i j ↦ sys.B (Sum.inl i) j,
       Matrix.of fun i j ↦ sys.C i (Sum.inl j), sys.D⟩
    sys₁.IsBalancedGLB σ₁ ∧ sys₁.A.IsSchurStable ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖sys.transferFn z - sys₁.transferFn z‖ ≤ 2 * s := by
  classical
  intro sys₁
  rw [DiscreteLTI.isBalancedGLB_iff, DiscreteLTI.isGenCtrbGramian_iff,
    DiscreteLTI.isGenObsvGramian_iff] at hbal
  let A₁₁ := sys.A.toBlocks₁₁; let A₁₂ := sys.A.toBlocks₁₂
  let A₂₁ := sys.A.toBlocks₂₁; let A₂₂ := sys.A.toBlocks₂₂
  let B₁ : Matrix r m ℝ := Matrix.of fun i j ↦ sys.B (Sum.inl i) j
  let B₂ : Matrix k m ℝ := Matrix.of fun i j ↦ sys.B (Sum.inr i) j
  let C₁ : Matrix p r ℝ := Matrix.of fun i j ↦ sys.C i (Sum.inl j)
  let C₂ : Matrix p k ℝ := Matrix.of fun i j ↦ sys.C i (Sum.inr j)
  have hσ₁ : ∀ i, 0 < σ₁ i := fun i ↦ by simpa using hbal.1 (Sum.inl i)
  have hCtrb₁ : sys₁.IsGenCtrbGramian (Matrix.diagonal σ₁) :=
    (DiscreteLTI.isGenCtrbGramian_iff _ _).mpr
      ⟨Matrix.PosDef.diagonal hσ₁, submatrix_inl_genLyap_posDef hs hbal.2.1.2⟩
  have hObsv₁ : sys₁.IsGenObsvGramian (Matrix.diagonal σ₁) := by
    rw [DiscreteLTI.isGenObsvGramian_iff]
    refine ⟨Matrix.PosDef.diagonal hσ₁, ?_⟩
    have h1 := submatrix_inl_genLyap_posDef (A := sys.Aᵀ) (B := sys.Cᵀ) hs
      (by simpa [Matrix.transpose_transpose] using hbal.2.2.2)
    have hA : sys.Aᵀ.toBlocks₁₁ = sys₁.Aᵀ := rfl
    have hC : (Matrix.of fun i j ↦ sys.Cᵀ (Sum.inl i) j) = sys₁.Cᵀ := rfl
    rwa [hA, hC, Matrix.transpose_transpose, Matrix.transpose_transpose] at h1
  have hbal₁ : sys₁.IsBalancedGLB σ₁ :=
    (DiscreteLTI.isBalancedGLB_iff _ _).mpr ⟨hσ₁, hCtrb₁, hObsv₁⟩
  have hstab₁ : sys₁.A.IsSchurStable := isSchurStable_of_isGenCtrbGramian hCtrb₁
  refine ⟨hbal₁, hstab₁, fun z hz ↦ ?_⟩
  have hzz : z * star z = 1 := mul_star_eq_one_of_norm_eq_one hz
  have hzz' : star z * z = 1 := star_mul_eq_one_of_norm_eq_one hz
  let Ac₁₁ := A₁₁.map Complex.ofRealHom; let Ac₁₂ := A₁₂.map Complex.ofRealHom
  let Ac₂₁ := A₂₁.map Complex.ofRealHom; let Ac₂₂ := A₂₂.map Complex.ofRealHom
  let Bc₁ := B₁.map Complex.ofRealHom; let Bc₂ := B₂.map Complex.ofRealHom
  let Cc₁ := C₁.map Complex.ofRealHom; let Cc₂ := C₂.map Complex.ofRealHom
  have hU₁ : IsUnit (z • (1 : Matrix r r ℂ) - Ac₁₁).det :=
    isUnit_det_unitCircle_sub_of_isSchurStable hstab₁ z hz
  let R₁ : Matrix r r ℂ := (z • (1 : Matrix r r ℂ) - Ac₁₁)⁻¹
  have hR₁L : R₁ * (z • 1 - Ac₁₁) = 1 := Matrix.nonsing_inv_mul _ hU₁
  have hR₁R : (z • 1 - Ac₁₁) * R₁ = 1 := Matrix.mul_nonsing_inv _ hU₁
  let Atilde : Matrix k k ℂ := Ac₂₂ + Ac₂₁ * R₁ * Ac₁₂
  let Btilde : Matrix k m ℂ := Bc₂ + Ac₂₁ * R₁ * Bc₁
  let Ctilde : Matrix p k ℂ := Cc₂ + Cc₁ * R₁ * Ac₁₂
  have hPc_pos : (s • (1 - Atilde * Atildeᴴ) - Btilde * Btildeᴴ).PosDef :=
    schur_projected_lyapunov_posDef hz hbal.2.1.2 hU₁
  have hPo_pos : (s • (1 - Atildeᴴ * Atilde) - Ctildeᴴ * Ctilde).PosDef := by
    have hM_h : star z • (1 : Matrix r r ℂ) - sys.Aᵀ.toBlocks₁₁.map Complex.ofRealHom =
        (z • (1 : Matrix r r ℂ) - Ac₁₁)ᴴ := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Ac₁₁, A₁₁, Matrix.toBlocks₁₁, Matrix.conjTranspose_apply]
      · simp [Ac₁₁, A₁₁, Matrix.toBlocks₁₁, Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hU₁' : IsUnit (star z • (1 : Matrix r r ℂ) -
        sys.Aᵀ.toBlocks₁₁.map Complex.ofRealHom).det := by
      rw [hM_h, Matrix.det_conjTranspose]; exact hU₁.map (starRingEnd ℂ)
    have hdual := schur_projected_lyapunov_posDef (A := sys.Aᵀ) (B := sys.Cᵀ) (by simpa using hz)
      (by simpa [Matrix.transpose_transpose] using hbal.2.2.2) hU₁'
    have hR₁_h : (star z • (1 : Matrix r r ℂ) - sys.Aᵀ.toBlocks₁₁.map Complex.ofRealHom)⁻¹ =
        R₁ᴴ := by rw [hM_h, ← Matrix.conjTranspose_nonsing_inv]
    have hAt : sys.Aᵀ.toBlocks₂₂.map Complex.ofRealHom +
        sys.Aᵀ.toBlocks₂₁.map Complex.ofRealHom *
          (star z • (1 : Matrix r r ℂ) - sys.Aᵀ.toBlocks₁₁.map Complex.ofRealHom)⁻¹ *
          sys.Aᵀ.toBlocks₁₂.map Complex.ofRealHom = Atildeᴴ := by
      rw [hR₁_h, show sys.Aᵀ.toBlocks₂₁.map Complex.ofRealHom = Ac₁₂ᴴ by
          ext i j
          simp [Ac₁₂, A₁₂, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply],
        show sys.Aᵀ.toBlocks₁₂.map Complex.ofRealHom = Ac₂₁ᴴ by
          ext i j
          simp [Ac₂₁, A₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply],
        show sys.Aᵀ.toBlocks₂₂.map Complex.ofRealHom = Ac₂₂ᴴ by
          ext i j; simp [Ac₂₂, A₂₂, Matrix.toBlocks₂₂, Matrix.conjTranspose_apply]]
      simp [Atilde, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hCt : (Matrix.of fun i j ↦ sys.Cᵀ (Sum.inr i) j).map Complex.ofRealHom +
        sys.Aᵀ.toBlocks₂₁.map Complex.ofRealHom *
          (star z • (1 : Matrix r r ℂ) - sys.Aᵀ.toBlocks₁₁.map Complex.ofRealHom)⁻¹ *
          (Matrix.of fun i j ↦ sys.Cᵀ (Sum.inl i) j).map Complex.ofRealHom = Ctildeᴴ := by
      rw [hR₁_h, show sys.Aᵀ.toBlocks₂₁.map Complex.ofRealHom = Ac₁₂ᴴ by
          ext i j
          simp [Ac₁₂, A₁₂, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply],
        show (Matrix.of fun i j ↦ sys.Cᵀ (Sum.inl i) j).map Complex.ofRealHom = Cc₁ᴴ by
          ext i j; simp [Cc₁, C₁, Matrix.conjTranspose_apply],
        show (Matrix.of fun i j ↦ sys.Cᵀ (Sum.inr i) j).map Complex.ofRealHom = Cc₂ᴴ by
          ext i j; simp [Cc₂, C₂, Matrix.conjTranspose_apply]]
      simp [Ctilde, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    dsimp only at hdual
    rwa [hAt, hCt, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at hdual
  let X : Matrix k k ℂ := star z • Atilde
  have hX₁_eq : 1 - Xᴴ * X = 1 - Atildeᴴ * Atilde := by
    simp only [X, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_star, hzz', one_smul]
  have hX₂_eq : 1 - X * Xᴴ = 1 - Atilde * Atildeᴴ := by
    simp only [X, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_star, hzz, one_smul]
  have hX₁_pos : (1 - Xᴴ * X).PosDef := by
    rw [hX₁_eq]
    have h1 := (hPo_pos.add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self Ctilde)).smul (inv_pos.mpr hs)
    rwa [sub_add_cancel, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h1
  have hX₂_pos : (1 - X * Xᴴ).PosDef := by
    rw [hX₂_eq]
    have h1 := (hPc_pos.add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose Btilde)).smul (inv_pos.mpr hs)
    rwa [sub_add_cancel, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h1
  obtain ⟨h1X_det, hdefect_norm⟩ := contraction_defect_norm_le_two hX₁_pos hX₂_pos
  have hzAtilde : z • (1 : Matrix k k ℂ) - Atilde = z • (1 - X) := by
    rw [smul_sub, smul_smul, hzz, one_smul]
  have hAtilde_det : IsUnit (z • (1 : Matrix k k ℂ) - Atilde).det := by
    rw [hzAtilde, Matrix.det_smul]
    exact ((IsUnit.mk0 z (fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz)).pow _).mul h1X_det
  have hAtilde_inv : (z • (1 : Matrix k k ℂ) - Atilde)⁻¹ = star z • (1 - X)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hzAtilde, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul,
      Matrix.mul_nonsing_inv _ h1X_det]
  have hdiff : sys.transferFn z - sys₁.transferFn z =
      Ctilde * (z • (1 : Matrix k k ℂ) - Atilde)⁻¹ * Btilde := by
    let E_L : Matrix (r ⊕ k) (r ⊕ k) ℂ := Matrix.fromBlocks 1 0 (Ac₂₁ * R₁) 1
    let E_R : Matrix (r ⊕ k) (r ⊕ k) ℂ := Matrix.fromBlocks 1 (R₁ * Ac₁₂) 0 1
    have hSchur : E_L * (z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom) * E_R =
        Matrix.fromBlocks (z • 1 - Ac₁₁) 0 0 (z • 1 - Atilde) := by
      have hM_blk : z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom =
          Matrix.fromBlocks (z • 1 - Ac₁₁) (-Ac₁₂) (-Ac₂₁) (z • 1 - Ac₂₂) := by
        ext i j; cases i <;> cases j <;> simp [Ac₁₁, Ac₁₂, Ac₂₁, Ac₂₂, A₁₁, A₁₂, A₂₁, A₂₂,
          Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          Matrix.one_apply]
      rw [hM_blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h21 : Ac₂₁ * R₁ * (z • 1 - Ac₁₁) + -Ac₂₁ = 0 := by
        rw [Matrix.mul_assoc, hR₁L, Matrix.mul_one, add_neg_cancel]
      have h12 : (z • 1 - Ac₁₁) * (R₁ * Ac₁₂) + -Ac₁₂ = 0 := by
        rw [← Matrix.mul_assoc, hR₁R, Matrix.one_mul, add_neg_cancel]
      have h22 : Ac₂₁ * R₁ * -Ac₁₂ + (z • 1 - Ac₂₂) = z • 1 - Atilde := by
        simp [Atilde, sub_eq_add_neg, add_comm, add_left_comm]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, h21, h12, h22]
    have hM_inv : (z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom)⁻¹ =
        E_R * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L := by
      apply Matrix.inv_eq_right_inv
      have h1 : E_L * (z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom) *
          (E_R * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L) = E_L := by
        calc E_L * (z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom) *
              (E_R * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L)
            = (E_L * (z • (1 : Matrix (r ⊕ k) (r ⊕ k) ℂ) - sys.A.map Complex.ofRealHom) * E_R) *
                Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L := by simp only [Matrix.mul_assoc]
          _ = E_L := by
              rw [hSchur, Matrix.fromBlocks_multiply]
              simp [hR₁R, Matrix.mul_nonsing_inv _ hAtilde_det]
      have hEL_left : Matrix.fromBlocks 1 0 (-(Ac₂₁ * R₁)) 1 * E_L = 1 := by
        simp [E_L, Matrix.fromBlocks_multiply]
      have h2 := congrArg (Matrix.fromBlocks 1 0 (-(Ac₂₁ * R₁)) 1 * ·) h1
      simp only [← Matrix.mul_assoc] at h2
      rw [hEL_left, Matrix.one_mul] at h2
      simpa only [Matrix.mul_assoc] using h2
    have hB_blk : sys.B.map Complex.ofRealHom = stackRows Bc₁ Bc₂ := by
      ext i j; cases i <;> simp [Bc₁, Bc₂, B₁, B₂]
    have hC_blk : sys.C.map Complex.ofRealHom = stackCols Cc₁ Cc₂ := by
      ext i j; cases j <;> simp [Cc₁, Cc₂, C₁, C₂]
    have hCE : stackCols Cc₁ Cc₂ * E_R = stackCols Cc₁ Ctilde := by
      ext i j; cases j with
      | inl j => simp [E_R, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      | inr j =>
        simp only [E_R, Ctilde, Matrix.mul_apply, Fintype.sum_sum_type, stackCols_apply_inl,
          stackCols_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, Matrix.add_apply]
        rw [add_comm]; congr 1
        exact congrFun (congrFun (Matrix.mul_assoc Cc₁ R₁ Ac₁₂).symm i) j
    have hEB : E_L * stackRows Bc₁ Bc₂ = stackRows Bc₁ Btilde := by
      ext i j; cases i with
      | inl i => simp [E_L, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      | inr i =>
        simp only [E_L, Btilde, Matrix.mul_apply, Fintype.sum_sum_type, stackRows_apply_inl,
          stackRows_apply_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Matrix.add_apply]
        rw [add_comm]
    rw [DiscreteLTI.transferFn_def, DiscreteLTI.transferFn_def, hM_inv, hC_blk, hB_blk]
    have hprod : stackCols Cc₁ Cc₂ * (E_R * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L) *
        stackRows Bc₁ Bc₂ = Cc₁ * R₁ * Bc₁ + Ctilde * (z • 1 - Atilde)⁻¹ * Btilde := by
      calc stackCols Cc₁ Cc₂ * (E_R * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ * E_L) *
            stackRows Bc₁ Bc₂
          = (stackCols Cc₁ Cc₂ * E_R) * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ *
              (E_L * stackRows Bc₁ Bc₂) := by simp only [Matrix.mul_assoc]
        _ = stackCols Cc₁ Ctilde * Matrix.fromBlocks R₁ 0 0 (z • 1 - Atilde)⁻¹ *
              stackRows Bc₁ Btilde := by rw [hCE, hEB]
        _ = Cc₁ * R₁ * Bc₁ + Ctilde * (z • 1 - Atilde)⁻¹ * Btilde := by
            ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul]
    rw [hprod]
    change (Cc₁ * R₁ * Bc₁ + Ctilde * (z • 1 - Atilde)⁻¹ * Btilde + sys.D.map Complex.ofRealHom) -
      (Cc₁ * R₁ * Bc₁ + sys.D.map Complex.ofRealHom) = Ctilde * (z • 1 - Atilde)⁻¹ * Btilde
    abel
  let D₁ : Matrix k k ℂ := CFC.sqrt (1 - Xᴴ * X)
  let D₂ : Matrix k k ℂ := CFC.sqrt (1 - X * Xᴴ)
  have hD₁_det : IsUnit D₁.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact hX₁_pos.isStrictlyPositive.isUnit_cfcSqrt _
  have hD₂_det : IsUnit D₂.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact hX₂_pos.isStrictlyPositive.isUnit_cfcSqrt _
  have hC_bound : ‖Ctilde * D₁⁻¹‖ ≤ Real.sqrt s :=
    l2_opNorm_mul_inv_sqrt_le hs hX₁_pos (by rwa [hX₁_eq])
  have hB_bound : ‖D₂⁻¹ * Btilde‖ ≤ Real.sqrt s := by
    have hD₂inv_herm : (D₂⁻¹)ᴴ = D₂⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
    rw [← Matrix.l2_opNorm_conjTranspose (D₂⁻¹ * Btilde), Matrix.conjTranspose_mul, hD₂inv_herm]
    exact l2_opNorm_mul_inv_sqrt_le hs hX₂_pos (by simpa [hX₂_eq] using hPc_pos)
  rw [hdiff, hAtilde_inv, Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_star, hz, one_mul]
  have hfact : (Ctilde * D₁⁻¹) * (D₁ * (1 - X)⁻¹ * D₂) * (D₂⁻¹ * Btilde) =
      Ctilde * (1 - X)⁻¹ * Btilde := by
    calc (Ctilde * D₁⁻¹) * (D₁ * (1 - X)⁻¹ * D₂) * (D₂⁻¹ * Btilde)
        = Ctilde * (D₁⁻¹ * D₁) * (1 - X)⁻¹ * (D₂ * D₂⁻¹) * Btilde := by simp only [Matrix.mul_assoc]
      _ = Ctilde * (1 - X)⁻¹ * Btilde := by
          rw [Matrix.nonsing_inv_mul _ hD₁_det, Matrix.mul_nonsing_inv _ hD₂_det,
            Matrix.mul_one, Matrix.mul_one]
  rw [← hfact]
  calc ‖(Ctilde * D₁⁻¹) * (D₁ * (1 - X)⁻¹ * D₂) * (D₂⁻¹ * Btilde)‖
      ≤ ‖(Ctilde * D₁⁻¹) * (D₁ * (1 - X)⁻¹ * D₂)‖ * ‖D₂⁻¹ * Btilde‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Ctilde * D₁⁻¹‖ * ‖D₁ * (1 - X)⁻¹ * D₂‖) * ‖D₂⁻¹ * Btilde‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (Real.sqrt s * 2) * Real.sqrt s := by gcongr
    _ = 2 * s := by rw [mul_comm (Real.sqrt s) 2, mul_assoc, Real.mul_self_sqrt (le_of_lt hs)]

private def prefixSum {κ : ℕ} (mult : Fin κ → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin κ, if i.1 < k then mult i else 0

private lemma prefixSum_succ {κ : ℕ} (mult : Fin κ → ℕ) {k : ℕ} (hk : k < κ) :
    prefixSum mult (k + 1) = prefixSum mult k + mult ⟨k, hk⟩ := by
  unfold prefixSum
  have hsplit : ∀ i : Fin κ, (if i.1 < k + 1 then mult i else 0) =
      (if i.1 < k then mult i else 0) + (if i = ⟨k, hk⟩ then mult i else 0) := fun i ↦ by
    by_cases hi : i.1 < k
    · simp [hi, show i ≠ ⟨k, hk⟩ from fun h ↦ by subst h; exact lt_irrefl _ hi,
        Nat.lt_succ_of_lt hi]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hne' : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
        simp [hi, heq, show ¬ i.1 < k + 1 by omega]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma prefixSum_mono {κ : ℕ} (mult : Fin κ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum mult a ≤ prefixSum mult b :=
  Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega

private lemma prefixSum_top {κ : ℕ} (mult : Fin κ → ℕ) :
    prefixSum mult κ = ∑ i : Fin κ, mult i :=
  Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private def finTrunc {n r : ℕ} {m p : Type*} (h : r ≤ n) (sys : DiscreteLTI (Fin n) m p) :
    DiscreteLTI (Fin r) m p :=
  let emb : Fin r → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 h⟩
  ⟨sys.A.submatrix emb emb, sys.B.submatrix emb id, sys.C.submatrix id emb, sys.D⟩

private lemma sum_truncProj {n r : ℕ} (h : r ≤ n) (j : Fin r) (f : Fin n → ℝ) :
    ∑ k : Fin n, truncProjMatrix n r k j * f k = f ⟨j.1, lt_of_lt_of_le j.2 h⟩ := by
  rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 h⟩]
  · simp [truncProjMatrix_apply]
  · intro k _ hk; simp [truncProjMatrix_apply, show k.1 ≠ j.1 from fun h1 ↦ hk (Fin.ext h1)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma finTrunc_eq_petrovGalerkin {n r : ℕ} {m p : Type*} (h : r ≤ n)
    (sys : DiscreteLTI (Fin n) m p) :
    finTrunc h sys = sys.petrovGalerkin (truncProjMatrix n r) (truncProjMatrix n r) := by
  ext i j
  · simp only [finTrunc, DiscreteLTI.petrovGalerkin_A, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp_rw [mul_comm _ (truncProjMatrix n r _ j), sum_truncProj h j, sum_truncProj h i]
  · simp only [finTrunc, DiscreteLTI.petrovGalerkin_B, Matrix.submatrix_apply, id_eq,
      Matrix.mul_apply, Matrix.transpose_apply, sum_truncProj h i]
  · simp only [finTrunc, DiscreteLTI.petrovGalerkin_C, Matrix.submatrix_apply, id_eq,
      Matrix.mul_apply]
    simp_rw [mul_comm (sys.C i _), sum_truncProj h j]
  · simp [finTrunc]

private lemma reindex_transferFn_eq {n₁ n₂ m p : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (sys : DiscreteLTI n₁ m p) (e : n₁ ≃ n₂) (z : ℂ) :
    (DiscreteLTI.mk (sys.A.submatrix e.symm e.symm) (sys.B.submatrix e.symm id)
      (sys.C.submatrix id e.symm) sys.D).transferFn z = sys.transferFn z := by
  let M : Matrix n₁ n₁ ℂ := z • 1 - sys.A.map Complex.ofRealHom
  let M' : Matrix n₂ n₂ ℂ := z • 1 - (sys.A.submatrix e.symm e.symm).map Complex.ofRealHom
  have hM'_eq : M' = M.submatrix e.symm e.symm := by
    ext i j; simp [M', M, Matrix.one_apply, e.symm.injective.eq_iff]
  have hdet_eq : M'.det = M.det := by rw [hM'_eq]; simp
  have hinv : M'⁻¹ = M⁻¹.submatrix e.symm e.symm := by
    by_cases hU : IsUnit M.det
    · apply Matrix.inv_eq_right_inv
      rw [hM'_eq]; ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [← e.sum_comp]
      simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
        congrFun (congrFun (Matrix.mul_nonsing_inv M hU) (e.symm i)) (e.symm j)
    · have hU' : ¬ IsUnit M'.det := by rwa [hdet_eq]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hU, Matrix.nonsing_inv_apply_not_isUnit _ hU']; rfl
  rw [DiscreteLTI.transferFn_def, DiscreteLTI.transferFn_def]
  change (sys.C.submatrix id e.symm).map Complex.ofRealHom * M'⁻¹ *
      (sys.B.submatrix e.symm id).map Complex.ofRealHom + sys.D.map Complex.ofRealHom =
    sys.C.map Complex.ofRealHom * M⁻¹ * sys.B.map Complex.ofRealHom + sys.D.map Complex.ofRealHom
  rw [hinv]; ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
  congr 1; rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.sum_comp]; simp

private lemma reindex_isBalancedGLB {n₁ n₂ m p : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p]
    {sys : DiscreteLTI n₁ m p} {σ : n₁ → ℝ} (hbal : sys.IsBalancedGLB σ) (e : n₁ ≃ n₂) :
    (DiscreteLTI.mk (sys.A.submatrix e.symm e.symm) (sys.B.submatrix e.symm id)
      (sys.C.submatrix id e.symm) sys.D).IsBalancedGLB (σ ∘ e.symm) := by
  rw [DiscreteLTI.isBalancedGLB_iff, DiscreteLTI.isGenCtrbGramian_iff,
    DiscreteLTI.isGenObsvGramian_iff] at hbal ⊢
  have hpos : ∀ i, 0 < (σ ∘ e.symm) i := fun i ↦ hbal.1 (e.symm i)
  refine ⟨hpos, ⟨Matrix.PosDef.diagonal hpos, ?_⟩, ⟨Matrix.PosDef.diagonal hpos, ?_⟩⟩
  · convert hbal.2.1.2.submatrix e.symm.injective using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply, Function.comp_apply, id_eq, e.symm.injective.eq_iff]
    congr 1; congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.sum_comp]; simp
  · convert hbal.2.2.2.submatrix e.symm.injective using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply, Function.comp_apply, id_eq, e.symm.injective.eq_iff]
    congr 1; congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.sum_comp]; simp

/-- **Proposition 1 (`prop:gen_bal`, `root.tex:458-464`)**: Discrete-time generalized balanced
truncation preserves GLB balancing and Schur stability, and satisfies the `ℋ_∞` error bound
`‖sys - syshat‖_{ℋ_∞} ≤ 2 ∑_{i=ℓ+1}^κ σ_i`. -/
theorem generalized_balanced_truncation_props {n κ : ℕ} {m p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p]
    {sys : DiscreteLTI (Fin n) m p} {P Q T : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} {σ_val : Fin κ → ℝ} {mult : Fin κ → ℕ} {ℓ : ℕ}
    (hP : sys.IsGenCtrbGramian P) (hQ : sys.IsGenObsvGramian Q)
    (hbal : IsBalancingTransform P Q T σ)
    (_hσ_anti : StrictAnti σ_val) (hσ_pos : ∀ i, 0 < σ_val i)
    (hmult_sum : ∑ i : Fin κ, mult i = n) (hmult_pos : ∀ i, 0 < mult i)
    (hσ_block : ∀ (i : Fin κ) (j : Fin n),
      (∑ t : Fin κ, if t.1 < i.1 then mult t else 0) ≤ j.1 →
      j.1 < (∑ t : Fin κ, if t.1 ≤ i.1 then mult t else 0) →
      σ j = σ_val i)
    (hℓ : ℓ < κ) :
    let r : ℕ := ∑ i : Fin κ, if i.1 < ℓ then mult i else 0
    have hr : r < n := by
      have h1 : prefixSum mult (ℓ + 1) ≤ n := by
        rw [← hmult_sum, ← prefixSum_top mult]; exact prefixSum_mono mult hℓ
      have h2 := prefixSum_succ mult hℓ
      have h3 := hmult_pos ⟨ℓ, hℓ⟩
      change prefixSum mult ℓ < n; omega
    let P_proj : Matrix (Fin n) (Fin r) ℝ := truncProjMatrix n r
    let Vhat : Matrix (Fin n) (Fin r) ℝ := T⁻¹ * P_proj
    let What : Matrix (Fin n) (Fin r) ℝ := Tᵀ * P_proj
    let syshat : DiscreteLTI (Fin r) m p := sys.petrovGalerkin Vhat What
    syshat.IsBalancedGLB (fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt hr)⟩) ∧
      syshat.A.IsSchurStable ∧
      (0 < r → spectralRadius ℂ (syshat.A.map Complex.ofRealHom) < 1) ∧
      sys.hInftyDist syshat ≤ 2 * ∑ i : Fin κ, if ℓ ≤ i.1 then σ_val i else 0 := by
  intro r hr P_proj Vhat What syshat
  have hbal_sim := isBalancedGLB_similarityTransform_of_isBalancingTransform hP hQ hbal
  let sysBal : DiscreteLTI (Fin n) m p := sys.similarityTransform T
  have hsyshat_eq : syshat = finTrunc (le_of_lt hr) sysBal := by
    rw [finTrunc_eq_petrovGalerkin]
    ext i j <;> simp [syshat, sysBal, Vhat, What, P_proj, Matrix.mul_assoc]
  have hstep : ∀ d : ℕ, ℓ + d ≤ κ →
      ∀ hk : prefixSum mult (ℓ + d) ≤ n,
      (finTrunc hk sysBal).IsBalancedGLB (fun j : Fin (prefixSum mult (ℓ + d)) ↦
        σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) →
      (finTrunc (le_of_lt hr) sysBal).IsBalancedGLB
        (fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt hr)⟩) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(finTrunc hk sysBal).transferFn z - (finTrunc (le_of_lt hr) sysBal).transferFn z‖ ≤
          2 * ∑ i : Fin κ, if ℓ ≤ i.1 ∧ i.1 < ℓ + d then σ_val i else 0 := by
    intro d
    induction d with
    | zero =>
      intro _ hk hbal_k
      refine ⟨hbal_k, fun z _ ↦ ?_⟩
      have htf : (finTrunc hk sysBal).transferFn z = (finTrunc (le_of_lt hr) sysBal).transferFn z :=
        rfl
      rw [htf, sub_self, norm_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact le_of_lt (hσ_pos i)
        · exact le_rfl)
    | succ d ih =>
      intro hle hk hbal_succ
      have hk_lt : ℓ + d < κ := by omega
      have hps : prefixSum mult (ℓ + d + 1) = prefixSum mult (ℓ + d) + mult ⟨ℓ + d, hk_lt⟩ :=
        prefixSum_succ mult hk_lt
      have hk' : prefixSum mult (ℓ + d) ≤ n := by
        have hk1 : prefixSum mult (ℓ + d + 1) ≤ n := by simpa [Nat.add_assoc] using hk
        omega
      let e : Fin (prefixSum mult (ℓ + d + 1)) ≃
          Fin (prefixSum mult (ℓ + d)) ⊕ Fin (mult ⟨ℓ + d, hk_lt⟩) :=
        (finCongr hps).trans finSumFinEquiv.symm
      let sysCur : DiscreteLTI (Fin (prefixSum mult (ℓ + d)) ⊕ Fin (mult ⟨ℓ + d, hk_lt⟩)) m p :=
        ⟨(finTrunc hk sysBal).A.submatrix e.symm e.symm,
         (finTrunc hk sysBal).B.submatrix e.symm id,
         (finTrunc hk sysBal).C.submatrix id e.symm, (finTrunc hk sysBal).D⟩
      let σprev : Fin (prefixSum mult (ℓ + d)) → ℝ := fun j ↦ σ ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
      have hσ_eq : (fun j : Fin (prefixSum mult (ℓ + d + 1)) ↦
          σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∘ e.symm =
          Sum.elim σprev (fun _ ↦ σ_val ⟨ℓ + d, hk_lt⟩) := by
        ext x; cases x with
        | inl j => simp [e, σprev, finSumFinEquiv]
        | inr j =>
          simp only [Function.comp_apply, Sum.elim_inr]
          have hval : (e.symm (Sum.inr j)).1 = prefixSum mult (ℓ + d) + j.1 := by
            simp [e, finSumFinEquiv]
          have hlo : (∑ t : Fin κ, if t.1 < (⟨ℓ + d, hk_lt⟩ : Fin κ).1 then mult t else 0) ≤
              (e.symm (Sum.inr j)).1 := by rw [hval]; exact Nat.le_add_right _ _
          have hhi : (e.symm (Sum.inr j)).1 <
              (∑ t : Fin κ, if t.1 ≤ (⟨ℓ + d, hk_lt⟩ : Fin κ).1 then mult t else 0) := by
            have hsum_le : (∑ t : Fin κ, if t.1 ≤ ℓ + d then mult t else 0) =
                prefixSum mult (ℓ + d + 1) :=
              Finset.sum_congr rfl fun t _ ↦ by congr 1; exact propext Nat.lt_succ_iff.symm
            rw [hsum_le, hval, hps]; exact Nat.add_lt_add_left j.2 _
          exact hσ_block ⟨ℓ + d, hk_lt⟩ ⟨(e.symm (Sum.inr j)).1, _⟩ hlo hhi
      have hcur_bal : sysCur.IsBalancedGLB (Sum.elim σprev (fun _ ↦ σ_val ⟨ℓ + d, hk_lt⟩)) := by
        rw [← hσ_eq]; exact reindex_isBalancedGLB hbal_succ e
      obtain ⟨hprev_bal_raw, _, h1step⟩ :=
        oneStep_balanced_truncation (hσ_pos ⟨ℓ + d, hk_lt⟩) hcur_bal
      have hprev_eq : (DiscreteLTI.mk sysCur.A.toBlocks₁₁
          (Matrix.of fun i j ↦ sysCur.B (Sum.inl i) j)
          (Matrix.of fun i j ↦ sysCur.C i (Sum.inl j)) sysCur.D) = finTrunc hk' sysBal := by
        ext i j <;> simp [sysCur, finTrunc, e, finSumFinEquiv, Matrix.toBlocks₁₁]
      rw [hprev_eq] at hprev_bal_raw h1step
      obtain ⟨hfinal_bal, htail⟩ := ih (Nat.le_of_lt hk_lt) hk' hprev_bal_raw
      refine ⟨hfinal_bal, fun z hz ↦ ?_⟩
      have hreidx := reindex_transferFn_eq (finTrunc hk sysBal) e z
      have hsum_split : (∑ i : Fin κ, if ℓ ≤ i.1 ∧ i.1 < ℓ + (d + 1) then σ_val i else 0) =
          (∑ i : Fin κ, if ℓ ≤ i.1 ∧ i.1 < ℓ + d then σ_val i else 0) + σ_val ⟨ℓ + d, hk_lt⟩ := by
        have hpt : ∀ i : Fin κ,
            (if ℓ ≤ i.1 ∧ i.1 < ℓ + (d + 1) then σ_val i else 0) =
              (if ℓ ≤ i.1 ∧ i.1 < ℓ + d then σ_val i else 0) +
              (if i = ⟨ℓ + d, hk_lt⟩ then σ_val i else 0) := fun i ↦ by
          by_cases h1 : ℓ ≤ i.1 ∧ i.1 < ℓ + d
          · simp [h1, show i ≠ ⟨ℓ + d, hk_lt⟩ from fun h ↦ by subst h; exact lt_irrefl _ h1.2,
              show ℓ ≤ i.1 ∧ i.1 < ℓ + (d + 1) by omega]
          · by_cases heq : i = ⟨ℓ + d, hk_lt⟩
            · subst heq; simp [show ℓ ≤ ℓ + d ∧ ℓ + d < ℓ + (d + 1) by omega]
            · have hne' : i.1 ≠ ℓ + d := fun h ↦ heq (Fin.ext h)
              simp [h1, heq, show ¬ (ℓ ≤ i.1 ∧ i.1 < ℓ + (d + 1)) by omega]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum_split, mul_add]
      calc ‖(finTrunc hk sysBal).transferFn z - (finTrunc (le_of_lt hr) sysBal).transferFn z‖
          = ‖((finTrunc hk sysBal).transferFn z - (finTrunc hk' sysBal).transferFn z) +
              ((finTrunc hk' sysBal).transferFn z -
                (finTrunc (le_of_lt hr) sysBal).transferFn z)‖ := by congr 1; abel
        _ ≤ ‖(finTrunc hk sysBal).transferFn z - (finTrunc hk' sysBal).transferFn z‖ +
              ‖(finTrunc hk' sysBal).transferFn z -
                (finTrunc (le_of_lt hr) sysBal).transferFn z‖ := norm_add_le _ _
        _ ≤ 2 * σ_val ⟨ℓ + d, hk_lt⟩ +
              2 * ∑ i : Fin κ, if ℓ ≤ i.1 ∧ i.1 < ℓ + d then σ_val i else 0 := by
            rw [← hreidx]; exact add_le_add (h1step z hz) (htail z hz)
        _ = _ := add_comm _ _
  have htop_eq : prefixSum mult (ℓ + (κ - ℓ)) = n := by
    rw [Nat.add_sub_of_le (le_of_lt hℓ), prefixSum_top, hmult_sum]
  have htop_le : prefixSum mult (ℓ + (κ - ℓ)) ≤ n := le_of_eq htop_eq
  let eTop : Fin n ≃ Fin (prefixSum mult (ℓ + (κ - ℓ))) := (finCongr htop_eq).symm
  have htop_sys : finTrunc htop_le sysBal =
      DiscreteLTI.mk (sysBal.A.submatrix eTop.symm eTop.symm)
        (sysBal.B.submatrix eTop.symm id) (sysBal.C.submatrix id eTop.symm) sysBal.D := by
    ext i j <;> rfl
  have htop_bal : (finTrunc htop_le sysBal).IsBalancedGLB
      (fun j : Fin (prefixSum mult (ℓ + (κ - ℓ))) ↦ σ ⟨j.1, lt_of_lt_of_le j.2 htop_le⟩) := by
    rw [htop_sys]; exact reindex_isBalancedGLB hbal_sim.1 eTop
  obtain ⟨hhat_bal_trunc, hpt_bound⟩ := hstep (κ - ℓ) (by omega) htop_le htop_bal
  have hhat_bal : syshat.IsBalancedGLB
      (fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt hr)⟩) := by rwa [hsyshat_eq]
  have hhat_stab : syshat.A.IsSchurStable :=
    isSchurStable_of_isGenCtrbGramian ((DiscreteLTI.isBalancedGLB_iff _ _).mp hhat_bal).2.1
  have hsys_stab : sys.A.IsSchurStable := isSchurStable_of_isGenCtrbGramian hP
  refine ⟨hhat_bal, hhat_stab, fun hr0 ↦ ?_, ?_⟩
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr0
    exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hhat_stab
  · rw [DiscreteLTI.hInftyDist_def,
      RobustControl.hInftyNorm_le_iff
        (bddAbove_norm_transferFn_sub_of_isSchurStable hsys_stab hhat_stab)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact le_of_lt (hσ_pos i)
          · exact le_rfl))]
    intro ω
    let z : ℂ := Complex.exp (Complex.I * (ω : ℂ))
    have hz : ‖z‖ = 1 := by
      rw [show z = Complex.exp ((ω : ℂ) * Complex.I) by simp [z, mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I ω
    have htop_tf : (finTrunc htop_le sysBal).transferFn z = sysBal.transferFn z := by
      rw [htop_sys]; exact reindex_transferFn_eq sysBal eTop z
    have hsum_eq : (∑ i : Fin κ, if ℓ ≤ i.1 ∧ i.1 < ℓ + (κ - ℓ) then σ_val i else 0) =
        ∑ i : Fin κ, if ℓ ≤ i.1 then σ_val i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [show i.1 < ℓ + (κ - ℓ) by omega]
    rw [hsyshat_eq, ← hbal_sim.2 z hz, ← htop_tf, ← hsum_eq]
    exact hpt_bound z hz

end Papers.arxiv_2109_11685

end
