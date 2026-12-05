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

public import Papers.arxiv_2109_11685.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Schur Stability, Transfer-Function Regularity, and Bounded Real Lemma Sufficiency

This module establishes the stability and frequency-domain foundations for Burohman, Besselink,
Scherpen, and Camlibel (`arXiv:2109.11685`):

1. **Schur stability from generalized Gramians** (Section 2.2, `root.tex:408`; Remark 1,
   `root.tex:682-691`): existence of a generalized controllability or observability Gramian
   implies `IsSchurStable` and `spectralRadius < 1`, together with unit-circle resolvent
   invertibility, transfer-function continuity/boundedness, and difference-system realization.
2. **Discrete-time Bounded Real Lemma sufficiency** (Appendices E and F, eq. (19)/(20),
   `root.tex:1843, 1993`): both the complex Hermitian version
   `complex_boundedReal_imp_transferFn_norm_lt` (also used in the real-vs-complex counterexample)
   and the real difference-system version `hInftyDist_lt_of_diff_boundedReal_posDef`.
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ### Shared Positivity, Complexification, and Stability Helpers -/

/-- Congruence `Kᴴ P K > 0` for positive-definite `P` and injective `K`. -/
theorem posDef_conjTranspose_mul_mul_of_injective {n m 𝕜 : Type*}
    [Fintype n] [Fintype m] [RCLike 𝕜]
    {P : Matrix n n 𝕜} (hP : P.PosDef) {K : Matrix n m 𝕜} (hK : Function.Injective K.mulVec) :
    (Kᴴ * P * K).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.mul_assoc] using
    Matrix.isHermitian_conjTranspose_mul_mul K hP.isHermitian, fun x hx ↦ ?_⟩
  have hKx : K *ᵥ x ≠ 0 := fun h ↦ hx (hK (by simpa [Matrix.mulVec_zero] using h))
  convert hP.dotProduct_mulVec_pos hKx using 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private lemma posDef_mul_mul_conjTranspose_of_injective {n m 𝕜 : Type*}
    [Fintype n] [Fintype m] [RCLike 𝕜]
    {P : Matrix n n 𝕜} (hP : P.PosDef) {L : Matrix m n 𝕜} (hL : Function.Injective Lᴴ.mulVec) :
    (L * P * Lᴴ).PosDef := by
  simpa using posDef_conjTranspose_mul_mul_of_injective hP (K := Lᴴ) hL

/-- Injectivity of `M.mulVec` is equivalent to `IsUnit M.det` for a square matrix over a field. -/
theorem mulVec_injective_iff_isUnit_det {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {M : Matrix n n 𝕜} : Function.Injective M.mulVec ↔ IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  refine ⟨fun hinj hdet ↦ ?_, fun hdet x y hxy ↦ ?_⟩
  · rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hMv⟩
    exact hv (hinj (by simpa [Matrix.mulVec_zero] using hMv))
  · exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet (by
      rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- Complexification of a real positive-definite matrix is Hermitian positive definite. -/
theorem posDef_map_ofReal {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : (M.map Complex.ofRealHom).PosDef := by
  classical
  have := Fintype.ofFinite n
  let L : Matrix n n ℝ := CFC.sqrt M
  have hL_tr : Lᵀ = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hL_det : IsUnit L.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hLc_h : (L.map Complex.ofRealHom)ᴴ = L.map Complex.ofRealHom := by
    ext i j; simpa [Matrix.conjTranspose_apply] using
      congrArg Complex.ofReal (congrFun (congrFun hL_tr i) j)
  have hLc_det : IsUnit (L.map Complex.ofRealHom)ᴴ.det := by
    rw [hLc_h]; change IsUnit ((RingHom.mapMatrix Complex.ofRealHom) L).det
    rw [← RingHom.map_det]; exact hL_det.map Complex.ofRealHom
  have hEq : L.map Complex.ofRealHom * (1 : Matrix n n ℂ) * (L.map Complex.ofRealHom)ᴴ =
      M.map Complex.ofRealHom := by
    rw [Matrix.mul_one, hLc_h, ← Matrix.map_mul, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  rw [← hEq]
  exact posDef_mul_mul_conjTranspose_of_injective Matrix.PosDef.one
    (mulVec_injective_iff_isUnit_det.mpr hLc_det)

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact mul_star_eq_one_of_norm_eq_one hz

private lemma star_dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    star (v : n → ℂ) ⬝ᵥ (v : n → ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm]
  simpa [inner_self_eq_norm_sq_to_K] using (EuclideanSpace.inner_eq_star_dotProduct v v).symm

/-- Discrete-time Lyapunov sufficiency: `P > 0` and `P - A P Aᵀ > 0` imply `A.IsSchurStable`. -/
theorem isSchurStable_of_posDef_sub_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : P.PosDef) (hS : (P - A * P * Aᵀ).PosDef) : A.IsSchurStable := by
  rw [← Matrix.isSchurStable_transpose_iff, Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨P, P - A * P * Aᵀ, hP, hS, by simp [Matrix.steinLinearMap_apply]⟩

private lemma continuous_finset_sum_c {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_c {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Generalized Gramians Imply Schur Stability and Transfer-Function Regularity -/

/-- Existence of a generalized controllability Gramian implies `sys.A` is Schur stable
(Section 2.2, `root.tex:408`; Remark 1, `root.tex:682-691`). -/
theorem isSchurStable_of_isGenCtrbGramian {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {sys : DiscreteLTI n m p} {P : Matrix n n ℝ} (hP : sys.IsGenCtrbGramian P) :
    sys.A.IsSchurStable := by
  rw [DiscreteLTI.isGenCtrbGramian_iff] at hP
  have hBB : (sys.B * sys.Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose sys.B
  refine isSchurStable_of_posDef_sub_mul_transpose hP.1 ?_
  rw [show P - sys.A * P * sys.Aᵀ =
    (P - sys.A * P * sys.Aᵀ - sys.B * sys.Bᵀ) + sys.B * sys.Bᵀ by abel]
  exact hP.2.add_posSemidef hBB

/-- Existence of a generalized observability Gramian implies `sys.A` is Schur stable
(Section 2.2, `root.tex:408`; Remark 1, `root.tex:682-691`). -/
theorem isSchurStable_of_isGenObsvGramian {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTI n m p} {Q : Matrix n n ℝ} (hQ : sys.IsGenObsvGramian Q) :
    sys.A.IsSchurStable := by
  rw [DiscreteLTI.isGenObsvGramian_iff] at hQ
  have hCC : (sys.Cᵀ * sys.C).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self sys.C
  have hR : (Q - sys.Aᵀ * Q * sys.A).PosDef := by
    rw [show Q - sys.Aᵀ * Q * sys.A =
      (Q - sys.Aᵀ * Q * sys.A - sys.Cᵀ * sys.C) + sys.Cᵀ * sys.C by abel]
    exact hQ.2.add_posSemidef hCC
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨Q, Q - sys.Aᵀ * Q * sys.A, hQ.1, hR, by simp [Matrix.steinLinearMap_apply]⟩

/-- Existence of a generalized controllability Gramian implies `ρ(A) < 1` (`root.tex:408`). -/
theorem spectralRadius_lt_one_of_isGenCtrbGramian {n m p : Type*}
    [Fintype n] [Nonempty n] [Fintype m]
    {sys : DiscreteLTI n m p} {P : Matrix n n ℝ} (hP : sys.IsGenCtrbGramian P) :
    spectralRadius ℂ (sys.A.map Complex.ofRealHom) < 1 := by
  classical
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp (isSchurStable_of_isGenCtrbGramian hP)

/-- Existence of a generalized observability Gramian implies `ρ(A) < 1` (`root.tex:408`). -/
theorem spectralRadius_lt_one_of_isGenObsvGramian {n m p : Type*}
    [Fintype n] [Nonempty n] [Fintype p]
    {sys : DiscreteLTI n m p} {Q : Matrix n n ℝ} (hQ : sys.IsGenObsvGramian Q) :
    spectralRadius ℂ (sys.A.map Complex.ofRealHom) < 1 := by
  classical
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp (isSchurStable_of_isGenObsvGramian hQ)

/-- For a Schur-stable system, `z I - A` is invertible for every `z` on the unit circle. -/
theorem isUnit_det_unitCircle_sub_of_isSchurStable {n m p : Type*} [Fintype n] [DecidableEq n]
    {sys : DiscreteLTI n m p} (hA : sys.A.IsSchurStable) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnit (z • (1 : Matrix n n ℂ) - sys.A.map Complex.ofRealHom).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hnot : z ∉ spectrum ℂ (sys.A.map Complex.ofRealHom) := fun hmem ↦ by
    have hlt := (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) z hmem
    linarith
  simpa [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hnot

private lemma continuous_norm_transferFn_unitCircle_of_isSchurStable {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {sys : DiscreteLTI n m p} (hA : sys.A.IsSchurStable) :
    Continuous (fun ω : ℝ ↦ ‖sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖) := by
  let f : ℝ → n → n → ℂ := fun ω ↦
    Complex.exp (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - sys.A.map Complex.ofRealHom
  have hf : Continuous f := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [f, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const).sub continuous_const
  have hdet : ∀ ω : ℝ, IsUnit (Matrix.of (f ω)).det := fun ω ↦
    isUnit_det_unitCircle_sub_of_isSchurStable hA _ (by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω)
  have hdet_cont : Continuous (fun ω ↦ (Matrix.of (f ω)).det) := by
    simp only [Matrix.det_apply]
    exact continuous_finset_sum_c _ fun σ _ ↦
      (continuous_finset_prod_c _ fun i _ ↦ (continuous_apply_apply (σ i) i).comp hf).const_smul _
  have hinv_entry : ∀ i j, Continuous (fun ω ↦ (Matrix.of (f ω))⁻¹ i j) := fun i j ↦ by
    rw [show (fun ω ↦ (Matrix.of (f ω))⁻¹ i j) =
      fun ω ↦ ((Matrix.of (f ω)).det)⁻¹ * (Matrix.of (f ω)).adjugate i j by
        ext ω; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    refine (hdet_cont.inv₀ fun ω ↦ (hdet ω).ne_zero).mul ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finset_sum_c _ fun σ _ ↦
      (continuous_finset_prod_c _ fun k _ ↦ ?_).const_smul _
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply_apply _ _).comp hf
  have hG_pi : Continuous (fun ω : ℝ ↦
      (sys.transferFn (Complex.exp (Complex.I * (ω : ℂ))) : p → m → ℂ)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [DiscreteLTI.transferFn_def, Matrix.add_apply, Matrix.mul_apply]
      exact (continuous_finset_sum_c _ fun k _ ↦
        (continuous_finset_sum_c _ fun l _ ↦
          continuous_const.mul (hinv_entry l k)).mul continuous_const).add continuous_const
  let toL2 : (p → m → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ p) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin (Matrix.of M)).toContinuousLinearMap
      map_add' := fun A B ↦ by
        ext x i; exact congrFun (Matrix.add_mulVec (Matrix.of A) (Matrix.of B) x.ofLp) i
      map_smul' := fun c A ↦ by
        ext x i; exact congrFun (Matrix.smul_mulVec c (Matrix.of A) x.ofLp) i }
  have hnorm_eq : (fun ω : ℝ ↦ ‖sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖) =
      fun ω : ℝ ↦ ‖toL2 (sys.transferFn (Complex.exp (Complex.I * (ω : ℂ))))‖ :=
    funext fun ω ↦ by rw [Matrix.l2_opNorm_def]; rfl
  rw [hnorm_eq]
  exact (toL2.continuous_of_finiteDimensional.comp hG_pi).norm

private lemma exp_I_mul_periodic (ω : ℝ) :
    Complex.exp (Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ)) := by
  push_cast; rw [mul_add, Complex.exp_add]
  have h2pi : Complex.exp (Complex.I * (2 * ↑Real.pi)) = 1 := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_two_pi_mul_I
  rw [h2pi, mul_one]

private lemma range_eq_image_Icc_of_periodic {α : Type*} {f : ℝ → α}
    (hf : ∀ ω, f (ω + 2 * Real.pi) = f ω) :
    Set.range f = f '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
  ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  refine ⟨?_, fun ⟨ω, _, h⟩ ↦ ⟨ω, h⟩⟩
  rintro ⟨ω, rfl⟩
  have hpos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ω / (2 * Real.pi)⌋
  let ω₀ : ℝ := ω - k * (2 * Real.pi)
  refine ⟨ω₀, ⟨by linarith [(le_div_iff₀ hpos).mp (Int.floor_le (ω / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (ω / (2 * Real.pi)))]⟩, ?_⟩
  have hper : ∀ m : ℤ, ∀ t : ℝ, f (t + (m : ℝ) * (2 * Real.pi)) = f t := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [show t + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hf, ih]
    | pred n ih =>
      intro t
      rw [← hf, show t + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        t + ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]
  conv_rhs => rw [show ω = ω₀ + (k : ℝ) * (2 * Real.pi) by simp [ω₀]]
  exact (hper k ω₀).symm

/-- The unit-circle frequency response norm of a Schur-stable system is bounded above. -/
theorem bddAbove_norm_transferFn_of_isSchurStable {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {sys : DiscreteLTI n m p} (hA : sys.A.IsSchurStable) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖) := by
  rw [range_eq_image_Icc_of_periodic fun ω ↦ by rw [exp_I_mul_periodic]]
  exact (isCompact_Icc.image
    (continuous_norm_transferFn_unitCircle_of_isSchurStable hA)).bddAbove

/-- The unit-circle frequency response norm of the difference of two Schur-stable systems is
bounded above. -/
theorem bddAbove_norm_transferFn_sub_of_isSchurStable {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [DecidableEq m] [Fintype p]
    {sys₁ : DiscreteLTI n₁ m p} {sys₂ : DiscreteLTI n₂ m p}
    (hA₁ : sys₁.A.IsSchurStable) (hA₂ : sys₂.A.IsSchurStable) :
    BddAbove (Set.range fun ω : ℝ ↦
      ‖sys₁.transferFn (Complex.exp (Complex.I * (ω : ℂ))) -
        sys₂.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖) := by
  rcases bddAbove_norm_transferFn_of_isSchurStable hA₁ with ⟨M₁, hM₁⟩
  rcases bddAbove_norm_transferFn_of_isSchurStable hA₂ with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨ω, rfl⟩) (hM₂ ⟨ω, rfl⟩))

/-- For Schur-stable systems `sys₁` and `sys₂`, the difference system `sys₁.diff sys₂` realizes
the transfer-function difference `G₁(z) - G₂(z)` on the unit circle. -/
theorem diff_transferFn_eq_sub {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {sys₁ : DiscreteLTI n₁ m p} {sys₂ : DiscreteLTI n₂ m p}
    (hA₁ : sys₁.A.IsSchurStable) (hA₂ : sys₂.A.IsSchurStable) (z : ℂ) (hz : ‖z‖ = 1) :
    (sys₁.diff sys₂).transferFn z = sys₁.transferFn z - sys₂.transferFn z := by
  let M₁ : Matrix n₁ n₁ ℂ := z • 1 - sys₁.A.map Complex.ofRealHom
  let M₂ : Matrix n₂ n₂ ℂ := z • 1 - sys₂.A.map Complex.ofRealHom
  have hU₁ : IsUnit M₁.det := isUnit_det_unitCircle_sub_of_isSchurStable hA₁ z hz
  have hU₂ : IsUnit M₂.det := isUnit_det_unitCircle_sub_of_isSchurStable hA₂ z hz
  have hM : z • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) - (sys₁.diff sys₂).A.map Complex.ofRealHom =
      Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext i j; cases i <;> cases j <;> simp [M₁, M₂, DiscreteLTI.diff_A, Matrix.one_apply]
  have hinv : (Matrix.fromBlocks M₁ 0 0 M₂)⁻¹ = Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by
    apply Matrix.inv_eq_right_inv; rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ hU₁, Matrix.mul_nonsing_inv _ hU₂]
  rw [DiscreteLTI.transferFn_def, DiscreteLTI.transferFn_def, DiscreteLTI.transferFn_def,
    hM, hinv]
  ext i j
  simp only [DiscreteLTI.diff_C, DiscreteLTI.diff_B, DiscreteLTI.diff_D,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.map_apply, stackCols_apply_inl, stackCols_apply_inr, stackRows_apply_inl,
    stackRows_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.neg_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, neg_zero,
    map_sub, map_neg, neg_mul, Finset.sum_neg_distrib]
  dsimp only [M₁, M₂]; ring

/-! ### Section 2: Discrete-Time Bounded Real Lemma Sufficiency -/

/-- Complex Hermitian discrete-time Bounded Real Lemma sufficiency (Appendices E and F):
a strict bounded-real inequality with `K > 0` and `γ > 0` implies unit-circle invertibility of
`z I - A` and strict transfer-function norm bound `‖C (z I - A)⁻¹ B + D‖ < γ` for all `‖z‖ = 1`. -/
theorem complex_boundedReal_imp_transferFn_norm_lt {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ} {D : Matrix p m ℂ}
    {K : Matrix n n ℂ} {γ : ℝ}
    (_hK : K.PosDef) (hγ : 0 < γ)
    (hBR : (Matrix.fromBlocks K 0 0 1 -
      Matrix.fromBlocks A B C D *
        Matrix.fromBlocks K 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) *
        (Matrix.fromBlocks A B C D)ᴴ).PosDef) :
    ∀ z : ℂ, ‖z‖ = 1 →
      IsUnit (z • (1 : Matrix n n ℂ) - A).det ∧
        ‖C * (z • (1 : Matrix n n ℂ) - A)⁻¹ * B + D‖ < γ := by
  let S : Matrix (n ⊕ p) (n ⊕ m) ℂ := Matrix.fromBlocks A B C D
  let M : Matrix (n ⊕ p) (n ⊕ p) ℂ :=
    Matrix.fromBlocks K 0 0 1 -
      S * Matrix.fromBlocks K 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) * Sᴴ
  have hquad : ∀ (w : n → ℂ) (v : p → ℂ),
      star (Sum.elim w v) ⬝ᵥ (M *ᵥ Sum.elim w v) =
        star w ⬝ᵥ (K *ᵥ w) + star v ⬝ᵥ v -
          star (Aᴴ *ᵥ w + Cᴴ *ᵥ v) ⬝ᵥ (K *ᵥ (Aᴴ *ᵥ w + Cᴴ *ᵥ v)) -
          (((γ ^ 2)⁻¹ : ℝ) : ℂ) *
            (star (Bᴴ *ᵥ w + Dᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ w + Dᴴ *ᵥ v)) := fun w v ↦ by
    have hS_mul : Sᴴ *ᵥ Sum.elim w v = Sum.elim (Aᴴ *ᵥ w + Cᴴ *ᵥ v) (Bᴴ *ᵥ w + Dᴴ *ᵥ v) := by
      ext i; cases i <;> simp [S, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.conjTranspose_apply]
    have h1 : star (Sum.elim w v) ⬝ᵥ (Matrix.fromBlocks K 0 0 1 *ᵥ Sum.elim w v) =
        star w ⬝ᵥ (K *ᵥ w) + star v ⬝ᵥ v := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.one_apply]
    have h2 : star (Sum.elim w v) ⬝ᵥ
        ((S * Matrix.fromBlocks K 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) * Sᴴ) *ᵥ
          Sum.elim w v) =
        star (Aᴴ *ᵥ w + Cᴴ *ᵥ v) ⬝ᵥ (K *ᵥ (Aᴴ *ᵥ w + Cᴴ *ᵥ v)) +
          (((γ ^ 2)⁻¹ : ℝ) : ℂ) *
            (star (Bᴴ *ᵥ w + Dᴴ *ᵥ v) ⬝ᵥ (Bᴴ *ᵥ w + Dᴴ *ᵥ v)) := by
      have hvec : star (Sum.elim w v) ᵥ* S = star (Sᴴ *ᵥ Sum.elim w v) := by
        rw [← Matrix.conjTranspose_conjTranspose S, ← Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc S, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
        ← Matrix.mulVec_mulVec, hS_mul]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
        Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq]; ring
    simp only [M, Matrix.sub_mulVec, dotProduct_sub, h1, h2]; ring
  intro z hz
  have hzz' : star z * z = 1 := star_mul_eq_one_of_norm_eq_one hz
  have hcancel : ∀ w : n → ℂ, star (star z • w) ⬝ᵥ (K *ᵥ (star z • w)) = star w ⬝ᵥ (K *ᵥ w) :=
    fun w ↦ by
      simp only [star_smul, star_star, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
      rw [← mul_assoc, hzz', one_mul]
  have hdetH : IsUnit (star z • (1 : Matrix n n ℂ) - Aᴴ).det := by
    rw [← mulVec_injective_iff_isUnit_det]
    intro w₁ w₂ hw
    let w : n → ℂ := w₁ - w₂
    have hAw : Aᴴ *ᵥ w = star z • w := by
      have h0 : (star z • (1 : Matrix n n ℂ) - Aᴴ) *ᵥ w = 0 := by
        rw [Matrix.mulVec_sub, hw, sub_self]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0.symm
    by_contra hne
    have hx_ne : Sum.elim w (0 : p → ℂ) ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne (funext fun i ↦ by
      simpa [w] using congrFun h0 (Sum.inl i))
    have hpos := hBR.dotProduct_mulVec_pos hx_ne
    have hBw : star (Bᴴ *ᵥ w) ⬝ᵥ (Bᴴ *ᵥ w) =
        ((‖Bᴴ.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 : ℝ) : ℂ) :=
      star_dotProduct_self_eq_norm_sq (Bᴴ.toEuclideanLin (WithLp.toLp 2 w))
    rw [hquad w 0] at hpos
    simp only [Matrix.mulVec_zero, add_zero, hAw, hcancel w, dotProduct_zero, star_zero,
      hBw] at hpos
    have hreal : star w ⬝ᵥ (K *ᵥ w) - star w ⬝ᵥ (K *ᵥ w) -
        (((γ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖Bᴴ.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 : ℝ) : ℂ) =
        ((-((γ ^ 2)⁻¹ * ‖Bᴴ.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.zero_lt_real] at hpos
    have hnn : 0 ≤ (γ ^ 2)⁻¹ * ‖Bᴴ.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 := by positivity
    linarith
  have hdet : IsUnit (z • (1 : Matrix n n ℂ) - A).det := by
    rw [show star z • (1 : Matrix n n ℂ) - Aᴴ = (z • (1 : Matrix n n ℂ) - A)ᴴ by simp,
      Matrix.det_conjTranspose] at hdetH
    simpa using hdetH.map (starRingEnd ℂ)
  let G : Matrix p m ℂ := C * (z • (1 : Matrix n n ℂ) - A)⁻¹ * B + D
  have hGh : Gᴴ = Bᴴ * (star z • (1 : Matrix n n ℂ) - Aᴴ)⁻¹ * Cᴴ + Dᴴ := by
    have hinv : ((z • (1 : Matrix n n ℂ) - A)⁻¹)ᴴ = (star z • (1 : Matrix n n ℂ) - Aᴴ)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv]; simp
    simp [G, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hinv, Matrix.mul_assoc]
  have hvec_lt : ∀ v : EuclideanSpace ℂ p, v ≠ 0 → ‖Gᴴ.toEuclideanLin v‖ < γ * ‖v‖ := fun v hv ↦ by
    have hv' : (v : p → ℂ) ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
    let w : n → ℂ := (star z • (1 : Matrix n n ℂ) - Aᴴ)⁻¹ *ᵥ (Cᴴ *ᵥ (v : p → ℂ))
    have hAwC : Aᴴ *ᵥ w + Cᴴ *ᵥ (v : p → ℂ) = star z • w := by
      have h1 : (star z • (1 : Matrix n n ℂ) - Aᴴ) *ᵥ w = Cᴴ *ᵥ (v : p → ℂ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetH, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [← h1, add_sub_cancel]
    have hBwD : Bᴴ *ᵥ w + Dᴴ *ᵥ (v : p → ℂ) = Gᴴ *ᵥ (v : p → ℂ) := by
      simp [w, hGh, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hx_ne : Sum.elim w (v : p → ℂ) ≠ 0 := fun h0 ↦ hv' (funext fun i ↦ by
      simpa using congrFun h0 (Sum.inr i))
    have hpos := hBR.dotProduct_mulVec_pos hx_ne
    have hGv : star (Gᴴ *ᵥ (v : p → ℂ)) ⬝ᵥ (Gᴴ *ᵥ (v : p → ℂ)) =
        ((‖Gᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) :=
      star_dotProduct_self_eq_norm_sq (Gᴴ.toEuclideanLin v)
    rw [hquad w (v : p → ℂ), hAwC, hBwD, hcancel w, star_dotProduct_self_eq_norm_sq v, hGv] at hpos
    have hreal : star w ⬝ᵥ (K *ᵥ w) + ((‖v‖ ^ 2 : ℝ) : ℂ) - star w ⬝ᵥ (K *ᵥ w) -
        (((γ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖Gᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
        ((‖v‖ ^ 2 - (γ ^ 2)⁻¹ * ‖Gᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.zero_lt_real] at hpos
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    have hmul := mul_lt_mul_of_pos_left hpos hγ2
    rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hγ2), one_mul] at hmul
    have hγv : 0 ≤ γ * ‖v‖ := mul_nonneg (le_of_lt hγ) (norm_nonneg v)
    nlinarith [norm_nonneg (Gᴴ.toEuclideanLin v), hγv]
  refine ⟨hdet, ?_⟩
  rw [← Matrix.l2_opNorm_conjTranspose G]
  by_cases hp : Nonempty p
  · let v := Gᴴ.l2OpNormMaximizer
    have hv1 : ‖v‖ = 1 := Matrix.norm_l2OpNormMaximizer Gᴴ
    have hv_ne : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv1; norm_num at hv1
    simpa [v, hv1, Matrix.norm_toEuclideanLin_l2OpNormMaximizer Gᴴ] using hvec_lt v hv_ne
  · have : IsEmpty p := not_nonempty_iff.mp hp
    have hzero : ‖Gᴴ‖ ≤ 0 := Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le le_rfl fun x ↦ by
      simp [Subsingleton.elim x 0]
    linarith

private lemma boundedReal_topLeft_stein {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    {sys : DiscreteLTI n m p} {K : Matrix n n ℝ} {γ : ℝ}
    (hBR : (boundedRealMatrix sys K γ).PosDef) :
    (K - sys.A * K * sys.Aᵀ).PosDef := by
  have htl := hBR.submatrix Sum.inl_injective
  have hEq : (boundedRealMatrix sys K γ).submatrix Sum.inl Sum.inl =
      K - sys.A * K * sys.Aᵀ - (γ ^ 2)⁻¹ • (sys.B * sys.Bᵀ) := by
    rw [boundedRealMatrix_def, DiscreteLTI.systemMatrix_def]; ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    have hB : ∑ x : m, sys.B i x * (γ ^ 2)⁻¹ * sys.B j x =
        ∑ x : m, (γ ^ 2)⁻¹ * (sys.B i x * sys.B j x) := Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hB]; ring
  rw [hEq] at htl
  have hBB : (sys.B * sys.Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose sys.B
  rw [show K - sys.A * K * sys.Aᵀ =
    (K - sys.A * K * sys.Aᵀ - (γ ^ 2)⁻¹ • (sys.B * sys.Bᵀ)) +
      (γ ^ 2)⁻¹ • (sys.B * sys.Bᵀ) by abel]
  exact htl.add_posSemidef (hBB.smul (by positivity))

/-- Real discrete-time Bounded Real Lemma sufficiency (`root.tex:1843, 1993`):
if `K > 0`, `γ > 0`, and `boundedRealMatrix sys K γ > 0`, then `sys.A` is Schur stable and
`sys.hInftyNorm < γ`. -/
theorem hInftyNorm_lt_of_boundedReal_posDef {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {sys : DiscreteLTI n m p} {K : Matrix n n ℝ} {γ : ℝ}
    (hK : K.PosDef) (hγ : 0 < γ) (hBR : (boundedRealMatrix sys K γ).PosDef) :
    sys.A.IsSchurStable ∧ sys.hInftyNorm < γ := by
  have hstab := isSchurStable_of_posDef_sub_mul_transpose hK (boundedReal_topLeft_stein hBR)
  let Kc := K.map Complex.ofRealHom
  let Ac := sys.A.map Complex.ofRealHom; let Bc := sys.B.map Complex.ofRealHom
  let Cc := sys.C.map Complex.ofRealHom; let Dc := sys.D.map Complex.ofRealHom
  have hBR_c : (Matrix.fromBlocks Kc 0 0 1 -
      Matrix.fromBlocks Ac Bc Cc Dc *
        Matrix.fromBlocks Kc 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) *
        (Matrix.fromBlocks Ac Bc Cc Dc)ᴴ).PosDef := by
    have hmap := posDef_map_ofReal hBR
    have hEq : (boundedRealMatrix sys K γ).map Complex.ofRealHom =
        Matrix.fromBlocks Kc 0 0 1 -
        Matrix.fromBlocks Ac Bc Cc Dc *
          Matrix.fromBlocks Kc 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) *
          (Matrix.fromBlocks Ac Bc Cc Dc)ᴴ := by
      rw [boundedRealMatrix_def, DiscreteLTI.systemMatrix_def, Matrix.map_sub _ (map_sub _),
        Matrix.map_mul, Matrix.map_mul]
      have h1 : (Matrix.fromBlocks K (0 : Matrix n p ℝ) 0 (1 : Matrix p p ℝ)).map
          Complex.ofRealHom = Matrix.fromBlocks Kc 0 0 1 := by
        ext i j; cases i <;> cases j <;> simp [Kc, Matrix.one_apply]
      have h2 : (Matrix.fromBlocks sys.A sys.B sys.C sys.D).map Complex.ofRealHom =
          Matrix.fromBlocks Ac Bc Cc Dc := by ext i j; cases i <;> cases j <;> rfl
      have h3 : (Matrix.fromBlocks K (0 : Matrix n m ℝ) 0
          ((γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))).map Complex.ofRealHom =
          Matrix.fromBlocks Kc 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℂ)) := by
        ext i j; rcases i with i | i <;> rcases j with j | j
        · simp [Kc]
        · simp
        · simp
        · by_cases h : i = j <;> simp [Complex.real_smul, h]
      have h4 : (Matrix.fromBlocks sys.A sys.B sys.C sys.D)ᵀ.map Complex.ofRealHom =
          (Matrix.fromBlocks Ac Bc Cc Dc)ᴴ := by
        ext i j; cases i <;> cases j <;>
          simp [Ac, Bc, Cc, Dc, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [h1, h2, h3, h4]
    rwa [hEq] at hmap
  have hpt : ∀ ω : ℝ, ‖sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖ < γ := fun ω ↦ by
    rw [DiscreteLTI.transferFn_def]
    exact (complex_boundedReal_imp_transferFn_norm_lt (posDef_map_ofReal hK) hγ hBR_c _ (by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω)).2
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨ω₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm_transferFn_unitCircle_of_isSchurStable hstab).continuousOn
  have hle : sys.hInftyNorm ≤ ‖sys.transferFn (Complex.exp (Complex.I * (ω₀ : ℂ)))‖ := by
    rw [DiscreteLTI.hInftyNorm_def,
      RobustControl.hInftyNorm_le_iff
        (bddAbove_norm_transferFn_of_isSchurStable hstab) (norm_nonneg _)]
    intro ω
    have hmem : ‖sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))‖ ∈
        (fun t : ℝ ↦ ‖sys.transferFn (Complex.exp (Complex.I * (t : ℂ)))‖) ''
          Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [← range_eq_image_Icc_of_periodic fun t ↦ by rw [exp_I_mul_periodic]]
      exact ⟨ω, rfl⟩
    rcases hmem with ⟨t, ht, hEq⟩
    rw [← hEq]; exact hmax ht
  exact ⟨hstab, lt_of_le_of_lt hle (hpt ω₀)⟩

/-- Bounded Real Lemma sufficiency specialized to the difference system `sys₁.diff sys₂`
(Appendices E and F, eq. (19)/(20), `root.tex:1843, 1993`). -/
theorem hInftyDist_lt_of_diff_boundedReal_posDef {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {sys₁ : DiscreteLTI n m p} {sys₂ : DiscreteLTI r m p}
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {γ : ℝ}
    (hK : K.PosDef) (hγ : 0 < γ) (hBR : (boundedRealMatrix (sys₁.diff sys₂) K γ).PosDef) :
    sys₁.A.IsSchurStable ∧ sys₂.A.IsSchurStable ∧ sys₁.hInftyDist sys₂ < γ := by
  obtain ⟨_, hnorm_lt⟩ := hInftyNorm_lt_of_boundedReal_posDef hK hγ hBR
  have hStein := boundedReal_topLeft_stein hBR
  have hstab₁ : sys₁.A.IsSchurStable := by
    refine isSchurStable_of_posDef_sub_mul_transpose (hK.submatrix Sum.inl_injective) ?_
    have h1 := hStein.submatrix Sum.inl_injective
    have hEq : (K - (sys₁.diff sys₂).A * K * (sys₁.diff sys₂).Aᵀ).submatrix Sum.inl Sum.inl =
        K.toBlocks₁₁ - sys₁.A * K.toBlocks₁₁ * sys₁.Aᵀ := by
      ext i j; simp [DiscreteLTI.diff_A, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type]
    rwa [hEq] at h1
  have hstab₂ : sys₂.A.IsSchurStable := by
    refine isSchurStable_of_posDef_sub_mul_transpose (hK.submatrix Sum.inr_injective) ?_
    have h1 := hStein.submatrix Sum.inr_injective
    have hEq : (K - (sys₁.diff sys₂).A * K * (sys₁.diff sys₂).Aᵀ).submatrix Sum.inr Sum.inr =
        K.toBlocks₂₂ - sys₂.A * K.toBlocks₂₂ * sys₂.Aᵀ := by
      ext i j; simp [DiscreteLTI.diff_A, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
    rwa [hEq] at h1
  have hdist_eq : sys₁.hInftyDist sys₂ = (sys₁.diff sys₂).hInftyNorm := by
    rw [DiscreteLTI.hInftyDist_def, DiscreteLTI.hInftyNorm_def]
    exact congrArg RobustControl.hInftyNorm (funext fun ω ↦
      (diff_transferFn_eq_sub hstab₁ hstab₂ (Complex.exp (Complex.I * (ω : ℂ))) (by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω)).symm)
  exact ⟨hstab₁, hstab₂, hdist_eq ▸ hnorm_lt⟩

end Papers.arxiv_2109_11685

end
