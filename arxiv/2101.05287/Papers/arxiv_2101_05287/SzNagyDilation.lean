module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Hu, Kade Head-Marsden, David A.
   Mazziotti, Prineha Narang, Sabre Kais, "A general quantum algorithm for open quantum dynamics
   demonstrated with the Fenna-Matthews-Olson complex", arXiv:2101.05287,
   https://arxiv.org/abs/2101.05287, DOI: https://doi.org/10.22331/q-2022-05-30-726. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Sz.-Nagy Unitary Dilations and Observable Evaluation

Formalizes Supplementary Information Section S1 (Eqs. S1–S6, `main.tex:258-293`) and the higher
dilation construction in the main text and Methods (`main.tex:136, 227-230`) of `arXiv:2101.05287`:

* Contractions and defect operators `D_M = √(I - Mᴴ M)` via continuous functional calculus
  (`CFC.sqrt`), together with the intertwining identity `M D_M = D_{Mᴴ} M`.
* The Sz.-Nagy 1-dilation `U_M = [[M, D_{Mᴴ}], [D_M, -Mᴴ]]` (Eq. S3): proof of unitarity,
  action on `(v, 0)`, and recovery of diagonal populations by computational-basis projection
  measurement on the first half subspace (Eq. S4).
* The Sz.-Nagy `m`-dilation of dimension `(m + 1) N` implementing arbitrary products
  `M_{m-1} ⋯ M_0` in block `0` (including the 2-dilation for Eq. S5 and 3-dilation of dimension
  `4 N` in Methods), plus an explicit formula showing the cross-term `D_L D_M` when two
  1-dilations are naively multiplied.
* Observable normalization `Ã = (A + ‖A‖ I) / (2 ‖A‖)` (Eqs. S5–S6), positive semidefinite
  factorization `Ã = L Lᴴ` with contractive `Lᴴ`, the trace identity
  `Tr(Ã ρ(t)) = ∑_{i,k} p_i Tr(Lᴴ |φ_{ik}⟩⟨φ_{ik}| L)`, and recovery
  `Tr(A ρ) = 2 ‖A‖ Tr(Ã ρ) - ‖A‖`.
* Formalization note witness (`main.tex:418`): for non-Hermitian factors `L`, `Tr(Lᴴ L ρ)` need
  not equal `Tr(Lᴴ ρ L)`, confirming that `Ã = L Lᴴ` (as in Section S1, `main.tex:283`) is needed.
-/

public section

namespace Papers.arxiv_2101_05287

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

section ContractionAndDefect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix `M` is a contraction when its `ℓ²` operator norm is at most `1`. -/
def IsContraction (M : Matrix ι ι ℂ) : Prop :=
  ‖M‖ ≤ 1

/-- Extracting the operator-norm bound `‖M‖ ≤ 1` from `IsContraction M`. -/
theorem IsContraction.norm_le_one {M : Matrix ι ι ℂ} (hM : IsContraction M) : ‖M‖ ≤ 1 :=
  hM

/-- The defect operator `D_M = √(I - Mᴴ M)` of a matrix `M` (Eq. S3, `main.tex:277`). -/
noncomputable def defectOp (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt (1 - Mᴴ * M)

/-- Helper connecting the quadratic form `star x ⬝ᵥ (A *ᵥ x)` to the Euclidean inner product. -/
private lemma star_dotProduct_mulVec_eq_inner (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) =
      @inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 x)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x)) := by
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
/-- Helper connecting `star x ⬝ᵥ x` to the squared Euclidean norm of `toLp 2 x`. -/
private lemma star_dotProduct_self_eq_norm_sq (x : ι → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

/-- Helper connecting `star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)` to the squared Euclidean norm of `M x`. -/
private lemma star_dotProduct_conjTranspose_mul_self (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) =
      ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 x)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (Mᴴ * M) *ᵥ x = Mᴴ *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x Mᴴ M).symm
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    star_dotProduct_self_eq_norm_sq (M *ᵥ x), ← Matrix.toEuclideanCLM_toLp (n := ι) (𝕜 := ℂ) M x]

/-- `M` is a contraction iff `Mᴴ * M ≤ 1` in the Loewner order. -/
theorem isContraction_iff_conjTranspose_mul_le_one (M : Matrix ι ι ℂ) :
    IsContraction M ↔ Mᴴ * M ≤ 1 := by
  rw [IsContraction, Matrix.cstar_norm_def, Matrix.le_iff,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hM
    refine ⟨(Matrix.isHermitian_one).sub (Matrix.isHermitian_conjTranspose_mul_self M), ?_⟩
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      star_dotProduct_self_eq_norm_sq, star_dotProduct_conjTranspose_mul_self,
      ← Complex.ofReal_sub, Complex.zero_le_real]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)
      (WithLp.toLp 2 x)
    have hle1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 x)‖ ≤
        ‖WithLp.toLp 2 x‖ :=
      hle.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 x)])
    have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 x)‖ ^ 2 ≤
        ‖WithLp.toLp 2 x‖ ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 x)),
        norm_nonneg (WithLp.toLp 2 x)]
    linarith
  · intro hpos
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hq := hpos.2 v.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      star_dotProduct_self_eq_norm_sq, star_dotProduct_conjTranspose_mul_self,
      ← Complex.ofReal_sub, Complex.zero_le_real] at hq
    have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa using (sub_nonneg.1 hq)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M v), norm_nonneg v]

/-- Taking the conjugate transpose preserves contractivity. -/
theorem IsContraction.conjTranspose {M : Matrix ι ι ℂ} (hM : IsContraction M) :
    IsContraction Mᴴ := by
  simpa only [IsContraction, Matrix.l2_opNorm_conjTranspose] using hM

/-- `M` is a contraction iff `M * Mᴴ ≤ 1` in the Loewner order. -/
theorem isContraction_iff_mul_conjTranspose_le_one (M : Matrix ι ι ℂ) :
    IsContraction M ↔ M * Mᴴ ≤ 1 := by
  constructor
  · intro hM
    simpa [Matrix.conjTranspose_conjTranspose] using
      (isContraction_iff_conjTranspose_mul_le_one Mᴴ).1 hM.conjTranspose
  · intro h
    have hM' : IsContraction Mᴴ :=
      (isContraction_iff_conjTranspose_mul_le_one Mᴴ).2 (by simpa using h)
    simpa using hM'.conjTranspose

/-- The product of two contractions is a contraction. -/
theorem IsContraction.mul {A B : Matrix ι ι ℂ} (hA : IsContraction A) (hB : IsContraction B) :
    IsContraction (A * B) := by
  calc
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := Matrix.l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul hA hB (norm_nonneg B) zero_le_one
    _ = 1 := one_mul 1

/-- The identity matrix is a contraction. -/
theorem isContraction_one : IsContraction (1 : Matrix ι ι ℂ) := by
  rw [isContraction_iff_conjTranspose_mul_le_one, Matrix.conjTranspose_one, one_mul]

/-- Every unitary matrix is a contraction. -/
theorem isContraction_of_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsContraction U := by
  rw [isContraction_iff_conjTranspose_mul_le_one]
  have h1 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU
  rw [h1]

/-- For a contraction `M`, `1 - Mᴴ * M` is positive semidefinite. -/
theorem IsContraction.one_sub_conjTranspose_mul_posSemidef {M : Matrix ι ι ℂ}
    (hM : IsContraction M) : (1 - Mᴴ * M).PosSemidef :=
  Matrix.le_iff.1 ((isContraction_iff_conjTranspose_mul_le_one M).1 hM)

/-- For a contraction `M`, `1 - M * Mᴴ` is positive semidefinite. -/
theorem IsContraction.one_sub_mul_conjTranspose_posSemidef {M : Matrix ι ι ℂ}
    (hM : IsContraction M) : (1 - M * Mᴴ).PosSemidef :=
  Matrix.le_iff.1 ((isContraction_iff_mul_conjTranspose_le_one M).1 hM)

/-- The defect operator `D_M` is always positive semidefinite. -/
theorem defectOp_posSemidef (M : Matrix ι ι ℂ) : (defectOp M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (1 - Mᴴ * M))

/-- The defect operator `D_M` is Hermitian. -/
theorem defectOp_isHermitian (M : Matrix ι ι ℂ) : (defectOp M).IsHermitian :=
  (defectOp_posSemidef M).isHermitian

/-- For a contraction `M`, `D_M² = I - Mᴴ M`. -/
theorem defectOp_mul_self {M : Matrix ι ι ℂ} (hM : IsContraction M) :
    defectOp M * defectOp M = 1 - Mᴴ * M :=
  CFC.sqrt_mul_sqrt_self (1 - Mᴴ * M) hM.one_sub_conjTranspose_mul_posSemidef.nonneg

/-- Spectral formula for `CFC.sqrt` of a positive semidefinite complex matrix. -/
private lemma cfc_sqrt_eq_spectral {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A =
      hA.isHermitian.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        hA.isHermitian.eigenvectorUnitary.1ᴴ := by
  set U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary.1
  set d : ι → ℂ := fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.1 hA.isHermitian.eigenvectorUnitary.2
  have hD_psd : (Matrix.diagonal d).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.2 (Real.sqrt_nonneg _)
  have hS_psd : (U * Matrix.diagonal d * Uᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same U
  have hdd : Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    dsimp [d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  have hS_sq : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ) = A := by
    calc
      (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
          = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            rw [hdd]
      _ = A := by
            have hspec := hA.isHermitian.spectral_theorem
            simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def, Complex.coe_algebraMap] using hspec.symm
  exact (CFC.sqrt_eq_iff A (U * Matrix.diagonal d * Uᴴ) hA.nonneg hS_psd.nonneg).2 hS_sq

end ContractionAndDefect

section DefectIntertwine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Defect-operator intertwining relation `M D_M = D_{Mᴴ} M` for any contraction `M`. -/
theorem mul_defectOp {M : Matrix ι ι ℂ} (hM : IsContraction M) :
    M * defectOp M = defectOp Mᴴ * M := by
  set A : Matrix ι ι ℂ := 1 - Mᴴ * M
  set B : Matrix ι ι ℂ := 1 - M * Mᴴ
  have hA : A.PosSemidef := hM.one_sub_conjTranspose_mul_posSemidef
  have hB : B.PosSemidef := hM.one_sub_mul_conjTranspose_posSemidef
  have hBM : B * M = M * A := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  set UA : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary.1
  set UB : Matrix ι ι ℂ := hB.isHermitian.eigenvectorUnitary.1
  have hUA1 : UAᴴ * UA = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.1 hA.isHermitian.eigenvectorUnitary.2
  have hUA2 : UA * UAᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.1 hA.isHermitian.eigenvectorUnitary.2
  have hUB1 : UBᴴ * UB = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.1 hB.isHermitian.eigenvectorUnitary.2
  have hUB2 : UB * UBᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.1 hB.isHermitian.eigenvectorUnitary.2
  set DA : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))
  set DB : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))
  have hA_eq : A = UA * DA * UAᴴ := by
    have hspec := hA.isHermitian.spectral_theorem
    simpa only [UA, DA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Complex.coe_algebraMap] using hspec
  have hB_eq : B = UB * DB * UBᴴ := by
    have hspec := hB.isHermitian.spectral_theorem
    simpa only [UB, DB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Complex.coe_algebraMap] using hspec
  set N : Matrix ι ι ℂ := UBᴴ * M * UA
  have hDN : DB * N = N * DA := by
    calc
      DB * N = UBᴴ * (UB * DB * UBᴴ) * M * UA := by
        simp only [N, ← Matrix.mul_assoc, hUB1, Matrix.one_mul]
      _ = UBᴴ * (B * M) * UA := by
        rw [← hB_eq]
        simp only [Matrix.mul_assoc]
      _ = UBᴴ * (M * A) * UA := by rw [hBM]
      _ = UBᴴ * M * (UA * DA * UAᴴ) * UA := by rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = N * DA := by
        simp only [N, Matrix.mul_assoc, hUA1, Matrix.mul_one]
  set sDA : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ))
  set sDB : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (hB.isHermitian.eigenvalues i) : ℂ))
  have hsDN : sDB * N = N * sDA := by
    ext i j
    have hij := congr_fun (congr_fun hDN i) j
    simp only [DB, DA, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    simp only [sDB, sDA, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hN : N i j = 0
    · simp [hN]
    · have heig : (hB.isHermitian.eigenvalues i : ℂ) = (hA.isHermitian.eigenvalues j : ℂ) :=
        mul_right_cancel₀ hN (by rw [hij, mul_comm])
      have heigR : hB.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues j :=
        Complex.ofReal_injective heig
      rw [heigR, mul_comm]
  have h : CFC.sqrt B * M = M * CFC.sqrt A := by
    rw [cfc_sqrt_eq_spectral hA, cfc_sqrt_eq_spectral hB]
    calc
      UB * sDB * UBᴴ * M = UB * (sDB * N) * UAᴴ := by
        simp only [N, Matrix.mul_assoc, hUA2, Matrix.mul_one]
      _ = UB * (N * sDA) * UAᴴ := by rw [hsDN]
      _ = M * (UA * sDA * UAᴴ) := by
        calc
          UB * (N * sDA) * UAᴴ = (UB * UBᴴ) * (M * (UA * sDA * UAᴴ)) := by
            simp only [N, Matrix.mul_assoc]
          _ = M * (UA * sDA * UAᴴ) := by rw [hUB2, Matrix.one_mul]
  rw [defectOp, defectOp, Matrix.conjTranspose_conjTranspose]
  exact h.symm

/-- Adjoint defect-operator intertwining relation `Mᴴ D_{Mᴴ} = D_M Mᴴ` for any contraction `M`. -/
theorem conjTranspose_mul_defectOp_conjTranspose {M : Matrix ι ι ℂ} (hM : IsContraction M) :
    Mᴴ * defectOp Mᴴ = defectOp M * Mᴴ := by
  simpa only [Matrix.conjTranspose_conjTranspose] using mul_defectOp hM.conjTranspose

end DefectIntertwine

section OneDilation

/-- Embeds a state vector `v : EuclideanSpace ℂ ι` into the first half `(v, 0)` of `ι ⊕ ι`. -/
noncomputable def embedFirstHalf {ι : Type*} (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim v.ofLp 0)

/-- Entry evaluation of `embedFirstHalf` on the first half. -/
@[simp]
theorem embedFirstHalf_inl {ι : Type*} (v : EuclideanSpace ℂ ι) (i : ι) :
    (embedFirstHalf v).ofLp (Sum.inl i) = v.ofLp i := by
  simp [embedFirstHalf]

/-- Entry evaluation of `embedFirstHalf` on the second half. -/
@[simp]
theorem embedFirstHalf_inr {ι : Type*} (v : EuclideanSpace ℂ ι) (i : ι) :
    (embedFirstHalf v).ofLp (Sum.inr i) = 0 := by
  simp [embedFirstHalf]

/-- Embedding into the first half preserves the Euclidean norm. -/
theorem norm_embedFirstHalf {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖embedFirstHalf v‖ = ‖v‖ := by
  have hsq : ‖embedFirstHalf v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [embedFirstHalf]
  nlinarith [norm_nonneg (embedFirstHalf v), norm_nonneg v]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Sz.-Nagy 1-dilation unitary matrix `U_M = [[M, D_{Mᴴ}], [D_M, -Mᴴ]]` on `ι ⊕ ι`
(Eq. S3, `main.tex:275-276`). -/
noncomputable def szNagyDilation (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks M (defectOp Mᴴ) (defectOp M) (-Mᴴ)

/-- Unitarity of the Sz.-Nagy 1-dilation `U_M` for every contraction `M` (Eq. S3). -/
theorem szNagyDilation_mem_unitaryGroup {M : Matrix ι ι ℂ} (hM : IsContraction M) :
    szNagyDilation M ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hD : (defectOp M)ᴴ = defectOp M := (defectOp_isHermitian M).eq
  have hD' : (defectOp Mᴴ)ᴴ = defectOp Mᴴ := (defectOp_isHermitian Mᴴ).eq
  have hsq : defectOp M * defectOp M = 1 - Mᴴ * M := defectOp_mul_self hM
  have hsq' : defectOp Mᴴ * defectOp Mᴴ = 1 - M * Mᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using defectOp_mul_self hM.conjTranspose
  have hint1 : Mᴴ * defectOp Mᴴ = defectOp M * Mᴴ := conjTranspose_mul_defectOp_conjTranspose hM
  have hint2 : defectOp Mᴴ * M = M * defectOp M := (mul_defectOp hM).symm
  rw [szNagyDilation, Matrix.fromBlocks_conjTranspose, hD, hD', Matrix.conjTranspose_neg,
    Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply]
  rw [hsq, hsq', hint1, hint2]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_sub_cancel, add_neg_cancel,
    sub_add_cancel]
  exact Matrix.fromBlocks_one

/-- Action of the Sz.-Nagy 1-dilation on `(v, 0)` produces `M v` on the first half and `D_M v`
on the second half (Eq. S3, `main.tex:272`). -/
theorem szNagyDilation_mulVec_embedFirstHalf (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (szNagyDilation M).toEuclideanLin (embedFirstHalf v) =
      WithLp.toLp 2 (Sum.elim (M *ᵥ v.ofLp) (defectOp M *ᵥ v.ofLp)) := by
  ext x
  cases x with
  | inl i =>
    change (szNagyDilation M *ᵥ Sum.elim v.ofLp 0) (Sum.inl i) = (M *ᵥ v.ofLp) i
    simp [szNagyDilation, Matrix.fromBlocks_mulVec]
  | inr i =>
    change (szNagyDilation M *ᵥ Sum.elim v.ofLp 0) (Sum.inr i) = (defectOp M *ᵥ v.ofLp) i
    simp [szNagyDilation, Matrix.fromBlocks_mulVec]

/-- Computational-basis projection measurement of `U_M (v, 0)` on basis state `Sum.inl j` yields
the `j`-th diagonal entry of `|M v⟩⟨M v|` (Eq. S4, `main.tex:278-281`). -/
theorem measureProb_szNagyDilation_inl_singleton (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι)
    (j : ι) :
    measureProb ((szNagyDilation M).toEuclideanLin (embedFirstHalf v)) {Sum.inl j} =
      (pureState (M.toEuclideanLin v) j j).re := by
  rw [szNagyDilation_mulVec_embedFirstHalf, measureProb, Finset.sum_singleton]
  simp only [Sum.elim_inl, pureState_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

/-- Projection measurement of `U_M (v, 0)` onto the entire first-half subspace `Sum.inl '' univ`
yields `‖M v‖² = Tr(|M v⟩⟨M v|)`. -/
theorem measureProb_szNagyDilation_firstHalf (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    measureProb ((szNagyDilation M).toEuclideanLin (embedFirstHalf v))
        (Finset.univ.image Sum.inl) =
      ‖M.toEuclideanLin v‖ ^ 2 := by
  rw [szNagyDilation_mulVec_embedFirstHalf, measureProb,
    Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Multiplying two 1-dilations directly produces an extra defect cross-term `D_{Bᴴ} D_A v` in
the first half, explaining why products of `m ≥ 2` Kraus operators use an `m`-dilation. -/
theorem szNagyDilation_mul_firstHalf (B A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    ((szNagyDilation B * szNagyDilation A).toEuclideanLin (embedFirstHalf v)).ofLp (Sum.inl i) =
      ((B * A + defectOp Bᴴ * defectOp A) *ᵥ v.ofLp) i := by
  change ((szNagyDilation B * szNagyDilation A) *ᵥ Sum.elim v.ofLp 0) (Sum.inl i) = _
  rw [szNagyDilation, szNagyDilation, Matrix.fromBlocks_multiply, Matrix.fromBlocks_mulVec]
  simp

end OneDilation

section HigherDilation

/-- Embeds a state vector `v : EuclideanSpace ℂ ι` into block `0` of `Fin (m + 1) × ι`. -/
noncomputable def embedZeroBlock {ι : Type*} (m : ℕ) (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin (m + 1) × ι) :=
  WithLp.toLp 2 fun p => if p.1 = 0 then v.ofLp p.2 else 0

/-- Block-`0` embedding preserves the Euclidean norm. -/
theorem norm_embedZeroBlock {ι : Type*} [Fintype ι] (m : ℕ) (v : EuclideanSpace ℂ ι) :
    ‖embedZeroBlock m v‖ = ‖v‖ := by
  have hsq : ‖embedZeroBlock m v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))
      (fun a _ ha => by simp [embedZeroBlock, ha])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [embedZeroBlock]
  nlinarith [norm_nonneg (embedZeroBlock m v), norm_nonneg v]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step `(m + 1) N × (m + 1) N` unitary dilation embedding the 1-dilation of `M` into
blocks `(0, k.succ)` and acting as the identity on all other blocks (`main.tex:136, 229, 285`). -/
noncomputable def szNagyStepUnitary (m : ℕ) (k : Fin m) (M : Matrix ι ι ℂ) :
    Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then M p.2 q.2
    else if p.1 = 0 ∧ q.1 = k.succ then defectOp Mᴴ p.2 q.2
    else if p.1 = k.succ ∧ q.1 = 0 then defectOp M p.2 q.2
    else if p.1 = k.succ ∧ q.1 = k.succ then -(Mᴴ p.2 q.2)
    else if p.1 = q.1 ∧ p.1 ≠ 0 ∧ p.1 ≠ k.succ then (1 : Matrix ι ι ℂ) p.2 q.2
    else 0

/-- Helper block-entry characterization of `szNagyStepUnitary`. -/
private lemma szNagyStepUnitary_apply (m : ℕ) (k : Fin m) (M : Matrix ι ι ℂ)
    (a b : Fin (m + 1)) (i j : ι) :
    szNagyStepUnitary m k M (a, i) (b, j) =
      if a = 0 ∧ b = 0 then M i j
      else if a = 0 ∧ b = k.succ then defectOp Mᴴ i j
      else if a = k.succ ∧ b = 0 then defectOp M i j
      else if a = k.succ ∧ b = k.succ then -(Mᴴ i j)
      else if a = b ∧ a ≠ 0 ∧ a ≠ k.succ then (1 : Matrix ι ι ℂ) i j
      else 0 :=
  rfl

/-- Every step factor `szNagyStepUnitary m k M` is unitary whenever `M` is a contraction. -/
theorem szNagyStepUnitary_mem_unitaryGroup (m : ℕ) (k : Fin m) {M : Matrix ι ι ℂ}
    (hM : IsContraction M) :
    szNagyStepUnitary m k M ∈ Matrix.unitaryGroup (Fin (m + 1) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hD : (defectOp M)ᴴ = defectOp M := (defectOp_isHermitian M).eq
  have hD' : (defectOp Mᴴ)ᴴ = defectOp Mᴴ := (defectOp_isHermitian Mᴴ).eq
  have hsq : defectOp M * defectOp M = 1 - Mᴴ * M := defectOp_mul_self hM
  have hsq' : defectOp Mᴴ * defectOp Mᴴ = 1 - M * Mᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using defectOp_mul_self hM.conjTranspose
  have hint1 : Mᴴ * defectOp Mᴴ = defectOp M * Mᴴ := conjTranspose_mul_defectOp_conjTranspose hM
  have hint2 : defectOp Mᴴ * M = M * defectOp M := (mul_defectOp hM).symm
  have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ c : Fin (m + 1), ∀ r : ι,
      (szNagyStepUnitary m k M)ᴴ (a, i) (c, r) * szNagyStepUnitary m k M (c, r) (b, j) =
      star (szNagyStepUnitary m k M (c, r) (a, i)) * szNagyStepUnitary m k M (c, r) (b, j) :=
    fun _ _ => rfl
  simp_rw [hterm]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0
      have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
          star (szNagyStepUnitary m k M (c, r) (0, i)) *
            szNagyStepUnitary m k M (c, r) (0, j) =
          (Mᴴ * M + defectOp M * defectOp M) i j := by
        rw [Finset.sum_eq_add (a := 0) (b := k.succ) hk0.symm
          (fun c _ hc => by
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [szNagyStepUnitary_apply, hc.1, hc.2])
          (fun h => absurd (Finset.mem_univ _) h)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [szNagyStepUnitary_apply, hk0, hk0.symm, and_self, false_and,
          ↓reduceIte, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hDr : star (defectOp M r i) = defectOp M i r := by
          have := congr_fun (congr_fun hD i) r
          simpa [Matrix.conjTranspose_apply] using this
        rw [hDr]
      rw [hsum, hsq, add_sub_cancel]
      simp [Matrix.one_apply]
    · by_cases hbk : b = k.succ
      · subst hbk
        have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
            star (szNagyStepUnitary m k M (c, r) (0, i)) *
              szNagyStepUnitary m k M (c, r) (k.succ, j) =
            (Mᴴ * defectOp Mᴴ - defectOp M * Mᴴ) i j := by
          rw [Finset.sum_eq_add (a := 0) (b := k.succ) hk0.symm
            (fun c _ hc => by
              refine Finset.sum_eq_zero fun r _ => ?_
              simp [szNagyStepUnitary_apply, hc.1, hc.2])
            (fun h => absurd (Finset.mem_univ _) h)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [szNagyStepUnitary_apply, hk0, hk0.symm, and_self, and_false, false_and,
            ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hDr : star (defectOp M r i) = defectOp M i r := by
            have := congr_fun (congr_fun hD i) r
            simpa [Matrix.conjTranspose_apply] using this
          rw [hDr]
        rw [hsum, hint1, sub_self, Matrix.zero_apply]
        simp [hk0.symm]
      · have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
            star (szNagyStepUnitary m k M (c, r) (0, i)) *
              szNagyStepUnitary m k M (c, r) (b, j) = 0 := by
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
          by_cases hc0 : c = 0
          · subst hc0; simp [szNagyStepUnitary_apply, hb0, hbk]
          · by_cases hck : c = k.succ
            · subst hck; simp [szNagyStepUnitary_apply, hb0, hbk, hk0]
            · simp [szNagyStepUnitary_apply, hc0, hck]
        rw [hsum]
        simp [Ne.symm hb0]
  · by_cases hak : a = k.succ
    · subst hak
      by_cases hb0 : b = 0
      · subst hb0
        have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
            star (szNagyStepUnitary m k M (c, r) (k.succ, i)) *
              szNagyStepUnitary m k M (c, r) (0, j) =
            (defectOp Mᴴ * M - M * defectOp M) i j := by
          rw [Finset.sum_eq_add (a := 0) (b := k.succ) hk0.symm
            (fun c _ hc => by
              refine Finset.sum_eq_zero fun r _ => ?_
              simp [szNagyStepUnitary_apply, hc.1, hc.2])
            (fun h => absurd (Finset.mem_univ _) h)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [szNagyStepUnitary_apply, hk0, hk0.symm, and_self, and_false, false_and,
            ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hDr : star (defectOp Mᴴ r i) = defectOp Mᴴ i r := by
              have := congr_fun (congr_fun hD' i) r
              simpa [Matrix.conjTranspose_apply] using this
            rw [hDr]
          · congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            simp
        rw [hsum, hint2, sub_self, Matrix.zero_apply]
        simp [hk0]
      · by_cases hbk : b = k.succ
        · subst hbk
          have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
              star (szNagyStepUnitary m k M (c, r) (k.succ, i)) *
                szNagyStepUnitary m k M (c, r) (k.succ, j) =
              (defectOp Mᴴ * defectOp Mᴴ + M * Mᴴ) i j := by
            rw [Finset.sum_eq_add (a := 0) (b := k.succ) hk0.symm
              (fun c _ hc => by
                refine Finset.sum_eq_zero fun r _ => ?_
                simp [szNagyStepUnitary_apply, hc.1, hc.2])
              (fun h => absurd (Finset.mem_univ _) h)
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [szNagyStepUnitary_apply, hk0, and_self, and_false, false_and,
              ↓reduceIte, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              star_neg, neg_mul, mul_neg, neg_neg]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              have hDr : star (defectOp Mᴴ r i) = defectOp Mᴴ i r := by
                have := congr_fun (congr_fun hD' i) r
                simpa [Matrix.conjTranspose_apply] using this
              rw [hDr]
            · refine Finset.sum_congr rfl fun r _ => ?_
              simp
          rw [hsum, hsq', sub_add_cancel]
          simp [Matrix.one_apply]
        · have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
              star (szNagyStepUnitary m k M (c, r) (k.succ, i)) *
                szNagyStepUnitary m k M (c, r) (b, j) = 0 := by
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun r _ => ?_
            by_cases hc0 : c = 0
            · subst hc0; simp [szNagyStepUnitary_apply, hb0, hbk]
            · by_cases hck : c = k.succ
              · subst hck; simp [szNagyStepUnitary_apply, hb0, hbk, hk0]
              · simp [szNagyStepUnitary_apply, hc0, hck]
          rw [hsum]
          simp [Ne.symm hbk]
    · have hsum : ∑ c : Fin (m + 1), ∑ r : ι,
          star (szNagyStepUnitary m k M (c, r) (a, i)) *
            szNagyStepUnitary m k M (c, r) (b, j) =
          if a = b then (1 : Matrix ι ι ℂ) i j else 0 := by
        rw [Finset.sum_eq_single a
          (fun c _ hca => by
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [szNagyStepUnitary_apply, ha0, hak, hca])
          (fun h => absurd (Finset.mem_univ a) h)]
        by_cases hab : a = b
        · subst hab
          simp [szNagyStepUnitary_apply, ha0, hak, Matrix.one_apply, eq_comm]
        · simp [szNagyStepUnitary_apply, ha0, hak, hab]
      rw [hsum]
      by_cases hab : a = b
      · subst hab; simp [Matrix.one_apply]
      · simp [hab]

/-- Ordered matrix product `Ms (k - 1) * ⋯ * Ms 0` of the first `k` contractions in a sequence. -/
def prefixProd {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ) : (k : ℕ) → k ≤ m → Matrix ι ι ℂ
  | 0, _ => 1
  | k + 1, hk => Ms ⟨k, hk⟩ * prefixProd Ms k (Nat.le_of_succ_le hk)

/-- Full ordered product `Ms (m - 1) * ⋯ * Ms 0` of `m` matrices. -/
def seqProd {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  prefixProd Ms m le_rfl

/-- Empty ordered matrix product equals the identity matrix. -/
theorem seqProd_zero (Ms : Fin 0 → Matrix ι ι ℂ) : seqProd Ms = 1 := by
  simp [seqProd, prefixProd]

/-- Appending one matrix at the end of a sequence left-multiplies `seqProd`. -/
theorem seqProd_snoc {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) :
    seqProd (Fin.snoc (α := fun _ => Matrix ι ι ℂ) Ms M) = M * seqProd Ms := by
  have hpre : ∀ (r : ℕ) (hr : r ≤ m),
      prefixProd (Fin.snoc (α := fun _ => Matrix ι ι ℂ) Ms M) r (Nat.le_succ_of_le hr) =
        prefixProd Ms r hr := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ihr =>
      intro hr
      simp only [prefixProd]
      congr 1
      · exact Fin.snoc_castSucc (α := fun _ => Matrix ι ι ℂ) M Ms ⟨r, hr⟩
      · exact ihr (Nat.le_of_succ_le hr)
  change (Fin.snoc (α := fun _ => Matrix ι ι ℂ) Ms M) ⟨m, Nat.lt_succ_self m⟩ *
    prefixProd (Fin.snoc (α := fun _ => Matrix ι ι ℂ) Ms M) m (Nat.le_succ m) = M * seqProd Ms
  rw [hpre m le_rfl]
  congr 1
  exact Fin.snoc_last (α := fun _ => Matrix ι ι ℂ) M Ms

/-- Prefix product of the Sz.-Nagy step unitaries `U_{k-1} ⋯ U_0` on `Fin (m + 1) × ι`. -/
noncomputable def szNagyPrefixDilation {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ) :
    (k : ℕ) → k ≤ m → Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      szNagyStepUnitary m ⟨k, hk⟩ (Ms ⟨k, hk⟩) *
        szNagyPrefixDilation Ms k (Nat.le_of_succ_le hk)

/-- The Sz.-Nagy `m`-dilation unitary of dimension `(m + 1) N` for a sequence of `m` contractions
(Main Text `main.tex:136`, Methods `main.tex:229`, Eq. S5 `main.tex:285`). -/
noncomputable def szNagyMDilation {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ) :
    Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) ℂ :=
  szNagyPrefixDilation Ms m le_rfl

/-- Helper: every prefix dilation is unitary when all matrices in `Ms` are contractions. -/
private lemma szNagyPrefixDilation_mem_unitaryGroup {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ)
    (hMs : ∀ k, IsContraction (Ms k)) :
    ∀ (k : ℕ) (hk : k ≤ m),
      szNagyPrefixDilation Ms k hk ∈ Matrix.unitaryGroup (Fin (m + 1) × ι) ℂ
  | 0, _ => OneMemClass.one_mem _
  | k + 1, hk =>
      MulMemClass.mul_mem
        (szNagyStepUnitary_mem_unitaryGroup m ⟨k, hk⟩ (hMs ⟨k, hk⟩))
        (szNagyPrefixDilation_mem_unitaryGroup Ms hMs k (Nat.le_of_succ_le hk))

/-- The Sz.-Nagy `m`-dilation is a unitary `(m + 1) N × (m + 1) N` matrix. -/
theorem szNagyMDilation_mem_unitaryGroup {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ)
    (hMs : ∀ k, IsContraction (Ms k)) :
    szNagyMDilation Ms ∈ Matrix.unitaryGroup (Fin (m + 1) × ι) ℂ :=
  szNagyPrefixDilation_mem_unitaryGroup Ms hMs m le_rfl

/-- Action of a single step unitary on a vector whose `k.succ` block vanishes: block `0` is
multiplied by `M`, block `k.succ` becomes `D_M` times the old block `0`, and blocks outside
`{0, k.succ}` are unchanged. -/
private lemma szNagyStepUnitary_mulVec_of_zero (m : ℕ) (k : Fin m) (M : Matrix ι ι ℂ)
    (w : Fin (m + 1) × ι → ℂ) (hw : ∀ i, w (k.succ, i) = 0) :
    (∀ i, (szNagyStepUnitary m k M *ᵥ w) (0, i) = (M *ᵥ fun j => w (0, j)) i) ∧
    (∀ (a : Fin (m + 1)), a ≠ 0 → a ≠ k.succ →
      ∀ i, (szNagyStepUnitary m k M *ᵥ w) (a, i) = w (a, i)) := by
  have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
  constructor
  · intro i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_add (a := 0) (b := k.succ) hk0.symm
      (fun b _ hb => by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [szNagyStepUnitary_apply, hb.1, hb.2])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hzero : ∑ j : ι, szNagyStepUnitary m k M (0, i) (k.succ, j) * w (k.succ, j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => by simp [hw j]
    rw [hzero, add_zero]
    simp only [szNagyStepUnitary_apply, and_self, ↓reduceIte, Matrix.mulVec, dotProduct]
  · intro a ha0 hak i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a
      (fun b _ hba => by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [szNagyStepUnitary_apply, ha0, hak, Ne.symm hba])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [szNagyStepUnitary_apply, ha0, hak, Matrix.one_apply]

/-- Inductive invariant of the prefix `m`-dilation: after `k` steps, block `0` holds
`prefixProd Ms k *ᵥ v` and all blocks `a` with `a.val > k` remain identically zero. -/
private lemma szNagyPrefixDilation_mulVec_invariant {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∀ i, ((szNagyPrefixDilation Ms k hk).toEuclideanLin (embedZeroBlock m v)).ofLp (0, i) =
        (prefixProd Ms k hk *ᵥ v.ofLp) i) ∧
      (∀ (a : Fin (m + 1)), k < a.val →
        ∀ i, ((szNagyPrefixDilation Ms k hk).toEuclideanLin (embedZeroBlock m v)).ofLp (a, i) = 0)
  | 0, _ => by
    constructor
    · intro i
      simp [szNagyPrefixDilation, prefixProd, embedZeroBlock, Matrix.toEuclideanLin]
    · intro a ha i
      have ha0 : a ≠ 0 := by
        intro h; subst h; simp at ha
      simp [szNagyPrefixDilation, embedZeroBlock, ha0, Matrix.toEuclideanLin]
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    obtain ⟨h0, htail⟩ := szNagyPrefixDilation_mulVec_invariant Ms v k hk'
    set w : Fin (m + 1) × ι → ℂ :=
      ((szNagyPrefixDilation Ms k hk').toEuclideanLin (embedZeroBlock m v)).ofLp
    have hw_k : ∀ i, w (Fin.succ ⟨k, hk⟩, i) = 0 := fun i =>
      htail (Fin.succ ⟨k, hk⟩) (by simp) i
    have hstep := szNagyStepUnitary_mulVec_of_zero m ⟨k, hk⟩ (Ms ⟨k, hk⟩) w hw_k
    have hmul : ((szNagyPrefixDilation Ms (k + 1) hk).toEuclideanLin (embedZeroBlock m v)).ofLp =
        szNagyStepUnitary m ⟨k, hk⟩ (Ms ⟨k, hk⟩) *ᵥ w := by
      ext p
      change ((szNagyStepUnitary m ⟨k, hk⟩ (Ms ⟨k, hk⟩) *
        szNagyPrefixDilation Ms k hk') *ᵥ (embedZeroBlock m v).ofLp) p = _
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [hmul]
    constructor
    · intro i
      rw [hstep.1 i]
      have hw0 : (fun j => w (0, j)) = prefixProd Ms k hk' *ᵥ v.ofLp := funext h0
      rw [hw0, Matrix.mulVec_mulVec]
      rfl
    · intro a ha i
      have ha0 : a ≠ 0 := by
        intro h; subst h; simp at ha
      have hak : a ≠ Fin.succ ⟨k, hk⟩ := by
        intro h; subst h; simp at ha
      rw [hstep.2 a ha0 hak i]
      exact htail a (Nat.lt_of_succ_lt ha) i

/-- Applying the Sz.-Nagy `m`-dilation to `(v, 0, …, 0)` recovers the product
`(Ms (m - 1) ⋯ Ms 0) *ᵥ v` exactly in block `0`. -/
theorem szNagyMDilation_mulVec_zeroBlock {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    ((szNagyMDilation Ms).toEuclideanLin (embedZeroBlock m v)).ofLp (0, i) =
      (seqProd Ms *ᵥ v.ofLp) i :=
  (szNagyPrefixDilation_mulVec_invariant Ms v m le_rfl).1 i

/-- Projection measurement onto the first `N`-dimensional subspace (block `0`) of the
Sz.-Nagy `m`-dilation recovers `‖(Ms (m - 1) ⋯ Ms 0) v‖²`. -/
theorem measureProb_szNagyMDilation_zeroBlock {m : ℕ} (Ms : Fin m → Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    measureProb ((szNagyMDilation Ms).toEuclideanLin (embedZeroBlock m v))
        (Finset.univ.image fun i : ι => ((0 : Fin (m + 1)), i)) =
      ‖(seqProd Ms).toEuclideanLin v‖ ^ 2 := by
  rw [measureProb,
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [szNagyMDilation_mulVec_zeroBlock]
  rfl

/-- Concrete 2-dilation implementing `Lᴴ * M` in block `0` of `Fin 3 × ι` (Eq. S5,
`main.tex:285`). -/
noncomputable def szNagyTwoDilation (M L : Matrix ι ι ℂ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  szNagyMDilation ![M, Lᴴ]

/-- The 2-dilation `U_{Lᴴ} U_M` is unitary whenever `M` and `Lᴴ` are contractions. -/
theorem szNagyTwoDilation_mem_unitaryGroup {M L : Matrix ι ι ℂ} (hM : IsContraction M)
    (hL : IsContraction Lᴴ) :
    szNagyTwoDilation M L ∈ Matrix.unitaryGroup (Fin 3 × ι) ℂ := by
  refine szNagyMDilation_mem_unitaryGroup ![M, Lᴴ] fun k => ?_
  fin_cases k
  · exact hM
  · exact hL

/-- Helper: `seqProd ![M, Lᴴ] = Lᴴ * M`. -/
private lemma seqProd_two (M L : Matrix ι ι ℂ) : seqProd ![M, Lᴴ] = Lᴴ * M := by
  simp [seqProd, prefixProd]

/-- Projection measurement onto the first `N`-dimensional subspace of the 2-dilation
`U_{Lᴴ} U_M (v, 0, 0)` yields `Re Tr(Lᴴ |M v⟩⟨M v| L)` (Eqs. S5–S6, `main.tex:285-293`). -/
theorem measureProb_szNagyTwoDilation_zeroBlock (M L : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    measureProb ((szNagyTwoDilation M L).toEuclideanLin (embedZeroBlock 2 v))
        (Finset.univ.image fun i : ι => ((0 : Fin 3), i)) =
      (Matrix.trace (Lᴴ * pureState (M.toEuclideanLin v) * L)).re := by
  rw [szNagyTwoDilation, measureProb_szNagyMDilation_zeroBlock, seqProd_two]
  have hconj : Lᴴ * pureState (M.toEuclideanLin v) * L =
      pureState ((Lᴴ * M).toEuclideanLin v) := by
    have h1 := densityConj_pureState Lᴴ (M.toEuclideanLin v)
    rw [densityConj_apply, Matrix.conjTranspose_conjTranspose] at h1
    rw [h1]
    congr 1
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hconj, trace_pureState, Complex.ofReal_re]

end HigherDilation

section ObservableEvaluation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rescaled positive semidefinite observable `Ã = (A + ‖A‖ I) / (2 ‖A‖)` (Section S1,
`main.tex:283`). -/
noncomputable def normalizedObservable (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (((2 * ‖A‖)⁻¹ : ℝ) : ℂ) • (A + ((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))

/-- Explicit affine-rescaling formula for `normalizedObservable A`. -/
theorem normalizedObservable_eq_smul (A : Matrix ι ι ℂ) :
    normalizedObservable A =
      (((2 * ‖A‖)⁻¹ : ℝ) : ℂ) • (A + ((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
  rw [normalizedObservable]

/-- For any Hermitian matrix `A`, `-(‖A‖ • 1) ≤ A ≤ ‖A‖ • 1` in the Loewner order. -/
private lemma hermitian_abs_le_norm_smul_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A + ((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef ∧
    (((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have h1 : (((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hbound : ∀ x : ι → ℂ,
      ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    intro x
    rw [star_dotProduct_mulVec_eq_inner]
    calc
      ‖@inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 x)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x))‖
          ≤ ‖WithLp.toLp 2 x‖ *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x)‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 x‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
            rw [← Matrix.cstar_norm_def]; ring
  have hreal : ∀ x : ι → ℂ, (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
    intro x
    have hconj : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
      calc
        star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by
          congr 1
          ext j
          simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        _ = star x ⬝ᵥ (A *ᵥ x) := by rw [hA.eq, Matrix.dotProduct_mulVec]
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.add h1, fun x => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hre : |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 :=
        (Complex.abs_re_le_norm _).trans (hbound x)
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      linarith [(abs_le.1 hre).1]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, hreal x]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1.sub hA, fun x => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hre : |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 :=
        (Complex.abs_re_le_norm _).trans (hbound x)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      linarith [(abs_le.1 hre).2]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, sub_zero, hreal x]

/-- The normalized observable `Ã` is positive semidefinite for every Hermitian observable `A`. -/
theorem normalizedObservable_posSemidef {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (normalizedObservable A).PosSemidef := by
  have hc : (0 : ℂ) ≤ (((2 * ‖A‖)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  exact (hermitian_abs_le_norm_smul_one hA).1.smul hc

/-- The normalized observable `Ã` satisfies `Ã ≤ 1` in the Loewner order for Hermitian `A`. -/
theorem normalizedObservable_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    normalizedObservable A ≤ 1 := by
  by_cases h0 : A = 0
  · subst h0
    simp [normalizedObservable]
  · have hAn : 0 < ‖A‖ := norm_pos_iff.2 h0
    have hc : (0 : ℂ) ≤ (((2 * ‖A‖)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
    rw [Matrix.le_iff]
    have hEq : (1 : Matrix ι ι ℂ) - normalizedObservable A =
        (((2 * ‖A‖)⁻¹ : ℝ) : ℂ) • ((((‖A‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - A) := by
      have hne : ((2 * ‖A‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * ‖A‖).ne'
      ext i j
      simp only [normalizedObservable, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hne]
      ring
    rw [hEq]
    exact (hermitian_abs_le_norm_smul_one hA).2.smul hc

/-- Every normalized Hermitian observable admits a factorization `Ã = L Lᴴ` with `Lᴴ` contractive
(Section S1, `main.tex:283-286`). -/
theorem exists_factor_normalizedObservable {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ L : Matrix ι ι ℂ, normalizedObservable A = L * Lᴴ ∧ IsContraction Lᴴ := by
  set L := CFC.sqrt (normalizedObservable A)
  have hpsd := normalizedObservable_posSemidef hA
  have hLh : L.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian
  have hfac : L * Lᴴ = normalizedObservable A := by
    rw [hLh.eq, CFC.sqrt_mul_sqrt_self _ hpsd.nonneg]
  refine ⟨L, hfac.symm, ?_⟩
  rw [isContraction_iff_conjTranspose_mul_le_one, Matrix.conjTranspose_conjTranspose, hfac]
  exact normalizedObservable_le_one hA

/-- Trace formula for `⟨Ã⟩ = Tr(Ã ρ(t))` over a pure-state mixture evolved by Kraus operators
`M_k` (Eq. S6, `main.tex:290`). -/
theorem trace_normalizedObservable_eq_sum_kraus {α κ : Type*} [Fintype α] [Fintype κ]
    (A L : Matrix ι ι ℂ) (hfac : normalizedObservable A = L * Lᴴ)
    (p : α → ℝ) (v : α → EuclideanSpace ℂ ι) (M : κ → Matrix ι ι ℂ) :
    Matrix.trace (normalizedObservable A *
        (∑ k : κ, M k * (∑ i : α, (p i : ℂ) • pureState (v i)) * (M k)ᴴ)) =
      ∑ i : α, ∑ k : κ,
        (p i : ℂ) * Matrix.trace (Lᴴ * pureState ((M k).toEuclideanLin (v i)) * L) := by
  have hstep :
      ∑ k : κ, M k * (∑ i : α, (p i : ℂ) • pureState (v i)) * (M k)ᴴ =
        ∑ i : α, ∑ k : κ, (p i : ℂ) • pureState ((M k).toEuclideanLin (v i)) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simpa only [densityConj_apply] using densityConj_pureState (M k) (v i)
  rw [hstep, hfac, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * pureState ((M k).toEuclideanLin (v i))),
    Matrix.mul_assoc]

/-- Exact recovery of `⟨A⟩ = Tr(A ρ)` from `⟨Ã⟩ = Tr(Ã ρ)` via `⟨A⟩ = 2 ‖A‖ ⟨Ã⟩ - ‖A‖`
(`main.tex:293`). -/
theorem trace_observable_recovery {A ρ : Matrix ι ι ℂ} (hA : A ≠ 0) (hρ : ρ.trace = 1) :
    Matrix.trace (A * ρ) =
      ((2 * ‖A‖ : ℝ) : ℂ) * Matrix.trace (normalizedObservable A * ρ) - ((‖A‖ : ℝ) : ℂ) := by
  have hAn : (2 * ‖A‖ : ℝ) ≠ 0 := (mul_pos two_pos (norm_pos_iff.2 hA)).ne'
  have hAnC : ((2 * ‖A‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hAn
  rw [normalizedObservable, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hρ, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.ofReal_inv]
  field_simp [hAnC]
  ring

/-- Formalization note witness (`main.tex:418`): for a non-Hermitian factor `L` (such as a
lower-triangular Cholesky factor), `Tr((Lᴴ L) ρ)` does not generally equal `Tr(Lᴴ ρ L)`,
confirming that the Section S1 convention `Ã = L Lᴴ` (`main.tex:283`) is required for Eq. S6. -/
theorem exists_nonhermitian_cholesky_order_ne :
    ∃ (L ρ : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix ρ ∧
      Matrix.trace (L * Lᴴ * ρ) = Matrix.trace (Lᴴ * ρ * L) ∧
      Matrix.trace (Lᴴ * L * ρ) ≠ Matrix.trace (Lᴴ * ρ * L) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 1 ∧ j = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureState (ket (0 : Fin 2))
  refine ⟨L, ρ, isDensityMatrix_pureState (norm_ket (0 : Fin 2)), ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm L (Lᴴ * ρ), Matrix.mul_assoc]
  · intro heq
    have h1 : Matrix.trace (Lᴴ * L * ρ) = 1 := by
      simp [L, ρ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        pureState_apply, ket_apply]
    have h2 : Matrix.trace (Lᴴ * ρ * L) = 0 := by
      simp [L, ρ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        pureState_apply, ket_apply]
    rw [h1, h2] at heq
    exact one_ne_zero heq

/-- Joint non-vacuity witness on `Fin 2`: a non-diagonal contraction `M` and non-scalar
Hermitian observable `A` simultaneously satisfying all hypotheses of the Sz.-Nagy 1-dilation,
2-dilation, and observable recovery theorems. -/
theorem szNagy_nonvacuity_witness :
    ∃ (M A L : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      IsContraction M ∧ A.IsHermitian ∧ A ≠ 0 ∧
      normalizedObservable A = L * Lᴴ ∧ IsContraction Lᴴ ∧ IsDensityMatrix ρ ∧
      szNagyDilation M ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
      szNagyTwoDilation M L ∈ Matrix.unitaryGroup (Fin 3 × Fin 2) ℂ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then (1 / 2 : ℂ) else 0
  have hM : IsContraction M := by
    rw [isContraction_iff_conjTranspose_mul_le_one, Matrix.le_iff]
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mᴴ * M =
        Matrix.diagonal ![1, (3 / 4 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]
      norm_num
    rw [hmat, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact zero_le_one
    · dsimp
      rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.zero_le_real]
      norm_num
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAne : A ≠ 0 := by
    intro h
    have := congr_fun (congr_fun h 0) 0
    simp [A] at this
  obtain ⟨L, hfac, hL⟩ := exists_factor_normalizedObservable hA
  refine ⟨M, A, L, pureState (ket (0 : Fin 2)), hM, hA, hAne, hfac, hL,
    isDensityMatrix_pureState (norm_ket (0 : Fin 2)),
    szNagyDilation_mem_unitaryGroup hM,
    szNagyTwoDilation_mem_unitaryGroup hM hL⟩

end ObservableEvaluation

end Papers.arxiv_2101_05287
