module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiGeneralizedSylvester
public import Papers.arxiv_2101_04566.WilsonConditions

/-!
# Petrov–Galerkin Projection and Two-Sided Iteration Algorithms

This module formalizes Petrov–Galerkin state-space projection, Euclidean and $E$-weighted
biorthogonalization, the infinite-horizon and frequency-limited Two-Sided Iteration Algorithms
(Algorithms 1 and 2), and fixed-point Wilson stationarity theorems for Xin Du, M. Monir Uddin,
A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, *Frequency Limited
$\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`).

## Main declarations

* `Papers.arxiv_2101_04566.petrovGalerkinRealization`,
  `Papers.arxiv_2101_04566.petrovGalerkinRealization_E_inv`,
  `Papers.arxiv_2101_04566.petrovGalerkinRealization_transfer_basis_inv`,
  `Papers.arxiv_2101_04566.tsiaNormalizeW`, `Papers.arxiv_2101_04566.tsiaNormalizeWE`,
  `Papers.arxiv_2101_04566.tsiaNormalizeWHerm`, `Papers.arxiv_2101_04566.tsiaNormalizeWEHerm`.
* `Papers.arxiv_2101_04566.isUnit_semiGenSylvesterMap_of_existsUnique`,
  `Papers.arxiv_2101_04566.tsiaTrialSolve`, `Papers.arxiv_2101_04566.tsiaTestSolve`,
  `Papers.arxiv_2101_04566.tsiaStep`, `Papers.arxiv_2101_04566.tsiaIter`,
  `Papers.arxiv_2101_04566.flTsiaTrialSolve`, `Papers.arxiv_2101_04566.flTsiaTestSolve`,
  `Papers.arxiv_2101_04566.flTsiaStep`, `Papers.arxiv_2101_04566.flTsiaIter`.
* `Papers.arxiv_2101_04566.tsia_fixedPoint_isWilsonStationary`,
  `Papers.arxiv_2101_04566.tsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one`,
  `Papers.arxiv_2101_04566.flTsia_intertwining_of_invariant`,
  `Papers.arxiv_2101_04566.flTsia_fixedPoint_isWilsonStationary`,
  `Papers.arxiv_2101_04566.wilson_tsia_fin2_nonvacuous`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, \eqref{eq:gensys:reducedmatrices} and Algorithm 1 (``):
  `petrovGalerkinRealization`, `petrovGalerkinRealization_E_inv`,
  `petrovGalerkinRealization_transfer_basis_inv`, `tsiaNormalizeW`, `tsiaNormalizeWE`,
  `tsiaTrialSolve`, `tsiaTestSolve`, `tsiaStep`, `tsiaIter`,
  `tsia_fixedPoint_isWilsonStationary`, `tsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one`.
* Section 3, Algorithm 2 (``) and
  \eqref{eq:flmor:alg:se1}--\eqref{eq:flmor:alg:se2}:
  `tsiaNormalizeWHerm`, `tsiaNormalizeWEHerm`, `flTsiaTrialSolve`, `flTsiaTestSolve`, `flTsiaStep`,
  `flTsiaIter`, `flTsia_intertwining_of_invariant`, `flTsia_fixedPoint_isWilsonStationary`.

## Formalization Notes

Accounts for the $E^{-1}$ scaling difference between Algorithm 1 (``) and
$E$-biorthogonal Wilson stationarity when $E \ne I_n$, and repairs the transposed observability
Sylvester equation in \eqref{eq:flmor:alg:se2} (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix
open scoped Matrix

/-! ### 1. Petrov–Galerkin Projection, Biorthogonalization, and Basis Invariance -/

section PetrovGalerkin

variable {n r p m R : Type*} [Fintype n] [CommRing R]

/-- **Petrov–Galerkin projected reduced-order realization** for `sys = (E, A, B, C, D)` with trial
basis `V` and test basis `W`: $(W^\mathsf{T} E V, W^\mathsf{T} A V, W^\mathsf{T} B, C V, D)$. -/
def petrovGalerkinRealization (sys : DescriptorRealization n p m R) (W V : Matrix n r R) :
    DescriptorRealization r p m R :=
  ⟨Wᵀ * sys.E * V, Wᵀ * sys.A * V, Wᵀ * sys.B, sys.C * V, sys.D⟩

/-- Definitional expansion of `petrovGalerkinRealization`. -/
theorem petrovGalerkinRealization_def (sys : DescriptorRealization n p m R) (W V : Matrix n r R) :
    petrovGalerkinRealization sys W V =
      ⟨Wᵀ * sys.E * V, Wᵀ * sys.A * V, Wᵀ * sys.B, sys.C * V, sys.D⟩ := rfl

@[simp, grind =] theorem petrovGalerkinRealization_E (sys : DescriptorRealization n p m R)
    (W V : Matrix n r R) : (petrovGalerkinRealization sys W V).E = Wᵀ * sys.E * V := rfl

@[simp, grind =] theorem petrovGalerkinRealization_A (sys : DescriptorRealization n p m R)
    (W V : Matrix n r R) : (petrovGalerkinRealization sys W V).A = Wᵀ * sys.A * V := rfl

@[simp, grind =] theorem petrovGalerkinRealization_B (sys : DescriptorRealization n p m R)
    (W V : Matrix n r R) : (petrovGalerkinRealization sys W V).B = Wᵀ * sys.B := rfl

@[simp, grind =] theorem petrovGalerkinRealization_C (sys : DescriptorRealization n p m R)
    (W V : Matrix n r R) : (petrovGalerkinRealization sys W V).C = sys.C * V := rfl

@[simp, grind =] theorem petrovGalerkinRealization_D (sys : DescriptorRealization n p m R)
    (W V : Matrix n r R) : (petrovGalerkinRealization sys W V).D = sys.D := rfl

/-- **$E^{-1}$-scaled Petrov–Galerkin projection**: given `W₀, V₀` with $W_0^\mathsf{T} V_0 = I_r$
and invertible $E$, `petrovGalerkinRealization sys ((sys.E⁻¹)ᵀ * W₀) V₀` equals the standard
realization `(W₀ᵀ * E⁻¹ * A * V₀, W₀ᵀ * E⁻¹ * B, C * V₀, D)`. -/
theorem petrovGalerkinRealization_E_inv [DecidableEq n] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (W₀ V₀ : Matrix n r R)
    (hE : IsUnit sys.E) (hWV : W₀ᵀ * V₀ = 1) :
    petrovGalerkinRealization sys ((sys.E⁻¹)ᵀ * W₀) V₀ =
      DescriptorRealization.std (W₀ᵀ * sys.E⁻¹ * sys.A * V₀)
        (W₀ᵀ * sys.E⁻¹ * sys.B) (sys.C * V₀) sys.D := by
  have hEdet : IsUnit sys.E.det := (isUnit_iff_isUnit_det sys.E).mp hE
  have hWT : ((sys.E⁻¹)ᵀ * W₀)ᵀ = W₀ᵀ * sys.E⁻¹ := by rw [transpose_mul, transpose_transpose]
  ext i j <;> simp only [petrovGalerkinRealization_E, petrovGalerkinRealization_A,
    petrovGalerkinRealization_B, petrovGalerkinRealization_C, petrovGalerkinRealization_D,
    DescriptorRealization.std_E, DescriptorRealization.std_A, DescriptorRealization.std_B,
    DescriptorRealization.std_C, DescriptorRealization.std_D, hWT, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc sys.E⁻¹ sys.E V₀, Matrix.nonsing_inv_mul sys.E hEdet, Matrix.one_mul, hWV]

/-- **Right basis-change invariance of the Petrov–Galerkin transfer function**: multiplying `V` and
`W` on the right by invertible `TR` and `TL` preserves `.transfer s` whenever $s \hat E - \hat A$
is invertible. -/
theorem petrovGalerkinRealization_transfer_basis_inv [Fintype r] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (W V : Matrix n r R) (TL TR : Matrix r r R)
    (hTL : IsUnit TL) (hTR : IsUnit TR) (s : R)
    (hred : IsUnit (s • (Wᵀ * sys.E * V) - Wᵀ * sys.A * V)) :
    (petrovGalerkinRealization sys (W * TL) (V * TR)).transfer s =
      (petrovGalerkinRealization sys W V).transfer s := by
  have hTLT_det : IsUnit TLᵀ.det := by rwa [det_transpose, ← isUnit_iff_isUnit_det]
  have hTR_det : IsUnit TR.det := (isUnit_iff_isUnit_det TR).mp hTR
  have hred_det : IsUnit (s • (Wᵀ * sys.E * V) - Wᵀ * sys.A * V).det :=
    (isUnit_iff_isUnit_det _).mp hred
  set K := s • (Wᵀ * sys.E * V) - Wᵀ * sys.A * V
  have hK' : s • ((W * TL)ᵀ * sys.E * (V * TR)) - (W * TL)ᵀ * sys.A * (V * TR) =
      TLᵀ * K * TR := by
    simp only [K, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
  have hinv_eq : (TLᵀ * K * TR)⁻¹ = TR⁻¹ * K⁻¹ * (TLᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (TLᵀ * K * TR) * (TR⁻¹ * K⁻¹ * (TLᵀ)⁻¹) =
      TLᵀ * (K * ((TR * TR⁻¹) * K⁻¹)) * (TLᵀ)⁻¹ by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv TR hTR_det, Matrix.one_mul, Matrix.mul_nonsing_inv K hred_det,
      Matrix.mul_one, Matrix.mul_nonsing_inv TLᵀ hTLT_det]
  simp only [DescriptorRealization.transfer_def, Matrix.pencilTransfer_def,
    petrovGalerkinRealization_E, petrovGalerkinRealization_A, petrovGalerkinRealization_B,
    petrovGalerkinRealization_C, petrovGalerkinRealization_D]
  rw [hK', hinv_eq, transpose_mul]; congr 1
  rw [show sys.C * (V * TR) * (TR⁻¹ * K⁻¹ * (TLᵀ)⁻¹) * (TLᵀ * Wᵀ * sys.B) =
    sys.C * V * ((TR * TR⁻¹) * K⁻¹ * ((TLᵀ)⁻¹ * TLᵀ)) * (Wᵀ * sys.B) by
    simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv TR hTR_det, Matrix.nonsing_inv_mul TLᵀ hTLT_det,
    Matrix.one_mul, Matrix.mul_one]

end PetrovGalerkin

section TSIANormalization

variable {n r R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R]

/-- Euclidean biorthogonalization step $W_{\mathrm{new}} = W (V^\mathsf{T} W)^{-1}$. -/
noncomputable def tsiaNormalizeW (W V : Matrix n r R) : Matrix n r R := W * (Vᵀ * W)⁻¹

/-- Definitional expansion of `tsiaNormalizeW`. -/
theorem tsiaNormalizeW_def (W V : Matrix n r R) : tsiaNormalizeW W V = W * (Vᵀ * W)⁻¹ := rfl

/-- **Biorthogonality of `tsiaNormalizeW`**: $(W (V^\mathsf{T} W)^{-1})^\mathsf{T} V = I_r$. -/
theorem tsiaNormalizeW_biorthogonal {W V : Matrix n r R} (hVW : IsUnit (Vᵀ * W)) :
    (tsiaNormalizeW W V)ᵀ * V = 1 := by
  have hT : Wᵀ * V = (Vᵀ * W)ᵀ := by simp [transpose_mul]
  have hdetT : IsUnit (Wᵀ * V).det := by
    rw [hT, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hVW
  rw [tsiaNormalizeW_def, transpose_mul, Matrix.mul_assoc, transpose_nonsing_inv, ← hT,
    Matrix.nonsing_inv_mul _ hdetT]

/-- $E$-weighted biorthogonalization step $W (V^\mathsf{T} E^\mathsf{T} W)^{-1}$. -/
noncomputable def tsiaNormalizeWE (E : Matrix n n R) (W V : Matrix n r R) : Matrix n r R :=
  W * (Vᵀ * Eᵀ * W)⁻¹

/-- Definitional expansion of `tsiaNormalizeWE`. -/
theorem tsiaNormalizeWE_def (E : Matrix n n R) (W V : Matrix n r R) :
    tsiaNormalizeWE E W V = W * (Vᵀ * Eᵀ * W)⁻¹ := rfl

/-- **$E$-biorthogonality of `tsiaNormalizeWE`**:
$(W (V^\mathsf{T} E^\mathsf{T} W)^{-1})^\mathsf{T} E V = I_r$. -/
theorem tsiaNormalizeWE_biorthogonal {E : Matrix n n R} {W V : Matrix n r R}
    (hVEW : IsUnit (Vᵀ * Eᵀ * W)) : (tsiaNormalizeWE E W V)ᵀ * E * V = 1 := by
  have hT : Wᵀ * E * V = (Vᵀ * Eᵀ * W)ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
  have hdetT : IsUnit (Wᵀ * E * V).det := by
    rw [hT, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hVEW
  rw [tsiaNormalizeWE_def, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ,
    transpose_nonsing_inv, ← hT, Matrix.nonsing_inv_mul _ hdetT]

end TSIANormalization

section TSIANormalizationHermitian

variable {n r R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]

private lemma conjTranspose_inv_eq {X : Matrix r r R} (hX : IsUnit X) :
    (X⁻¹)ᴴ = (Xᴴ)⁻¹ ∧ IsUnit Xᴴ := by
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have hprod1 : Xᴴ * (X⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.nonsing_inv_mul X hdet, conjTranspose_one]
  have hprod2 : (X⁻¹)ᴴ * Xᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv X hdet, conjTranspose_one]
  exact ⟨(Matrix.inv_eq_right_inv hprod1).symm, isUnit_iff_exists.mpr ⟨(X⁻¹)ᴴ, hprod1, hprod2⟩⟩

/-- Hermitian Euclidean biorthogonalization step $W_{\mathrm{new}} = W (V^\mathrm{H} W)^{-1}$. -/
noncomputable def tsiaNormalizeWHerm (W V : Matrix n r R) : Matrix n r R := W * (Vᴴ * W)⁻¹

/-- Definitional expansion of `tsiaNormalizeWHerm`. -/
theorem tsiaNormalizeWHerm_def (W V : Matrix n r R) :
    tsiaNormalizeWHerm W V = W * (Vᴴ * W)⁻¹ := rfl

@[simp, grind =] theorem tsiaNormalizeWHerm_of_trivialStar [TrivialStar R] (W V : Matrix n r R) :
    tsiaNormalizeWHerm W V = tsiaNormalizeW W V := by
  simp [tsiaNormalizeWHerm_def, tsiaNormalizeW_def]

/-- **Hermitian biorthogonality of `tsiaNormalizeWHerm`**:
$(W (V^\mathrm{H} W)^{-1})^\mathrm{H} V = I_r$. -/
theorem tsiaNormalizeWHerm_biorthogonal {W V : Matrix n r R} (hVW : IsUnit (Vᴴ * W)) :
    (tsiaNormalizeWHerm W V)ᴴ * V = 1 := by
  obtain ⟨hinvH, hunitH⟩ := conjTranspose_inv_eq hVW
  have hH : (Vᴴ * W)ᴴ = Wᴴ * V := by simp [conjTranspose_mul]
  rw [hH] at hinvH hunitH
  rw [tsiaNormalizeWHerm_def, conjTranspose_mul, Matrix.mul_assoc, hinvH,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunitH)]

/-- Hermitian $E$-weighted biorthogonalization step $W (V^\mathrm{H} E^\mathrm{H} W)^{-1}$. -/
noncomputable def tsiaNormalizeWEHerm (E : Matrix n n R) (W V : Matrix n r R) : Matrix n r R :=
  W * (Vᴴ * Eᴴ * W)⁻¹

/-- Definitional expansion of `tsiaNormalizeWEHerm`. -/
theorem tsiaNormalizeWEHerm_def (E : Matrix n n R) (W V : Matrix n r R) :
    tsiaNormalizeWEHerm E W V = W * (Vᴴ * Eᴴ * W)⁻¹ := rfl

@[simp, grind =] theorem tsiaNormalizeWEHerm_of_trivialStar [TrivialStar R] (E : Matrix n n R)
    (W V : Matrix n r R) : tsiaNormalizeWEHerm E W V = tsiaNormalizeWE E W V := by
  simp [tsiaNormalizeWEHerm_def, tsiaNormalizeWE_def]

/-- **Hermitian $E$-biorthogonality of `tsiaNormalizeWEHerm`**:
$(W (V^\mathrm{H} E^\mathrm{H} W)^{-1})^\mathrm{H} E V = I_r$. -/
theorem tsiaNormalizeWEHerm_biorthogonal {E : Matrix n n R} {W V : Matrix n r R}
    (hVEW : IsUnit (Vᴴ * Eᴴ * W)) : (tsiaNormalizeWEHerm E W V)ᴴ * E * V = 1 := by
  obtain ⟨hinvH, hunitH⟩ := conjTranspose_inv_eq hVEW
  have hH : (Vᴴ * Eᴴ * W)ᴴ = Wᴴ * E * V := by simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [hH] at hinvH hunitH
  rw [tsiaNormalizeWEHerm_def, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᴴ, hinvH, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunitH)]

end TSIANormalizationHermitian

/-! ### 2. Explicit Two-Sided Iteration Algorithms and Sylvester Solvers -/

section LinearEndInverseHelpers

private lemma semiGenSylvesterMap_ringInverse_spec {n r R : Type*} [Fintype n] [Fintype r]
    [CommRing R] {A E : Matrix n n R} {M : Matrix r r R}
    (hL : IsUnit (semiGenSylvesterMap A E M)) (F : Matrix n r R) :
    let S := Ring.inverse (semiGenSylvesterMap A E M) F
    A * S + E * S * M = F ∧ ∀ X : Matrix n r R, A * X + E * X * M = F → X = S := by
  intro S; set L := semiGenSylvesterMap A E M
  have happ : L (Ring.inverse L F) = F := by
    change (L * Ring.inverse L) F = (1 : Matrix n r R →ₗ[R] Matrix n r R) F
    rw [Ring.mul_inverse_cancel L hL]
  refine ⟨by simpa only [L, semiGenSylvesterMap_apply] using happ, fun X hX ↦ ?_⟩
  have hLX : L X = F := by rwa [semiGenSylvesterMap_apply]
  rw [show S = (Ring.inverse L * L) X by change S = Ring.inverse L (L X); rw [hLX],
    Ring.inverse_mul_cancel L hL]; rfl

/-- **Invertibility of `Matrix.semiGenSylvesterMap` from unique solvability**: whenever
`A * X + E * X * M + F = 0` admits a unique solution `X` for every right-hand side `F`, the linear
operator `Matrix.semiGenSylvesterMap A E M` is a unit in the endomorphism ring. -/
theorem isUnit_semiGenSylvesterMap_of_existsUnique {n r R : Type*} [Fintype n] [Fintype r]
    [CommRing R] {A E : Matrix n n R} {M : Matrix r r R}
    (huniq : ∀ F : Matrix n r R, ∃! X : Matrix n r R, A * X + E * X * M + F = 0) :
    IsUnit (semiGenSylvesterMap A E M) := by
  have hbij : Function.Bijective (semiGenSylvesterMap A E M) := by
    refine ⟨fun X₁ X₂ h12 ↦ ?_, fun Y ↦ ?_⟩
    · set F := -(semiGenSylvesterMap A E M X₁)
      have hsol1 : A * X₁ + E * X₁ * M + F = 0 := by
        simpa only [F, semiGenSylvesterMap_apply] using add_neg_cancel (A * X₁ + E * X₁ * M)
      have h12' : A * X₂ + E * X₂ * M = A * X₁ + E * X₁ * M := by
        simpa only [semiGenSylvesterMap_apply] using h12.symm
      have hsol2 : A * X₂ + E * X₂ * M + F = 0 := by
        simpa only [F, semiGenSylvesterMap_apply, h12'] using add_neg_cancel (A * X₁ + E * X₁ * M)
      exact (huniq F).unique hsol1 hsol2
    · obtain ⟨X, hX, _⟩ := huniq (-Y)
      refine ⟨X, ?_⟩
      rw [semiGenSylvesterMap_apply]
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hX)
  let e := LinearEquiv.ofBijective (semiGenSylvesterMap A E M) hbij
  exact isUnit_iff_exists.mpr ⟨e.symm.toLinearMap,
    LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩

end LinearEndInverseHelpers

section StandardTSIAIter

variable {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R]

/-- Trial-basis Sylvester solver $V$ solving $A V + E V \hat A^\mathsf{T} + B \hat B^\mathsf{T} = 0$
via `Ring.inverse (semiGenSylvesterMap sys.A sys.E red.Aᵀ)`. -/
noncomputable def tsiaTrialSolve [Fintype p] (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : Matrix n r R :=
  Ring.inverse (semiGenSylvesterMap sys.A sys.E red.Aᵀ) (-(sys.B * red.Bᵀ))

/-- Definitional expansion of `tsiaTrialSolve`. -/
theorem tsiaTrialSolve_def [Fintype p] (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : tsiaTrialSolve sys red =
      Ring.inverse (semiGenSylvesterMap sys.A sys.E red.Aᵀ) (-(sys.B * red.Bᵀ)) := rfl

/-- Test-basis Sylvester solver $W$ solving $A^\mathsf{T} W + E^\mathsf{T} W \hat A -
C^\mathsf{T} \hat C = 0$ via `Ring.inverse (semiGenSylvesterMap sys.Aᵀ sys.Eᵀ red.A)`. -/
noncomputable def tsiaTestSolve [Fintype m] (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : Matrix n r R :=
  Ring.inverse (semiGenSylvesterMap sys.Aᵀ sys.Eᵀ red.A) (sys.Cᵀ * red.C)

/-- Definitional expansion of `tsiaTestSolve`. -/
theorem tsiaTestSolve_def [Fintype m] (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : tsiaTestSolve sys red =
      Ring.inverse (semiGenSylvesterMap sys.Aᵀ sys.Eᵀ red.A) (sys.Cᵀ * red.C) := rfl

/-- **Controllability Sylvester satisfaction and uniqueness of `tsiaTrialSolve`**. -/
theorem tsiaTrialSolve_sylvester [Fintype p]
    {sys : DescriptorRealization n p m R} {red : DescriptorRealization r p m R}
    (hL : IsUnit (semiGenSylvesterMap sys.A sys.E red.Aᵀ)) :
    sys.A * tsiaTrialSolve sys red + sys.E * tsiaTrialSolve sys red * red.Aᵀ +
      sys.B * red.Bᵀ = 0 ∧
    ∀ X : Matrix n r R,
      sys.A * X + sys.E * X * red.Aᵀ + sys.B * red.Bᵀ = 0 → X = tsiaTrialSolve sys red := by
  obtain ⟨hsol, huniq⟩ := semiGenSylvesterMap_ringInverse_spec hL (-(sys.B * red.Bᵀ))
  rw [← tsiaTrialSolve_def] at hsol huniq
  exact ⟨by rw [hsol, neg_add_cancel], fun X hX ↦ huniq X (eq_neg_of_add_eq_zero_left hX)⟩

/-- **Observability Sylvester satisfaction and uniqueness of `tsiaTestSolve`**. -/
theorem tsiaTestSolve_sylvester [Fintype m]
    {sys : DescriptorRealization n p m R} {red : DescriptorRealization r p m R}
    (hL : IsUnit (semiGenSylvesterMap sys.Aᵀ sys.Eᵀ red.A)) :
    sys.Aᵀ * tsiaTestSolve sys red + sys.Eᵀ * tsiaTestSolve sys red * red.A -
      sys.Cᵀ * red.C = 0 ∧
    ∀ Y : Matrix n r R,
      sys.Aᵀ * Y + sys.Eᵀ * Y * red.A - sys.Cᵀ * red.C = 0 → Y = tsiaTestSolve sys red := by
  obtain ⟨hsol, huniq⟩ := semiGenSylvesterMap_ringInverse_spec hL (sys.Cᵀ * red.C)
  rw [← tsiaTestSolve_def] at hsol huniq
  exact ⟨by rw [hsol, sub_self], fun Y hY ↦ huniq Y (sub_eq_zero.mp hY)⟩

section StepAndIter

variable [DecidableEq n] [DecidableEq r] [Fintype p] [Fintype m]

/-- One iteration step of the infinite-horizon Two-Sided Iteration Algorithm. -/
noncomputable def tsiaStep (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : DescriptorRealization r p m R :=
  let V := tsiaTrialSolve sys red; let W' := tsiaNormalizeW (tsiaTestSolve sys red) V
  DescriptorRealization.std (W'ᵀ * sys.E⁻¹ * sys.A * V) (W'ᵀ * sys.E⁻¹ * sys.B) (sys.C * V) sys.D

/-- Definitional expansion of `tsiaStep`. -/
theorem tsiaStep_def (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    tsiaStep sys red = (let V := tsiaTrialSolve sys red
      let W' := tsiaNormalizeW (tsiaTestSolve sys red) V
      DescriptorRealization.std (W'ᵀ * sys.E⁻¹ * sys.A * V) (W'ᵀ * sys.E⁻¹ * sys.B)
        (sys.C * V) sys.D) := rfl

@[simp, grind =] theorem tsiaStep_E (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : (tsiaStep sys red).E = 1 := rfl
@[simp, grind =] theorem tsiaStep_D (sys : DescriptorRealization n p m R)
    (red : DescriptorRealization r p m R) : (tsiaStep sys red).D = sys.D := rfl

/-- **Biorthogonality and Petrov–Galerkin realization of `tsiaStep`**. -/
theorem tsiaStep_biorthogonal {sys : DescriptorRealization n p m R}
    {red : DescriptorRealization r p m R}
    (hVW : IsUnit ((tsiaTrialSolve sys red)ᵀ * tsiaTestSolve sys red)) :
    let V := tsiaTrialSolve sys red; let W' := tsiaNormalizeW (tsiaTestSolve sys red) V
    W'ᵀ * V = 1 ∧
      (IsUnit sys.E → tsiaStep sys red = petrovGalerkinRealization sys ((sys.E⁻¹)ᵀ * W') V) := by
  intro V W'; have hbio : W'ᵀ * V = 1 := tsiaNormalizeW_biorthogonal hVW
  exact ⟨hbio, fun hE ↦ (petrovGalerkinRealization_E_inv sys W' V hE hbio).symm⟩

/-- Explicit $\mathbb{N}$-indexed infinite-horizon TSIA loop initialized from `(W₀, V₀)`. -/
noncomputable def tsiaIter (sys : DescriptorRealization n p m R) (W₀ V₀ : Matrix n r R) :
    ℕ → DescriptorRealization r p m R
  | 0 => DescriptorRealization.std (W₀ᵀ * sys.E⁻¹ * sys.A * V₀)
      (W₀ᵀ * sys.E⁻¹ * sys.B) (sys.C * V₀) sys.D
  | k + 1 => tsiaStep sys (tsiaIter sys W₀ V₀ k)

@[simp, grind =] theorem tsiaIter_zero (sys : DescriptorRealization n p m R)
    (W₀ V₀ : Matrix n r R) : tsiaIter sys W₀ V₀ 0 = DescriptorRealization.std
      (W₀ᵀ * sys.E⁻¹ * sys.A * V₀) (W₀ᵀ * sys.E⁻¹ * sys.B) (sys.C * V₀) sys.D := rfl

@[simp, grind =] theorem tsiaIter_succ (sys : DescriptorRealization n p m R)
    (W₀ V₀ : Matrix n r R) (k : ℕ) :
    tsiaIter sys W₀ V₀ (k + 1) = tsiaStep sys (tsiaIter sys W₀ V₀ k) := rfl

@[simp, grind =] theorem tsiaIter_E (sys : DescriptorRealization n p m R)
    (W₀ V₀ : Matrix n r R) (N : ℕ) : (tsiaIter sys W₀ V₀ N).E = 1 := by cases N <;> rfl

@[simp, grind =] theorem tsiaIter_D (sys : DescriptorRealization n p m R)
    (W₀ V₀ : Matrix n r R) (N : ℕ) : (tsiaIter sys W₀ V₀ N).D = sys.D := by cases N <;> rfl

end StepAndIter

end StandardTSIAIter

section FrequencyLimitedTSIAIter

variable {n r p m : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- Trial-basis frequency-limited Sylvester solver $M_\omega$ on $[\omega_1, \omega_2]$. -/
noncomputable def flTsiaTrialSolve [Fintype p] (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) : Matrix n r ℂ :=
  Ring.inverse (semiGenSylvesterMap sys.A sys.E red.Aᴴ)
    (-(freqLimitedFilterLeft sys.E sys.A ω₁ ω₂ * (sys.B * red.Bᴴ) +
      (sys.B * red.Bᴴ) * (freqLimitedFilterLeft 1 red.A ω₁ ω₂)ᴴ))

/-- Definitional expansion of `flTsiaTrialSolve`. -/
theorem flTsiaTrialSolve_def [Fintype p] (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) :
    flTsiaTrialSolve sys red ω₁ ω₂ = Ring.inverse (semiGenSylvesterMap sys.A sys.E red.Aᴴ)
      (-(freqLimitedFilterLeft sys.E sys.A ω₁ ω₂ * (sys.B * red.Bᴴ) +
        (sys.B * red.Bᴴ) * (freqLimitedFilterLeft 1 red.A ω₁ ω₂)ᴴ)) := rfl

/-- Test-basis frequency-limited Sylvester solver $N_\omega$ on $[\omega_1, \omega_2]$. -/
noncomputable def flTsiaTestSolve [Fintype m] (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) : Matrix n r ℂ :=
  Ring.inverse (semiGenSylvesterMap sys.Aᴴ sys.Eᴴ red.A)
    ((freqLimitedFilterRight sys.E sys.A ω₁ ω₂)ᴴ * (sys.Cᴴ * red.C) +
      (sys.Cᴴ * red.C) * freqLimitedFilterRight 1 red.A ω₁ ω₂)

/-- Definitional expansion of `flTsiaTestSolve`. -/
theorem flTsiaTestSolve_def [Fintype m] (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) :
    flTsiaTestSolve sys red ω₁ ω₂ = Ring.inverse (semiGenSylvesterMap sys.Aᴴ sys.Eᴴ red.A)
      ((freqLimitedFilterRight sys.E sys.A ω₁ ω₂)ᴴ * (sys.Cᴴ * red.C) +
        (sys.Cᴴ * red.C) * freqLimitedFilterRight 1 red.A ω₁ ω₂) := rfl

/-- **Controllability Sylvester satisfaction and uniqueness of `flTsiaTrialSolve`**. -/
theorem flTsiaTrialSolve_sylvester [Fintype p] {sys : DescriptorRealization n p m ℂ}
    {red : DescriptorRealization r p m ℂ} {ω₁ ω₂ : ℝ}
    (hL : IsUnit (semiGenSylvesterMap sys.A sys.E red.Aᴴ)) :
    let Bω := freqLimitedFilterLeft sys.E sys.A ω₁ ω₂
    let Bhatω := freqLimitedFilterLeft 1 red.A ω₁ ω₂
    let Mω := flTsiaTrialSolve sys red ω₁ ω₂
    sys.A * Mω + sys.E * Mω * red.Aᴴ + Bω * (sys.B * red.Bᴴ) +
      (sys.B * red.Bᴴ) * Bhatωᴴ = 0 ∧
    ∀ X : Matrix n r ℂ,
      sys.A * X + sys.E * X * red.Aᴴ + Bω * (sys.B * red.Bᴴ) +
        (sys.B * red.Bᴴ) * Bhatωᴴ = 0 → X = Mω := by
  intro Bω Bhatω Mω
  obtain ⟨hsol, huniq⟩ :=
    semiGenSylvesterMap_ringInverse_spec hL (-(Bω * (sys.B * red.Bᴴ) + (sys.B * red.Bᴴ) * Bhatωᴴ))
  change sys.A * Mω + sys.E * Mω * red.Aᴴ = _ at hsol
  change ∀ X, _ → X = Mω at huniq
  exact ⟨by rw [add_assoc, hsol, neg_add_cancel],
    fun X hX ↦ huniq X (eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hX))⟩

/-- **Observability Sylvester satisfaction and uniqueness of `flTsiaTestSolve`**. -/
theorem flTsiaTestSolve_sylvester [Fintype m] {sys : DescriptorRealization n p m ℂ}
    {red : DescriptorRealization r p m ℂ} {ω₁ ω₂ : ℝ}
    (hL : IsUnit (semiGenSylvesterMap sys.Aᴴ sys.Eᴴ red.A)) :
    let Cω := freqLimitedFilterRight sys.E sys.A ω₁ ω₂
    let Chatω := freqLimitedFilterRight 1 red.A ω₁ ω₂
    let Nω := flTsiaTestSolve sys red ω₁ ω₂
    sys.Aᴴ * Nω + sys.Eᴴ * Nω * red.A - Cωᴴ * (sys.Cᴴ * red.C) -
      (sys.Cᴴ * red.C) * Chatω = 0 ∧
    ∀ Y : Matrix n r ℂ,
      sys.Aᴴ * Y + sys.Eᴴ * Y * red.A - Cωᴴ * (sys.Cᴴ * red.C) -
        (sys.Cᴴ * red.C) * Chatω = 0 → Y = Nω := by
  intro Cω Chatω Nω
  obtain ⟨hsol, huniq⟩ :=
    semiGenSylvesterMap_ringInverse_spec hL (Cωᴴ * (sys.Cᴴ * red.C) + (sys.Cᴴ * red.C) * Chatω)
  change sys.Aᴴ * Nω + sys.Eᴴ * Nω * red.A = _ at hsol
  change ∀ Y, _ → Y = Nω at huniq
  exact ⟨by rw [sub_sub, hsol, sub_self],
    fun Y hY ↦ huniq Y (sub_eq_zero.mp (by simpa only [sub_sub] using hY))⟩

section FLStepAndIter

variable [Fintype p] [Fintype m]

/-- One iteration step of the frequency-limited Two-Sided Iteration Algorithm on
$[\omega_1, \omega_2]$ over $\mathbb{C}$. -/
noncomputable def flTsiaStep (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) : DescriptorRealization r p m ℂ :=
  let V := flTsiaTrialSolve sys red ω₁ ω₂
  let W' := tsiaNormalizeWHerm (flTsiaTestSolve sys red ω₁ ω₂) V
  DescriptorRealization.std (W'ᴴ * sys.E⁻¹ * sys.A * V) (W'ᴴ * sys.E⁻¹ * sys.B) (sys.C * V) sys.D

/-- Definitional expansion of `flTsiaStep`. -/
theorem flTsiaStep_def (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) :
    flTsiaStep sys red ω₁ ω₂ =
      let V := flTsiaTrialSolve sys red ω₁ ω₂
      let W' := tsiaNormalizeWHerm (flTsiaTestSolve sys red ω₁ ω₂) V
      DescriptorRealization.std (W'ᴴ * sys.E⁻¹ * sys.A * V) (W'ᴴ * sys.E⁻¹ * sys.B)
        (sys.C * V) sys.D := rfl

@[simp, grind =] theorem flTsiaStep_E (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) : (flTsiaStep sys red ω₁ ω₂).E = 1 := rfl

@[simp, grind =] theorem flTsiaStep_D (sys : DescriptorRealization n p m ℂ)
    (red : DescriptorRealization r p m ℂ) (ω₁ ω₂ : ℝ) : (flTsiaStep sys red ω₁ ω₂).D = sys.D := rfl

/-- **Hermitian biorthogonality of `flTsiaStep`**: `W'ᴴ * V = 1` when `Vᴴ * W` is invertible. -/
theorem flTsiaStep_biorthogonal {sys : DescriptorRealization n p m ℂ}
    {red : DescriptorRealization r p m ℂ} {ω₁ ω₂ : ℝ}
    (hVW : IsUnit ((flTsiaTrialSolve sys red ω₁ ω₂)ᴴ * flTsiaTestSolve sys red ω₁ ω₂)) :
    (tsiaNormalizeWHerm (flTsiaTestSolve sys red ω₁ ω₂)
      (flTsiaTrialSolve sys red ω₁ ω₂))ᴴ * flTsiaTrialSolve sys red ω₁ ω₂ = 1 :=
  tsiaNormalizeWHerm_biorthogonal hVW

/-- Explicit $\mathbb{N}$-indexed frequency-limited TSIA loop on $[\omega_1, \omega_2]$ over
$\mathbb{C}$. -/
noncomputable def flTsiaIter (sys : DescriptorRealization n p m ℂ) (W₀ V₀ : Matrix n r ℂ)
    (ω₁ ω₂ : ℝ) : ℕ → DescriptorRealization r p m ℂ
  | 0 => DescriptorRealization.std (W₀ᴴ * sys.E⁻¹ * sys.A * V₀)
      (W₀ᴴ * sys.E⁻¹ * sys.B) (sys.C * V₀) sys.D
  | k + 1 => flTsiaStep sys (flTsiaIter sys W₀ V₀ ω₁ ω₂ k) ω₁ ω₂

@[simp, grind =] theorem flTsiaIter_zero (sys : DescriptorRealization n p m ℂ)
    (W₀ V₀ : Matrix n r ℂ) (ω₁ ω₂ : ℝ) : flTsiaIter sys W₀ V₀ ω₁ ω₂ 0 =
      DescriptorRealization.std (W₀ᴴ * sys.E⁻¹ * sys.A * V₀)
        (W₀ᴴ * sys.E⁻¹ * sys.B) (sys.C * V₀) sys.D := rfl

@[simp, grind =] theorem flTsiaIter_succ (sys : DescriptorRealization n p m ℂ)
    (W₀ V₀ : Matrix n r ℂ) (ω₁ ω₂ : ℝ) (k : ℕ) :
    flTsiaIter sys W₀ V₀ ω₁ ω₂ (k + 1) = flTsiaStep sys (flTsiaIter sys W₀ V₀ ω₁ ω₂ k) ω₁ ω₂ := rfl

@[simp, grind =] theorem flTsiaIter_E (sys : DescriptorRealization n p m ℂ)
    (W₀ V₀ : Matrix n r ℂ) (ω₁ ω₂ : ℝ) (N : ℕ) :
    (flTsiaIter sys W₀ V₀ ω₁ ω₂ N).E = 1 := by cases N <;> rfl

@[simp, grind =] theorem flTsiaIter_D (sys : DescriptorRealization n p m ℂ)
    (W₀ V₀ : Matrix n r ℂ) (ω₁ ω₂ : ℝ) (N : ℕ) :
    (flTsiaIter sys W₀ V₀ ω₁ ω₂ N).D = sys.D := by cases N <;> rfl

end FLStepAndIter

end FrequencyLimitedTSIAIter

/-! ### 3. Fixed-Point Wilson Stationarity and Non-Vacuity -/

section FixedPointOptimality

/-- **Infinite-horizon TSIA fixed-point stationarity theorem**: if `(Ahat, Bhat, Chat)` is a fixed
point of the $E$-biorthogonal TSIA update from Sylvester solutions `(M, N)` and `(Phat, Qhat)` are
unique reduced Lyapunov solutions, then `IsWilsonStationary sys Bhat Chat Phat Qhat M N` holds
whenever $M^\mathsf{T} E^\mathsf{T} N$ is invertible. -/
theorem tsia_fixedPoint_isWilsonStationary
    {n r p m R : Type*} [Fintype n] [Fintype r] [Fintype p] [Fintype m] [DecidableEq r] [CommRing R]
    {sys : DescriptorRealization n p m R} {Ahat : Matrix r r R} {Bhat : Matrix r p R}
    {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hMEN : IsUnit (Mᵀ * sys.Eᵀ * N))
    (hAhat : Ahat = (tsiaNormalizeWE sys.E N M)ᵀ * sys.A * M)
    (hBhat : Bhat = (tsiaNormalizeWE sys.E N M)ᵀ * sys.B)
    (hChat : Chat = sys.C * M)
    (hM_sylv : sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ = 0)
    (hN_sylv : sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat = 0)
    (hPhat_uniq : ∀ X : Matrix r r R, Ahat * X + X * Ahatᵀ + Bhat * Bhatᵀ = 0 → X = Phat)
    (hQhat_uniq : ∀ Y : Matrix r r R, Ahatᵀ * Y + Y * Ahat + Chatᵀ * Chat = 0 → Y = Qhat) :
    IsWilsonStationary sys Bhat Chat Phat Qhat M N := by
  set W := tsiaNormalizeWE sys.E N M
  have hbio : Wᵀ * sys.E * M = 1 := tsiaNormalizeWE_biorthogonal hMEN
  have hI_P : Phat = 1 := by
    have hmul := congrArg (Wᵀ * ·) hM_sylv
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at hmul
    rw [← hAhat, hbio, Matrix.one_mul, ← hBhat] at hmul
    exact (hPhat_uniq 1 (by simpa only [Matrix.mul_one, Matrix.one_mul] using hmul)).symm
  have hT : Nᵀ * sys.E * M = (Mᵀ * sys.Eᵀ * N)ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
  have hTdet : IsUnit (Nᵀ * sys.E * M).det := by
    rw [hT, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hMEN
  have hWT_eq : Wᵀ = (Nᵀ * sys.E * M)⁻¹ * Nᵀ := by
    rw [show W = tsiaNormalizeWE sys.E N M from rfl, tsiaNormalizeWE_def, transpose_mul,
      transpose_nonsing_inv, ← hT]
  have hQ_eq : Qhat = -(Nᵀ * sys.E * M) := by
    set S := -(Nᵀ * sys.E * M)
    have hN_right := congrArg (· * M) (congrArg Matrix.transpose hN_sylv)
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, transpose_zero,
      Matrix.sub_mul, Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc] at hN_right
    have hS_A : S * Ahat = -(Nᵀ * (sys.A * M)) := by
      rw [hAhat, hWT_eq, show S * ((Nᵀ * sys.E * M)⁻¹ * Nᵀ * sys.A * M) =
        -(((Nᵀ * sys.E * M) * (Nᵀ * sys.E * M)⁻¹) * (Nᵀ * (sys.A * M))) by
        simp [S, Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]
    have hS_lyap : Ahatᵀ * S + S * Ahat + Chatᵀ * Chat = 0 := by
      rw [show Ahatᵀ * S + S * Ahat + Chatᵀ * Chat =
        -(Nᵀ * (sys.A * M) + Ahatᵀ * (Nᵀ * (sys.E * M)) - Chatᵀ * (sys.C * M)) by
        rw [show Ahatᵀ * S = -(Ahatᵀ * (Nᵀ * sys.E * M)) by simp [S], hS_A,
          show Chatᵀ * Chat = Chatᵀ * (sys.C * M) by rw [← hChat]]
        simp only [Matrix.mul_assoc, neg_sub]; abel, hN_right, neg_zero]
    exact (hQhat_uniq S hS_lyap).symm
  rw [isWilsonStationary_iff]
  refine ⟨by rw [hI_P, hQ_eq, Matrix.mul_one, neg_add_cancel], ?_,
    by rw [hI_P, hChat, Matrix.mul_one, sub_self]⟩
  rw [hQ_eq, hBhat, hWT_eq, show -(Nᵀ * sys.E * M) * ((Nᵀ * sys.E * M)⁻¹ * Nᵀ * sys.B) =
    -(((Nᵀ * sys.E * M) * (Nᵀ * sys.E * M)⁻¹) * (Nᵀ * sys.B)) by simp [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul, neg_add_cancel]

/-- **Direct fixed-point Wilson stationarity of `tsiaStep` for standard realizations (`E = 1`)**:
when `sys.E = 1`, any fixed point `tsiaStep sys red = red` with invertible Sylvester operators,
invertible `(tsiaTrialSolve sys red)ᵀ * tsiaTestSolve sys red`, and uniquely determined reduced
Lyapunov Gramians `(Phat, Qhat)` satisfies `IsWilsonStationary` directly. -/
theorem tsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one
    {n r p m R : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] [CommRing R]
    {sys : DescriptorRealization n p m R} {red : DescriptorRealization r p m R}
    {Phat Qhat : Matrix r r R} (hE : sys.E = 1) (hfp : tsiaStep sys red = red)
    (hL_ctrl : IsUnit (semiGenSylvesterMap sys.A 1 red.Aᵀ))
    (hL_obs : IsUnit (semiGenSylvesterMap sys.Aᵀ 1 red.A))
    (hVW : IsUnit ((tsiaTrialSolve sys red)ᵀ * tsiaTestSolve sys red))
    (hPhat_uniq : ∀ X : Matrix r r R, red.A * X + X * red.Aᵀ + red.B * red.Bᵀ = 0 → X = Phat)
    (hQhat_uniq : ∀ Y : Matrix r r R, red.Aᵀ * Y + Y * red.A + red.Cᵀ * red.C = 0 → Y = Qhat) :
    IsWilsonStationary sys red.B red.C Phat Qhat
      (tsiaTrialSolve sys red) (tsiaTestSolve sys red) := by
  set M := tsiaTrialSolve sys red; set N := tsiaTestSolve sys red
  have hMEN : IsUnit (Mᵀ * sys.Eᵀ * N) := by simpa [hE] using hVW
  have hWN : tsiaNormalizeWE 1 N M = tsiaNormalizeW N M := by
    simp [tsiaNormalizeWE_def, tsiaNormalizeW_def]
  have hAhat : red.A = (tsiaNormalizeWE sys.E N M)ᵀ * sys.A * M := by
    simpa [tsiaStep_def, hE, hWN] using congrArg DescriptorRealization.A hfp.symm
  have hBhat : red.B = (tsiaNormalizeWE sys.E N M)ᵀ * sys.B := by
    simpa [tsiaStep_def, hE, hWN] using congrArg DescriptorRealization.B hfp.symm
  have hChat : red.C = sys.C * M := by
    simpa only [tsiaStep_def, DescriptorRealization.std_C] using
      congrArg DescriptorRealization.C hfp.symm
  have hL_ctrl' : IsUnit (semiGenSylvesterMap sys.A sys.E red.Aᵀ) := hE.symm ▸ hL_ctrl
  have hL_obs' : IsUnit (semiGenSylvesterMap sys.Aᵀ sys.Eᵀ red.A) := by
    rw [hE, transpose_one]; exact hL_obs
  exact tsia_fixedPoint_isWilsonStationary hMEN hAhat hBhat hChat
    (tsiaTrialSolve_sylvester hL_ctrl').1 (tsiaTestSolve_sylvester hL_obs').1 hPhat_uniq hQhat_uniq

/-- **Filter intertwining on invariant subspaces (and scalar filters)**: whenever
$W^\mathrm{H} B_\omega = \hat B_\omega W^\mathrm{H}$ and
$C_\omega M_\omega = M_\omega \hat C_\omega$ (including scalar filters), $\hat B = W^\mathrm{H} B$
and $\hat C = C M_\omega$ satisfy $W^\mathrm{H} (B_\omega B) = \hat B_\omega \hat B$ and
$(C C_\omega) M_\omega = \hat C \hat C_\omega$. -/
theorem flTsia_intertwining_of_invariant
    {n r p m R : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    [CommRing R] [StarRing R] (sys : DescriptorRealization n p m R)
    {W Mω : Matrix n r R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Bω Cω : Matrix n n R} {Bhatω Chatω : Matrix r r R}
    (hBhat : Bhat = Wᴴ * sys.B) (hChat : Chat = sys.C * Mω) :
    ((Wᴴ * Bω = Bhatω * Wᴴ → Wᴴ * (Bω * sys.B) = Bhatω * Bhat) ∧
      (Cω * Mω = Mω * Chatω → (sys.C * Cω) * Mω = Chat * Chatω)) ∧
    ∀ c₁ c₂ : R,
      (Bω = c₁ • (1 : Matrix n n R) → Bhatω = c₁ • (1 : Matrix r r R) →
        Wᴴ * (Bω * sys.B) = Bhatω * Bhat) ∧
      (Cω = c₂ • (1 : Matrix n n R) → Chatω = c₂ • (1 : Matrix r r R) →
        (sys.C * Cω) * Mω = Chat * Chatω) := by
  refine ⟨⟨fun hWB ↦ by rw [← Matrix.mul_assoc, hWB, Matrix.mul_assoc, ← hBhat],
      fun hCM ↦ by rw [Matrix.mul_assoc, hCM, ← Matrix.mul_assoc, ← hChat]⟩,
    fun c₁ c₂ ↦ ⟨fun hB1 hB2 ↦ ?_, fun hC1 hC2 ↦ ?_⟩⟩
  · rw [hB1, hB2, hBhat, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul]
  · rw [hC1, hC2, hChat, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]

/-- **Frequency-limited TSIA fixed-point stationarity theorem**: if `(Ahat, Bhat, Chat)` is a
fixed point of the Hermitian $E$-biorthogonal frequency-limited TSIA update from Sylvester solutions
`(Mω, Nω)` satisfying the filter intertwining identities and `(Phatω, Qhatω)` are unique reduced
frequency-limited Lyapunov solutions, then `Phatω = 1`, `Qhatω = -(Nωᴴ * sys.E * Mω)`, and
`IsHermitianWilsonStationary sys Bhat Chat Phatω Qhatω Mω Nω` hold whenever
$M_\omega^\mathrm{H} E^\mathrm{H} N_\omega$ is invertible. -/
theorem flTsia_fixedPoint_isWilsonStationary
    {n r p m R : Type*} [Fintype n] [Fintype r] [Fintype p] [Fintype m] [DecidableEq r]
    [CommRing R] [StarRing R]
    {sys : DescriptorRealization n p m R} {Ahat : Matrix r r R} {Bhat : Matrix r p R}
    {Chat : Matrix m r R} {Phatω Qhatω : Matrix r r R} {Mω Nω : Matrix n r R}
    {Bω Cω : Matrix n n R} {Bhatω Chatω : Matrix r r R}
    (hMEN : IsUnit (Mωᴴ * sys.Eᴴ * Nω))
    (hAhat : Ahat = (tsiaNormalizeWEHerm sys.E Nω Mω)ᴴ * sys.A * Mω)
    (hBhat : Bhat = (tsiaNormalizeWEHerm sys.E Nω Mω)ᴴ * sys.B)
    (hChat : Chat = sys.C * Mω)
    (hB_intertwine : (tsiaNormalizeWEHerm sys.E Nω Mω)ᴴ * (Bω * sys.B) = Bhatω * Bhat)
    (hC_intertwine : (sys.C * Cω) * Mω = Chat * Chatω)
    (hM_sylv : sys.A * Mω + sys.E * Mω * Ahatᴴ + Bω * (sys.B * Bhatᴴ) +
      (sys.B * Bhatᴴ) * Bhatωᴴ = 0)
    (hN_sylv : sys.Aᴴ * Nω + sys.Eᴴ * Nω * Ahat - Cωᴴ * (sys.Cᴴ * Chat) -
      (sys.Cᴴ * Chat) * Chatω = 0)
    (hPhat_uniq : ∀ X : Matrix r r R,
      Ahat * X + X * Ahatᴴ + Bhatω * (Bhat * Bhatᴴ) + (Bhat * Bhatᴴ) * Bhatωᴴ = 0 → X = Phatω)
    (hQhat_uniq : ∀ Y : Matrix r r R,
      Ahatᴴ * Y + Y * Ahat + Chatωᴴ * (Chatᴴ * Chat) + (Chatᴴ * Chat) * Chatω = 0 → Y = Qhatω) :
    Phatω = 1 ∧ Qhatω = -(Nωᴴ * sys.E * Mω) ∧
      IsHermitianWilsonStationary sys Bhat Chat Phatω Qhatω Mω Nω := by
  set W := tsiaNormalizeWEHerm sys.E Nω Mω
  have hbio : Wᴴ * sys.E * Mω = 1 := tsiaNormalizeWEHerm_biorthogonal hMEN
  have hI_P : Phatω = 1 := by
    have hmul := congrArg (Wᴴ * ·) hM_sylv
    simp only [Matrix.mul_add, Matrix.mul_zero] at hmul
    rw [show Wᴴ * (sys.A * Mω) = Ahat * (1 : Matrix r r R) by
        rw [Matrix.mul_one, ← Matrix.mul_assoc, ← hAhat],
      show Wᴴ * (sys.E * Mω * Ahatᴴ) = (1 : Matrix r r R) * Ahatᴴ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hbio],
      show Wᴴ * (Bω * (sys.B * Bhatᴴ)) = Bhatω * (Bhat * Bhatᴴ) by
        rw [← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc (Wᴴ * Bω), Matrix.mul_assoc Wᴴ Bω sys.B,
          hB_intertwine, Matrix.mul_assoc],
      show Wᴴ * ((sys.B * Bhatᴴ) * Bhatωᴴ) = (Bhat * Bhatᴴ) * Bhatωᴴ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hBhat]] at hmul
    exact (hPhat_uniq 1 hmul).symm
  obtain ⟨hinvH, hunitH⟩ := conjTranspose_inv_eq hMEN
  have hH : (Mωᴴ * sys.Eᴴ * Nω)ᴴ = Nωᴴ * sys.E * Mω := by simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [hH] at hinvH hunitH
  have hNEM_det : IsUnit (Nωᴴ * sys.E * Mω).det := (isUnit_iff_isUnit_det _).mp hunitH
  have hWH_eq : Wᴴ = (Nωᴴ * sys.E * Mω)⁻¹ * Nωᴴ := by
    rw [show W = tsiaNormalizeWEHerm sys.E Nω Mω from rfl, tsiaNormalizeWEHerm_def,
      conjTranspose_mul, hinvH]
  have hQ_eq : Qhatω = -(Nωᴴ * sys.E * Mω) := by
    set S := -(Nωᴴ * sys.E * Mω)
    have hN_right := congrArg (· * Mω) (congrArg Matrix.conjTranspose hN_sylv)
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_zero, Matrix.sub_mul, Matrix.add_mul,
      Matrix.zero_mul, Matrix.mul_assoc] at hN_right
    have hS_A : S * Ahat = -(Nωᴴ * (sys.A * Mω)) := by
      rw [hAhat, hWH_eq, show S * ((Nωᴴ * sys.E * Mω)⁻¹ * Nωᴴ * sys.A * Mω) =
        -(((Nωᴴ * sys.E * Mω) * (Nωᴴ * sys.E * Mω)⁻¹) * (Nωᴴ * (sys.A * Mω))) by
        simp [S, Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hNEM_det, Matrix.one_mul]
    have hC2 : (Chatᴴ * Chat) * Chatω = Chatᴴ * (sys.C * (Cω * Mω)) := by
      rw [Matrix.mul_assoc, ← hC_intertwine, Matrix.mul_assoc]
    have hS_lyap : Ahatᴴ * S + S * Ahat + Chatωᴴ * (Chatᴴ * Chat) + (Chatᴴ * Chat) * Chatω = 0 := by
      rw [show Ahatᴴ * S + S * Ahat + Chatωᴴ * (Chatᴴ * Chat) + (Chatᴴ * Chat) * Chatω =
        -(Nωᴴ * (sys.A * Mω) + Ahatᴴ * (Nωᴴ * (sys.E * Mω)) -
          Chatᴴ * (sys.C * (Cω * Mω)) - Chatωᴴ * (Chatᴴ * (sys.C * Mω))) by
        rw [show Ahatᴴ * S = -(Ahatᴴ * (Nωᴴ * (sys.E * Mω))) by simp [S, Matrix.mul_assoc], hS_A,
          show Chatωᴴ * (Chatᴴ * Chat) = Chatωᴴ * (Chatᴴ * (sys.C * Mω)) by rw [← hChat], hC2]
        abel, hN_right, neg_zero]
    exact (hQhat_uniq S hS_lyap).symm
  rw [isHermitianWilsonStationary_iff]
  refine ⟨hI_P, hQ_eq, by rw [hI_P, hQ_eq, Matrix.mul_one, neg_add_cancel], ?_,
    by rw [hI_P, hChat, Matrix.mul_one, sub_self]⟩
  rw [hQ_eq, hBhat, hWH_eq, show -(Nωᴴ * sys.E * Mω) * ((Nωᴴ * sys.E * Mω)⁻¹ * Nωᴴ * sys.B) =
    -(((Nωᴴ * sys.E * Mω) * (Nωᴴ * sys.E * Mω)⁻¹) * (Nωᴴ * sys.B)) by simp [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hNEM_det, Matrix.one_mul, neg_add_cancel]

/-- **Direct fixed-point Wilson stationarity of `flTsiaStep` for standard realizations (`E = 1`)**
under filter intertwining. -/
theorem flTsiaStep_fixedPoint_isWilsonStationary_of_E_eq_one
    {n r p m : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] {sys : DescriptorRealization n p m ℂ}
    {red : DescriptorRealization r p m ℂ} {Phatω Qhatω : Matrix r r ℂ} {ω₁ ω₂ : ℝ}
    (hE : sys.E = 1) (hfp : flTsiaStep sys red ω₁ ω₂ = red)
    (hL_ctrl : IsUnit (semiGenSylvesterMap sys.A 1 red.Aᴴ))
    (hL_obs : IsUnit (semiGenSylvesterMap sys.Aᴴ 1 red.A))
    (hVW : IsUnit ((flTsiaTrialSolve sys red ω₁ ω₂)ᴴ * flTsiaTestSolve sys red ω₁ ω₂))
    (hB_inter : (tsiaNormalizeWHerm (flTsiaTestSolve sys red ω₁ ω₂)
      (flTsiaTrialSolve sys red ω₁ ω₂))ᴴ * (freqLimitedFilterLeft 1 sys.A ω₁ ω₂ * sys.B) =
      freqLimitedFilterLeft 1 red.A ω₁ ω₂ * red.B)
    (hC_inter : (sys.C * freqLimitedFilterRight 1 sys.A ω₁ ω₂) *
      flTsiaTrialSolve sys red ω₁ ω₂ = red.C * freqLimitedFilterRight 1 red.A ω₁ ω₂)
    (hP_uniq : ∀ X : Matrix r r ℂ, red.A * X + X * red.Aᴴ +
      freqLimitedFilterLeft 1 red.A ω₁ ω₂ * (red.B * red.Bᴴ) +
      (red.B * red.Bᴴ) * (freqLimitedFilterLeft 1 red.A ω₁ ω₂)ᴴ = 0 → X = Phatω)
    (hQ_uniq : ∀ Y : Matrix r r ℂ, red.Aᴴ * Y + Y * red.A +
      (freqLimitedFilterRight 1 red.A ω₁ ω₂)ᴴ * (red.Cᴴ * red.C) +
      (red.Cᴴ * red.C) * freqLimitedFilterRight 1 red.A ω₁ ω₂ = 0 → Y = Qhatω) :
    Phatω = 1 ∧
      Qhatω = -((flTsiaTestSolve sys red ω₁ ω₂)ᴴ * flTsiaTrialSolve sys red ω₁ ω₂) ∧
      IsHermitianWilsonStationary sys red.B red.C Phatω Qhatω
        (flTsiaTrialSolve sys red ω₁ ω₂) (flTsiaTestSolve sys red ω₁ ω₂) := by
  set Mω := flTsiaTrialSolve sys red ω₁ ω₂; set Nω := flTsiaTestSolve sys red ω₁ ω₂
  have hWN : tsiaNormalizeWEHerm 1 Nω Mω = tsiaNormalizeWHerm Nω Mω := by
    simp [tsiaNormalizeWEHerm_def, tsiaNormalizeWHerm_def]
  have hAhat : red.A = (tsiaNormalizeWEHerm sys.E Nω Mω)ᴴ * sys.A * Mω := by
    simpa [flTsiaStep_def, hE, hWN] using congrArg DescriptorRealization.A hfp.symm
  have hBhat : red.B = (tsiaNormalizeWEHerm sys.E Nω Mω)ᴴ * sys.B := by
    simpa [flTsiaStep_def, hE, hWN] using congrArg DescriptorRealization.B hfp.symm
  have hChat : red.C = sys.C * Mω := by
    simpa only [flTsiaStep_def, DescriptorRealization.std_C] using
      congrArg DescriptorRealization.C hfp.symm
  have hLc : IsUnit (semiGenSylvesterMap sys.A sys.E red.Aᴴ) := hE.symm ▸ hL_ctrl
  have hLo : IsUnit (semiGenSylvesterMap sys.Aᴴ sys.Eᴴ red.A) := by
    rw [hE, conjTranspose_one]; exact hL_obs
  simpa [hE] using flTsia_fixedPoint_isWilsonStationary (by simpa [hE] using hVW)
    hAhat hBhat hChat (by simpa [hE, hWN] using hB_inter) (by simpa [hE] using hC_inter)
    (flTsiaTrialSolve_sylvester hLc).1 (flTsiaTestSolve_sylvester hLo).1 hP_uniq hQ_uniq

/-- Concrete `Fin 2` non-vacuity check for `IsWilsonStationary`, `IsHermitianWilsonStationary`,
`petrovGalerkinRealization`, `tsiaIter`, and `flTsiaIter` on a non-identity $2 \times 2$ system. -/
theorem wilson_tsia_fin2_nonvacuous :
    let sys : DescriptorRealization (Fin 2) (Fin 2) (Fin 2) ℝ :=
      ⟨(2 : ℝ) • 1, (-2 : ℝ) • 1, (2 : ℝ) • 1, 1, 1⟩
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := -(4⁻¹ : ℝ) • 1
    IsWilsonStationary sys 1 1 Phat Phat Phat N ∧
      IsHermitianWilsonStationary sys.toComplex 1 1 (Phat.map Complex.ofReal)
        (Phat.map Complex.ofReal) (Phat.map Complex.ofReal) (N.map Complex.ofReal) ∧
      (petrovGalerkinRealization sys (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).D = 1 ∧
      (tsiaIter sys (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 2).D = 1 ∧
      (flTsiaIter sys.toComplex (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 1 2).D = 1 := by
  intro sys Phat N; rw [isWilsonStationary_iff, isHermitianWilsonStationary_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, rfl, rfl, by simp [sys]⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, Phat, N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

end FixedPointOptimality

end Papers.arxiv_2101_04566
