module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantTGM

/-!
# Multilevel Kronecker Algebra, Extremal Eigenvalues, and Multilevel Symbol Carriers

Formalization of the multi-index Kronecker algebra, general-index extremal Hermitian eigenvalues,
multilevel Fourier grids, multilevel block-circulant operators, multilevel cutting projectors,
tensor-product symbols `\eqref{eqn:def_kron_p}`, corner shift sets $\Omega(\boldsymbol{\theta})$,
and multilevel projector conditions `\eqref{eqn:condition_on_f_multi}`–
`\eqref{eqn:condition_on_s_f_multi}` from Section 6 (`\label{sect:multiD}`, lines 1844–1899) of
Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `piVec`, `piKronecker`: $m$-factor tensor vectors and Kronecker products with algebraic,
  adjoint, inversion, positive semidefiniteness, positive definiteness, and Loewner monotonicity
  theorems (`piKronecker_mul`, `piKronecker_conjTranspose`, `piKronecker_mulVec_piVec`,
  `posSemidef_piKronecker`, `posDef_piKronecker`, `piKronecker_inv`,
  `piKronecker_le_piKronecker`).
* `hermitianMinEigenvalue`, `hermitianMaxEigenvalue`: extremal eigenvalues on any nonempty finite
  index type with `Fin d` bridges, superadditivity `sum_hermitianMinEigenvalue_le`, and exact
  Kronecker formulas `hermitianMaxEigenvalue_piKronecker` and
  `hermitianMinEigenvalue_piKronecker`.
* `multilevelFourierGrid`, `multilevelDFT`, `multilevelBlockDiagGrid`, `multilevelBlockCirculant`,
  `multilevelDownsamplingEven`, `multilevelCuttingProjector`: multilevel block-circulant and
  cutting-projector operators of Section 6 (lines 1850–1858).
* `multilevelTensorSymbol`, `multilevelTensorSumSymbol`, `cornerShift`, `multilevelSymbolGram`,
  `multilevelSymbolProjector`, `SatisfiesMultilevelSingleZeroSymbol`,
  `SatisfiesMultilevelSymbolConditionI`, `SatisfiesMultilevelSymbolConditionII`,
  `SatisfiesMultilevelSymbolConditionIII`: multilevel symbol carriers and conditions
  `\eqref{eqn:condition_on_f_multi}`–`\eqref{eqn:def_kron_p}`.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 6 (`\label{sect:multiD}`,
lines 1844–1899).

## Formalization notes

See `Multilevel.lean` and `README.md` (`## Formalization Notes`) for Lemma 6.5
(`\label{lemma:limit_s_multi}`).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Multi-Factor Tensor Vectors and Kronecker Products -/

section PiKroneckerAlgebra

/-- Rank-one tensor vector $\bigotimes_{\ell = 1}^m v_\ell$ on `∀ ℓ : Fin m, I ℓ`. -/
def piVec {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R]
    (v : ∀ ℓ : Fin m, I ℓ → R) : (∀ ℓ : Fin m, I ℓ) → R :=
  fun x ↦ ∏ ℓ : Fin m, v ℓ (x ℓ)

/-- Unfolded definition of `piVec`. -/
theorem piVec_def {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R]
    (v : ∀ ℓ : Fin m, I ℓ → R) : piVec v = fun x ↦ ∏ ℓ : Fin m, v ℓ (x ℓ) := by rfl

/-- Entrywise evaluation of `piVec`. -/
@[simp, grind =]
theorem piVec_apply {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R]
    (v : ∀ ℓ : Fin m, I ℓ → R) (x : ∀ ℓ : Fin m, I ℓ) :
    piVec v x = ∏ ℓ : Fin m, v ℓ (x ℓ) := by rfl

/-- Scalar homogeneity of `piVec`. -/
theorem piVec_smul {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R]
    (c : Fin m → R) (v : ∀ ℓ : Fin m, I ℓ → R) :
    piVec (fun ℓ ↦ c ℓ • v ℓ) = (∏ ℓ : Fin m, c ℓ) • piVec v := by
  funext x; simp [piVec_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- If any factor vector vanishes, the tensor vector `piVec v` is zero. -/
theorem piVec_eq_zero_of_exists {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R]
    {v : ∀ ℓ : Fin m, I ℓ → R} (h : ∃ ℓ : Fin m, v ℓ = 0) : piVec v = 0 := by
  rcases h with ⟨ℓ₀, hℓ₀⟩
  funext x; simp only [piVec_apply, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [hℓ₀])

/-- Entrywise star of a tensor vector is the tensor vector of starred factors. -/
theorem star_piVec {m : ℕ} {I : Fin m → Type*} {R : Type*} [CommSemiring R] [StarRing R]
    (v : ∀ ℓ : Fin m, I ℓ → R) : star (piVec v) = piVec (fun ℓ ↦ star (v ℓ)) := by
  funext x; simp [piVec_apply, star_prod]

/-- Inner dot product of two tensor vectors factors across coordinates. -/
theorem dotProduct_piVec {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Fintype (I ℓ)]
    {R : Type*} [CommSemiring R] (u v : ∀ ℓ : Fin m, I ℓ → R) :
    piVec u ⬝ᵥ piVec v = ∏ ℓ : Fin m, u ℓ ⬝ᵥ v ℓ := by
  classical
  simp only [dotProduct, piVec_apply]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_mul_distrib.symm

/-- Squared Euclidean norm of a complex tensor vector equals the product of squared norms. -/
theorem norm_sq_piVec {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Fintype (I ℓ)]
    (v : ∀ ℓ : Fin m, I ℓ → ℂ) :
    ‖WithLp.toLp 2 (piVec v)‖ ^ 2 = ∏ ℓ : Fin m, ‖WithLp.toLp 2 (v ℓ)‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq, piVec_apply, norm_prod]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.prod_pow _ _ _).symm

/-- Tensor product of unit vectors is a unit vector. -/
theorem norm_piVec_eq_one {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Fintype (I ℓ)]
    {v : ∀ ℓ : Fin m, I ℓ → ℂ} (hv : ∀ ℓ : Fin m, ‖WithLp.toLp 2 (v ℓ)‖ = 1) :
    ‖WithLp.toLp 2 (piVec v)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (piVec v)‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_piVec]; simp [hv]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- $m$-factor Kronecker product $\bigotimes_{\ell = 1}^m M_\ell$ on `∀ ℓ : Fin m, I ℓ` by
`∀ ℓ : Fin m, J ℓ`. -/
def piKronecker {m : ℕ} {I J : Fin m → Type*} {R : Type*} [CommSemiring R]
    (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) :
    Matrix (∀ ℓ : Fin m, I ℓ) (∀ ℓ : Fin m, J ℓ) R :=
  of fun x y ↦ ∏ ℓ : Fin m, M ℓ (x ℓ) (y ℓ)

/-- Unfolded definition of `piKronecker`. -/
theorem piKronecker_def {m : ℕ} {I J : Fin m → Type*} {R : Type*} [CommSemiring R]
    (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) :
    piKronecker M = of fun x y ↦ ∏ ℓ : Fin m, M ℓ (x ℓ) (y ℓ) := by rfl

/-- Entrywise evaluation of `piKronecker`. -/
@[simp, grind =]
theorem piKronecker_apply {m : ℕ} {I J : Fin m → Type*} {R : Type*} [CommSemiring R]
    (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) (x : ∀ ℓ : Fin m, I ℓ) (y : ∀ ℓ : Fin m, J ℓ) :
    piKronecker M x y = ∏ ℓ : Fin m, M ℓ (x ℓ) (y ℓ) := by rfl

/-- Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem piKronecker_one {m : ℕ} {I : Fin m → Type*} [∀ ℓ, DecidableEq (I ℓ)]
    {R : Type*} [CommSemiring R] :
    piKronecker (fun ℓ ↦ (1 : Matrix (I ℓ) (I ℓ) R)) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [piKronecker_apply]
  · simp only [piKronecker_apply, Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ ℓ : Fin m, x ℓ ≠ y ℓ := by by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [hℓ₀])

/-- Multilinear scalar homogeneity of `piKronecker`. -/
theorem piKronecker_smul {m : ℕ} {I J : Fin m → Type*} {R : Type*} [CommSemiring R]
    (c : Fin m → R) (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) :
    piKronecker (fun ℓ ↦ c ℓ • M ℓ) = (∏ ℓ : Fin m, c ℓ) • piKronecker M := by
  ext x y; simp [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Mixed-product property $(\bigotimes_\ell M_\ell)(\bigotimes_\ell N_\ell) =
\bigotimes_\ell (M_\ell N_\ell)$. -/
theorem piKronecker_mul {m : ℕ} {I J K : Fin m → Type*} [∀ ℓ, Fintype (J ℓ)]
    {R : Type*} [CommSemiring R]
    (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) (N : ∀ ℓ : Fin m, Matrix (J ℓ) (K ℓ) R) :
    piKronecker M * piKronecker N = piKronecker (fun ℓ ↦ M ℓ * N ℓ) := by
  classical
  ext x z; simp only [Matrix.mul_apply, piKronecker_apply]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.prod_mul_distrib.symm

/-- Conjugate transpose commutes with `piKronecker`. -/
theorem piKronecker_conjTranspose {m : ℕ} {I J : Fin m → Type*}
    {R : Type*} [CommSemiring R] [StarRing R] (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) :
    (piKronecker M)ᴴ = piKronecker (fun ℓ ↦ (M ℓ)ᴴ) := by
  ext y x; simp [conjTranspose_apply, piKronecker_apply, star_prod]

/-- Action of `piKronecker M` on a tensor vector `piVec v`. -/
theorem piKronecker_mulVec_piVec {m : ℕ} {I J : Fin m → Type*} [∀ ℓ, Fintype (J ℓ)]
    {R : Type*} [CommSemiring R]
    (M : ∀ ℓ : Fin m, Matrix (I ℓ) (J ℓ) R) (v : ∀ ℓ : Fin m, J ℓ → R) :
    piKronecker M *ᵥ piVec v = piVec (fun ℓ ↦ M ℓ *ᵥ v ℓ) := by
  classical
  funext x; simp only [mulVec, dotProduct, piKronecker_apply, piVec_apply]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.prod_mul_distrib.symm

/-- Kronecker product of Hermitian matrices is Hermitian. -/
theorem isHermitian_piKronecker {m : ℕ} {I : Fin m → Type*}
    {R : Type*} [CommSemiring R] [StarRing R]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) R} (hM : ∀ ℓ : Fin m, (M ℓ).IsHermitian) :
    (piKronecker M).IsHermitian := by
  rw [IsHermitian, piKronecker_conjTranspose]; congr 1; funext ℓ; exact (hM ℓ).eq

/-- Kronecker product of invertible matrices is invertible. -/
theorem isUnit_piKronecker {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Fintype (I ℓ)]
    [∀ ℓ, DecidableEq (I ℓ)] {R : Type*} [CommRing R]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) R} (hM : ∀ ℓ : Fin m, IsUnit (M ℓ)) :
    IsUnit (piKronecker M) := by
  classical
  have hL : piKronecker (fun ℓ ↦ (M ℓ)⁻¹) * piKronecker M = 1 := by
    rw [piKronecker_mul, show (fun ℓ ↦ (M ℓ)⁻¹ * M ℓ) = fun ℓ ↦ (1 : Matrix (I ℓ) (I ℓ) R) from
      funext fun ℓ ↦ nonsing_inv_mul (M ℓ) ((M ℓ).isUnit_iff_isUnit_det.mp (hM ℓ)),
      piKronecker_one]
  have hR : piKronecker M * piKronecker (fun ℓ ↦ (M ℓ)⁻¹) = 1 := by
    rw [piKronecker_mul, show (fun ℓ ↦ M ℓ * (M ℓ)⁻¹) = fun ℓ ↦ (1 : Matrix (I ℓ) (I ℓ) R) from
      funext fun ℓ ↦ mul_nonsing_inv (M ℓ) ((M ℓ).isUnit_iff_isUnit_det.mp (hM ℓ)),
      piKronecker_one]
  exact isUnit_iff_exists.mpr ⟨piKronecker (fun ℓ ↦ (M ℓ)⁻¹), hR, hL⟩

/-- Inverse of a Kronecker product of invertible matrices equals the Kronecker product of their
inverses. -/
theorem piKronecker_inv {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Fintype (I ℓ)]
    [∀ ℓ, DecidableEq (I ℓ)] {R : Type*} [CommRing R]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) R} (hM : ∀ ℓ : Fin m, IsUnit (M ℓ)) :
    (piKronecker M)⁻¹ = piKronecker (fun ℓ ↦ (M ℓ)⁻¹) := by
  classical
  refine Matrix.inv_eq_right_inv ?_
  rw [piKronecker_mul, show (fun ℓ ↦ M ℓ * (M ℓ)⁻¹) = fun ℓ ↦ (1 : Matrix (I ℓ) (I ℓ) R) from
    funext fun ℓ ↦ mul_nonsing_inv (M ℓ) ((M ℓ).isUnit_iff_isUnit_det.mp (hM ℓ)), piKronecker_one]

/-- Kronecker product of positive semidefinite complex matrices is positive semidefinite, proved
directly via the factorized square root $\bigotimes_\ell M_\ell^{1/2}$. -/
theorem posSemidef_piKronecker {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Finite (I ℓ)]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) ℂ} (hM : ∀ ℓ : Fin m, (M ℓ).PosSemidef) :
    (piKronecker M).PosSemidef := by
  have : ∀ ℓ, Fintype (I ℓ) := fun ℓ ↦ Fintype.ofFinite (I ℓ)
  classical
  let R := piKronecker (fun ℓ ↦ CFC.sqrt (M ℓ))
  have hfac : piKronecker M = Rᴴ * R := by
    dsimp only [R]; rw [piKronecker_conjTranspose, piKronecker_mul]; congr 1; funext ℓ
    have hH : (CFC.sqrt (M ℓ)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M ℓ))).isHermitian
    rw [hH.eq, CFC.sqrt_mul_sqrt_self (M ℓ) (hM ℓ).nonneg]
  rw [hfac]; exact posSemidef_conjTranspose_mul_self R

/-- Kronecker product of positive definite complex matrices is positive definite. -/
theorem posDef_piKronecker {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Finite (I ℓ)]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) ℂ} (hM : ∀ ℓ : Fin m, (M ℓ).PosDef) :
    (piKronecker M).PosDef := by
  have : ∀ ℓ, Fintype (I ℓ) := fun ℓ ↦ Fintype.ofFinite (I ℓ)
  classical
  let R := piKronecker (fun ℓ ↦ CFC.sqrt (M ℓ))
  have hfac : piKronecker M = Rᴴ * R := by
    dsimp only [R]; rw [piKronecker_conjTranspose, piKronecker_mul]; congr 1; funext ℓ
    have hH : (CFC.sqrt (M ℓ)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M ℓ))).isHermitian
    rw [hH.eq, CFC.sqrt_mul_sqrt_self (M ℓ) (hM ℓ).posSemidef.nonneg]
  have hR_unit : IsUnit R :=
    isUnit_piKronecker fun ℓ ↦ (hM ℓ).isStrictlyPositive.isUnit_cfcSqrt
  have hR_inj : Function.Injective R.mulVec := fun x y hxy ↦ by
    have hdet := R.isUnit_iff_isUnit_det.mp hR_unit
    simpa only [mulVec_mulVec, nonsing_inv_mul R hdet, one_mulVec] using congrArg R⁻¹.mulVec hxy
  rw [hfac, posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_conjTranspose_mul_self R).isHermitian, fun x hx ↦ ?_⟩
  have hRx_ne : R *ᵥ x ≠ 0 := fun h0 ↦ hx (hR_inj (by rw [h0, mulVec_zero]))
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hRx_ne (congrArg WithLp.ofLp h0))
  have hnorm_eq := hermitianNormSq_one (I := ∀ ℓ : Fin m, I ℓ) (𝕜 := ℂ) (R *ᵥ x)
  rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at hnorm_eq
  rw [RCLike.pos_iff]
  exact ⟨hnorm_eq ▸ hnorm_pos,
    (posSemidef_conjTranspose_mul_self R).isHermitian.im_star_dotProduct_mulVec_self x⟩

/-- **Loewner monotonicity of `piKronecker`**: if $0 \le A_\ell \le B_\ell$ for all $\ell$, then
$\bigotimes_\ell A_\ell \le \bigotimes_\ell B_\ell$ in the Loewner order. -/
theorem piKronecker_le_piKronecker {m : ℕ} {I : Fin m → Type*} [∀ ℓ, Finite (I ℓ)]
    {A B : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) ℂ}
    (hA : ∀ ℓ : Fin m, (A ℓ).PosSemidef) (hAB : ∀ ℓ : Fin m, A ℓ ≤ B ℓ) :
    piKronecker A ≤ piKronecker B := by
  classical
  have hB : ∀ ℓ : Fin m, (B ℓ).PosSemidef := fun ℓ ↦ by
    simpa only [sub_add_cancel] using (Matrix.le_iff.mp (hAB ℓ)).add (hA ℓ)
  suffices hsub : ∀ s : Finset (Fin m),
      (piKronecker (fun ℓ ↦ if ℓ ∈ s then B ℓ else A ℓ) - piKronecker A).PosSemidef by
    rw [Matrix.le_iff]; simpa using hsub Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte, sub_self]; exact Matrix.PosSemidef.zero
  | @insert ℓ₀ s hℓ₀ ih =>
      have hstep : piKronecker (fun ℓ ↦ if ℓ ∈ insert ℓ₀ s then B ℓ else A ℓ) -
          piKronecker (fun ℓ ↦ if ℓ ∈ s then B ℓ else A ℓ) =
          piKronecker (fun ℓ ↦ if ℓ = ℓ₀ then B ℓ - A ℓ
            else if ℓ ∈ s then B ℓ else A ℓ) := by
        ext x y; simp only [Matrix.sub_apply, piKronecker_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
        have htail₁ :
            ∏ ℓ ∈ Finset.univ.erase ℓ₀, (if ℓ ∈ insert ℓ₀ s then B ℓ else A ℓ) (x ℓ) (y ℓ) =
            ∏ ℓ ∈ Finset.univ.erase ℓ₀, (if ℓ ∈ s then B ℓ else A ℓ) (x ℓ) (y ℓ) :=
          Finset.prod_congr rfl fun ℓ hℓ ↦ by simp [Finset.mem_insert, (Finset.mem_erase.mp hℓ).1]
        have htail₂ :
            ∏ ℓ ∈ Finset.univ.erase ℓ₀,
              (if ℓ = ℓ₀ then B ℓ - A ℓ else if ℓ ∈ s then B ℓ else A ℓ) (x ℓ) (y ℓ) =
            ∏ ℓ ∈ Finset.univ.erase ℓ₀, (if ℓ ∈ s then B ℓ else A ℓ) (x ℓ) (y ℓ) :=
          Finset.prod_congr rfl fun ℓ hℓ ↦ by simp [(Finset.mem_erase.mp hℓ).1]
        rw [htail₁, htail₂]; simp only [Finset.mem_insert_self, ↓reduceIte, hℓ₀, Matrix.sub_apply]
        ring
      have hpsd_step : (piKronecker (fun ℓ ↦ if ℓ = ℓ₀ then B ℓ - A ℓ
          else if ℓ ∈ s then B ℓ else A ℓ)).PosSemidef := by
        refine posSemidef_piKronecker fun ℓ ↦ ?_
        by_cases h1 : ℓ = ℓ₀
        · subst h1; simpa using Matrix.le_iff.mp (hAB ℓ)
        · simp only [h1, ↓reduceIte]
          split_ifs
          · exact hB ℓ
          · exact hA ℓ
      have hdecomp : piKronecker (fun ℓ ↦ if ℓ ∈ insert ℓ₀ s then B ℓ else A ℓ) - piKronecker A =
          (piKronecker (fun ℓ ↦ if ℓ ∈ insert ℓ₀ s then B ℓ else A ℓ) -
            piKronecker (fun ℓ ↦ if ℓ ∈ s then B ℓ else A ℓ)) +
          (piKronecker (fun ℓ ↦ if ℓ ∈ s then B ℓ else A ℓ) - piKronecker A) := by abel
      rw [hdecomp, hstep]; exact hpsd_step.add ih

end PiKroneckerAlgebra

/-! ### 2. General-Index Extremal Hermitian Eigenvalues and Kronecker Spectral Identities -/

section GeneralHermitianEigenvalues

/-- Minimal real eigenvalue of `A : Matrix I I ℂ` on any nonempty finite index type `I` when `A`
is Hermitian (and `0` otherwise). -/
noncomputable def hermitianMinEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) : ℝ :=
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦ Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) (fun _ ↦ 0)

/-- Maximal real eigenvalue of `A : Matrix I I ℂ` on any nonempty finite index type `I` when `A`
is Hermitian (and `0` otherwise). -/
noncomputable def hermitianMaxEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) : ℝ :=
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) (fun _ ↦ 0)

/-- Formula for `hermitianMinEigenvalue` on Hermitian matrices. -/
theorem hermitianMinEigenvalue_of_isHermitian {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    hermitianMinEigenvalue A = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
  unfold hermitianMinEigenvalue; simp only [hA, ↓reduceDIte]

/-- Formula for `hermitianMaxEigenvalue` on Hermitian matrices. -/
theorem hermitianMaxEigenvalue_of_isHermitian {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    hermitianMaxEigenvalue A = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  unfold hermitianMaxEigenvalue; simp only [hA, ↓reduceDIte]

/-- Agreement of `hermitianMinEigenvalue` with `minHermitianEigenvalue` on Hermitian `Fin d`
matrices. -/
theorem hermitianMinEigenvalue_fin_eq {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : hermitianMinEigenvalue A = minHermitianEigenvalue A := by
  rw [hermitianMinEigenvalue_of_isHermitian hA, minHermitianEigenvalue_of_isHermitian hA]

/-- Agreement of `hermitianMaxEigenvalue` with `maxHermitianEigenvalue` on Hermitian `Fin d`
matrices. -/
theorem hermitianMaxEigenvalue_fin_eq {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : hermitianMaxEigenvalue A = maxHermitianEigenvalue A := by
  rw [hermitianMaxEigenvalue_of_isHermitian hA, maxHermitianEigenvalue_of_isHermitian hA]

/-- Attainment of `hermitianMinEigenvalue A` on a unit eigenvector. -/
theorem exists_unit_eigenvector_hermitianMinEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    ∃ v : I → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      A *ᵥ v = (hermitianMinEigenvalue A : ℂ) • v ∧
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = hermitianMinEigenvalue A := by
  rw [hermitianMinEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_, ?_⟩
  · rw [WithLp.toLp_ofLp]; exact hA.eigenvectorBasis.orthonormal.1 i
  · rw [hi]; exact hA.mulVec_eigenvectorBasis i
  · rw [hi, ← hA.eigenvalues_eq i]

/-- Attainment of `hermitianMaxEigenvalue A` on a unit eigenvector. -/
theorem exists_unit_eigenvector_hermitianMaxEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    ∃ v : I → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      A *ᵥ v = (hermitianMaxEigenvalue A : ℂ) • v ∧
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = hermitianMaxEigenvalue A := by
  rw [hermitianMaxEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_, ?_⟩
  · rw [WithLp.toLp_ofLp]; exact hA.eigenvectorBasis.orthonormal.1 i
  · rw [hi]; exact hA.mulVec_eigenvectorBasis i
  · rw [hi, ← hA.eigenvalues_eq i]

private lemma hermitian_quad_eq_sum_eigenvalues_gen {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) (x : I → ℂ) :
    let B := hA.eigenvectorBasis
    let xLp : EuclideanSpace ℂ I := WithLp.toLp 2 x
    ‖xLp‖ ^ 2 = ∑ i : I, ‖B.repr xLp i‖ ^ 2 ∧
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = ∑ i : I, hA.eigenvalues i * ‖B.repr xLp i‖ ^ 2 := by
  intro B xLp
  have hnorm : ‖xLp‖ ^ 2 = ∑ i : I, ‖B.repr xLp i‖ ^ 2 := by
    rw [← B.repr.norm_map xLp, EuclideanSpace.norm_sq_eq]
  have hrepr : ∀ i : I, B.repr (WithLp.toLp 2 (A *ᵥ x)) i =
      (hA.eigenvalues i : ℂ) * B.repr xLp i := fun i ↦ by
    rw [B.repr_apply_apply, B.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]
    have hcomm : (A *ᵥ x) ⬝ᵥ star (B i).ofLp = x ⬝ᵥ star (Aᴴ *ᵥ (B i).ofLp) := by
      rw [dotProduct_comm, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
        dotProduct_comm]
    rw [hcomm, hA.eq, hA.mulVec_eigenvectorBasis i]
    change x ⬝ᵥ star (hA.eigenvalues i • (B i).ofLp) = _
    rw [star_smul, star_trivial, dotProduct_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul]
    rfl
  refine ⟨hnorm, ?_⟩
  have hinner : star x ⬝ᵥ (A *ᵥ x) = ⟪xLp, WithLp.toLp 2 (A *ᵥ x)⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]; exact dotProduct_comm _ _
  rw [hinner, ← B.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- Lower Rayleigh quotient bound on general finite index types. -/
theorem hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (x : I → ℂ) :
    hermitianMinEigenvalue A * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨hnorm, hquad⟩ := hermitian_quad_eq_sum_eigenvalues_gen hA x
  rw [hnorm, hquad, Finset.mul_sum, hermitianMinEigenvalue_of_isHermitian hA]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper Rayleigh quotient bound on general finite index types. -/
theorem re_dotProduct_le_hermitianMaxEigenvalue_mul_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (x : I → ℂ) :
    RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤ hermitianMaxEigenvalue A * ‖WithLp.toLp 2 x‖ ^ 2 := by
  obtain ⟨hnorm, hquad⟩ := hermitian_quad_eq_sum_eigenvalues_gen hA x
  rw [hnorm, hquad, Finset.mul_sum, hermitianMaxEigenvalue_of_isHermitian hA]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Nonnegativity of `hermitianMinEigenvalue` on PSD matrices. -/
theorem hermitianMinEigenvalue_nonneg {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) : 0 ≤ hermitianMinEigenvalue A := by
  rw [hermitianMinEigenvalue_of_isHermitian hA.isHermitian, Finset.le_inf'_iff]
  intro i _; exact hA.eigenvalues_nonneg i

/-- Strict positivity of `hermitianMinEigenvalue` on positive definite matrices. -/
theorem hermitianMinEigenvalue_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.PosDef) : 0 < hermitianMinEigenvalue A := by
  rw [hermitianMinEigenvalue_of_isHermitian hA.isHermitian, Finset.lt_inf'_iff]
  intro i _; exact hA.eigenvalues_pos i

/-- Nonnegativity of `hermitianMaxEigenvalue` on PSD matrices. -/
theorem hermitianMaxEigenvalue_nonneg {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) : 0 ≤ hermitianMaxEigenvalue A := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [hermitianMaxEigenvalue_of_isHermitian hA.isHermitian]
  exact (hA.eigenvalues_nonneg i).trans (Finset.le_sup' _ (Finset.mem_univ i))

private lemma isHermitian_real_smul_one {I : Type*} [DecidableEq I] (c : ℝ) :
    (((c : ℝ) : ℂ) • (1 : Matrix I I ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-- Real part of `xᴴ (c • x)` for a real scalar `c : ℝ`. -/
theorem re_dotProduct_real_smul {I : Type*} [Fintype I] (c : ℝ) (x : I → ℂ) :
    RCLike.re (star x ⬝ᵥ (((c : ℝ) : ℂ) • x)) = c * ‖WithLp.toLp 2 x‖ ^ 2 := by
  classical
  have h1 := hermitianNormSq_one (I := I) (𝕜 := ℂ) x
  rw [hermitianNormSq_def, one_mulVec] at h1
  rw [dotProduct_smul, smul_eq_mul]
  change (((c : ℝ) : ℂ) * (star x ⬝ᵥ x)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (c * ·) h1

/-- Loewner lower bound $\lambda_{\min}(A) I \le A$ for Hermitian `A`. -/
theorem smul_one_le_of_hermitianMinEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    ((hermitianMinEigenvalue A : ℝ) : ℂ) • (1 : Matrix I I ℂ) ≤ A := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hH : (A - ((hermitianMinEigenvalue A : ℝ) : ℂ) • (1 : Matrix I I ℂ)).IsHermitian :=
    hA.sub (isHermitian_real_smul_one _)
  refine ⟨hH, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul]
  linarith [hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct hA x]

/-- Loewner upper bound $A \le \lambda_{\max}(A) I$ for Hermitian `A`. -/
theorem le_smul_one_of_hermitianMaxEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A ≤ ((hermitianMaxEigenvalue A : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hH : (((hermitianMaxEigenvalue A : ℝ) : ℂ) • (1 : Matrix I I ℂ) - A).IsHermitian :=
    (isHermitian_real_smul_one _).sub hA
  refine ⟨hH, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul]
  linarith [re_dotProduct_le_hermitianMaxEigenvalue_mul_norm_sq hA x]

/-- If $c I \le A$, then $c \le \lambda_{\min}(A)$. -/
theorem le_hermitianMinEigenvalue_of_smul_one_le {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ((c : ℝ) : ℂ) • (1 : Matrix I I ℂ) ≤ A) : c ≤ hermitianMinEigenvalue A := by
  obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_hermitianMinEigenvalue hA
  have hnn := (Matrix.le_iff.mp hc).re_dotProduct_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul,
    hv1, one_pow, mul_one, hvq] at hnn
  linarith

/-- If $A \le c I$, then $\lambda_{\max}(A) \le c$. -/
theorem hermitianMaxEigenvalue_le_of_le_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : A ≤ ((c : ℝ) : ℂ) • (1 : Matrix I I ℂ)) : hermitianMaxEigenvalue A ≤ c := by
  obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_hermitianMaxEigenvalue hA
  have hnn := (Matrix.le_iff.mp hc).re_dotProduct_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, map_sub, re_dotProduct_real_smul,
    hv1, one_pow, mul_one, hvq] at hnn
  linarith

/-- Superadditivity of minimal Hermitian eigenvalues:
$\sum_{k \in s} \lambda_{\min}(A_k) \le \lambda_{\min}(\sum_{k \in s} A_k)$. -/
theorem sum_hermitianMinEigenvalue_le {ι I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (s : Finset ι) {A : ι → Matrix I I ℂ} (hA : ∀ k ∈ s, (A k).IsHermitian) :
    ∑ k ∈ s, hermitianMinEigenvalue (A k) ≤ hermitianMinEigenvalue (∑ k ∈ s, A k) := by
  have hsumH : (∑ k ∈ s, A k).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (hA k hk).eq
  obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_hermitianMinEigenvalue hsumH
  rw [← hvq, sum_mulVec, dotProduct_sum, map_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hle := hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct (hA k hk) v
  rw [hv1, one_pow, mul_one] at hle; exact hle

/-- **Kronecker product maximal eigenvalue identity**: for positive semidefinite Hermitian matrices
$S_\ell$, $\lambda_{\max}(\bigotimes_\ell S_\ell) = \prod_\ell \lambda_{\max}(S_\ell)$. -/
theorem hermitianMaxEigenvalue_piKronecker {m : ℕ} {I : Fin m → Type*}
    [∀ ℓ, Fintype (I ℓ)] [∀ ℓ, DecidableEq (I ℓ)] [∀ ℓ, Nonempty (I ℓ)]
    {S : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) ℂ} (hS : ∀ ℓ : Fin m, (S ℓ).PosSemidef) :
    hermitianMaxEigenvalue (piKronecker S) = ∏ ℓ : Fin m, hermitianMaxEigenvalue (S ℓ) := by
  classical
  have hH : (piKronecker S).IsHermitian := isHermitian_piKronecker fun ℓ ↦ (hS ℓ).isHermitian
  apply le_antisymm
  · refine hermitianMaxEigenvalue_le_of_le_smul_one hH ?_
    have hle : piKronecker S ≤ piKronecker (fun ℓ ↦
        ((hermitianMaxEigenvalue (S ℓ) : ℝ) : ℂ) • (1 : Matrix (I ℓ) (I ℓ) ℂ)) :=
      piKronecker_le_piKronecker hS fun ℓ ↦ le_smul_one_of_hermitianMaxEigenvalue (hS ℓ).isHermitian
    simpa only [piKronecker_smul, piKronecker_one, Complex.ofReal_prod] using hle
  · choose v hv1 hveig _ using fun ℓ ↦
      exists_unit_eigenvector_hermitianMaxEigenvalue (hS ℓ).isHermitian
    have hq := re_dotProduct_le_hermitianMaxEigenvalue_mul_norm_sq hH (piVec v)
    rw [piKronecker_mulVec_piVec, show (fun ℓ ↦ S ℓ *ᵥ v ℓ) =
        fun ℓ ↦ (hermitianMaxEigenvalue (S ℓ) : ℂ) • v ℓ from funext hveig,
      piVec_smul, ← Complex.ofReal_prod, re_dotProduct_real_smul, norm_piVec_eq_one hv1,
      one_pow, mul_one, mul_one] at hq
    exact hq

/-- **Kronecker product minimal eigenvalue identity**: for positive semidefinite Hermitian matrices
$M_\ell$, $\lambda_{\min}(\bigotimes_\ell M_\ell) = \prod_\ell \lambda_{\min}(M_\ell)$. -/
theorem hermitianMinEigenvalue_piKronecker {m : ℕ} {I : Fin m → Type*}
    [∀ ℓ, Fintype (I ℓ)] [∀ ℓ, DecidableEq (I ℓ)] [∀ ℓ, Nonempty (I ℓ)]
    {M : ∀ ℓ : Fin m, Matrix (I ℓ) (I ℓ) ℂ} (hM : ∀ ℓ : Fin m, (M ℓ).PosSemidef) :
    hermitianMinEigenvalue (piKronecker M) = ∏ ℓ : Fin m, hermitianMinEigenvalue (M ℓ) := by
  classical
  have hH : (piKronecker M).IsHermitian := isHermitian_piKronecker fun ℓ ↦ (hM ℓ).isHermitian
  apply le_antisymm
  · choose v hv1 hveig _ using fun ℓ ↦
      exists_unit_eigenvector_hermitianMinEigenvalue (hM ℓ).isHermitian
    have hq := hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct hH (piVec v)
    rw [piKronecker_mulVec_piVec, show (fun ℓ ↦ M ℓ *ᵥ v ℓ) =
        fun ℓ ↦ (hermitianMinEigenvalue (M ℓ) : ℂ) • v ℓ from funext hveig,
      piVec_smul, ← Complex.ofReal_prod, re_dotProduct_real_smul, norm_piVec_eq_one hv1,
      one_pow, mul_one, mul_one] at hq
    exact hq
  · refine le_hermitianMinEigenvalue_of_smul_one_le hH ?_
    have hpsd_sc : ∀ ℓ : Fin m,
        (((hermitianMinEigenvalue (M ℓ) : ℝ) : ℂ) • (1 : Matrix (I ℓ) (I ℓ) ℂ)).PosSemidef := by
      intro ℓ
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_real_smul_one _, fun x ↦ RCLike.nonneg_iff.mpr
        ⟨?_, (isHermitian_real_smul_one _).im_star_dotProduct_mulVec_self x⟩⟩
      rw [smul_mulVec, one_mulVec, re_dotProduct_real_smul]
      exact mul_nonneg (hermitianMinEigenvalue_nonneg (hM ℓ)) (sq_nonneg _)
    have hle : piKronecker (fun ℓ ↦
        ((hermitianMinEigenvalue (M ℓ) : ℝ) : ℂ) • (1 : Matrix (I ℓ) (I ℓ) ℂ)) ≤ piKronecker M :=
      piKronecker_le_piKronecker hpsd_sc fun ℓ ↦
        smul_one_le_of_hermitianMinEigenvalue (hM ℓ).isHermitian
    simpa only [piKronecker_smul, piKronecker_one, Complex.ofReal_prod] using hle

end GeneralHermitianEigenvalues

/-! ### 3. Multilevel Fourier Grids, Block-Circulant Projectors, and Tensor Symbols -/

section MultilevelCarriers

/-- Multilevel Fourier grid point $\boldsymbol{\theta}_{\mathbf{i}}^{(\mathbf{n})} =
(\theta_{i_1}^{(n_1)}, \dots, \theta_{i_m}^{(n_m)})$. -/
noncomputable def multilevelFourierGrid {m : ℕ} (n : Fin m → ℕ)
    (i : ∀ ℓ : Fin m, Fin (n ℓ)) : Fin m → ℝ :=
  fun ℓ ↦ fourierGridPoint (n ℓ) (i ℓ)

/-- Entrywise evaluation of `multilevelFourierGrid`. -/
@[simp]
theorem multilevelFourierGrid_apply {m : ℕ} (n : Fin m → ℕ) (i : ∀ ℓ : Fin m, Fin (n ℓ))
    (ℓ : Fin m) : multilevelFourierGrid n i ℓ = fourierGridPoint (n ℓ) (i ℓ) := by rfl

/-- Multilevel unitary DFT matrix $F_{\mathbf{n}} = \bigotimes_{\ell = 1}^m F_{n_\ell}$. -/
noncomputable def multilevelDFT {m : ℕ} (n : Fin m → ℕ) :
    Matrix (∀ ℓ : Fin m, Fin (n ℓ)) (∀ ℓ : Fin m, Fin (n ℓ)) ℂ :=
  piKronecker fun ℓ ↦ unitaryDFT1D (n ℓ)

/-- Unfolded definition of `multilevelDFT`. -/
theorem multilevelDFT_def {m : ℕ} (n : Fin m → ℕ) :
    multilevelDFT n = piKronecker fun ℓ ↦ unitaryDFT1D (n ℓ) := by rfl

/-- Right unitarity $F_{\mathbf{n}} F_{\mathbf{n}}^H = I$. -/
@[simp]
theorem multilevelDFT_mul_conjTranspose {m : ℕ} (n : Fin m → ℕ) [∀ ℓ, NeZero (n ℓ)] :
    multilevelDFT n * (multilevelDFT n)ᴴ = 1 := by
  rw [multilevelDFT_def, piKronecker_conjTranspose, piKronecker_mul,
    show (fun ℓ ↦ unitaryDFT1D (n ℓ) * (unitaryDFT1D (n ℓ))ᴴ) =
      fun ℓ ↦ (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ) from
      funext fun ℓ ↦ unitaryDFT1D_mul_conjTranspose (n ℓ),
    piKronecker_one]

/-- Left unitarity $F_{\mathbf{n}}^H F_{\mathbf{n}} = I$. -/
@[simp]
theorem conjTranspose_mul_multilevelDFT {m : ℕ} (n : Fin m → ℕ) [∀ ℓ, NeZero (n ℓ)] :
    (multilevelDFT n)ᴴ * multilevelDFT n = 1 := by
  rw [multilevelDFT_def, piKronecker_conjTranspose, piKronecker_mul,
    show (fun ℓ ↦ (unitaryDFT1D (n ℓ))ᴴ * unitaryDFT1D (n ℓ)) =
      fun ℓ ↦ (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ) from
      funext fun ℓ ↦ conjTranspose_mul_unitaryDFT1D (n ℓ),
    piKronecker_one]

/-- Multilevel block-diagonal grid matrix
$\mathrm{diag}_{\mathbf{i}}(\mathbf{f}(\boldsymbol{\theta}_{\mathbf{i}}^{(\mathbf{n})}))$. -/
noncomputable def multilevelBlockDiagGrid {m : ℕ} (n : Fin m → ℕ) {I : Type*}
    (f : (Fin m → ℝ) → Matrix I I ℂ) :
    Matrix ((∀ ℓ : Fin m, Fin (n ℓ)) × I) ((∀ ℓ : Fin m, Fin (n ℓ)) × I) ℂ :=
  of fun p q ↦ if p.1 = q.1 then f (multilevelFourierGrid n p.1) p.2 q.2 else 0

/-- Multilevel block-circulant matrix $\mathcal{A}_{\mathbf{n}}(\mathbf{f})$ (line 1852). -/
noncomputable def multilevelBlockCirculant {m : ℕ} (n : Fin m → ℕ) {I : Type*} [Fintype I]
    [DecidableEq I] (f : (Fin m → ℝ) → Matrix I I ℂ) :
    Matrix ((∀ ℓ : Fin m, Fin (n ℓ)) × I) ((∀ ℓ : Fin m, Fin (n ℓ)) × I) ℂ :=
  (multilevelDFT n ⊗ₖ (1 : Matrix I I ℂ)) * multilevelBlockDiagGrid n f *
    ((multilevelDFT n)ᴴ ⊗ₖ (1 : Matrix I I ℂ))

/-- Unfolded definition of `multilevelBlockCirculant`. -/
theorem multilevelBlockCirculant_def {m : ℕ} (n : Fin m → ℕ) {I : Type*} [Fintype I]
    [DecidableEq I] (f : (Fin m → ℝ) → Matrix I I ℂ) :
    multilevelBlockCirculant n f =
      (multilevelDFT n ⊗ₖ (1 : Matrix I I ℂ)) * multilevelBlockDiagGrid n f *
        ((multilevelDFT n)ᴴ ⊗ₖ (1 : Matrix I I ℂ)) := by rfl

/-- Multilevel even-row downsampling matrix
$K_{\mathbf{n}, \mathbf{k}}^{\mathrm{Even}} =
\bigotimes_{\ell = 1}^m K_{n_\ell, k_\ell}^{\mathrm{Even}}$ (line 1857). -/
def multilevelDownsamplingEven {m : ℕ} (n k : Fin m → ℕ) (R : Type*) [CommSemiring R] :
    Matrix (∀ ℓ : Fin m, Fin (n ℓ)) (∀ ℓ : Fin m, Fin (k ℓ)) R :=
  piKronecker fun ℓ ↦ downsamplingEven (n ℓ) (k ℓ) R

/-- Multilevel cutting projector
$P_{\mathbf{n}, \mathbf{k}} = \mathcal{A}_{\mathbf{n}}(\mathbf{p})
(K_{\mathbf{n}, \mathbf{k}}^{\mathrm{Even}} \otimes I_r)$ (line 1855). -/
noncomputable def multilevelCuttingProjector {m : ℕ} (n k : Fin m → ℕ) {I : Type*} [Fintype I]
    [DecidableEq I] (p : (Fin m → ℝ) → Matrix I I ℂ) :
    Matrix ((∀ ℓ : Fin m, Fin (n ℓ)) × I) ((∀ ℓ : Fin m, Fin (k ℓ)) × I) ℂ :=
  multilevelBlockCirculant n p * (multilevelDownsamplingEven n k ℂ ⊗ₖ (1 : Matrix I I ℂ))

/-- Unfolded definition of `multilevelCuttingProjector`. -/
theorem multilevelCuttingProjector_def {m : ℕ} (n k : Fin m → ℕ) {I : Type*} [Fintype I]
    [DecidableEq I] (p : (Fin m → ℝ) → Matrix I I ℂ) :
    multilevelCuttingProjector n k p =
      multilevelBlockCirculant n p * (multilevelDownsamplingEven n k ℂ ⊗ₖ (1 : Matrix I I ℂ)) := by
  rfl

/-- Multilevel tensor-product symbol `\eqref{eqn:def_kron_p}` (line 1894):
$\mathbf{p}_{\mathbf{r}}^{(m)}(\theta_1, \dots, \theta_m) =
\bigotimes_{\ell = 1}^m \mathbf{p}_{r_\ell}(\theta_\ell)$. -/
noncomputable def multilevelTensorSymbol {m : ℕ} {r : Fin m → ℕ}
    (p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ) :
    Matrix (∀ ℓ : Fin m, Fin (r ℓ)) (∀ ℓ : Fin m, Fin (r ℓ)) ℂ :=
  piKronecker fun ℓ ↦ p ℓ (θ ℓ)

/-- Unfolded definition of `multilevelTensorSymbol`. -/
theorem multilevelTensorSymbol_def {m : ℕ} {r : Fin m → ℕ}
    (p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ) :
    multilevelTensorSymbol p θ = piKronecker fun ℓ ↦ p ℓ (θ ℓ) := by rfl

/-- Entrywise evaluation of `multilevelTensorSymbol`. -/
@[simp]
theorem multilevelTensorSymbol_apply {m : ℕ} {r : Fin m → ℕ}
    (p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ)
    (x y : ∀ ℓ : Fin m, Fin (r ℓ)) :
    multilevelTensorSymbol p θ x y = ∏ ℓ : Fin m, p ℓ (θ ℓ) (x ℓ) (y ℓ) := by rfl

/-- Multilevel tensor-sum stiffness symbol
$\mathbf{f}(\boldsymbol{\theta}) = \sum_{\ell = 1}^m
\big(\bigotimes_{j \ne \ell} M_j(\theta_j)\big) \otimes \mathbf{f}_\ell(\theta_\ell)$. -/
noncomputable def multilevelTensorSumSymbol {m : ℕ} {r : Fin m → ℕ}
    (f M : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ) :
    Matrix (∀ ℓ : Fin m, Fin (r ℓ)) (∀ ℓ : Fin m, Fin (r ℓ)) ℂ :=
  ∑ ℓ : Fin m, piKronecker fun j ↦ if j = ℓ then f j (θ j) else M j (θ j)

/-- Unfolded definition of `multilevelTensorSumSymbol`. -/
theorem multilevelTensorSumSymbol_def {m : ℕ} {r : Fin m → ℕ}
    (f M : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ) :
    multilevelTensorSumSymbol f M θ =
      ∑ ℓ : Fin m, piKronecker fun j ↦ if j = ℓ then f j (θ j) else M j (θ j) := by rfl

/-- Corner shift $\boldsymbol{\theta} + \pi \boldsymbol{\varepsilon}$ indexing the $2^m$ corners
$\Omega(\boldsymbol{\theta})$ (line 1870). -/
noncomputable def cornerShift {m : ℕ} (θ : Fin m → ℝ) (ε : Fin m → Bool) : Fin m → ℝ :=
  fun ℓ ↦ if ε ℓ then θ ℓ + Real.pi else θ ℓ

/-- Entrywise evaluation of `cornerShift`. -/
@[simp]
theorem cornerShift_apply {m : ℕ} (θ : Fin m → ℝ) (ε : Fin m → Bool) (ℓ : Fin m) :
    cornerShift θ ε ℓ = if ε ℓ then θ ℓ + Real.pi else θ ℓ := by rfl

/-- The all-false corner shift is the identity. -/
@[simp]
theorem cornerShift_false {m : ℕ} (θ : Fin m → ℝ) :
    cornerShift θ (fun _ ↦ false) = θ := by funext ℓ; simp

/-- Multilevel projector Gram matrix
$\sum_{\xi \in \Omega(\boldsymbol{\theta})} \mathbf{p}(\xi)^H \mathbf{p}(\xi)$ (line 1874). -/
noncomputable def multilevelSymbolGram {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) : Matrix I I ℂ :=
  ∑ ε : Fin m → Bool, (P (cornerShift θ ε))ᴴ * P (cornerShift θ ε)

/-- Unfolded definition of `multilevelSymbolGram`. -/
theorem multilevelSymbolGram_def {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) :
    multilevelSymbolGram P θ =
      ∑ ε : Fin m → Bool, (P (cornerShift θ ε))ᴴ * P (cornerShift θ ε) := by rfl

/-- `multilevelSymbolGram P θ` is Hermitian for every `θ`. -/
theorem isHermitian_multilevelSymbolGram {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) :
    (multilevelSymbolGram P θ).IsHermitian := by
  rw [IsHermitian, multilevelSymbolGram_def, conjTranspose_sum]
  exact Finset.sum_congr rfl fun ε _ ↦
    (posSemidef_conjTranspose_mul_self (P (cornerShift θ ε))).isHermitian.eq

/-- `multilevelSymbolGram P θ` is positive semidefinite for every `θ`. -/
theorem posSemidef_multilevelSymbolGram {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) :
    (multilevelSymbolGram P θ).PosSemidef := by
  rw [multilevelSymbolGram_def]
  exact Finset.sum_induction _ (fun A : Matrix I I ℂ ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun ε _ ↦ posSemidef_conjTranspose_mul_self _

/-- Multilevel projector symbol
$\mathbf{s}(\boldsymbol{\theta}) = \mathbf{p}(\boldsymbol{\theta})
\big(\sum_{\xi \in \Omega(\boldsymbol{\theta})} \mathbf{p}(\xi)^H \mathbf{p}(\xi)\big)^{-1}
\mathbf{p}(\boldsymbol{\theta})^H$ (line 1878). -/
noncomputable def multilevelSymbolProjector {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) : Matrix I I ℂ :=
  P θ * (multilevelSymbolGram P θ)⁻¹ * (P θ)ᴴ

/-- Unfolded definition of `multilevelSymbolProjector`. -/
theorem multilevelSymbolProjector_def {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) :
    multilevelSymbolProjector P θ = P θ * (multilevelSymbolGram P θ)⁻¹ * (P θ)ᴴ := by rfl

/-- `multilevelSymbolProjector P θ` is Hermitian for every `θ`. -/
theorem isHermitian_multilevelSymbolProjector {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ : Fin m → ℝ) :
    (multilevelSymbolProjector P θ).IsHermitian := by
  rw [IsHermitian, multilevelSymbolProjector_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    (isHermitian_multilevelSymbolGram P θ).eq, Matrix.mul_assoc]

/-- **Multilevel single-zero symbol condition `\eqref{eqn:condition_on_f_multi}`
(lines 1861–1869)**: $2\pi$-periodic in every coordinate, continuous, pointwise PSD, simple zero
along unit vector `q₀` at `θ₀`, and strictly positive definite at all
$\boldsymbol{\theta} \notin \boldsymbol{\theta}_0 + (2\pi\mathbb{Z})^m$. -/
def SatisfiesMultilevelSingleZeroSymbol {m : ℕ} {I : Type*} [Fintype I]
    (F : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) : Prop :=
  (∀ (θ : Fin m → ℝ) (k : Fin m → ℤ), F (fun ℓ ↦ θ ℓ + (k ℓ : ℝ) * (2 * Real.pi)) = F θ) ∧
  Continuous F ∧ (∀ θ : Fin m → ℝ, (F θ).PosSemidef) ∧ ‖WithLp.toLp 2 q₀‖ = 1 ∧
  F θ₀ *ᵥ q₀ = 0 ∧ (∀ v : I → ℂ, F θ₀ *ᵥ v = 0 → ∃ c : ℂ, v = c • q₀) ∧
  (∀ θ : Fin m → ℝ, (∃ ℓ : Fin m, ∀ k : ℤ, θ ℓ ≠ θ₀ ℓ + (k : ℝ) * (2 * Real.pi)) → (F θ).PosDef)

/-- Characterization of `SatisfiesMultilevelSingleZeroSymbol`. -/
@[simp]
theorem satisfiesMultilevelSingleZeroSymbol_iff {m : ℕ} {I : Type*} [Fintype I]
    (F : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) :
    SatisfiesMultilevelSingleZeroSymbol F θ₀ q₀ ↔
      (∀ (θ : Fin m → ℝ) (k : Fin m → ℤ), F (fun ℓ ↦ θ ℓ + (k ℓ : ℝ) * (2 * Real.pi)) = F θ) ∧
      Continuous F ∧ (∀ θ : Fin m → ℝ, (F θ).PosSemidef) ∧ ‖WithLp.toLp 2 q₀‖ = 1 ∧
      F θ₀ *ᵥ q₀ = 0 ∧ (∀ v : I → ℂ, F θ₀ *ᵥ v = 0 → ∃ c : ℂ, v = c • q₀) ∧
      (∀ θ : Fin m → ℝ,
        (∃ ℓ : Fin m, ∀ k : ℤ, θ ℓ ≠ θ₀ ℓ + (k : ℝ) * (2 * Real.pi)) → (F θ).PosDef) :=
  Iff.rfl

/-- **Multilevel Condition `(i)` `\eqref{eqn:condition_on_p_multi}` (line 1874)**:
$\sum_{\xi \in \Omega(\boldsymbol{\theta})} \mathbf{p}(\xi)^H \mathbf{p}(\xi) > 0$. -/
def SatisfiesMultilevelSymbolConditionI {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) : Prop :=
  ∀ θ : Fin m → ℝ, (multilevelSymbolGram P θ).PosDef

/-- Characterization of `SatisfiesMultilevelSymbolConditionI`. -/
@[simp]
theorem satisfiesMultilevelSymbolConditionI_iff {m : ℕ} {I : Type*} [Fintype I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) :
    SatisfiesMultilevelSymbolConditionI P ↔
      ∀ θ : Fin m → ℝ, (multilevelSymbolGram P θ).PosDef := Iff.rfl

/-- **Multilevel Condition `(ii)` `\eqref{eqn:condition_on_s_multi}` (line 1882)**:
$\mathbf{s}(\boldsymbol{\theta}_0) q_0 = q_0$. -/
def SatisfiesMultilevelSymbolConditionII {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) : Prop :=
  multilevelSymbolProjector P θ₀ *ᵥ q₀ = q₀

/-- Characterization of `SatisfiesMultilevelSymbolConditionII`. -/
@[simp]
theorem satisfiesMultilevelSymbolConditionII_iff {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) :
    SatisfiesMultilevelSymbolConditionII P θ₀ q₀ ↔
      multilevelSymbolProjector P θ₀ *ᵥ q₀ = q₀ := Iff.rfl

/-- **Multilevel Condition `(iii)` `\eqref{eqn:condition_on_s_f_multi}` (line 1885)**: existence of
a unit-eigenvector branch `(w, μ)` of `multilevelSymbolProjector P θ` converging to the nullvector
`q₀` of `F θ₀` (`w θ → q₀` as `θ → θ₀`, with
`multilevelSymbolProjector P θ *ᵥ w θ = (μ θ : ℂ) • w θ` near `θ₀`) whose associated eigenvalue
satisfies $\lim_{\boldsymbol{\theta} \to \boldsymbol{\theta}_0}
\lambda_{\min}(\mathbf{f}(\boldsymbol{\theta}))^{-1} (1 - \mu(\boldsymbol{\theta})) = c$. -/
def SatisfiesMultilevelSymbolConditionIII {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (F P : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) : Prop :=
  ∃ (w : (Fin m → ℝ) → I → ℂ) (μ : (Fin m → ℝ) → ℝ) (c : ℝ),
    (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
      multilevelSymbolProjector P θ *ᵥ w θ = (μ θ : ℂ) • w θ) ∧
    Tendsto w (𝓝 θ₀) (𝓝 q₀) ∧
    Tendsto (fun θ ↦ (1 - μ θ) / hermitianMinEigenvalue (F θ)) (𝓝[≠] θ₀) (𝓝 c)

/-- Characterization of `SatisfiesMultilevelSymbolConditionIII`. -/
theorem satisfiesMultilevelSymbolConditionIII_iff {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (F P : (Fin m → ℝ) → Matrix I I ℂ) (θ₀ : Fin m → ℝ) (q₀ : I → ℂ) :
    SatisfiesMultilevelSymbolConditionIII F P θ₀ q₀ ↔
      ∃ (w : (Fin m → ℝ) → I → ℂ) (μ : (Fin m → ℝ) → ℝ) (c : ℝ),
        (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
          multilevelSymbolProjector P θ *ᵥ w θ = (μ θ : ℂ) • w θ) ∧
        Tendsto w (𝓝 θ₀) (𝓝 q₀) ∧
        Tendsto (fun θ ↦ (1 - μ θ) / hermitianMinEigenvalue (F θ)) (𝓝[≠] θ₀) (𝓝 c) := Iff.rfl

end MultilevelCarriers

end Papers.arxiv_2101_06434
