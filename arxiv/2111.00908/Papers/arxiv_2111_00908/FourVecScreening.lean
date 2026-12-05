module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2111_00908.SchwingerFormalTheory
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Pauli Four-Vector Screening Representation and Macroscopic Maxwell Correspondence

Formalization of Section II.D (`\label{secD}`) of Sjöstrand and Aryasetiawan
(`arXiv:2111.00908v1`): spacetime Pauli four-vector equivalences for fields and spin densities,
the inverse Pauli chain rules for functional derivatives, macroscopic Maxwell four-potentials, the
four-vector electromagnetic screening tensor $\mathcal{S}^{-1}_{\mu_1 \mu_3}$ (including
$\varepsilon_r^{-1}$ and ${\mu_r}_{ij}$), and the four-vector representation of the induced field.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».FourVecField`, `fourVecBasis`: two-point spacetime Pauli four-vector
  carrier and coordinate basis.
* `Papers.«arxiv-2111.00908».fieldFourVecEquiv`, `densityFourVecEquiv`: $\mathbb{C}$-linear
  equivalences $\varphi_\mu \leftrightarrow \varphi_{\sigma_1 \sigma_2}$ and $\varrho_\mu
  \leftrightarrow \varrho_{\sigma_1 \sigma_2}$.
* `Papers.«arxiv-2111.00908».fderiv_comp_fieldFourVecEquiv_symm`,
  `fderiv_comp_fieldFourVecEquiv`, `fderiv_comp_densityFourVecEquiv_symm`,
  `fderiv_comp_densityFourVecEquiv`: Fréchet derivative chain rules between spin and four-vector
  bases.
* `Papers.«arxiv-2111.00908».emFourPotential`, `maxwellExtFourPotential`,
  `maxwellIndFourPotential`, `emFourPotential_eq_maxwell_add`: macroscopic Maxwell external,
  induced, and total four-potentials.
* `Papers.«arxiv-2111.00908».fourVecInvScreening`, `invRelDielectric`, `relPermeability`,
  `jacobianFourPoint_eq_pauli_fourVecInvScreening`: four-vector electromagnetic screening tensor,
  inverse relative dielectric function, relative magnetic permeability, and Pauli reconstruction
  of `jacobianFourPoint`.
* `Papers.«arxiv-2111.00908».pauliFourPointKernel`, `pauliFourPointKernel_fourVecInteraction`,
  `fourVec_inducedFieldFromScreening_eq`: Pauli-expanded four-point interaction kernel and
  four-vector induced potential `\label{indnew}` via $\mathrm{tr}(\sigma^{\mu_1} \sigma^{\mu_2}
  \sigma^{\mu_3} \sigma^{\mu_4})$.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. II.D (`\label{secD}`): four-vector field transforms
  `\label{varphi1}` and `\label{varphi2}`, field-derivative transforms `\label{fd1}` and
  `\label{fd2}`, spin-density transpose `\label{n}` and Pauli expansion `\label{G1}`, four-vector
  induced field `\label{indnew}`, macroscopic Maxwell four-potentials, inverse relative dielectric
  function, relative permeability `\label{eqmu}`, and electromagnetic screening tensor.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

/-! ### 1. Spacetime Pauli Four-Vector Carrier and Field/Density Equivalences -/

/-- Spacetime two-point Pauli four-vector field $A_\mu(x_1, x_2)$ (`\label{secD}`). -/
abbrev FourVecField (X : Type*) : Type _ := X → X → PauliIndex → ℂ

/-- Coordinate basis element of `FourVecField X` localized at $(x_1, x_2, \mu)$. -/
def fourVecBasis {X : Type*} [DecidableEq X] (x₁ x₂ : X) (μ : PauliIndex) : FourVecField X :=
  fun y₁ y₂ ν ↦ if y₁ = x₁ ∧ y₂ = x₂ ∧ ν = μ then 1 else 0

theorem fourVecBasis_def {X : Type*} [DecidableEq X] (x₁ x₂ : X) (μ : PauliIndex) :
    fourVecBasis x₁ x₂ μ = fun y₁ y₂ ν ↦ if y₁ = x₁ ∧ y₂ = x₂ ∧ ν = μ then 1 else 0 :=
  (rfl)

@[simp]
theorem fourVecBasis_apply {X : Type*} [DecidableEq X] (x₁ x₂ y₁ y₂ : X) (μ ν : PauliIndex) :
    fourVecBasis x₁ x₂ μ y₁ y₂ ν = if y₁ = x₁ ∧ y₂ = x₂ ∧ ν = μ then 1 else 0 :=
  (rfl)

/-- Complex linear equivalence between spacetime Pauli four-vector potentials $\varphi_\mu(12)$
and spin-matrix potentials $\varphi_{\sigma_1 \sigma_2}(12)$ (`\label{varphi1}` and
`\label{varphi2}`). -/
noncomputable def fieldFourVecEquiv {X : Type*} : FourVecField X ≃ₗ[ℂ] TwoPointField X where
  toFun φ := Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦ fieldPauliEquiv (φ x₁ x₂) σ₁ σ₂
  invFun M x₁ x₂ := fieldPauliEquiv.symm (Matrix.of fun σ₁ σ₂ ↦ M (x₁, σ₁) (x₂, σ₂))
  left_inv φ := by
    ext x₁ x₂ μ
    exact congrFun (fieldPauliEquiv.left_inv (φ x₁ x₂)) μ
  right_inv M := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    exact congrFun (congrFun (fieldPauliEquiv.right_inv
      (Matrix.of fun τ₁ τ₂ ↦ M (x₁, τ₁) (x₂, τ₂))) σ₁) σ₂
  map_add' φ ψ := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, fieldPauliEquiv_apply,
      fourVecToSpinMat_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      fieldPauliEquiv_apply, fourVecToSpinMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring

@[simp]
theorem fieldFourVecEquiv_apply {X : Type*} (φ : FourVecField X) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    fieldFourVecEquiv φ (x₁, σ₁) (x₂, σ₂) = ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ * φ x₁ x₂ μ := by
  change fieldPauliEquiv (φ x₁ x₂) σ₁ σ₂ = _
  rw [fieldPauliEquiv_apply, fourVecToSpinMat_apply]

@[simp]
theorem fieldFourVecEquiv_symm_apply {X : Type*} (M : TwoPointField X)
    (x₁ x₂ : X) (μ : PauliIndex) :
    fieldFourVecEquiv.symm M x₁ x₂ μ =
      (2 : ℂ)⁻¹ * ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₄ σ₃ * M (x₁, σ₃) (x₂, σ₄) := by
  change fieldPauliEquiv.symm (Matrix.of fun σ₁ σ₂ ↦ M (x₁, σ₁) (x₂, σ₂)) μ = _
  rw [fieldPauliEquiv_symm_apply, spinMatToFourVec_apply]
  rfl

/-- Complex linear equivalence between spacetime Pauli spin-density four-vectors
$\varrho_\mu(12)$ and spin-density matrices $\varrho_{\sigma_1 \sigma_2}(12)$ (`\label{G1}`). -/
noncomputable def densityFourVecEquiv {X : Type*} : FourVecField X ≃ₗ[ℂ] TwoPointField X where
  toFun ϱ := Matrix.of fun ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ ↦ densityPauliEquiv (ϱ x₁ x₂) σ₁ σ₂
  invFun M x₁ x₂ := densityPauliEquiv.symm (Matrix.of fun σ₁ σ₂ ↦ M (x₁, σ₁) (x₂, σ₂))
  left_inv ϱ := by
    ext x₁ x₂ μ
    exact congrFun (densityPauliEquiv.left_inv (ϱ x₁ x₂)) μ
  right_inv M := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    exact congrFun (congrFun (densityPauliEquiv.right_inv
      (Matrix.of fun τ₁ τ₂ ↦ M (x₁, τ₁) (x₂, τ₂))) σ₁) σ₂
  map_add' ϱ₁ ϱ₂ := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, densityPauliEquiv_apply,
      fourVecToDensityMat_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ϱ := by
    ext ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      densityPauliEquiv_apply, fourVecToDensityMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring

@[simp]
theorem densityFourVecEquiv_apply {X : Type*} (ϱ : FourVecField X) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    densityFourVecEquiv ϱ (x₁, σ₁) (x₂, σ₂) =
      (2 : ℂ)⁻¹ * ∑ μ : PauliIndex, pauliFour μ σ₂ σ₁ * ϱ x₁ x₂ μ := by
  change densityPauliEquiv (ϱ x₁ x₂) σ₁ σ₂ = _
  rw [densityPauliEquiv_apply, fourVecToDensityMat_apply]

@[simp]
theorem densityFourVecEquiv_symm_apply {X : Type*} (M : TwoPointField X)
    (x₁ x₂ : X) (μ : PauliIndex) :
    densityFourVecEquiv.symm M x₁ x₂ μ =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ * M (x₁, σ₃) (x₂, σ₄) := by
  change densityPauliEquiv.symm (Matrix.of fun σ₁ σ₂ ↦ M (x₁, σ₁) (x₂, σ₂)) μ = _
  rw [densityPauliEquiv_symm_apply, densityMatToFourVec_apply]
  rfl

/-! ### 2. Pauli Chain Rules for Fréchet Functional Derivatives -/

private noncomputable def twoPointToFourVecCLM {X : Type*} [Fintype X]
    (L : TwoPointField X →ₗ[ℂ] FourVecField X) :
    TwoPointField X →L[ℂ] FourVecField X :=
  let _ : NormedAddCommGroup (TwoPointField X) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℂ (TwoPointField X) := Matrix.linftyOpNormedSpace
  LinearMap.toContinuousLinearMap L

private noncomputable def fourVecToTwoPointCLM {X : Type*} [Fintype X]
    (L : FourVecField X →ₗ[ℂ] TwoPointField X) :
    FourVecField X →L[ℂ] TwoPointField X :=
  let _ : NormedAddCommGroup (TwoPointField X) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℂ (TwoPointField X) := Matrix.linftyOpNormedSpace
  LinearMap.toContinuousLinearMap L

private lemma fderiv_comp_twoPoint_to_fourVec {X E : Type*} [Finite X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : TwoPointField X →ₗ[ℂ] FourVecField X)
    {F₄ : FourVecField X → E} {M : TwoPointField X}
    (hF : DifferentiableAt ℂ F₄ (L M)) (δM : TwoPointField X) :
    fderiv ℂ (fun x ↦ F₄ (L x)) M δM = fderiv ℂ F₄ (L M) (L δM) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : NormedAddCommGroup (TwoPointField X) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℂ (TwoPointField X) := Matrix.linftyOpNormedSpace
  let Lc : TwoPointField X →L[ℂ] FourVecField X := twoPointToFourVecCLM L
  have hcomp : HasFDerivAt (fun x ↦ F₄ (Lc x)) ((fderiv ℂ F₄ (L M)).comp Lc) M :=
    hF.hasFDerivAt.comp M Lc.hasFDerivAt
  exact DFunLike.congr_fun hcomp.fderiv δM

private lemma fderiv_comp_fourVec_to_twoPoint {X E : Type*} [Finite X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : FourVecField X →ₗ[ℂ] TwoPointField X)
    {F : TwoPointField X → E} {φ : FourVecField X}
    (hF : DifferentiableAt ℂ F (L φ)) (δφ : FourVecField X) :
    fderiv ℂ (fun x ↦ F (L x)) φ δφ = fderiv ℂ F (L φ) (L δφ) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : NormedAddCommGroup (TwoPointField X) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℂ (TwoPointField X) := Matrix.linftyOpNormedSpace
  let Lc : FourVecField X →L[ℂ] TwoPointField X := fourVecToTwoPointCLM L
  have hcomp : HasFDerivAt (fun x ↦ F (Lc x)) ((fderiv ℂ F (L φ)).comp Lc) φ :=
    hF.hasFDerivAt.comp φ Lc.hasFDerivAt
  exact DFunLike.congr_fun hcomp.fderiv δφ

/-- Pauli chain rule transforming potential spin-component functional derivatives into four-vector
derivatives: $\delta / \delta \varphi_{\sigma_1 \sigma_2}(12) = \frac{1}{2} \sum_\mu
\sigma^\mu_{\sigma_2 \sigma_1} \delta / \delta \varphi_\mu(12)$ (`\label{fd1}`). -/
theorem fderiv_comp_fieldFourVecEquiv_symm {X E : Type*} [Finite X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₄ : FourVecField X → E} {M : TwoPointField X}
    (hF : DifferentiableAt ℂ F₄ (fieldFourVecEquiv.symm M)) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    fderiv ℂ (fun N ↦ F₄ (fieldFourVecEquiv.symm N)) M (Matrix.single (x₁, σ₁) (x₂, σ₂) 1) =
      ∑ μ : PauliIndex, ((2 : ℂ)⁻¹ * pauliFour μ σ₂ σ₁) •
        fderiv ℂ F₄ (fieldFourVecEquiv.symm M) (fourVecBasis x₁ x₂ μ) := by
  have hstep := fderiv_comp_twoPoint_to_fourVec fieldFourVecEquiv.symm.toLinearMap hF
    (Matrix.single (x₁, σ₁) (x₂, σ₂) 1)
  have hbasis : fieldFourVecEquiv.symm (Matrix.single (x₁, σ₁) (x₂, σ₂) (1 : ℂ)) =
      ∑ μ : PauliIndex, ((2 : ℂ)⁻¹ * pauliFour μ σ₂ σ₁) • fourVecBasis x₁ x₂ μ := by
    ext y₁ y₂ ν
    simp only [fieldFourVecEquiv_symm_apply, Finset.sum_apply, Pi.smul_apply, fourVecBasis_apply,
      smul_eq_mul]
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂
    · subst h1 h2
      rw [Finset.sum_eq_single ν]
      · simp only [and_self, ↓reduceIte, mul_one]
        congr 1
        rw [Finset.sum_eq_single σ₁]
        · rw [Finset.sum_eq_single σ₂]
          · simp
          · intro τ₄ _ hne; simp [Matrix.single, hne.symm]
          · simp
        · intro τ₃ _ hne
          refine Finset.sum_eq_zero fun τ₄ _ ↦ by simp [Matrix.single, hne.symm]
        · simp
      · intro μ _ hne; simp [hne.symm]
      · simp
    · simp [Matrix.single, h1, h2, Ne.symm]
    · simp [Matrix.single, h1, Ne.symm]
    · simp [Matrix.single, h1, Ne.symm]
  refine hstep.trans ?_
  change fderiv ℂ F₄ (fieldFourVecEquiv.symm M)
    (fieldFourVecEquiv.symm (Matrix.single (x₁, σ₁) (x₂, σ₂) 1)) = _
  rw [hbasis, map_sum]
  simp only [map_smul]

/-- Pauli chain rule transforming potential four-vector functional derivatives into spin-component
derivatives: $\delta / \delta \varphi_\mu(12) = \sum_{\sigma_3, \sigma_4}
\sigma^\mu_{\sigma_3 \sigma_4} \delta / \delta \varphi_{\sigma_3 \sigma_4}(12)$ (`\label{fd2}`). -/
theorem fderiv_comp_fieldFourVecEquiv {X E : Type*} [Finite X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : TwoPointField X → E} {φ : FourVecField X}
    (hF : DifferentiableAt ℂ F (fieldFourVecEquiv φ)) (x₁ x₂ : X) (μ : PauliIndex) :
    fderiv ℂ (fun ψ ↦ F (fieldFourVecEquiv ψ)) φ (fourVecBasis x₁ x₂ μ) =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ •
        fderiv ℂ F (fieldFourVecEquiv φ) (Matrix.single (x₁, σ₃) (x₂, σ₄) 1) := by
  have hstep := fderiv_comp_fourVec_to_twoPoint fieldFourVecEquiv.toLinearMap hF
    (fourVecBasis x₁ x₂ μ)
  have hbasis : fieldFourVecEquiv (fourVecBasis x₁ x₂ μ) =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ • Matrix.single (x₁, σ₃) (x₂, σ₄) (1 : ℂ) := by
    ext ⟨y₁, τ₃⟩ ⟨y₂, τ₄⟩
    simp only [fieldFourVecEquiv_apply, fourVecBasis_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂
    · subst h1 h2
      rw [Finset.sum_eq_single μ]
      · simp only [and_self, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single τ₃]
        · rw [Finset.sum_eq_single τ₄]
          · simp
          · intro σ₄ _ hne; simp [Matrix.single, hne]
          · simp
        · intro σ₃ _ hne
          refine Finset.sum_eq_zero fun σ₄ _ ↦ by simp [Matrix.single, hne]
        · simp
      · intro ν _ hne; simp [hne]
      · simp
    · simp [Matrix.single, h1, h2, Ne.symm h2]
    · simp [Matrix.single, h1, Ne.symm h1]
    · simp [Matrix.single, h1, Ne.symm h1]
  refine hstep.trans ?_
  change fderiv ℂ F (fieldFourVecEquiv φ) (fieldFourVecEquiv (fourVecBasis x₁ x₂ μ)) = _
  rw [hbasis, map_sum]
  simp only [map_sum, map_smul]

/-- Pauli chain rule transforming spin-density matrix functional derivatives into four-vector
derivatives: $\delta / \delta \varrho_{\sigma_1 \sigma_2}(12) = \sum_\mu
\sigma^\mu_{\sigma_1 \sigma_2} \delta / \delta \varrho_\mu(12)$ (Sec. II.D). -/
theorem fderiv_comp_densityFourVecEquiv_symm {X E : Type*} [Finite X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₄ : FourVecField X → E} {ϱ : TwoPointField X}
    (hF : DifferentiableAt ℂ F₄ (densityFourVecEquiv.symm ϱ)) (x₁ x₂ : X) (σ₁ σ₂ : Spin) :
    fderiv ℂ (fun M ↦ F₄ (densityFourVecEquiv.symm M)) ϱ (Matrix.single (x₁, σ₁) (x₂, σ₂) 1) =
      ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ •
        fderiv ℂ F₄ (densityFourVecEquiv.symm ϱ) (fourVecBasis x₁ x₂ μ) := by
  have hstep := fderiv_comp_twoPoint_to_fourVec densityFourVecEquiv.symm.toLinearMap hF
    (Matrix.single (x₁, σ₁) (x₂, σ₂) 1)
  have hbasis : densityFourVecEquiv.symm (Matrix.single (x₁, σ₁) (x₂, σ₂) (1 : ℂ)) =
      ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ • fourVecBasis x₁ x₂ μ := by
    ext y₁ y₂ ν
    simp only [densityFourVecEquiv_symm_apply, Finset.sum_apply, Pi.smul_apply, fourVecBasis_apply,
      smul_eq_mul]
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂
    · subst h1 h2
      rw [Finset.sum_eq_single ν]
      · simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single σ₁]
        · rw [Finset.sum_eq_single σ₂]
          · simp
          · intro τ₄ _ hne; simp [Matrix.single, hne.symm]
          · simp
        · intro τ₃ _ hne
          refine Finset.sum_eq_zero fun τ₄ _ ↦ by simp [Matrix.single, hne.symm]
        · simp
      · intro μ _ hne; simp [hne.symm]
      · simp
    · simp [Matrix.single, h1, h2, Ne.symm]
    · simp [Matrix.single, h1, Ne.symm]
    · simp [Matrix.single, h1, Ne.symm]
  refine hstep.trans ?_
  change fderiv ℂ F₄ (densityFourVecEquiv.symm ϱ)
    (densityFourVecEquiv.symm (Matrix.single (x₁, σ₁) (x₂, σ₂) 1)) = _
  rw [hbasis, map_sum]
  simp only [map_smul]

/-- Pauli chain rule transforming spin-density four-vector functional derivatives into spin-matrix
derivatives: $\delta / \delta \varrho_\mu(12) = \frac{1}{2} \sum_{\sigma_3, \sigma_4}
\sigma^\mu_{\sigma_4 \sigma_3} \delta / \delta \varrho_{\sigma_3 \sigma_4}(12)$ (Sec. II.D). -/
theorem fderiv_comp_densityFourVecEquiv {X E : Type*} [Finite X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : TwoPointField X → E} {ϱ₄ : FourVecField X}
    (hF : DifferentiableAt ℂ F (densityFourVecEquiv ϱ₄)) (x₁ x₂ : X) (μ : PauliIndex) :
    fderiv ℂ (fun ψ ↦ F (densityFourVecEquiv ψ)) ϱ₄ (fourVecBasis x₁ x₂ μ) =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, ((2 : ℂ)⁻¹ * pauliFour μ σ₄ σ₃) •
        fderiv ℂ F (densityFourVecEquiv ϱ₄) (Matrix.single (x₁, σ₃) (x₂, σ₄) 1) := by
  have hstep := fderiv_comp_fourVec_to_twoPoint densityFourVecEquiv.toLinearMap hF
    (fourVecBasis x₁ x₂ μ)
  have hbasis : densityFourVecEquiv (fourVecBasis x₁ x₂ μ) =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        ((2 : ℂ)⁻¹ * pauliFour μ σ₄ σ₃) • Matrix.single (x₁, σ₃) (x₂, σ₄) (1 : ℂ) := by
    ext ⟨y₁, τ₃⟩ ⟨y₂, τ₄⟩
    simp only [densityFourVecEquiv_apply, fourVecBasis_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂
    · subst h1 h2
      rw [Finset.sum_eq_single μ]
      · simp only [and_self, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single τ₃]
        · rw [Finset.sum_eq_single τ₄]
          · simp
          · intro σ₄ _ hne; simp [Matrix.single, hne]
          · simp
        · intro σ₃ _ hne
          refine Finset.sum_eq_zero fun σ₄ _ ↦ by simp [Matrix.single, hne]
        · simp
      · intro ν _ hne; simp [hne]
      · simp
    · simp [Matrix.single, h1, h2, Ne.symm h2]
    · simp [Matrix.single, h1, Ne.symm h1]
    · simp [Matrix.single, h1, Ne.symm h1]
  refine hstep.trans ?_
  change fderiv ℂ F (densityFourVecEquiv ϱ₄) (densityFourVecEquiv (fourVecBasis x₁ x₂ μ)) = _
  rw [hbasis, map_sum]
  simp only [map_sum, map_smul]

/-! ### 3. Macroscopic Maxwell Potentials and Electromagnetic Screening Tensor -/

/-- Electromagnetic four-potential $\varphi_\mu(12) = (\phi(12), -\frac{1}{2} B_i(12))$ packaging
a scalar electric potential and magnetic flux density with Bohr magneton $1/2$ (`\label{secD}`). -/
noncomputable def emFourPotential {X : Type*}
    (ϕ : X → X → ℂ) (B : Fin 3 → X → X → ℂ) : FourVecField X :=
  fun x₁ x₂ μ ↦
    match μ with
    | 0 => ϕ x₁ x₂
    | 1 => -(2 : ℂ)⁻¹ * B 0 x₁ x₂
    | 2 => -(2 : ℂ)⁻¹ * B 1 x₁ x₂
    | 3 => -(2 : ℂ)⁻¹ * B 2 x₁ x₂

theorem emFourPotential_def {X : Type*} (ϕ : X → X → ℂ) (B : Fin 3 → X → X → ℂ) :
    emFourPotential ϕ B = fun x₁ x₂ μ ↦
      match μ with
      | 0 => ϕ x₁ x₂
      | 1 => -(2 : ℂ)⁻¹ * B 0 x₁ x₂
      | 2 => -(2 : ℂ)⁻¹ * B 1 x₁ x₂
      | 3 => -(2 : ℂ)⁻¹ * B 2 x₁ x₂ :=
  (rfl)

@[simp]
theorem emFourPotential_zero {X : Type*} (ϕ : X → X → ℂ) (B : Fin 3 → X → X → ℂ) (x₁ x₂ : X) :
    emFourPotential ϕ B x₁ x₂ 0 = ϕ x₁ x₂ :=
  (rfl)

@[simp]
theorem emFourPotential_succ {X : Type*} (ϕ : X → X → ℂ) (B : Fin 3 → X → X → ℂ)
    (x₁ x₂ : X) (i : Fin 3) :
    emFourPotential ϕ B x₁ x₂ i.succ = -(2 : ℂ)⁻¹ * B i x₁ x₂ := by
  fin_cases i <;> rfl

/-- External electromagnetic four-potential $\varphi^{\mathrm{ext}}_\mu =
(\varepsilon_0^{-1} \phi_D, -\frac{1}{2} \mu_0 H_i)$ in macroscopic Maxwell theory (Sec. II.D). -/
noncomputable def maxwellExtFourPotential {X : Type*} (ε₀ μ₀ : ℂ)
    (ϕD : X → X → ℂ) (H : Fin 3 → X → X → ℂ) : FourVecField X :=
  emFourPotential (fun x₁ x₂ ↦ ε₀⁻¹ * ϕD x₁ x₂) (fun i x₁ x₂ ↦ μ₀ * H i x₁ x₂)

/-- Induced electromagnetic four-potential $\varphi^{\mathrm{ind}}_\mu =
(-\varepsilon_0^{-1} \phi_P, -\frac{1}{2} \mu_0 M_i)$ in macroscopic Maxwell theory (Sec. II.D). -/
noncomputable def maxwellIndFourPotential {X : Type*} (ε₀ μ₀ : ℂ)
    (ϕP : X → X → ℂ) (M : Fin 3 → X → X → ℂ) : FourVecField X :=
  emFourPotential (fun x₁ x₂ ↦ -(ε₀⁻¹ * ϕP x₁ x₂)) (fun i x₁ x₂ ↦ μ₀ * M i x₁ x₂)

/-- Constitutive Maxwell superposition $\phi = \varepsilon_0^{-1}(\phi_D - \phi_P)$ and
$B_i = \mu_0(H_i + M_i)$ decomposes the total electromagnetic four-potential into external plus
induced four-potentials (`\label{fields}` and Sec. II.D). -/
theorem emFourPotential_eq_maxwell_add {X : Type*} (ε₀ μ₀ : ℂ)
    (ϕ ϕD ϕP : X → X → ℂ) (B H M : Fin 3 → X → X → ℂ)
    (hϕ : ∀ x₁ x₂, ϕ x₁ x₂ = ε₀⁻¹ * (ϕD x₁ x₂ - ϕP x₁ x₂))
    (hB : ∀ i x₁ x₂, B i x₁ x₂ = μ₀ * (H i x₁ x₂ + M i x₁ x₂)) :
    fieldFourVecEquiv (emFourPotential ϕ B) =
      totalField (fieldFourVecEquiv (maxwellExtFourPotential ε₀ μ₀ ϕD H))
        (fieldFourVecEquiv (maxwellIndFourPotential ε₀ μ₀ ϕP M)) := by
  rw [totalField_def, ← map_add]
  refine congrArg fieldFourVecEquiv ?_
  ext x₁ x₂ μ
  fin_cases μ <;> simp [emFourPotential_def, maxwellExtFourPotential, maxwellIndFourPotential,
    hϕ, hB] <;> ring

/-- Four-vector inverse electromagnetic screening tensor
$\mathcal{S}^{-1}_{\mu_1 \mu_3}(12, 34) =
\delta \varphi^{\mathrm{tot}}_{\mu_1}(12) / \delta \varphi^{\mathrm{ext}}_{\mu_3}(34)$
(Sec. II.D). -/
noncomputable def fourVecInvScreening {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X)
    (x₁ x₂ x₃ x₄ : X) (μ₁ μ₃ : PauliIndex) : ℂ :=
  fderiv ℂ φtot₄ φext₄ (fourVecBasis x₃ x₄ μ₃) x₁ x₂ μ₁

theorem fourVecInvScreening_def {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X)
    (x₁ x₂ x₃ x₄ : X) (μ₁ μ₃ : PauliIndex) :
    fourVecInvScreening φtot₄ φext₄ x₁ x₂ x₃ x₄ μ₁ μ₃ =
      fderiv ℂ φtot₄ φext₄ (fourVecBasis x₃ x₄ μ₃) x₁ x₂ μ₁ :=
  (rfl)

/-- Inverse relative dielectric function $\varepsilon_r^{-1}(12, 34) =
\mathcal{S}^{-1}_{00}(12, 34)$ (Sec. II.D). -/
noncomputable def invRelDielectric {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X)
    (x₁ x₂ x₃ x₄ : X) : ℂ :=
  fourVecInvScreening φtot₄ φext₄ x₁ x₂ x₃ x₄ 0 0

theorem invRelDielectric_def {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X) (x₁ x₂ x₃ x₄ : X) :
    invRelDielectric φtot₄ φext₄ x₁ x₂ x₃ x₄ =
      fourVecInvScreening φtot₄ φext₄ x₁ x₂ x₃ x₄ 0 0 :=
  (rfl)

/-- Relative magnetic permeability tensor ${\mu_r}_{ij}(12, 34) =
\mathcal{S}^{-1}_{i+1, j+1}(12, 34)$ (`\label{eqmu}`). -/
noncomputable def relPermeability {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X)
    (i j : Fin 3) (x₁ x₂ x₃ x₄ : X) : ℂ :=
  fourVecInvScreening φtot₄ φext₄ x₁ x₂ x₃ x₄ i.succ j.succ

theorem relPermeability_def {X : Type*} [DecidableEq X]
    (φtot₄ : FourVecField X → FourVecField X) (φext₄ : FourVecField X)
    (i j : Fin 3) (x₁ x₂ x₃ x₄ : X) :
    relPermeability φtot₄ φext₄ i j x₁ x₂ x₃ x₄ =
      fourVecInvScreening φtot₄ φext₄ x₁ x₂ x₃ x₄ i.succ j.succ :=
  (rfl)

/-- Spin-basis inverse screening Jacobian reconstructed from `fourVecInvScreening` via
`fieldFourVecEquiv` (`\label{secD}`). -/
theorem jacobianFourPoint_eq_pauli_fourVecInvScreening {X : Type*} [Finite X] [DecidableEq X]
    {φtot₄ : FourVecField X → FourVecField X} {φext : TwoPointField X}
    (hdiff : DifferentiableAt ℂ φtot₄ (fieldFourVecEquiv.symm φext))
    (x₆ x₂ x₅ x₄ : X) (σ₆ σ₂ σ₅ σ₄ : Spin) :
    jacobianFourPoint (fieldFourVecEquiv ∘ φtot₄ ∘ fieldFourVecEquiv.symm) φext
        ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) =
      (2 : ℂ)⁻¹ * ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
        pauliFour μ₄ σ₆ σ₂ *
          fourVecInvScreening φtot₄ (fieldFourVecEquiv.symm φext) x₆ x₂ x₅ x₄ μ₄ μ₅ *
          pauliFour μ₅ σ₄ σ₅ := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : NormedAddCommGroup (TwoPointField X) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℂ (TwoPointField X) := Matrix.linftyOpNormedSpace
  let Lout := fourVecToTwoPointCLM (fieldFourVecEquiv (X := X)).toLinearMap
  let Lin := twoPointToFourVecCLM (fieldFourVecEquiv (X := X)).symm.toLinearMap
  have hmid : DifferentiableAt ℂ (fun N ↦ φtot₄ (fieldFourVecEquiv.symm N)) φext :=
    (hdiff.hasFDerivAt.comp φext Lin.hasFDerivAt).differentiableAt
  have hcomp : HasFDerivAt (fieldFourVecEquiv ∘ φtot₄ ∘ fieldFourVecEquiv.symm)
      (Lout.comp (fderiv ℂ (fun N ↦ φtot₄ (fieldFourVecEquiv.symm N)) φext)) φext :=
    Lout.hasFDerivAt.comp φext hmid.hasFDerivAt
  rw [jacobianFourPoint_apply, DFunLike.congr_fun hcomp.fderiv]
  change fieldFourVecEquiv
    (fderiv ℂ (fun N ↦ φtot₄ (fieldFourVecEquiv.symm N)) φext (Matrix.single (x₅, σ₅) (x₄, σ₄) 1))
      (x₆, σ₆) (x₂, σ₂) = _
  rw [fderiv_comp_fieldFourVecEquiv_symm hdiff x₅ x₄ σ₅ σ₄, fieldFourVecEquiv_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourVecInvScreening_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₄ _ ↦ Finset.sum_congr rfl fun μ₅ _ ↦ ?_
  ring

/-! ### 4. Four-Vector Representation of the Induced Potential (`\label{indnew}`) -/

/-- Pauli-expanded four-point spacetime-spin interaction kernel
$v^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34) = \sum_{\mu_1, \mu_2}
\sigma^{\mu_1}_{\sigma_1 \sigma_2} v_{\mu_1 \mu_2}(12, 34) \sigma^{\mu_2}_{\sigma_4 \sigma_3}$
(`\label{eqvnajs}` and `\label{eqv0}`). -/
noncomputable def pauliFourPointKernel {X : Type*}
    (v4 : PauliIndex → PauliIndex → X → X → X → X → ℂ) : FourPointKernel X :=
  Matrix.of fun ⟨⟨x₁, σ₁⟩, ⟨x₂, σ₂⟩⟩ ⟨⟨x₃, σ₃⟩, ⟨x₄, σ₄⟩⟩ ↦
    ∑ μ₁ : PauliIndex, ∑ μ₂ : PauliIndex,
      pauliFour μ₁ σ₁ σ₂ * v4 μ₁ μ₂ x₁ x₂ x₃ x₄ * pauliFour μ₂ σ₄ σ₃

@[simp]
theorem pauliFourPointKernel_apply {X : Type*}
    (v4 : PauliIndex → PauliIndex → X → X → X → X → ℂ)
    (x₁ x₂ x₃ x₄ : X) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) =
      ∑ μ₁ : PauliIndex, ∑ μ₂ : PauliIndex,
        pauliFour μ₁ σ₁ σ₂ * v4 μ₁ μ₂ x₁ x₂ x₃ x₄ * pauliFour μ₂ σ₄ σ₃ :=
  (rfl)

/-- The bare orbital crossing kernel equals `pauliFourPointKernel` applied to
`fourVecInteraction`. -/
@[simp]
theorem pauliFourPointKernel_fourVecInteraction {I : Type*} (v : I → I → I → I → ℂ) :
    pauliFourPointKernel (fourVecInteraction v) = bareCrossingKernel v := by
  ext ⟨⟨i₁, σ₁⟩, ⟨i₂, σ₂⟩⟩ ⟨⟨i₃, σ₃⟩, ⟨i₄, σ₄⟩⟩
  rw [pauliFourPointKernel_apply, bareCrossingKernel_apply, crossingInteraction_def]

private lemma sum_spin_pauliFour_mul_two (μ ν : PauliIndex) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ σ₂ σ₁ * pauliFour ν σ₁ σ₂) =
      if μ = ν then 2 else 0 := by
  rw [Finset.sum_comm]
  exact trace_pauliFour_mul μ ν

private lemma sum_spin_pauliFour_mul_four (μ₁ μ₂ μ₃ μ₄ : PauliIndex) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₆ : Spin,
      pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂) =
      (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace := by
  change _ = ∑ σ₂ : Spin, (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄) σ₂ σ₂
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma fourVec_inducedField_hartree_term {X : Type*} [Fintype X]
    (v4 : PauliIndex → PauliIndex → X → X → X → X → ℂ)
    (G : TwoPointField X) (x₁ x₂ : X) (μ₁ : PauliIndex) :
    let ϱ := densityFourVecEquiv.symm (spinDensityOfGreen G)
    (2 : ℂ)⁻¹ * (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
      ∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) =
      ∑ x₃ : X, ∑ x₄ : X, ∑ μ₃ : PauliIndex, v4 μ₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃ := by
  intro ϱ
  have hspin : ∀ x₃ x₄ : X,
      (2 : ℂ)⁻¹ * (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
        ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
            G (x₃, σ₃) (x₄, σ₄)) =
        ∑ μ₃ : PauliIndex, v4 μ₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃ := by
    intro x₃ x₄
    have hinner : ∀ σ₁ σ₂ : Spin,
        (∑ σ₃ : Spin, ∑ σ₄ : Spin,
          pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
            G (x₃, σ₃) (x₄, σ₄)) =
          ∑ ν₁ : PauliIndex, ∑ μ₃ : PauliIndex,
            pauliFour ν₁ σ₁ σ₂ * v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃ := by
      intro σ₁ σ₂
      simp only [pauliFourPointKernel_apply, Finset.sum_mul]
      have hL :
          (∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ ν₁ : PauliIndex, ∑ μ₃ : PauliIndex,
            pauliFour ν₁ σ₁ σ₂ * v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * pauliFour μ₃ σ₄ σ₃ *
              G (x₃, σ₃) (x₄, σ₄)) =
            ∑ p : Spin × Spin, ∑ q : PauliIndex × PauliIndex,
              pauliFour q.1 σ₁ σ₂ * v4 q.1 q.2 x₁ x₂ x₃ x₄ * pauliFour q.2 p.2 p.1 *
                G (x₃, p.1) (x₄, p.2) := by
        simp only [Fintype.sum_prod_type]
      have hR :
          (∑ q : PauliIndex × PauliIndex, ∑ p : Spin × Spin,
            pauliFour q.1 σ₁ σ₂ * v4 q.1 q.2 x₁ x₂ x₃ x₄ * pauliFour q.2 p.2 p.1 *
              G (x₃, p.1) (x₄, p.2)) =
            ∑ ν₁ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
              pauliFour ν₁ σ₁ σ₂ * v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * pauliFour μ₃ σ₄ σ₃ *
                G (x₃, σ₃) (x₄, σ₄) := by
        simp only [Fintype.sum_prod_type]
      rw [hL, Finset.sum_comm, hR]
      refine Finset.sum_congr rfl fun ν₁ _ ↦ Finset.sum_congr rfl fun μ₃ _ ↦ ?_
      simp only [ϱ, densityFourVecEquiv_symm_apply, spinDensityOfGreen_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₄ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦ by ring
    have hinner2 :
        (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
          ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
              G (x₃, σ₃) (x₄, σ₄)) =
          ∑ μ₃ : PauliIndex, ∑ ν₁ : PauliIndex,
            (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ * pauliFour ν₁ σ₁ σ₂) *
              (v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃) := by
      simp_rw [hinner, Finset.mul_sum]
      have hpull1 :
          (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ ν₁ : PauliIndex, ∑ μ₃ : PauliIndex,
            pauliFour μ₁ σ₂ σ₁ * (pauliFour ν₁ σ₁ σ₂ * v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃)) =
            ∑ p : Spin × Spin, ∑ q : PauliIndex × PauliIndex,
              pauliFour μ₁ p.2 p.1 *
                (pauliFour q.1 p.1 p.2 * v4 q.1 q.2 x₁ x₂ x₃ x₄ * ϱ x₄ x₃ q.2) := by
        simp only [Fintype.sum_prod_type]
      have hpull2 :
          (∑ q : PauliIndex × PauliIndex, ∑ p : Spin × Spin,
            pauliFour μ₁ p.2 p.1 *
              (pauliFour q.1 p.1 p.2 * v4 q.1 q.2 x₁ x₂ x₃ x₄ * ϱ x₄ x₃ q.2)) =
            ∑ μ₃ : PauliIndex, ∑ ν₁ : PauliIndex,
              (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ * pauliFour ν₁ σ₁ σ₂) *
                (v4 ν₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ₃ _ ↦ Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ by ring
      rw [hpull1, Finset.sum_comm, hpull2]
    rw [hinner2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₃ _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [sum_spin_pauliFour_mul_two]
    rw [Finset.sum_eq_single μ₁]
    · simp only [↓reduceIte]; ring
    · intro ν₁ _ hne; simp [hne.symm]
    · simp
  have houter :
      (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
        ∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) * G (x₃, σ₃) (x₄, σ₄)) =
        ∑ x₃ : X, ∑ x₄ : X, ∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
          ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
              G (x₃, σ₃) (x₄, σ₄) := by
    have hL :
        (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
          ∑ x₃ : X, ∑ x₄ : X, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
              G (x₃, σ₃) (x₄, σ₄)) =
          ∑ p : Spin × Spin, ∑ q : X × X,
            pauliFour μ₁ p.2 p.1 * ∑ σ₃ : Spin, ∑ σ₄ : Spin,
              pauliFourPointKernel v4 ((x₁, p.1), (x₂, p.2)) ((q.1, σ₃), (q.2, σ₄)) *
                G (q.1, σ₃) (q.2, σ₄) := by
      simp only [Finset.mul_sum, Fintype.sum_prod_type]
    have hR :
        (∑ q : X × X, ∑ p : Spin × Spin,
          pauliFour μ₁ p.2 p.1 * ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            pauliFourPointKernel v4 ((x₁, p.1), (x₂, p.2)) ((q.1, σ₃), (q.2, σ₄)) *
              G (q.1, σ₃) (q.2, σ₄)) =
          ∑ x₃ : X, ∑ x₄ : X, ∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
            ∑ σ₃ : Spin, ∑ σ₄ : Spin,
              pauliFourPointKernel v4 ((x₁, σ₁), (x₂, σ₂)) ((x₃, σ₃), (x₄, σ₄)) *
                G (x₃, σ₃) (x₄, σ₄) := by
      simp only [Fintype.sum_prod_type]
    rw [hL, Finset.sum_comm, hR]
  rw [houter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₄ _ ↦ hspin x₃ x₄

private lemma sum_spin6_pauli_factor (μ₁ μ₂ ν₅ μ₃ μ₄ μ₅ : PauliIndex) (c : ℂ) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
      pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
        (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) * c) =
      (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
        (if ν₅ = μ₅ then (2 : ℂ) else 0) * c := by
  have h1 :
      (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
        pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
          (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) * c) =
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin,
          (∑ σ₆ : Spin, pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ *
              pauliFour μ₄ σ₆ σ₂) *
            ((∑ σ₄ : Spin, ∑ σ₅ : Spin, pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) * c) := by
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦
      Finset.sum_congr rfl fun σ₃ _ ↦ ?_
    have hs4 : ∀ σ₄ σ₅ : Spin,
        (∑ σ₆ : Spin,
          pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
            (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) * c) =
          (∑ σ₆ : Spin, pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ *
              pauliFour μ₄ σ₆ σ₂) *
            ((pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) * c) := fun σ₄ σ₅ ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₆ _ ↦ by ring
    simp_rw [hs4, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
  rw [h1]
  simp_rw [← Finset.sum_mul]
  rw [sum_spin_pauliFour_mul_four, sum_spin_pauliFour_mul_two]
  ring

private lemma sum_spin1_pauli5_comm
    (g : Spin → PauliIndex → PauliIndex → PauliIndex → PauliIndex → PauliIndex → ℂ) :
    (∑ σ : Spin, ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex,
      ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex, g σ μ₂ ν₅ μ₃ μ₄ μ₅) =
    ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
      ∑ μ₅ : PauliIndex, ∑ σ : Spin, g σ μ₂ ν₅ μ₃ μ₄ μ₅ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν₅ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ₃ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ₄ _ ↦ Finset.sum_comm

private lemma sum_spin6_pauli5_comm
    (T : Spin → Spin → Spin → Spin → Spin → Spin → PauliIndex → PauliIndex → PauliIndex →
      PauliIndex → PauliIndex → ℂ) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
    ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
      ∑ μ₅ : PauliIndex, ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
        ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
  have h1 : ∀ (σ₁ σ₂ σ₃ σ₄ σ₅ : Spin),
      (∑ σ₆ : Spin, ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex,
        ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ :=
    fun σ₁ σ₂ σ₃ σ₄ σ₅ ↦ sum_spin1_pauli5_comm (T σ₁ σ₂ σ₃ σ₄ σ₅)
  have h2 : ∀ (σ₁ σ₂ σ₃ σ₄ : Spin),
      (∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex,
        ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, ∑ σ₅ : Spin, ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
    intro σ₁ σ₂ σ₃ σ₄
    simp_rw [h1]
    exact sum_spin1_pauli5_comm fun σ₅ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
      ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅
  have h3 : ∀ (σ₁ σ₂ σ₃ : Spin),
      (∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex,
        ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
    intro σ₁ σ₂ σ₃
    simp_rw [h2]
    exact sum_spin1_pauli5_comm fun σ₄ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
      ∑ σ₅ : Spin, ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅
  have h4 : ∀ (σ₁ σ₂ : Spin),
      (∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ μ₂ : PauliIndex,
        ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
    intro σ₁ σ₂
    simp_rw [h3]
    exact sum_spin1_pauli5_comm fun σ₃ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
      ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅
  have h5 : ∀ (σ₁ : Spin),
      (∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, ∑ μ₂ : PauliIndex,
        ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
    intro σ₁
    simp_rw [h4]
    exact sum_spin1_pauli5_comm fun σ₂ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅
  simp_rw [h5]
  exact sum_spin1_pauli5_comm fun σ₁ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
    ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
      T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅

private lemma sum_spin2_pauli_one (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : Spin)
    (v4 : PauliIndex → PauliIndex → ℂ) (ϱv : PauliIndex → ℂ) (S4 : PauliIndex → PauliIndex → ℂ) :
    (∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, pauliFour μ₂ σ₁ σ₃ * v4 μ₂ ν₅ * pauliFour ν₅ σ₅ σ₄) *
      (∑ μ₃ : PauliIndex, pauliFour μ₃ σ₃ σ₆ * ϱv μ₃) *
      (∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex, pauliFour μ₄ σ₆ σ₂ * S4 μ₄ μ₅ * pauliFour μ₅ σ₄ σ₅) =
    ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
      ∑ μ₅ : PauliIndex,
        (pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
          (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅)) *
          (v4 μ₂ ν₅ * ϱv μ₃ * S4 μ₄ μ₅) := by
  have step1 :
      (∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, pauliFour μ₂ σ₁ σ₃ * v4 μ₂ ν₅ * pauliFour ν₅ σ₅ σ₄) *
        (∑ μ₃ : PauliIndex, pauliFour μ₃ σ₃ σ₆ * ϱv μ₃) =
      ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex,
        (pauliFour μ₂ σ₁ σ₃ * v4 μ₂ ν₅ * pauliFour ν₅ σ₅ σ₄) * (pauliFour μ₃ σ₃ σ₆ * ϱv μ₃) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν₅ _ ↦ ?_
    exact Finset.mul_sum _ _ _
  rw [step1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν₅ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ₃ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₄ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₅ _ ↦ by ring

private lemma fourVec_inducedField_corr_inner
    {X : Type*} (v4 : PauliIndex → PauliIndex → X → X → X → X → ℂ)
    (Sinv : FourPointKernel X) (Sinv4 : X → X → X → X → PauliIndex → PauliIndex → ℂ)
    (G : TwoPointField X)
    (hSinv : ∀ x₆ x₂ x₅ x₄ σ₆ σ₂ σ₅ σ₄,
      Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) =
        (2 : ℂ)⁻¹ * ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          pauliFour μ₄ σ₆ σ₂ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ * pauliFour μ₅ σ₄ σ₅)
    (x₁ x₂ x₃ x₄ x₅ x₆ : X) (μ₁ : PauliIndex) :
    let ϱ := densityFourVecEquiv.symm (spinDensityOfGreen G)
    (2 : ℂ)⁻¹ * (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
        pauliFour μ₁ σ₂ σ₁ *
          pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
          G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
      (4 : ℂ)⁻¹ *
        ∑ μ₂ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
            v4 μ₂ μ₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ := by
  intro ϱ
  have hG : ∀ xa xb σa σb,
      G (xa, σa) (xb, σb) = (2 : ℂ)⁻¹ * ∑ μ : PauliIndex, pauliFour μ σa σb * ϱ xb xa μ := by
    intro xa xb σa σb
    have h2 : densityFourVecEquiv ϱ (xb, σb) (xa, σa) = spinDensityOfGreen G (xb, σb) (xa, σa) :=
      congrFun (congrFun (densityFourVecEquiv.right_inv (spinDensityOfGreen G)) (xb, σb)) (xa, σa)
    rw [densityFourVecEquiv_apply, spinDensityOfGreen_apply] at h2
    exact h2.symm
  have hS5 : ∀ (σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : Spin),
      pauliFour μ₁ σ₂ σ₁ *
          pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
          G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) =
        (4 : ℂ)⁻¹ * ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex,
          ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
            (pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
              (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) *
              (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅)) := by
    intro σ₁ σ₂ σ₃ σ₄ σ₅ σ₆
    rw [pauliFourPointKernel_apply, hG, hSinv]
    have h1 := sum_spin2_pauli_one σ₁ σ₂ σ₃ σ₄ σ₅ σ₆
      (fun a b ↦ v4 a b x₁ x₃ x₄ x₅) (fun a ↦ ϱ x₆ x₃ a) (fun a b ↦ Sinv4 x₆ x₂ x₅ x₄ a b)
    calc
      pauliFour μ₁ σ₂ σ₁ *
          (∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex,
            pauliFour μ₂ σ₁ σ₃ * v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * pauliFour ν₅ σ₅ σ₄) *
          ((2 : ℂ)⁻¹ * ∑ μ₃ : PauliIndex, pauliFour μ₃ σ₃ σ₆ * ϱ x₆ x₃ μ₃) *
          ((2 : ℂ)⁻¹ * ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
            pauliFour μ₄ σ₆ σ₂ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ * pauliFour μ₅ σ₄ σ₅)
        = (4 : ℂ)⁻¹ * (pauliFour μ₁ σ₂ σ₁ *
            ((∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex,
                pauliFour μ₂ σ₁ σ₃ * v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * pauliFour ν₅ σ₅ σ₄) *
              (∑ μ₃ : PauliIndex, pauliFour μ₃ σ₃ σ₆ * ϱ x₆ x₃ μ₃) *
              (∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
                pauliFour μ₄ σ₆ σ₂ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ * pauliFour μ₅ σ₄ σ₅))) := by ring
      _ = (4 : ℂ)⁻¹ * (pauliFour μ₁ σ₂ σ₁ *
            ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
              ∑ μ₅ : PauliIndex,
                pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
                  (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) *
                  (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅)) := by
          rw [h1]
      _ = _ := by
          congr 1
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ₂ _ ↦ Finset.sum_congr rfl fun ν₅ _ ↦
            Finset.sum_congr rfl fun μ₃ _ ↦ Finset.sum_congr rfl fun μ₄ _ ↦
            Finset.sum_congr rfl fun μ₅ _ ↦ by ring
  let T : Spin → Spin → Spin → Spin → Spin → Spin → PauliIndex → PauliIndex → PauliIndex →
      PauliIndex → PauliIndex → ℂ :=
    fun σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ ↦
      pauliFour μ₁ σ₂ σ₁ * pauliFour μ₂ σ₁ σ₃ * pauliFour μ₃ σ₃ σ₆ * pauliFour μ₄ σ₆ σ₂ *
        (pauliFour ν₅ σ₅ σ₄ * pauliFour μ₅ σ₄ σ₅) *
        (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅)
  have hcalc :
      (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
        pauliFour μ₁ σ₂ σ₁ *
          pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
          G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
      (4 : ℂ)⁻¹ *
        ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
          ∑ μ₅ : PauliIndex,
            (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
              (if ν₅ = μ₅ then (2 : ℂ) else 0) *
              (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅) := by
    have hsplit :
        (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          pauliFour μ₁ σ₂ σ₁ *
            pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
            G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
          (4 : ℂ)⁻¹ *
            ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
              ∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
                ∑ μ₅ : PauliIndex, T σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ μ₂ ν₅ μ₃ μ₄ μ₅ := by
      simp_rw [hS5, ← Finset.mul_sum]
      rfl
    rw [hsplit, sum_spin6_pauli5_comm T]
    congr 1
    refine Finset.sum_congr rfl fun μ₂ _ ↦ Finset.sum_congr rfl fun ν₅ _ ↦
      Finset.sum_congr rfl fun μ₃ _ ↦ Finset.sum_congr rfl fun μ₄ _ ↦
      Finset.sum_congr rfl fun μ₅ _ ↦ ?_
    exact sum_spin6_pauli_factor μ₁ μ₂ ν₅ μ₃ μ₄ μ₅
      (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅)
  rw [hcalc]
  have hcollapse :
      (∑ μ₂ : PauliIndex, ∑ ν₅ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex,
        ∑ μ₅ : PauliIndex,
          (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
            (if ν₅ = μ₅ then (2 : ℂ) else 0) *
            (v4 μ₂ ν₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅)) =
        2 * ∑ μ₂ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
            v4 μ₂ μ₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₃ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₄ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₅ _ ↦ ?_
    rw [Finset.sum_eq_single μ₅]
    · simp only [↓reduceIte]; ring
    · intro ν₅ _ hne; simp [hne]
    · simp
  rw [hcollapse]
  ring

/-- Four-vector representation of the induced potential (`\label{indnew}`): expresses
`fieldFourVecEquiv.symm (inducedFieldFromScreening (pauliFourPointKernel v4) Sinv G)` in terms
of the four-vector spin density $\varrho_\mu$ and four-vector inverse screening
$\mathcal{S}^{-1}_{\mu_4 \mu_5}$ via the four-Pauli trace
$\mathrm{tr}(\sigma^{\mu_1}\sigma^{\mu_2}\sigma^{\mu_3}\sigma^{\mu_4})$. -/
theorem fourVec_inducedFieldFromScreening_eq {X : Type*} [Fintype X]
    (v4 : PauliIndex → PauliIndex → X → X → X → X → ℂ)
    (Sinv : FourPointKernel X) (Sinv4 : X → X → X → X → PauliIndex → PauliIndex → ℂ)
    (G : TwoPointField X)
    (hSinv : ∀ x₆ x₂ x₅ x₄ σ₆ σ₂ σ₅ σ₄,
      Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) =
        (2 : ℂ)⁻¹ * ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          pauliFour μ₄ σ₆ σ₂ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ * pauliFour μ₅ σ₄ σ₅)
    (x₁ x₂ : X) (μ₁ : PauliIndex) :
    let ϱ := densityFourVecEquiv.symm (spinDensityOfGreen G)
    fieldFourVecEquiv.symm (inducedFieldFromScreening (pauliFourPointKernel v4) Sinv G)
        x₁ x₂ μ₁ =
      (∑ x₃ : X, ∑ x₄ : X, ∑ μ₃ : PauliIndex, v4 μ₁ μ₃ x₁ x₂ x₃ x₄ * ϱ x₄ x₃ μ₃) -
      (4 : ℂ)⁻¹ * ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
        ∑ μ₂ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
          (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
            v4 μ₂ μ₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ := by
  intro ϱ
  rw [fieldFourVecEquiv_symm_apply]
  simp only [inducedFieldFromScreening_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact fourVec_inducedField_hartree_term v4 G x₁ x₂ μ₁
  · have hswap :
        (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
          ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
            ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
              pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
                G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
          ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
            ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
              pauliFour μ₁ σ₂ σ₁ *
                pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
                G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) := by
      have hL :
          (∑ σ₁ : Spin, ∑ σ₂ : Spin, pauliFour μ₁ σ₂ σ₁ *
            ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
              ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
                pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
                  G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄))) =
            ∑ p : Spin × Spin, ∑ q : X × X × X × X,
              ∑ r : Spin × Spin × Spin × Spin,
                pauliFour μ₁ p.2 p.1 *
                  pauliFourPointKernel v4
                    ((x₁, p.1), (q.1, r.1)) ((q.2.1, r.2.1), (q.2.2.1, r.2.2.1)) *
                  G (q.1, r.1) (q.2.2.2, r.2.2.2) *
                  Sinv ((q.2.2.2, r.2.2.2), (x₂, p.2)) ((q.2.2.1, r.2.2.1), (q.2.1, r.2.1)) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      have hR :
          (∑ q : X × X × X × X, ∑ p : Spin × Spin, ∑ r : Spin × Spin × Spin × Spin,
            pauliFour μ₁ p.2 p.1 *
              pauliFourPointKernel v4
                ((x₁, p.1), (q.1, r.1)) ((q.2.1, r.2.1), (q.2.2.1, r.2.2.1)) *
              G (q.1, r.1) (q.2.2.2, r.2.2.2) *
              Sinv ((q.2.2.2, r.2.2.2), (x₂, p.2)) ((q.2.2.1, r.2.2.1), (q.2.1, r.2.1))) =
            ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
              ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
                pauliFour μ₁ σ₂ σ₁ *
                  pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
                  G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)) := by
        simp only [Fintype.sum_prod_type, mul_assoc]
      rw [hL, Finset.sum_comm, hR]
    rw [hswap, Finset.mul_sum]
    calc
      (∑ x₃ : X, (2 : ℂ)⁻¹ * ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, ∑ σ₆ : Spin,
          pauliFour μ₁ σ₂ σ₁ *
            pauliFourPointKernel v4 ((x₁, σ₁), (x₃, σ₃)) ((x₄, σ₄), (x₅, σ₅)) *
            G (x₃, σ₃) (x₆, σ₆) * Sinv ((x₆, σ₆), (x₂, σ₂)) ((x₅, σ₅), (x₄, σ₄)))
        = ∑ x₃ : X, ∑ x₄ : X, ∑ x₅ : X, ∑ x₆ : X,
            (4 : ℂ)⁻¹ *
              ∑ μ₂ : PauliIndex, ∑ μ₃ : PauliIndex, ∑ μ₄ : PauliIndex, ∑ μ₅ : PauliIndex,
                (pauliFour μ₁ * pauliFour μ₂ * pauliFour μ₃ * pauliFour μ₄).trace *
                  v4 μ₂ μ₅ x₁ x₃ x₄ x₅ * ϱ x₆ x₃ μ₃ * Sinv4 x₆ x₂ x₅ x₄ μ₄ μ₅ := by
          refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₄ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₅ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₆ _ ↦ ?_
          exact fourVec_inducedField_corr_inner v4 Sinv Sinv4 G hSinv x₁ x₂ x₃ x₄ x₅ x₆ μ₁
      _ = _ := by
          simp_rw [Finset.mul_sum]

end Papers.arxiv_2111_00908
