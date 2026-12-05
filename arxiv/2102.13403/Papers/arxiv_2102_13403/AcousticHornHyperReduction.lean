module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403 (v1),
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13403.AcousticHornReducedOrder

import Mathlib.Tactic.FinCases

/-!
# Acoustic Horn Finite-Element FOM, Reduced-Basis ROM, and DEIM/MDEIM Hyper-Reduction

Formalization of Appendix B (`HF and LF models for the acoustic horn problem`, Eqs. (19)–(21))
and the Section 5.1 affine frequency decomposition of Mengwu Guo, Andrea Manzoni, Maurice Amendt,
Paolo Conti, and Jan S. Hesthaven, *Multi-fidelity regression using artificial neural networks:
efficient approximation of parameter-dependent output quantities* (`arXiv:2102.13403v1`),
proved under standard Lean axioms.

## Main declarations

* `AcousticHorn.feReconstruct`, `AcousticHorn.feStiffnessMatrix`, `AcousticHorn.feLoadVector`,
  `AcousticHorn.helmholtzWeakForm_feReconstruct_basis`, `AcousticHorn.feWeakForm_iff_matrixMulVec`,
  `AcousticHorn.feWeakForm_acousticHorn_iff_matrixMulVec`: Galerkin finite-element full-order
  model linear system (Eq. (19)) and direct instantiation on `acousticHornHelmholtzForm` and
  `acousticHornLoadForm`.
* `AcousticHorn.petrovGalerkinReducedMatrix`, `AcousticHorn.petrovGalerkinReducedVector`,
  `AcousticHorn.petrovGalerkin_rom_iff_residual_orthog`,
  `AcousticHorn.galerkin_rom_iff_subspace_weakForm`, `AcousticHorn.rom_exact_of_fom_in_range`:
  Petrov-Galerkin and Galerkin reduced-basis ROM (Eq. (20)), residual orthogonality, and exact
  reproduction when the FOM solution lies in the reduced-basis span.
* `AcousticHorn.affineParamMatrix`, `AcousticHorn.affineParamVector`,
  `AcousticHorn.petrovGalerkinReducedMatrix_affineParam`,
  `AcousticHorn.petrovGalerkinReducedVector_affineParam`,
  `AcousticHorn.acousticHorn_p1_affineParamMatrix`,
  `AcousticHorn.acousticHorn_p1_affineParamVector`: offline-online affine parametric decomposition
  and exact $p = 1$ frequency separability of the Helmholtz stiffness matrix and inlet load vector.
* `AcousticHorn.hyperReducedRomMatrix`, `AcousticHorn.hyperReducedRomVector`,
  `AcousticHorn.hyperReducedRomMatrix_eq_petrovGalerkinReducedMatrix`,
  `AcousticHorn.hyperReducedRomVector_eq_petrovGalerkinReducedVector`,
  `AcousticHorn.hyperReducedRom_eq_rom_of_exact_affine`,
  `AcousticHorn.hyperReducedRom_residual_identity`: DEIM/MDEIM hyper-reduced ROM (Eq. (21)),
  consistency with affine surrogates, and exact ROM residual identity.
* `AcousticHorn.exists_nontrivial_acousticHorn_fom_rom_witness`: concrete non-degenerate `Fin 2`
  FOM, `Fin 1` Galerkin RB-ROM, and exact hyper-reduction witness at $f = 100 \in \mathcal{D}_1$.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`):

* Section 5.1 & Appendix B (lines 546–560, 758–801, Eqs. (19)–(21)): all declarations above.
-/

public section

namespace Papers.arxiv_2102_13403

namespace AcousticHorn

open scoped Matrix ComplexConjugate NNReal
open Finset MeasureTheory Module TopologicalSpace TauCeti

/-! ### Appendix B, Eq. (19): Galerkin Finite-Element Full-Order Model -/

section GalerkinFOM

/-- Finite-element basis expansion $p_h(\mathbf{x}) = \sum_{j=0}^{n-1} p_j \phi_j(\mathbf{x})$
(Appendix B, Eq. (19)). -/
def feReconstruct {V : Type*} [AddCommMonoid V] [Module ℂ V] {n : ℕ}
    (ϕ : Fin n → V) (p : Fin n → ℂ) : V :=
  ∑ j : Fin n, p j • ϕ j

theorem feReconstruct_def {V : Type*} [AddCommMonoid V] [Module ℂ V] {n : ℕ}
    (ϕ : Fin n → V) (p : Fin n → ℂ) :
    feReconstruct ϕ p = ∑ j : Fin n, p j • ϕ j := by rfl

/-- Galerkin finite-element stiffness matrix $A_{ij}(\boldsymbol{\mu}) = a(\phi_j, \phi_i;
\boldsymbol{\mu})$ (Appendix B, Eq. (19)). -/
def feStiffnessMatrix {V : Type*} (a : V → V → ℂ) {n : ℕ} (ϕ : Fin n → V) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ a (ϕ j) (ϕ i)

theorem feStiffnessMatrix_def {V : Type*} (a : V → V → ℂ) {n : ℕ} (ϕ : Fin n → V) :
    feStiffnessMatrix a ϕ = Matrix.of fun i j ↦ a (ϕ j) (ϕ i) := by rfl

@[simp, grind =]
theorem feStiffnessMatrix_apply {V : Type*} (a : V → V → ℂ) {n : ℕ} (ϕ : Fin n → V)
    (i j : Fin n) : feStiffnessMatrix a ϕ i j = a (ϕ j) (ϕ i) := by rfl

/-- Galerkin finite-element load vector $f_i(\boldsymbol{\mu}) = f(\phi_i; \boldsymbol{\mu})$
(Appendix B, Eq. (19)). -/
def feLoadVector {V : Type*} (f : V → ℂ) {n : ℕ} (ϕ : Fin n → V) : Fin n → ℂ :=
  fun i ↦ f (ϕ i)

theorem feLoadVector_def {V : Type*} (f : V → ℂ) {n : ℕ} (ϕ : Fin n → V) :
    feLoadVector f ϕ = fun i ↦ f (ϕ i) := by rfl

@[simp, grind =]
theorem feLoadVector_apply {V : Type*} (f : V → ℂ) {n : ℕ} (ϕ : Fin n → V) (i : Fin n) :
    feLoadVector f ϕ i = f (ϕ i) := by rfl

/-- Testing `feReconstruct ϕ p` against basis function `ϕ i` reproduces the matrix-vector product
`(feStiffnessMatrix a ϕ *ᵥ p) i`. -/
theorem helmholtzWeakForm_feReconstruct_basis {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {n : ℕ} {a : V → V → ℂ} (ha_sum : ∀ (s : Finset (Fin n)) (g : Fin n → V) (u : V),
      a (∑ j ∈ s, g j) u = ∑ j ∈ s, a (g j) u)
    (ha_smul : ∀ (c : ℂ) (p u : V), a (c • p) u = c * a p u)
    (ϕ : Fin n → V) (p : Fin n → ℂ) (i : Fin n) :
    a (feReconstruct ϕ p) (ϕ i) = (feStiffnessMatrix a ϕ *ᵥ p) i := by
  rw [feReconstruct_def, ha_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha_smul, feStiffnessMatrix_apply, mul_comm]

/-- **Equivalence of Galerkin FE weak problem and linear system (Appendix B, Eq. (19))**:
$a(p_h, u_h; \boldsymbol{\mu}) = f(u_h; \boldsymbol{\mu})$ for all $u_h \in V_h$ iff
$\mathbf{A}(\boldsymbol{\mu}) \mathbf{p}_h(\boldsymbol{\mu}) = \mathbf{f}(\boldsymbol{\mu})$. -/
theorem feWeakForm_iff_matrixMulVec {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {n : ℕ} {a : V → V → ℂ} {f : V → ℂ}
    (ha_sum_l : ∀ (s : Finset (Fin n)) (g : Fin n → V) (u : V),
      a (∑ j ∈ s, g j) u = ∑ j ∈ s, a (g j) u)
    (ha_smul_l : ∀ (c : ℂ) (p u : V), a (c • p) u = c * a p u)
    (ha_sum_r : ∀ (p : V) (s : Finset (Fin n)) (g : Fin n → V),
      a p (∑ i ∈ s, g i) = ∑ i ∈ s, a p (g i))
    (ha_smul_r : ∀ (c : ℂ) (p u : V), a p (c • u) = starRingEnd ℂ c * a p u)
    (hf_sum : ∀ (s : Finset (Fin n)) (g : Fin n → V), f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i))
    (hf_smul : ∀ (c : ℂ) (u : V), f (c • u) = starRingEnd ℂ c * f u)
    (ϕ : Fin n → V) (p : Fin n → ℂ) :
    (∀ v : Fin n → ℂ, a (feReconstruct ϕ p) (feReconstruct ϕ v) = f (feReconstruct ϕ v)) ↔
      feStiffnessMatrix a ϕ *ᵥ p = feLoadVector f ϕ := by
  constructor
  · intro hweak
    ext i
    have hi := hweak (Pi.single i 1)
    have hrec : feReconstruct ϕ (Pi.single i (1 : ℂ)) = ϕ i := by
      rw [feReconstruct_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hrec, helmholtzWeakForm_feReconstruct_basis ha_sum_l ha_smul_l] at hi
    exact hi
  · intro hmat v
    nth_rw 3 [feReconstruct_def]
    nth_rw 2 [feReconstruct_def]
    rw [ha_sum_r, hf_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_smul_r, hf_smul, helmholtzWeakForm_feReconstruct_basis ha_sum_l ha_smul_l,
      congrFun hmat i, feLoadVector_apply]

private lemma sesq_feWeakForm_iff_matrixMulVec
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V →L[ℂ] V →L⋆[ℂ] ℂ) (f : V →L⋆[ℂ] ℂ) {n : ℕ}
    (ϕ : Fin n → V) (p : Fin n → ℂ) :
    (∀ v : Fin n → ℂ, a (feReconstruct ϕ p) (feReconstruct ϕ v) = f (feReconstruct ϕ v)) ↔
      feStiffnessMatrix (fun p u ↦ a p u) ϕ *ᵥ p = feLoadVector f ϕ := by
  refine feWeakForm_iff_matrixMulVec
    (a := fun p u ↦ a p u) (f := f) ?_ ?_ ?_ ?_ ?_ ?_ ϕ p
  · intro s g u; rw [map_sum, sum_apply]
  · intro c q u; rw [map_smul, smul_apply, smul_eq_mul]
  · intro q s g; rw [map_sum]
  · intro c q u; rw [map_smulₛₗ, smul_eq_mul]
  · intro s g; rw [map_sum]
  · intro c u; rw [map_smulₛₗ, smul_eq_mul]

/-- **Canonical Sobolev instantiation of Eq. (19)**: for any bounded Lipschitz domain
$\Omega \subset \mathbb{R}^2$ and any finite-element nodal basis $\{\phi_i\}_{i=0}^{n-1} \subset
W^{1,2}(\Omega; \mathbb{C})$, the Galerkin discrete weak problem for `acousticHornHelmholtzForm`
and `acousticHornLoadForm` is equivalent to the finite-element linear system
$\mathbf{A}(\boldsymbol{\mu}) \mathbf{p}_h = \mathbf{f}(\boldsymbol{\mu})$. -/
theorem feWeakForm_acousticHorn_iff_matrixMulVec
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R A : ℝ) {n : ℕ}
    (ϕ : Fin n → W12Complex volume Ω) (p : Fin n → ℂ) :
    (∀ v : Fin n → ℂ,
      acousticHornHelmholtzForm hΩ hb Γo Γi k R (feReconstruct ϕ p) (feReconstruct ϕ v) =
        acousticHornLoadForm hΩ hb Γi k A (feReconstruct ϕ v)) ↔
      feStiffnessMatrix (fun p u ↦ acousticHornHelmholtzForm hΩ hb Γo Γi k R p u) ϕ *ᵥ p =
        feLoadVector (acousticHornLoadForm hΩ hb Γi k A) ϕ :=
  sesq_feWeakForm_iff_matrixMulVec
    (acousticHornHelmholtzForm hΩ hb Γo Γi k R) (acousticHornLoadForm hΩ hb Γi k A) ϕ p

end GalerkinFOM

/-! ### Appendix B, Eq. (20): Petrov-Galerkin & Galerkin Reduced-Basis ROM -/

section ReducedBasisROM

/-- Petrov-Galerkin reduced stiffness matrix
$\mathbf{A}_N(\boldsymbol{\mu}) = \mathbf{W}^{\mathrm{T}} \mathbf{A}(\boldsymbol{\mu})
\mathbf{V}$ (Appendix B, Eq. (20)). -/
def petrovGalerkinReducedMatrix {n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Wᵀ * A * V

theorem petrovGalerkinReducedMatrix_def {n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    petrovGalerkinReducedMatrix W V A = Wᵀ * A * V := by rfl

/-- Petrov-Galerkin reduced load vector
$\mathbf{f}_N(\boldsymbol{\mu}) = \mathbf{W}^{\mathrm{T}} \mathbf{f}(\boldsymbol{\mu})$
(Appendix B, Eq. (20)). -/
def petrovGalerkinReducedVector {n N : ℕ} (W : Matrix (Fin n) (Fin N) ℂ)
    (f : Fin n → ℂ) : Fin N → ℂ :=
  Wᵀ *ᵥ f

theorem petrovGalerkinReducedVector_def {n N : ℕ} (W : Matrix (Fin n) (Fin N) ℂ)
    (f : Fin n → ℂ) :
    petrovGalerkinReducedVector W f = Wᵀ *ᵥ f := by rfl

/-- **Petrov-Galerkin residual orthogonality equivalence (Appendix B, Eq. (20))**:
$\mathbf{A}_N(\boldsymbol{\mu}) \mathbf{p}_N(\boldsymbol{\mu}) =
\mathbf{f}_N(\boldsymbol{\mu})$ iff
$\mathbf{W}^{\mathrm{T}} (\mathbf{A}(\boldsymbol{\mu}) \mathbf{V} \mathbf{p}_N(\boldsymbol{\mu})
- \mathbf{f}(\boldsymbol{\mu})) = \mathbf{0}$. -/
theorem petrovGalerkin_rom_iff_residual_orthog {n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ) (pN : Fin N → ℂ) :
    petrovGalerkinReducedMatrix W V A *ᵥ pN = petrovGalerkinReducedVector W f ↔
      Wᵀ *ᵥ (A *ᵥ (V *ᵥ pN) - f) = 0 := by
  rw [petrovGalerkinReducedMatrix_def, petrovGalerkinReducedVector_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, sub_eq_zero]

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {n N : ℕ}
    (V : Matrix (Fin n) (Fin N) ℂ) (w : Fin N → ℂ) (u : Fin n → ℂ) :
    (V *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (Vᵀ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Galerkin RB projection equivalence ($\mathbf{W} = \mathbf{V}$)**: solving
$\mathbf{V}^{\mathrm{T}} \mathbf{A} \mathbf{V} \mathbf{p}_N = \mathbf{V}^{\mathrm{T}} \mathbf{f}$
is equivalent to testing the discrete residual against every column combination
$\mathbf{V}\mathbf{w}$ in the reduced subspace $\mathrm{range}(\mathbf{V})$. -/
theorem galerkin_rom_iff_subspace_weakForm {n N : ℕ} (V : Matrix (Fin n) (Fin N) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ) (pN : Fin N → ℂ) :
    petrovGalerkinReducedMatrix V V A *ᵥ pN = petrovGalerkinReducedVector V f ↔
      ∀ w : Fin N → ℂ, (V *ᵥ w) ⬝ᵥ (A *ᵥ (V *ᵥ pN)) = (V *ᵥ w) ⬝ᵥ f := by
  rw [petrovGalerkinReducedMatrix_def, petrovGalerkinReducedVector_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hrom w
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec,
      mulVec_dotProduct_eq_dotProduct_transpose_mulVec, hrom]
  · intro hweak
    ext j
    have hj := hweak (Pi.single j 1)
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec,
      mulVec_dotProduct_eq_dotProduct_transpose_mulVec] at hj
    simpa only [single_dotProduct, one_mul] using hj

/-- **Exact reproduction when the FOM solution lies in the reduced-basis span**:
if $\mathbf{A}(\boldsymbol{\mu}) (\mathbf{V} \mathbf{p}_N) = \mathbf{f}(\boldsymbol{\mu})$,
then $\mathbf{p}_N$ solves the Petrov-Galerkin ROM (Appendix B, Eq. (20)). -/
theorem rom_exact_of_fom_in_range {n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ) (pN : Fin N → ℂ)
    (hfom : A *ᵥ (V *ᵥ pN) = f) :
    petrovGalerkinReducedMatrix W V A *ᵥ pN = petrovGalerkinReducedVector W f := by
  rw [petrovGalerkin_rom_iff_residual_orthog, hfom, sub_self, Matrix.mulVec_zero]

end ReducedBasisROM

/-! ### Section 5.1 & Appendix B: Affine Parametric Decomposition -/

section AffineDecomposition

/-- Affine parametric matrix assembly
$\mathbf{A}(\boldsymbol{\mu}) = \sum_{q=0}^{Q_A - 1} \Theta_q^a(\boldsymbol{\mu}) \mathbf{A}_q$
(Appendix B, line 779). -/
def affineParamMatrix {Q n : ℕ} (Θ : Fin Q → ℝ) (A : Fin Q → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ q : Fin Q, (Θ q : ℂ) • A q

theorem affineParamMatrix_def {Q n : ℕ} (Θ : Fin Q → ℝ)
    (A : Fin Q → Matrix (Fin n) (Fin n) ℂ) :
    affineParamMatrix Θ A = ∑ q : Fin Q, (Θ q : ℂ) • A q := by rfl

/-- Affine parametric load vector assembly
$\mathbf{f}(\boldsymbol{\mu}) = \sum_{q=0}^{Q_f - 1} \Theta_q^f(\boldsymbol{\mu}) \mathbf{f}_q$
(Appendix B, line 780). -/
def affineParamVector {Q n : ℕ} (Θ : Fin Q → ℝ) (f : Fin Q → Fin n → ℂ) : Fin n → ℂ :=
  ∑ q : Fin Q, (Θ q : ℂ) • f q

theorem affineParamVector_def {Q n : ℕ} (Θ : Fin Q → ℝ) (f : Fin Q → Fin n → ℂ) :
    affineParamVector Θ f = ∑ q : Fin Q, (Θ q : ℂ) • f q := by rfl

/-- **Offline-online reduced matrix factorization**: under affine parametric dependence,
$\mathbf{W}^{\mathrm{T}} \mathbf{A}(\boldsymbol{\mu}) \mathbf{V} = \sum_{q=0}^{Q_A - 1}
\Theta_q^a(\boldsymbol{\mu}) (\mathbf{W}^{\mathrm{T}} \mathbf{A}_q \mathbf{V})$, decoupling the
$O(N^2)$ online assembly from the FOM dimension $n$. -/
theorem petrovGalerkinReducedMatrix_affineParam {Q n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (Θ : Fin Q → ℝ) (A : Fin Q → Matrix (Fin n) (Fin n) ℂ) :
    petrovGalerkinReducedMatrix W V (affineParamMatrix Θ A) =
      ∑ q : Fin Q, (Θ q : ℂ) • petrovGalerkinReducedMatrix W V (A q) := by
  simp only [petrovGalerkinReducedMatrix_def, affineParamMatrix_def, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Offline-online reduced load vector factorization**:
$\mathbf{W}^{\mathrm{T}} \mathbf{f}(\boldsymbol{\mu}) = \sum_{q=0}^{Q_f - 1}
\Theta_q^f(\boldsymbol{\mu}) (\mathbf{W}^{\mathrm{T}} \mathbf{f}_q)$. -/
theorem petrovGalerkinReducedVector_affineParam {Q n N : ℕ} (W : Matrix (Fin n) (Fin N) ℂ)
    (Θ : Fin Q → ℝ) (f : Fin Q → Fin n → ℂ) :
    petrovGalerkinReducedVector W (affineParamVector Θ f) =
      ∑ q : Fin Q, (Θ q : ℂ) • petrovGalerkinReducedVector W (f q) := by
  ext j
  simp only [petrovGalerkinReducedVector_def, affineParamVector_def, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma acousticHornHelmholtzForm_apply_decomp
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) (k R : ℝ) (p u : W12Complex volume Ω) :
    acousticHornHelmholtzForm hΩ hb Γo Γi k R p u =
      innerSLFlip ℂ (W12Complex.gradComplexL p) (W12Complex.gradComplexL u) -
        (k ^ 2 : ℂ) * innerSLFlip ℂ (W12Complex.value p) (W12Complex.value u) +
        Complex.I * (k : ℂ) *
          (innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo p) (w12BoundaryTrace hΩ hb Γo u) +
           innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γi p) (w12BoundaryTrace hΩ hb Γi u)) +
        ((1 / (2 * R) : ℝ) : ℂ) *
          innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo p) (w12BoundaryTrace hΩ hb Γo u) := by
  have h1 := DFunLike.congr_fun
    (DFunLike.congr_fun (acousticHornHelmholtzForm_def hΩ hb Γo Γi k R) p) u
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, W12Complex.valueL_apply] at h1
  exact h1

private lemma affineParamMatrix_four_apply {n : ℕ} (a b c d : ℝ)
    (A0 A1 A2 A3 : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    affineParamMatrix ![a, b, c, d] ![A0, A1, A2, A3] i j =
      (a : ℂ) * A0 i j + (b : ℂ) * A1 i j + (c : ℂ) * A2 i j + (d : ℂ) * A3 i j := by
  rw [affineParamMatrix_def, Fin.sum_univ_four]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

/-- **Exact $p = 1$ frequency affine structure of the stiffness matrix (Section 5.1 &
Appendix B)**: for a fixed reference geometry $(\Omega, \Gamma_o, \Gamma_i)$ and finite-element
basis $\phi$, there exist four $k$-independent (offline) matrices $\mathbf{A}_0, \mathbf{A}_1,
\mathbf{A}_2, \mathbf{A}_3$ corresponding to the gradient, bulk mass, imaginary radiation boundary,
and outlet Robin boundary terms such that
$\mathbf{A}(k, R) = \mathbf{A}_0 - k^2 \mathbf{A}_1 + k \mathbf{A}_2 + \frac{1}{2R} \mathbf{A}_3$.
-/
theorem acousticHorn_p1_affineParamMatrix
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γo Γi : Set (WithLp 2 (ℝ × ℝ))) {n : ℕ}
    (ϕ : Fin n → W12Complex volume Ω) :
    ∃ Aq : Fin 4 → Matrix (Fin n) (Fin n) ℂ,
      ∀ (k R : ℝ),
        feStiffnessMatrix (fun p u ↦ acousticHornHelmholtzForm hΩ hb Γo Γi k R p u) ϕ =
          affineParamMatrix ![1, -(k ^ 2), k, 1 / (2 * R)] Aq := by
  let A0 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    innerSLFlip ℂ (W12Complex.gradComplexL (ϕ j)) (W12Complex.gradComplexL (ϕ i))
  let A1 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    innerSLFlip ℂ (W12Complex.value (ϕ j)) (W12Complex.value (ϕ i))
  let A2 : Matrix (Fin n) (Fin n) ℂ := Complex.I • Matrix.of fun i j ↦
    innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo (ϕ j)) (w12BoundaryTrace hΩ hb Γo (ϕ i)) +
      innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γi (ϕ j)) (w12BoundaryTrace hΩ hb Γi (ϕ i))
  let A3 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    innerSLFlip ℂ (w12BoundaryTrace hΩ hb Γo (ϕ j)) (w12BoundaryTrace hΩ hb Γo (ϕ i))
  refine ⟨![A0, A1, A2, A3], fun k R ↦ ?_⟩
  ext i j
  have hdec := acousticHornHelmholtzForm_apply_decomp hΩ hb Γo Γi k R (ϕ j) (ϕ i)
  rw [feStiffnessMatrix_apply, hdec, affineParamMatrix_four_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, A0, A1, A2, A3]
  push_cast
  ring

/-- **Exact $p = 1$ frequency affine structure of the inlet load vector (Section 5.1 &
Appendix B)**: for a fixed reference geometry $(\Omega, \Gamma_i)$, inlet amplitude $A$, and
finite-element basis $\phi$, there exists a single $k$-independent load vector $\mathbf{f}_0$
such that $\mathbf{f}(k, A) = k \, \mathbf{f}_0$. -/
theorem acousticHorn_p1_affineParamVector
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (A : ℝ) {n : ℕ}
    (ϕ : Fin n → W12Complex volume Ω) :
    ∃ fq : Fin 1 → Fin n → ℂ,
      ∀ (k : ℝ),
        feLoadVector (acousticHornLoadForm hΩ hb Γi k A) ϕ =
          affineParamVector ![k] fq := by
  refine ⟨fun _ ↦ feLoadVector (acousticHornLoadForm hΩ hb Γi 1 A) ϕ, fun k ↦ ?_⟩
  ext i
  rw [feLoadVector_apply, affineParamVector_def, Fin.sum_univ_one]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, feLoadVector_apply]
  rw [acousticHornLoadForm_def, acousticHornLoadForm_def]
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_one, mul_one]
  ring

end AffineDecomposition

/-! ### Appendix B, Eq. (21): DEIM / MDEIM Hyper-Reduction -/

section HyperReduction

/-- Hyper-reduced (MDEIM) reduced stiffness matrix
$\mathbf{A}_N^m(\boldsymbol{\mu}) = \sum_{k=0}^{M_a - 1} \theta_k^a(\boldsymbol{\mu})
\mathbf{A}_N^k$ assembled from precomputed reduced matrices $\mathbf{A}_N^k =
\mathbf{W}^{\mathrm{T}} \mathbf{A}_k \mathbf{V}$ (Appendix B, Eq. (21)). -/
def hyperReducedRomMatrix {Ma n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (θa : Fin Ma → ℝ) (Ak : Fin Ma → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin Ma, (θa k : ℂ) • petrovGalerkinReducedMatrix W V (Ak k)

theorem hyperReducedRomMatrix_def {Ma n N : ℕ} (W V : Matrix (Fin n) (Fin N) ℂ)
    (θa : Fin Ma → ℝ) (Ak : Fin Ma → Matrix (Fin n) (Fin n) ℂ) :
    hyperReducedRomMatrix W V θa Ak =
      ∑ k : Fin Ma, (θa k : ℂ) • petrovGalerkinReducedMatrix W V (Ak k) := by rfl

/-- Hyper-reduced (DEIM) reduced load vector
$\mathbf{f}_N^m(\boldsymbol{\mu}) = \sum_{k=0}^{M_f - 1} \theta_k^f(\boldsymbol{\mu})
\mathbf{f}_N^k$ assembled from precomputed reduced vectors $\mathbf{f}_N^k =
\mathbf{W}^{\mathrm{T}} \mathbf{f}_k$ (Appendix B, Eq. (21)). -/
def hyperReducedRomVector {Mf n N : ℕ} (W : Matrix (Fin n) (Fin N) ℂ)
    (θf : Fin Mf → ℝ) (fk : Fin Mf → Fin n → ℂ) : Fin N → ℂ :=
  ∑ k : Fin Mf, (θf k : ℂ) • petrovGalerkinReducedVector W (fk k)

theorem hyperReducedRomVector_def {Mf n N : ℕ} (W : Matrix (Fin n) (Fin N) ℂ)
    (θf : Fin Mf → ℝ) (fk : Fin Mf → Fin n → ℂ) :
    hyperReducedRomVector W θf fk =
      ∑ k : Fin Mf, (θf k : ℂ) • petrovGalerkinReducedVector W (fk k) := by rfl

/-- Consistency of `hyperReducedRomMatrix` with Petrov-Galerkin projection of the MDEIM
matrix surrogate $\mathbf{A}_m(\boldsymbol{\mu}) = \sum_k \theta_k^a(\boldsymbol{\mu})
\mathbf{A}_k$. -/
theorem hyperReducedRomMatrix_eq_petrovGalerkinReducedMatrix {Ma n N : ℕ}
    (W V : Matrix (Fin n) (Fin N) ℂ) (θa : Fin Ma → ℝ)
    (Ak : Fin Ma → Matrix (Fin n) (Fin n) ℂ) :
    hyperReducedRomMatrix W V θa Ak =
      petrovGalerkinReducedMatrix W V (affineParamMatrix θa Ak) :=
  (petrovGalerkinReducedMatrix_affineParam W V θa Ak).symm

/-- Consistency of `hyperReducedRomVector` with Petrov-Galerkin projection of the DEIM
load surrogate $\mathbf{f}_m(\boldsymbol{\mu}) = \sum_k \theta_k^f(\boldsymbol{\mu})
\mathbf{f}_k$. -/
theorem hyperReducedRomVector_eq_petrovGalerkinReducedVector {Mf n N : ℕ}
    (W : Matrix (Fin n) (Fin N) ℂ) (θf : Fin Mf → ℝ) (fk : Fin Mf → Fin n → ℂ) :
    hyperReducedRomVector W θf fk =
      petrovGalerkinReducedVector W (affineParamVector θf fk) :=
  (petrovGalerkinReducedVector_affineParam W θf fk).symm

/-- When the DEIM/MDEIM affine approximations coincide with $(\mathbf{A}(\boldsymbol{\mu}),
\mathbf{f}(\boldsymbol{\mu}))$, the hyper-reduced ROM (Eq. (21)) recovers the exact ROM
(Eq. (20)). -/
theorem hyperReducedRom_eq_rom_of_exact_affine {Ma Mf n N : ℕ}
    (W V : Matrix (Fin n) (Fin N) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ)
    (θa : Fin Ma → ℝ) (Ak : Fin Ma → Matrix (Fin n) (Fin n) ℂ)
    (θf : Fin Mf → ℝ) (fk : Fin Mf → Fin n → ℂ)
    (hA : affineParamMatrix θa Ak = A) (hf : affineParamVector θf fk = f) :
    hyperReducedRomMatrix W V θa Ak = petrovGalerkinReducedMatrix W V A ∧
      hyperReducedRomVector W θf fk = petrovGalerkinReducedVector W f := by
  rw [hyperReducedRomMatrix_eq_petrovGalerkinReducedMatrix,
    hyperReducedRomVector_eq_petrovGalerkinReducedVector, hA, hf]
  exact ⟨rfl, rfl⟩

/-- **Exact ROM residual identity for a hyper-reduced solution**: if $\mathbf{p}_N^m$ solves
Eq. (21) ($\mathbf{A}_N^m \mathbf{p}_N^m = \mathbf{f}_N^m$), then its residual in the unreduced
ROM (Eq. (20)) equals
$\mathbf{W}^{\mathrm{T}} ((\mathbf{A} - \mathbf{A}_m) \mathbf{V} \mathbf{p}_N^m -
(\mathbf{f} - \mathbf{f}_m))$. -/
theorem hyperReducedRom_residual_identity {Ma Mf n N : ℕ}
    (W V : Matrix (Fin n) (Fin N) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ)
    (θa : Fin Ma → ℝ) (Ak : Fin Ma → Matrix (Fin n) (Fin n) ℂ)
    (θf : Fin Mf → ℝ) (fk : Fin Mf → Fin n → ℂ) (pNm : Fin N → ℂ)
    (hhyp : hyperReducedRomMatrix W V θa Ak *ᵥ pNm = hyperReducedRomVector W θf fk) :
    petrovGalerkinReducedMatrix W V A *ᵥ pNm - petrovGalerkinReducedVector W f =
      Wᵀ *ᵥ ((A - affineParamMatrix θa Ak) *ᵥ (V *ᵥ pNm) - (f - affineParamVector θf fk)) := by
  rw [hyperReducedRomMatrix_eq_petrovGalerkinReducedMatrix,
    hyperReducedRomVector_eq_petrovGalerkinReducedVector] at hhyp
  have hsub : petrovGalerkinReducedMatrix W V A *ᵥ pNm - petrovGalerkinReducedVector W f =
      (petrovGalerkinReducedMatrix W V A *ᵥ pNm -
        petrovGalerkinReducedMatrix W V (affineParamMatrix θa Ak) *ᵥ pNm) -
      (petrovGalerkinReducedVector W f -
        petrovGalerkinReducedVector W (affineParamVector θf fk)) := by
    rw [hhyp]; abel
  rw [hsub]
  simp only [petrovGalerkinReducedMatrix_def, petrovGalerkinReducedVector_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, Matrix.sub_mulVec]

end HyperReduction

/-! ### Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete non-vacuity witness for the acoustic horn FOM, RB-ROM, and DEIM/MDEIM pipeline**:
constructs an explicit non-degenerate algebraic `Fin 2` complex linear system parameterized by the
physical wave number $k = \omega / c > 0$ at $f = 100 \in \mathcal{D}_1$ together with a `Fin 1`
Galerkin reduced basis $\mathbf{V}$, verifying $A \ne 0$, $p_{\mathrm{FOM}} \ne 0$, exact FOM and
Galerkin RB-ROM solutions, and exact DEIM/MDEIM hyper-reduction recovery. -/
theorem exists_nontrivial_acousticHorn_fom_rom_witness :
    ∃ (f : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (rhs : Fin 2 → ℂ)
      (V : Matrix (Fin 2) (Fin 1) ℂ) (pFOM : Fin 2 → ℂ) (pROM : Fin 1 → ℂ)
      (θa : Fin 2 → ℝ) (Ak : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (θf : Fin 1 → ℝ) (fk : Fin 1 → Fin 2 → ℂ),
      f ∈ hornOneParamDomain ∧
      0 < hornWaveNumber f hornSoundSpeed ∧
      A ≠ 0 ∧
      pFOM ≠ 0 ∧
      A *ᵥ pFOM = rhs ∧
      petrovGalerkinReducedMatrix V V A *ᵥ pROM = petrovGalerkinReducedVector V rhs ∧
      V *ᵥ pROM = pFOM ∧
      hyperReducedRomMatrix V V θa Ak *ᵥ pROM = hyperReducedRomVector V θf fk := by
  let f : ℝ := 100
  let k : ℝ := hornWaveNumber f hornSoundSpeed
  let A0 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 / 2 : ℂ) else 2) else 0
  let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then Complex.I else 0
  let A : Matrix (Fin 2) (Fin 2) ℂ := A0 + (k : ℂ) • A1
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let pFOM : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let pROM : Fin 1 → ℂ := fun _ ↦ 1
  let rhs : Fin 2 → ℂ := fun i ↦ if i = 0 then (1 / 2 : ℂ) + Complex.I * (k : ℂ) else 0
  let θa : Fin 2 → ℝ := ![1, k]
  let Ak : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![A0, A1]
  let θf : Fin 1 → ℝ := ![1]
  let fk : Fin 1 → Fin 2 → ℂ := ![rhs]
  have hf_mem : f ∈ hornOneParamDomain := by
    rw [hornOneParamDomain_def, Set.mem_Icc]
    constructor <;> norm_num [f]
  have hk_pos : 0 < k := by
    refine hornWaveNumber_pos (by norm_num [f]) ?_
    rw [hornSoundSpeed_def]
    norm_num
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hre := congrArg Complex.re h00
    simp [A, A0, A1] at hre
  have hp_ne : pFOM ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [pFOM] at h00
  have hfom : A *ᵥ pFOM = rhs := by
    ext i; fin_cases i <;>
      simp [A, A0, A1, pFOM, rhs, Matrix.mulVec, dotProduct, mul_comm]
  have hVp : V *ᵥ pROM = pFOM := by
    ext i; fin_cases i <;>
      simp [V, pROM, pFOM, Matrix.mulVec, dotProduct]
  have hrom : petrovGalerkinReducedMatrix V V A *ᵥ pROM = petrovGalerkinReducedVector V rhs :=
    rom_exact_of_fom_in_range V V A rhs pROM (hVp.symm ▸ hfom)
  have hA_aff : affineParamMatrix θa Ak = A := by
    rw [affineParamMatrix_def, Fin.sum_univ_two]
    simp [θa, Ak, A]
  have hf_aff : affineParamVector θf fk = rhs := by
    rw [affineParamVector_def, Fin.sum_univ_one]
    simp [θf, fk]
  have hhyp : hyperReducedRomMatrix V V θa Ak *ᵥ pROM = hyperReducedRomVector V θf fk := by
    have heq := hyperReducedRom_eq_rom_of_exact_affine V V A rhs θa Ak θf fk hA_aff hf_aff
    rw [heq.1, heq.2]
    exact hrom
  exact ⟨f, A, rhs, V, pFOM, pROM, θa, Ak, θf, fk, hf_mem, hk_pos, hA_ne, hp_ne,
    hfom, hrom, hVp, hhyp⟩

end NonVacuityWitness

end AcousticHorn

end Papers.arxiv_2102_13403
