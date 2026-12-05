module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Dual-Energy Tomography Model, Penalties, and Quadratic Program

Discrete forward model, material-separating inner-product penalty, variational formulation, and
quadratic-programming matrix structure for dual-energy X-ray tomography (`arXiv:2107.03535`).

## Main declarations

- **Block indexing & bridge**: `Papers.arxiv_2107_03535.firstBlock`,
  `Papers.arxiv_2107_03535.secondBlock`, `Papers.arxiv_2107_03535.stackBlocks`,
  `Papers.arxiv_2107_03535.dotProduct_stackBlocks`, `Papers.arxiv_2107_03535.dotProduct_eq_blocks`,
  `Papers.arxiv_2107_03535.dualEnergyBridge`, `Papers.arxiv_2107_03535.dualEnergyBridge_dotProduct`.
- **Cone & forward model**: `Papers.arxiv_2107_03535.nonnegCone`,
  `Papers.arxiv_2107_03535.convex_nonnegCone`, `Papers.arxiv_2107_03535.isClosed_nonnegCone`,
  `Papers.arxiv_2107_03535.measurementLow`, `Papers.arxiv_2107_03535.measurementHigh`,
  `Papers.arxiv_2107_03535.attenuationMatrix`, `Papers.arxiv_2107_03535.attenuationMatrix_mulVec`,
  `unifiedMeasurementEq`, `unifiedMeasurementEq_fin`.
- **Regularizers**: `Papers.arxiv_2107_03535.tikhonovPenalty`,
  `Papers.arxiv_2107_03535.tikhonovPenalty_eq_sum_sq`,
  `tikhonovPenalty_eq_norm_sq`, `tikhonovPenalty_nonneg`,
  `Papers.arxiv_2107_03535.materialSepPenalty`,
  `Papers.arxiv_2107_03535.materialSepPenalty_eq_two_mul_sum`,
  `Papers.arxiv_2107_03535.materialSepPenalty_nonneg_of_mem_nonnegCone`,
  `Papers.arxiv_2107_03535.isMinOn_zero_materialSepPenalty`,
  `Papers.arxiv_2107_03535.materialSepPenalty_eq_zero_iff_of_mem_nonnegCone`,
  `Papers.arxiv_2107_03535.isMinOn_materialSepPenalty_iff_of_mem_nonnegCone`.
- **Matrices & QP**: `Papers.arxiv_2107_03535.coeffMatrixL`, `Papers.arxiv_2107_03535.coeffMatrixH`,
  `Papers.arxiv_2107_03535.coeffMatrixF`, `Papers.arxiv_2107_03535.regKernelK`,
  `Papers.arxiv_2107_03535.swapBlock2`, `Papers.arxiv_2107_03535.swapBlockMatrix`,
  `Papers.arxiv_2107_03535.qpMatrixQ1`, `Papers.arxiv_2107_03535.qpMatrixQ2`,
  `Papers.arxiv_2107_03535.qpMatrixQ`, `Papers.arxiv_2107_03535.qpMatrixQ1_eq_transpose_mul`,
  `qpMatrixQ1_eq_kronecker`, `qpMatrixQ2_eq_kronecker`,
  `Papers.arxiv_2107_03535.qpMatrixQ_eq_kronecker`,
  `Papers.arxiv_2107_03535.qpMatrixQ_eq_kronecker_of_eq`,
  `Papers.arxiv_2107_03535.materialSepPenalty_eq_dotProduct_swapBlockMatrix`,
  `Papers.arxiv_2107_03535.ipVariationalFunctional`, `Papers.arxiv_2107_03535.qpObjective`,
  `Papers.arxiv_2107_03535.ipVariationalFunctional_eq_variational_tikhonov`,
  `Papers.arxiv_2107_03535.ipVariationalFunctional_eq_add_two_mul_qpObjective`,
  `Papers.arxiv_2107_03535.isMinOn_ipVariationalFunctional_iff_isMinOn_qpObjective`.

## Source correspondence

- Equations (1)–(3): `measurementLow`, `measurementHigh`, `attenuationMatrix`,
  `attenuationMatrix_mulVec`, `unifiedMeasurementEq`, `unifiedMeasurementEq_fin`.
- Equations (4)–(6): `nonnegCone`, `tikhonovPenalty`, `tikhonovPenalty_eq_norm_sq`,
  `materialSepPenalty`, `materialSepPenalty_nonneg_of_mem_nonnegCone`,
  `isMinOn_zero_materialSepPenalty`, `materialSepPenalty_eq_zero_iff_of_mem_nonnegCone`,
  `isMinOn_materialSepPenalty_iff_of_mem_nonnegCone`.
- Equations (15)–(16): `swapBlockMatrix`, `materialSepPenalty_eq_dotProduct_swapBlockMatrix`,
  `ipVariationalFunctional`, `ipVariationalFunctional_eq_variational_tikhonov`, `qpObjective`,
  `ipVariationalFunctional_eq_add_two_mul_qpObjective`,
  `isMinOn_ipVariationalFunctional_iff_isMinOn_qpObjective`.
- Equations (17)–(19): `qpMatrixQ1`, `qpMatrixQ2`, `qpMatrixQ`, `qpMatrixQ1_eq_transpose_mul`,
  `qpMatrixQ1_eq_kronecker`, `qpMatrixQ2_eq_kronecker`, `qpMatrixQ_eq_kronecker`,
  `qpMatrixQ_eq_kronecker_of_eq`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker

namespace Papers.arxiv_2107_03535

/-! ### Block Indexing and Vectorization Bridge -/

section BlockIndexing

variable {ι : Type*}

/-- Extracts the first material block (`index 0`) from `Fin 2 × ι → ℝ`. -/
def firstBlock (v : Fin 2 × ι → ℝ) : ι → ℝ := fun i ↦ v (0, i)
/-- Definitional unfolding lemma for `firstBlock`. -/
theorem firstBlock_def (v : Fin 2 × ι → ℝ) : firstBlock v = fun i ↦ v (0, i) := rfl
@[simp, grind =] theorem firstBlock_apply (v : Fin 2 × ι → ℝ) (i : ι) :
    firstBlock v i = v (0, i) := rfl
@[simp] theorem firstBlock_zero : firstBlock (0 : Fin 2 × ι → ℝ) = 0 := rfl

/-- Extracts the second material block (`index 1`) from `Fin 2 × ι → ℝ`. -/
def secondBlock (v : Fin 2 × ι → ℝ) : ι → ℝ := fun i ↦ v (1, i)
/-- Definitional unfolding lemma for `secondBlock`. -/
theorem secondBlock_def (v : Fin 2 × ι → ℝ) : secondBlock v = fun i ↦ v (1, i) := rfl
@[simp, grind =] theorem secondBlock_apply (v : Fin 2 × ι → ℝ) (i : ι) :
    secondBlock v i = v (1, i) := rfl
@[simp] theorem secondBlock_zero : secondBlock (0 : Fin 2 × ι → ℝ) = 0 := rfl

/-- Stacks two vectors `u, v : ι → ℝ` into `Fin 2 × ι → ℝ` with `0 ↦ u` and `1 ↦ v`. -/
def stackBlocks (u v : ι → ℝ) : Fin 2 × ι → ℝ := fun p ↦ Fin.cases u (fun _ ↦ v) p.1 p.2
/-- Definitional unfolding lemma for `stackBlocks`. -/
theorem stackBlocks_def (u v : ι → ℝ) :
    stackBlocks u v = fun p ↦ Fin.cases u (fun _ ↦ v) p.1 p.2 := rfl
@[simp, grind =]
theorem stackBlocks_zero (u v : ι → ℝ) (i : ι) : stackBlocks u v (0, i) = u i := rfl
@[simp, grind =]
theorem stackBlocks_one (u v : ι → ℝ) (i : ι) : stackBlocks u v (1, i) = v i := rfl
@[simp, grind =]
theorem firstBlock_stackBlocks (u v : ι → ℝ) : firstBlock (stackBlocks u v) = u := rfl
@[simp, grind =]
theorem secondBlock_stackBlocks (u v : ι → ℝ) : secondBlock (stackBlocks u v) = v := rfl
@[simp, grind =] theorem stackBlocks_firstBlock_secondBlock (g : Fin 2 × ι → ℝ) :
    stackBlocks (firstBlock g) (secondBlock g) = g := by ext ⟨a, i⟩; fin_cases a <;> rfl
@[simp] theorem stackBlocks_inj {u₁ u₂ v₁ v₂ : ι → ℝ} :
    stackBlocks u₁ v₁ = stackBlocks u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg firstBlock h, by simpa using congrArg secondBlock h⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
@[simp] theorem stackBlocks_zero_zero : stackBlocks (0 : ι → ℝ) 0 = 0 := by
  ext ⟨a, i⟩; fin_cases a <;> rfl
/-- Pointwise addition distributes across stacked material blocks. -/
theorem stackBlocks_add (u₁ v₁ u₂ v₂ : ι → ℝ) :
    stackBlocks u₁ v₁ + stackBlocks u₂ v₂ = stackBlocks (u₁ + u₂) (v₁ + v₂) := by
  ext ⟨a, i⟩; fin_cases a <;> rfl
/-- Pointwise subtraction distributes across stacked material blocks. -/
theorem stackBlocks_sub (u₁ v₁ u₂ v₂ : ι → ℝ) :
    stackBlocks u₁ v₁ - stackBlocks u₂ v₂ = stackBlocks (u₁ - u₂) (v₁ - v₂) := by
  ext ⟨a, i⟩; fin_cases a <;> rfl
/-- Negation distributes across stacked material blocks. -/
theorem stackBlocks_neg (u v : ι → ℝ) : -stackBlocks u v = stackBlocks (-u) (-v) := by
  ext ⟨a, i⟩; fin_cases a <;> rfl
/-- Scalar multiplication distributes across stacked material blocks. -/
theorem stackBlocks_smul (c : ℝ) (u v : ι → ℝ) :
    c • stackBlocks u v = stackBlocks (c • u) (c • v) := by ext ⟨a, i⟩; fin_cases a <;> rfl

/-- Dot product decomposition on stacked block vectors. -/
theorem dotProduct_stackBlocks [Fintype ι] (u₁ v₁ u₂ v₂ : ι → ℝ) :
    stackBlocks u₁ v₁ ⬝ᵥ stackBlocks u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Dot product decomposition on `Fin 2 × ι → ℝ` into `firstBlock` and `secondBlock`. -/
theorem dotProduct_eq_blocks [Fintype ι] (u v : Fin 2 × ι → ℝ) :
    u ⬝ᵥ v = firstBlock u ⬝ᵥ firstBlock v + secondBlock u ⬝ᵥ secondBlock v := by
  conv_lhs => rw [← stackBlocks_firstBlock_secondBlock u, ← stackBlocks_firstBlock_secondBlock v]
  exact dotProduct_stackBlocks _ _ _ _

/-- Linear equivalence bridging `Fin 2 × Fin n → ℝ` with `Fin (2 * n) → ℝ`. -/
def dualEnergyBridge (n : ℕ) : (Fin 2 × Fin n → ℝ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm
/-- Definitional unfolding lemma for `dualEnergyBridge`. -/
theorem dualEnergyBridge_def (n : ℕ) :
    dualEnergyBridge n = LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm := rfl
@[simp, grind =] theorem dualEnergyBridge_apply (n : ℕ) (v : Fin 2 × Fin n → ℝ)
    (i : Fin (2 * n)) : dualEnergyBridge n v i = v (finProdFinEquiv.symm i) := rfl
@[simp, grind =] theorem dualEnergyBridge_symm_apply (n : ℕ) (w : Fin (2 * n) → ℝ)
    (p : Fin 2 × Fin n) : (dualEnergyBridge n).symm w p = w (finProdFinEquiv p) := rfl

/-- The vectorization bridge `dualEnergyBridge` preserves the Euclidean dot product. -/
theorem dualEnergyBridge_dotProduct (n : ℕ) (u v : Fin 2 × Fin n → ℝ) :
    dualEnergyBridge n u ⬝ᵥ dualEnergyBridge n v = u ⬝ᵥ v := by
  simpa [dotProduct] using
    Equiv.sum_comp (finProdFinEquiv (m := 2) (n := n)).symm (fun p ↦ u p * v p)

end BlockIndexing

/-! ### Nonnegative Cone and Forward Measurement Model -/

section ForwardModel

/-- Entrywise nonnegative cone `{g : ι → ℝ | ∀ i, 0 ≤ g i}`. -/
def nonnegCone (ι : Type*) : Set (ι → ℝ) := {g | ∀ i, 0 ≤ g i}
/-- Definitional unfolding lemma for `nonnegCone`. -/
theorem nonnegCone_def (ι : Type*) : nonnegCone ι = {g | ∀ i, 0 ≤ g i} := rfl
@[simp, grind =] theorem mem_nonnegCone {ι : Type*} {g : ι → ℝ} :
    g ∈ nonnegCone ι ↔ ∀ i, 0 ≤ g i := Iff.rfl
/-- Zero belongs to `nonnegCone ι`. -/
theorem zero_mem_nonnegCone (ι : Type*) : (0 : ι → ℝ) ∈ nonnegCone ι := fun _ ↦ le_rfl

/-- Membership of `stackBlocks u v` in `nonnegCone` splits componentwise. -/
theorem mem_nonnegCone_stackBlocks {ι : Type*} {u v : ι → ℝ} :
    stackBlocks u v ∈ nonnegCone (Fin 2 × ι) ↔ u ∈ nonnegCone ι ∧ v ∈ nonnegCone ι := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (0, i), fun i ↦ h (1, i)⟩, fun ⟨hu, hv⟩ ⟨a, i⟩ ↦ ?_⟩
  fin_cases a <;> [exact hu i; exact hv i]

/-- The nonnegative cone `nonnegCone ι` is convex over `ℝ`. -/
theorem convex_nonnegCone (ι : Type*) : Convex ℝ (nonnegCone ι) := fun _ hx _ hy _ _ ha hb _ i ↦
  add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The nonnegative cone `nonnegCone ι` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_nonnegCone (ι : Type*) : IsClosed (nonnegCone ι) := by
  have h_eq : nonnegCone ι = ⋂ i : ι, {g : ι → ℝ | 0 ≤ g i} := by ext g; simp
  rw [h_eq]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

variable {ιM ιN : Type*}

/-- Low-energy forward measurement `c₁₁ • (AL *ᵥ g⁽¹⁾) + c₁₂ • (AL *ᵥ g⁽²⁾)`. -/
def measurementLow [Fintype ιN] (c₁₁ c₁₂ : ℝ) (AL : Matrix ιM ιN ℝ) (g : Fin 2 × ιN → ℝ) :
    ιM → ℝ :=
  c₁₁ • (AL *ᵥ firstBlock g) + c₁₂ • (AL *ᵥ secondBlock g)
/-- Definitional unfolding lemma for `measurementLow`. -/
theorem measurementLow_def [Fintype ιN] (c₁₁ c₁₂ : ℝ) (AL : Matrix ιM ιN ℝ)
    (g : Fin 2 × ιN → ℝ) :
    measurementLow c₁₁ c₁₂ AL g = c₁₁ • (AL *ᵥ firstBlock g) + c₁₂ • (AL *ᵥ secondBlock g) := rfl
@[simp, grind =] theorem measurementLow_apply [Fintype ιN] (c₁₁ c₁₂ : ℝ) (AL : Matrix ιM ιN ℝ)
    (g : Fin 2 × ιN → ℝ) (i : ιM) : measurementLow c₁₁ c₁₂ AL g i =
      c₁₁ * (AL *ᵥ firstBlock g) i + c₁₂ * (AL *ᵥ secondBlock g) i := rfl

/-- High-energy forward measurement `c₂₁ • (AH *ᵥ g⁽¹⁾) + c₂₂ • (AH *ᵥ g⁽²⁾)`. -/
def measurementHigh [Fintype ιN] (c₂₁ c₂₂ : ℝ) (AH : Matrix ιM ιN ℝ) (g : Fin 2 × ιN → ℝ) :
    ιM → ℝ :=
  c₂₁ • (AH *ᵥ firstBlock g) + c₂₂ • (AH *ᵥ secondBlock g)
/-- Definitional unfolding lemma for `measurementHigh`. -/
theorem measurementHigh_def [Fintype ιN] (c₂₁ c₂₂ : ℝ) (AH : Matrix ιM ιN ℝ)
    (g : Fin 2 × ιN → ℝ) :
    measurementHigh c₂₁ c₂₂ AH g = c₂₁ • (AH *ᵥ firstBlock g) + c₂₂ • (AH *ᵥ secondBlock g) := rfl
@[simp, grind =] theorem measurementHigh_apply [Fintype ιN] (c₂₁ c₂₂ : ℝ) (AH : Matrix ιM ιN ℝ)
    (g : Fin 2 × ιN → ℝ) (i : ιM) : measurementHigh c₂₁ c₂₂ AH g i =
      c₂₁ * (AH *ᵥ firstBlock g) i + c₂₂ * (AH *ᵥ secondBlock g) i := rfl

/-- Unified `2 × 2` block forward operator `[[c₁₁ • AL, c₁₂ • AL], [c₂₁ • AH, c₂₂ • AH]]`. -/
def attenuationMatrix (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    Matrix (Fin 2 × ιM) (Fin 2 × ιN) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦
    Fin.cases (Fin.cases (c₁₁ * AL i j) (fun _ ↦ c₁₂ * AL i j) b)
      (fun _ ↦ Fin.cases (c₂₁ * AH i j) (fun _ ↦ c₂₂ * AH i j) b) a
/-- Definitional unfolding lemma for `attenuationMatrix`. -/
theorem attenuationMatrix_def (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH = Matrix.of fun (a, i) (b, j) ↦
      Fin.cases (Fin.cases (c₁₁ * AL i j) (fun _ ↦ c₁₂ * AL i j) b)
        (fun _ ↦ Fin.cases (c₂₁ * AH i j) (fun _ ↦ c₂₂ * AH i j) b) a := rfl
@[simp, grind =] theorem attenuationMatrix_apply_zero_zero (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i : ιM) (j : ιN) :
    attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH (0, i) (0, j) = c₁₁ * AL i j := rfl
@[simp, grind =] theorem attenuationMatrix_apply_zero_one (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i : ιM) (j : ιN) :
    attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH (0, i) (1, j) = c₁₂ * AL i j := rfl
@[simp, grind =] theorem attenuationMatrix_apply_one_zero (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i : ιM) (j : ιN) :
    attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH (1, i) (0, j) = c₂₁ * AH i j := rfl
@[simp, grind =] theorem attenuationMatrix_apply_one_one (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i : ιM) (j : ιN) :
    attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH (1, i) (1, j) = c₂₂ * AH i j := rfl

/-- Action of `attenuationMatrix` on `g` stacks `measurementLow` and `measurementHigh`. -/
theorem attenuationMatrix_mulVec [Fintype ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ)
    (g : Fin 2 × ιN → ℝ) : attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g =
      stackBlocks (measurementLow c₁₁ c₁₂ AL g) (measurementHigh c₂₁ c₂₂ AH g) := by
  ext ⟨a, i⟩
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
      mul_assoc]

/-- Equivalence between `stackBlocks mL mH = 𝒜 *ᵥ g` and the two measurement equations. -/
theorem unifiedMeasurementEq [Fintype ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ)
    (mL mH : ιM → ℝ) (g : Fin 2 × ιN → ℝ) :
    stackBlocks mL mH = attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g ↔
      mL = measurementLow c₁₁ c₁₂ AL g ∧ mH = measurementHigh c₂₁ c₂₂ AH g := by
  rw [attenuationMatrix_mulVec, stackBlocks_inj]

/-- Compatibility of `attenuationMatrix` multiplication with `finProdFinEquiv` reindexing. -/
theorem reindex_attenuationMatrix_mulVec {m n : ℕ} (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix (Fin m) (Fin n) ℝ) (g : Fin 2 × Fin n → ℝ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH) *ᵥ dualEnergyBridge n g =
      dualEnergyBridge m (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    dualEnergyBridge_apply]
  exact Equiv.sum_comp (finProdFinEquiv (m := 2) (n := n)).symm
    (fun p ↦ attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH (finProdFinEquiv.symm i) p * g p)

/-- Equivalence between the `Fin`-reindexed unified linear system and the two measurement
equations. -/
theorem unifiedMeasurementEq_fin {m n : ℕ} (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix (Fin m) (Fin n) ℝ) (mL mH : Fin m → ℝ) (g : Fin 2 × Fin n → ℝ) :
    dualEnergyBridge m (stackBlocks mL mH) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH) *ᵥ dualEnergyBridge n g ↔
      mL = measurementLow c₁₁ c₁₂ AL g ∧ mH = measurementHigh c₂₁ c₂₂ AH g := by
  rw [reindex_attenuationMatrix_mulVec, (dualEnergyBridge m).injective.eq_iff, unifiedMeasurementEq]

end ForwardModel

/-! ### Regularizers and Pointwise Material Separation -/

section Regularizers

/-- Tikhonov `ℓ²`-squared penalty `g ⬝ᵥ g`. -/
def tikhonovPenalty {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ := g ⬝ᵥ g
/-- Definitional unfolding lemma for `tikhonovPenalty`. -/
theorem tikhonovPenalty_def {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    tikhonovPenalty g = g ⬝ᵥ g := rfl
@[simp] theorem tikhonovPenalty_zero {ι : Type*} [Fintype ι] :
    tikhonovPenalty (0 : ι → ℝ) = 0 := by simp [tikhonovPenalty]

/-- Sum-of-squares expansion of `tikhonovPenalty`. -/
theorem tikhonovPenalty_eq_sum_sq {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    tikhonovPenalty g = ∑ i, (g i) ^ 2 := by simp [tikhonovPenalty, dotProduct, sq]

/-- Identification of `tikhonovPenalty g` with squared Euclidean norm `‖WithLp.toLp 2 g‖ ^ 2`. -/
theorem tikhonovPenalty_eq_norm_sq {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    tikhonovPenalty g = ‖WithLp.toLp 2 g‖ ^ 2 := by
  rw [tikhonovPenalty_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]

/-- Nonnegativity of `tikhonovPenalty`. -/
theorem tikhonovPenalty_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) : 0 ≤ tikhonovPenalty g := by
  rw [tikhonovPenalty_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable {ιN : Type*} [Fintype ιN]

/-- Material-separating inner-product penalty `2 * (firstBlock g ⬝ᵥ secondBlock g)`. -/
def materialSepPenalty (g : Fin 2 × ιN → ℝ) : ℝ := 2 * (firstBlock g ⬝ᵥ secondBlock g)
/-- Definitional unfolding lemma for `materialSepPenalty`. -/
theorem materialSepPenalty_def (g : Fin 2 × ιN → ℝ) :
    materialSepPenalty g = 2 * (firstBlock g ⬝ᵥ secondBlock g) := rfl
@[simp] theorem materialSepPenalty_zero :
    materialSepPenalty (0 : Fin 2 × ιN → ℝ) = 0 := by simp [materialSepPenalty]

/-- Coordinate sum representation of `materialSepPenalty`. -/
theorem materialSepPenalty_eq_two_mul_sum (g : Fin 2 × ιN → ℝ) :
    materialSepPenalty g = 2 * ∑ i, firstBlock g i * secondBlock g i := rfl

/-- On `nonnegCone (Fin 2 × ιN)`, `materialSepPenalty` is nonnegative. -/
theorem materialSepPenalty_nonneg_of_mem_nonnegCone {g : Fin 2 × ιN → ℝ}
    (hg : g ∈ nonnegCone (Fin 2 × ιN)) : 0 ≤ materialSepPenalty g := by
  rw [materialSepPenalty_eq_two_mul_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg (0, i)) (hg (1, i)))

/-- Zero minimizes `materialSepPenalty` over `nonnegCone (Fin 2 × ιN)`. -/
theorem isMinOn_zero_materialSepPenalty :
    IsMinOn materialSepPenalty (nonnegCone (Fin 2 × ιN)) 0 := fun _ hg ↦ by
  rw [materialSepPenalty_zero]; exact materialSepPenalty_nonneg_of_mem_nonnegCone hg

/-- On `nonnegCone`, `materialSepPenalty g = 0` iff at every pixel at least one component
vanishes. -/
theorem materialSepPenalty_eq_zero_iff_of_mem_nonnegCone {g : Fin 2 × ιN → ℝ}
    (hg : g ∈ nonnegCone (Fin 2 × ιN)) :
    materialSepPenalty g = 0 ↔ ∀ i, firstBlock g i = 0 ∨ secondBlock g i = 0 := by
  rw [materialSepPenalty_eq_two_mul_sum, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, firstBlock_apply, secondBlock_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hg (0, i)) (hg (1, i))]
  simp [mul_eq_zero]

/-- A nonnegative `g` minimizes `materialSepPenalty` on `nonnegCone` iff at every pixel at least
one component vanishes. -/
theorem isMinOn_materialSepPenalty_iff_of_mem_nonnegCone {g : Fin 2 × ιN → ℝ}
    (hg : g ∈ nonnegCone (Fin 2 × ιN)) :
    IsMinOn materialSepPenalty (nonnegCone (Fin 2 × ιN)) g ↔
      ∀ i, firstBlock g i = 0 ∨ secondBlock g i = 0 := by
  rw [← materialSepPenalty_eq_zero_iff_of_mem_nonnegCone hg]
  refine ⟨fun hmin ↦ ?_, fun h0 x hx ↦ ?_⟩
  · have hle : materialSepPenalty g ≤ materialSepPenalty 0 := hmin (zero_mem_nonnegCone _)
    rw [materialSepPenalty_zero] at hle
    exact le_antisymm hle (materialSepPenalty_nonneg_of_mem_nonnegCone hg)
  · rw [h0]; exact materialSepPenalty_nonneg_of_mem_nonnegCone hx

end Regularizers

/-! ### Block Matrices, Kronecker Structure, and Variational/QP Equivalence -/

section QuadraticProgram

/-- Low-energy `2 × 2` attenuation outer-product matrix `[[c₁₁², c₁₁ c₁₂], [c₁₁ c₁₂, c₁₂²]]`. -/
def coeffMatrixL (c₁₁ c₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases c₁₁ (fun _ ↦ c₁₂) i * Fin.cases c₁₁ (fun _ ↦ c₁₂) j
/-- Definitional unfolding lemma for `coeffMatrixL`. -/
theorem coeffMatrixL_def (c₁₁ c₁₂ : ℝ) : coeffMatrixL c₁₁ c₁₂ =
    Matrix.of fun i j ↦ Fin.cases c₁₁ (fun _ ↦ c₁₂) i * Fin.cases c₁₁ (fun _ ↦ c₁₂) j := rfl
@[simp] theorem coeffMatrixL_apply_zero_zero (c₁₁ c₁₂ : ℝ) :
    coeffMatrixL c₁₁ c₁₂ 0 0 = c₁₁ ^ 2 := (sq c₁₁).symm
@[simp] theorem coeffMatrixL_apply_zero_one (c₁₁ c₁₂ : ℝ) :
    coeffMatrixL c₁₁ c₁₂ 0 1 = c₁₁ * c₁₂ := rfl
@[simp] theorem coeffMatrixL_apply_one_zero (c₁₁ c₁₂ : ℝ) :
    coeffMatrixL c₁₁ c₁₂ 1 0 = c₁₁ * c₁₂ := mul_comm c₁₂ c₁₁
@[simp] theorem coeffMatrixL_apply_one_one (c₁₁ c₁₂ : ℝ) :
    coeffMatrixL c₁₁ c₁₂ 1 1 = c₁₂ ^ 2 := (sq c₁₂).symm
/-- Symmetry of `coeffMatrixL`. -/
theorem isSymm_coeffMatrixL (c₁₁ c₁₂ : ℝ) : (coeffMatrixL c₁₁ c₁₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- High-energy `2 × 2` attenuation outer-product matrix `[[c₂₁², c₂₁ c₂₂], [c₂₁ c₂₂, c₂₂²]]`. -/
def coeffMatrixH (c₂₁ c₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases c₂₁ (fun _ ↦ c₂₂) i * Fin.cases c₂₁ (fun _ ↦ c₂₂) j
/-- Definitional unfolding lemma for `coeffMatrixH`. -/
theorem coeffMatrixH_def (c₂₁ c₂₂ : ℝ) : coeffMatrixH c₂₁ c₂₂ =
    Matrix.of fun i j ↦ Fin.cases c₂₁ (fun _ ↦ c₂₂) i * Fin.cases c₂₁ (fun _ ↦ c₂₂) j := rfl
@[simp] theorem coeffMatrixH_apply_zero_zero (c₂₁ c₂₂ : ℝ) :
    coeffMatrixH c₂₁ c₂₂ 0 0 = c₂₁ ^ 2 := (sq c₂₁).symm
@[simp] theorem coeffMatrixH_apply_zero_one (c₂₁ c₂₂ : ℝ) :
    coeffMatrixH c₂₁ c₂₂ 0 1 = c₂₁ * c₂₂ := rfl
@[simp] theorem coeffMatrixH_apply_one_zero (c₂₁ c₂₂ : ℝ) :
    coeffMatrixH c₂₁ c₂₂ 1 0 = c₂₁ * c₂₂ := mul_comm c₂₂ c₂₁
@[simp] theorem coeffMatrixH_apply_one_one (c₂₁ c₂₂ : ℝ) :
    coeffMatrixH c₂₁ c₂₂ 1 1 = c₂₂ ^ 2 := (sq c₂₂).symm
/-- Symmetry of `coeffMatrixH`. -/
theorem isSymm_coeffMatrixH (c₂₁ c₂₂ : ℝ) : (coeffMatrixH c₂₁ c₂₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Combined `2 × 2` attenuation matrix `F = coeffMatrixL c₁₁ c₁₂ + coeffMatrixH c₂₁ c₂₂`. -/
def coeffMatrixF (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  coeffMatrixL c₁₁ c₁₂ + coeffMatrixH c₂₁ c₂₂
/-- Definitional unfolding lemma for `coeffMatrixF`. -/
theorem coeffMatrixF_def (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ = coeffMatrixL c₁₁ c₁₂ + coeffMatrixH c₂₁ c₂₂ := rfl
@[simp] theorem coeffMatrixF_apply_zero_zero (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ 0 0 = c₁₁ ^ 2 + c₂₁ ^ 2 := by simp [coeffMatrixF]
@[simp] theorem coeffMatrixF_apply_zero_one (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ 0 1 = c₁₁ * c₁₂ + c₂₁ * c₂₂ := by simp [coeffMatrixF]
@[simp] theorem coeffMatrixF_apply_one_zero (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ 1 0 = c₁₁ * c₁₂ + c₂₁ * c₂₂ := by simp [coeffMatrixF]
@[simp] theorem coeffMatrixF_apply_one_one (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ 1 1 = c₁₂ ^ 2 + c₂₂ ^ 2 := by simp [coeffMatrixF]
/-- Symmetry of `coeffMatrixF`. -/
theorem isSymm_coeffMatrixF (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) : (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).IsSymm :=
  (isSymm_coeffMatrixL c₁₁ c₁₂).add (isSymm_coeffMatrixH c₂₁ c₂₂)
/-- Hermitianness of `coeffMatrixF`. -/
theorem isHermitian_coeffMatrixF (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) :
    (coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂).IsHermitian := isSymm_coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂

/-- Regularization `2 × 2` kernel matrix `K = [[α, β], [β, α]]`. -/
def regKernelK (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases α (fun _ ↦ β) j) (fun _ ↦ Fin.cases β (fun _ ↦ α) j) i
/-- Definitional unfolding lemma for `regKernelK`. -/
theorem regKernelK_def (α β : ℝ) : regKernelK α β = Matrix.of fun i j ↦
    Fin.cases (Fin.cases α (fun _ ↦ β) j) (fun _ ↦ Fin.cases β (fun _ ↦ α) j) i := rfl
@[simp] theorem regKernelK_apply_zero_zero (α β : ℝ) : regKernelK α β 0 0 = α := rfl
@[simp] theorem regKernelK_apply_zero_one (α β : ℝ) : regKernelK α β 0 1 = β := rfl
@[simp] theorem regKernelK_apply_one_zero (α β : ℝ) : regKernelK α β 1 0 = β := rfl
@[simp] theorem regKernelK_apply_one_one (α β : ℝ) : regKernelK α β 1 1 = α := rfl
/-- Symmetry of `regKernelK`. -/
theorem isSymm_regKernelK (α β : ℝ) : (regKernelK α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Hermitianness of `regKernelK`. -/
theorem isHermitian_regKernelK (α β : ℝ) : (regKernelK α β).IsHermitian := isSymm_regKernelK α β

/-- `2 × 2` off-diagonal swap matrix `[[0, 1], [1, 0]]`. -/
def swapBlock2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) j) (fun _ ↦ Fin.cases 1 (fun _ ↦ 0) j) i
/-- Definitional unfolding lemma for `swapBlock2`. -/
theorem swapBlock2_def : swapBlock2 = Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) j) (fun _ ↦ Fin.cases 1 (fun _ ↦ 0) j) i := rfl
@[simp] theorem swapBlock2_apply_zero_zero : swapBlock2 0 0 = 0 := rfl
@[simp] theorem swapBlock2_apply_zero_one : swapBlock2 0 1 = 1 := rfl
@[simp] theorem swapBlock2_apply_one_zero : swapBlock2 1 0 = 1 := rfl
@[simp] theorem swapBlock2_apply_one_one : swapBlock2 1 1 = 0 := rfl
/-- Symmetry of `swapBlock2`. -/
theorem isSymm_swapBlock2 : swapBlock2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decomposition `regKernelK α β = α • 1 + β • swapBlock2`. -/
theorem regKernelK_eq_smul_one_add (α β : ℝ) :
    regKernelK α β = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • swapBlock2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Block swap matrix `L = swapBlock2 ⊗ₖ 1` of size `(Fin 2 × ιN) × (Fin 2 × ιN)`. -/
def swapBlockMatrix (ιN : Type*) [DecidableEq ιN] : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  swapBlock2 ⊗ₖ (1 : Matrix ιN ιN ℝ)
/-- Definitional unfolding lemma for `swapBlockMatrix`. -/
theorem swapBlockMatrix_def (ιN : Type*) [DecidableEq ιN] :
    swapBlockMatrix ιN = swapBlock2 ⊗ₖ (1 : Matrix ιN ιN ℝ) := rfl
@[simp] theorem swapBlockMatrix_apply_zero_zero (ιN : Type*) [DecidableEq ιN] (i j : ιN) :
    swapBlockMatrix ιN (0, i) (0, j) = 0 := by simp [swapBlockMatrix]
@[simp] theorem swapBlockMatrix_apply_zero_one (ιN : Type*) [DecidableEq ιN] (i j : ιN) :
    swapBlockMatrix ιN (0, i) (1, j) = if i = j then 1 else 0 := by
  simp [swapBlockMatrix, Matrix.one_apply]
@[simp] theorem swapBlockMatrix_apply_one_zero (ιN : Type*) [DecidableEq ιN] (i j : ιN) :
    swapBlockMatrix ιN (1, i) (0, j) = if i = j then 1 else 0 := by
  simp [swapBlockMatrix, Matrix.one_apply]
@[simp] theorem swapBlockMatrix_apply_one_one (ιN : Type*) [DecidableEq ιN] (i j : ιN) :
    swapBlockMatrix ιN (1, i) (1, j) = 0 := by simp [swapBlockMatrix]
/-- Symmetry of `swapBlockMatrix`. -/
theorem isSymm_swapBlockMatrix (ιN : Type*) [DecidableEq ιN] : (swapBlockMatrix ιN).IsSymm := by
  rw [Matrix.IsSymm, swapBlockMatrix_def, ← Matrix.kroneckerMap_transpose, isSymm_swapBlock2.eq,
    Matrix.transpose_one]

/-- Multiplying `swapBlockMatrix ιN` by `g` swaps the two material blocks. -/
theorem swapBlockMatrix_mulVec {ιN : Type*} [Fintype ιN] [DecidableEq ιN] (g : Fin 2 × ιN → ℝ) :
    swapBlockMatrix ιN *ᵥ g = stackBlocks (secondBlock g) (firstBlock g) := by
  ext ⟨a, i⟩
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Quadratic-form identity `materialSepPenalty g = g ⬝ᵥ (swapBlockMatrix ιN *ᵥ g)`. -/
theorem materialSepPenalty_eq_dotProduct_swapBlockMatrix {ιN : Type*} [Fintype ιN]
    [DecidableEq ιN] (g : Fin 2 × ιN → ℝ) :
    materialSepPenalty g = g ⬝ᵥ (swapBlockMatrix ιN *ᵥ g) := by
  rw [swapBlockMatrix_mulVec, dotProduct_eq_blocks, firstBlock_stackBlocks,
    secondBlock_stackBlocks, dotProduct_comm (secondBlock g) (firstBlock g),
    materialSepPenalty_def]; ring

variable {ιM ιN : Type*}

/-- Data-fidelity Hessian block matrix `Q₁`. -/
def qpMatrixQ1 [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦
    Fin.cases (Fin.cases (c₁₁ ^ 2 * (ALᵀ * AL) i j + c₂₁ ^ 2 * (AHᵀ * AH) i j)
        (fun _ ↦ c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j) b)
      (fun _ ↦ Fin.cases (c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j)
        (fun _ ↦ c₁₂ ^ 2 * (ALᵀ * AL) i j + c₂₂ ^ 2 * (AHᵀ * AH) i j) b) a
/-- Definitional unfolding lemma for `qpMatrixQ1`. -/
theorem qpMatrixQ1_def [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH = Matrix.of fun (a, i) (b, j) ↦
      Fin.cases (Fin.cases (c₁₁ ^ 2 * (ALᵀ * AL) i j + c₂₁ ^ 2 * (AHᵀ * AH) i j)
          (fun _ ↦ c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j) b)
        (fun _ ↦ Fin.cases (c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j)
          (fun _ ↦ c₁₂ ^ 2 * (ALᵀ * AL) i j + c₂₂ ^ 2 * (AHᵀ * AH) i j) b) a := rfl
@[simp] theorem qpMatrixQ1_apply_zero_zero [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i j : ιN) : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH (0, i) (0, j) =
      c₁₁ ^ 2 * (ALᵀ * AL) i j + c₂₁ ^ 2 * (AHᵀ * AH) i j := rfl
@[simp] theorem qpMatrixQ1_apply_zero_one [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i j : ιN) : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH (0, i) (1, j) =
      c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j := rfl
@[simp] theorem qpMatrixQ1_apply_one_zero [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i j : ιN) : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH (1, i) (0, j) =
      c₁₁ * c₁₂ * (ALᵀ * AL) i j + c₂₁ * c₂₂ * (AHᵀ * AH) i j := rfl
@[simp] theorem qpMatrixQ1_apply_one_one [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i j : ιN) : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH (1, i) (1, j) =
      c₁₂ ^ 2 * (ALᵀ * AL) i j + c₂₂ ^ 2 * (AHᵀ * AH) i j := rfl

private lemma sum_block_mul [Fintype ιM] (u₁ u₂ v₁ v₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (i j : ιN) :
    u₁ * u₂ * (ALᵀ * AL) i j + v₁ * v₂ * (AHᵀ * AH) i j =
      ∑ k, (u₁ * AL k i) * (u₂ * AL k j) + ∑ k, (v₁ * AH k i) * (v₂ * AH k j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Identification `Q₁ = 𝒜ᵀ * 𝒜`. -/
theorem qpMatrixQ1_eq_transpose_mul [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) : qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH =
      (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH)ᵀ * attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  revert a b; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor
  · rw [qpMatrixQ1_apply_zero_zero, sq c₁₁, sq c₂₁]; exact sum_block_mul _ _ _ _ AL AH i j
  · rw [qpMatrixQ1_apply_zero_one]; exact sum_block_mul c₁₁ c₁₂ c₂₁ c₂₂ AL AH i j
  · rw [qpMatrixQ1_apply_one_zero, mul_comm c₁₁ c₁₂, mul_comm c₂₁ c₂₂]
    exact sum_block_mul c₁₂ c₁₁ c₂₂ c₂₁ AL AH i j
  · rw [qpMatrixQ1_apply_one_one, sq c₁₂, sq c₂₂]; exact sum_block_mul _ _ _ _ AL AH i j

/-- Kronecker decomposition `Q₁ = coeffMatrixL ⊗ₖ (ALᵀ * AL) + coeffMatrixH ⊗ₖ (AHᵀ * AH)`. -/
theorem qpMatrixQ1_eq_kronecker [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH =
      coeffMatrixL c₁₁ c₁₂ ⊗ₖ (ALᵀ * AL) + coeffMatrixH c₂₁ c₂₂ ⊗ₖ (AHᵀ * AH) := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp

/-- Symmetry of `qpMatrixQ1`. -/
theorem isSymm_qpMatrixQ1 [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH).IsSymm := by
  rw [Matrix.IsSymm, qpMatrixQ1_eq_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Hermitianness of `qpMatrixQ1`. -/
theorem isHermitian_qpMatrixQ1 [Fintype ιM] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) :
    (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH).IsHermitian := isSymm_qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH

/-- Regularization Hessian block matrix `Q₂ = [[α I, β I], [β I, α I]]`. -/
def qpMatrixQ2 (ιN : Type*) [DecidableEq ιN] (α β : ℝ) : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦
    if a = b then (if i = j then α else 0) else (if i = j then β else 0)
/-- Definitional unfolding lemma for `qpMatrixQ2`. -/
theorem qpMatrixQ2_def (ιN : Type*) [DecidableEq ιN] (α β : ℝ) :
    qpMatrixQ2 ιN α β = Matrix.of fun (a, i) (b, j) ↦
      if a = b then (if i = j then α else 0) else (if i = j then β else 0) := rfl
@[simp] theorem qpMatrixQ2_apply_zero_zero (ιN : Type*) [DecidableEq ιN] (α β : ℝ) (i j : ιN) :
    qpMatrixQ2 ιN α β (0, i) (0, j) = if i = j then α else 0 := by simp [qpMatrixQ2]
@[simp] theorem qpMatrixQ2_apply_zero_one (ιN : Type*) [DecidableEq ιN] (α β : ℝ) (i j : ιN) :
    qpMatrixQ2 ιN α β (0, i) (1, j) = if i = j then β else 0 := by simp [qpMatrixQ2]
@[simp] theorem qpMatrixQ2_apply_one_zero (ιN : Type*) [DecidableEq ιN] (α β : ℝ) (i j : ιN) :
    qpMatrixQ2 ιN α β (1, i) (0, j) = if i = j then β else 0 := by simp [qpMatrixQ2]
@[simp] theorem qpMatrixQ2_apply_one_one (ιN : Type*) [DecidableEq ιN] (α β : ℝ) (i j : ιN) :
    qpMatrixQ2 ιN α β (1, i) (1, j) = if i = j then α else 0 := by simp [qpMatrixQ2]

/-- Kronecker decomposition `Q₂ = regKernelK α β ⊗ₖ 1`. -/
theorem qpMatrixQ2_eq_kronecker (ιN : Type*) [DecidableEq ιN] (α β : ℝ) :
    qpMatrixQ2 ιN α β = regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply, mul_ite]

/-- Decomposition `qpMatrixQ2 ιN α β = α • 1 + β • swapBlockMatrix ιN`. -/
theorem qpMatrixQ2_eq_smul_one_add (ιN : Type*) [DecidableEq ιN] (α β : ℝ) :
    qpMatrixQ2 ιN α β = α • (1 : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ) + β • swapBlockMatrix ιN := by
  rw [qpMatrixQ2_eq_kronecker, regKernelK_eq_smul_one_add, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one, swapBlockMatrix_def]

/-- Symmetry of `qpMatrixQ2`. -/
theorem isSymm_qpMatrixQ2 (ιN : Type*) [DecidableEq ιN] (α β : ℝ) :
    (qpMatrixQ2 ιN α β).IsSymm := by ext ⟨a, i⟩ ⟨b, j⟩; simp [qpMatrixQ2, eq_comm]
/-- Hermitianness of `qpMatrixQ2`. -/
theorem isHermitian_qpMatrixQ2 (ιN : Type*) [DecidableEq ιN] (α β : ℝ) :
    (qpMatrixQ2 ιN α β).IsHermitian := isSymm_qpMatrixQ2 ιN α β

/-- Full quadratic-program Hessian matrix `Q = Q₁ + Q₂`. -/
def qpMatrixQ [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH + qpMatrixQ2 ιN α β
/-- Definitional unfolding lemma for `qpMatrixQ`. -/
theorem qpMatrixQ_def [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) : qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β =
      qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH + qpMatrixQ2 ιN α β := rfl

/-- Exact Kronecker decomposition of `qpMatrixQ`. -/
theorem qpMatrixQ_eq_kronecker [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) : qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β =
      coeffMatrixL c₁₁ c₁₂ ⊗ₖ (ALᵀ * AL) + coeffMatrixH c₂₁ c₂₂ ⊗ₖ (AHᵀ * AH) +
        regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) := by
  rw [qpMatrixQ_def, qpMatrixQ1_eq_kronecker, qpMatrixQ2_eq_kronecker]

/-- Simplified Kronecker decomposition of `qpMatrixQ` when `AL = AH`. -/
theorem qpMatrixQ_eq_kronecker_of_eq [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    {AL AH : Matrix ιM ιN ℝ} (hA : AL = AH) (α β : ℝ) :
    qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β =
      coeffMatrixF c₁₁ c₁₂ c₂₁ c₂₂ ⊗ₖ (ALᵀ * AL) + regKernelK α β ⊗ₖ (1 : Matrix ιN ιN ℝ) := by
  subst hA; rw [qpMatrixQ_eq_kronecker, coeffMatrixF_def, Matrix.add_kronecker]

/-- Symmetry of `qpMatrixQ`. -/
theorem isSymm_qpMatrixQ [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) : (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).IsSymm :=
  (isSymm_qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH).add (isSymm_qpMatrixQ2 ιN α β)
/-- Hermitianness of `qpMatrixQ`. -/
theorem isHermitian_qpMatrixQ [Fintype ιM] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (α β : ℝ) :
    (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β).IsHermitian :=
  isSymm_qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β

/-- Discrete inner-product variational objective
`(m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) + α * tikhonovPenalty g + β * materialSepPenalty g`. -/
def ipVariationalFunctional [Fintype ιM] [Fintype ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ) (α β : ℝ) (g : Fin 2 × ιN → ℝ) : ℝ :=
  let 𝒜 := attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH
  (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) + α * tikhonovPenalty g + β * materialSepPenalty g
/-- Definitional unfolding lemma for `ipVariationalFunctional`. -/
theorem ipVariationalFunctional_def [Fintype ιM] [Fintype ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ) (α β : ℝ) (g : Fin 2 × ιN → ℝ) :
    ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β g =
      (m - attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) ⬝ᵥ
          (m - attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) +
        α * tikhonovPenalty g + β * materialSepPenalty g := rfl

/-- Equivalence of `ipVariationalFunctional` with norm-squared plus `swapBlockMatrix` form. -/
theorem ipVariationalFunctional_eq_variational_tikhonov [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    (α β : ℝ) (g : Fin 2 × ιN → ℝ) : ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β g =
      ‖WithLp.toLp 2 (m - attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g)‖ ^ 2 +
        α * ‖WithLp.toLp 2 g‖ ^ 2 + β * (g ⬝ᵥ (swapBlockMatrix ιN *ᵥ g)) := by
  rw [ipVariationalFunctional_def, ← tikhonovPenalty_def, tikhonovPenalty_eq_norm_sq,
    tikhonovPenalty_eq_norm_sq, materialSepPenalty_eq_dotProduct_swapBlockMatrix]

/-- Quadratic program objective `-(m ⬝ᵥ (𝒜 *ᵥ g)) + (1 / 2) * (g ⬝ᵥ (Q *ᵥ g))`. -/
def qpObjective [Fintype ιM] [Fintype ιN] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ) (α β : ℝ) (g : Fin 2 × ιN → ℝ) : ℝ :=
  -(m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g)) +
    (1 / 2 : ℝ) * (g ⬝ᵥ (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β *ᵥ g))
/-- Definitional unfolding lemma for `qpObjective`. -/
theorem qpObjective_def [Fintype ιM] [Fintype ιN] [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ)
    (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ) (α β : ℝ) (g : Fin 2 × ιN → ℝ) :
    qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β g =
      -(m ⬝ᵥ (attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g)) +
        (1 / 2 : ℝ) * (g ⬝ᵥ (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β *ᵥ g)) := rfl

/-- Exact affine identity relating `ipVariationalFunctional` and `qpObjective`. -/
theorem ipVariationalFunctional_eq_add_two_mul_qpObjective [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    (α β : ℝ) (g : Fin 2 × ιN → ℝ) : ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β g =
      m ⬝ᵥ m + 2 * qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β g := by
  set 𝒜 := attenuationMatrix c₁₁ c₁₂ c₂₁ c₂₂ AL AH
  have hQ1 : (𝒜 *ᵥ g) ⬝ᵥ (𝒜 *ᵥ g) = g ⬝ᵥ (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) := by
    rw [qpMatrixQ1_eq_transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      dotProduct_comm g, Matrix.dotProduct_mulVec]
  have hQ2 : α * tikhonovPenalty g + β * materialSepPenalty g = g ⬝ᵥ (qpMatrixQ2 ιN α β *ᵥ g) := by
    rw [tikhonovPenalty_def, materialSepPenalty_eq_dotProduct_swapBlockMatrix,
      qpMatrixQ2_eq_smul_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hQ : g ⬝ᵥ (qpMatrixQ1 c₁₁ c₁₂ c₂₁ c₂₂ AL AH *ᵥ g) + g ⬝ᵥ (qpMatrixQ2 ιN α β *ᵥ g) =
      g ⬝ᵥ (qpMatrixQ c₁₁ c₁₂ c₂₁ c₂₂ AL AH α β *ᵥ g) := by
    rw [qpMatrixQ_def, Matrix.add_mulVec, dotProduct_add]
  have hdata : (m - 𝒜 *ᵥ g) ⬝ᵥ (m - 𝒜 *ᵥ g) =
      m ⬝ᵥ m - 2 * (m ⬝ᵥ (𝒜 *ᵥ g)) + (𝒜 *ᵥ g) ⬝ᵥ (𝒜 *ᵥ g) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (𝒜 *ᵥ g) m]; ring
  rw [ipVariationalFunctional_def, qpObjective_def, add_assoc, hQ2, hdata, hQ1,
    add_assoc _ (g ⬝ᵥ _), hQ]; ring

/-- Minimizers of `ipVariationalFunctional` and `qpObjective` coincide on any constraint set `s`. -/
theorem isMinOn_ipVariationalFunctional_iff_isMinOn_qpObjective [Fintype ιM] [Fintype ιN]
    [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ : ℝ) (AL AH : Matrix ιM ιN ℝ) (m : Fin 2 × ιM → ℝ)
    (α β : ℝ) (s : Set (Fin 2 × ιN → ℝ)) (g : Fin 2 × ιN → ℝ) :
    IsMinOn (ipVariationalFunctional c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) s g ↔
      IsMinOn (qpObjective c₁₁ c₁₂ c₂₁ c₂₂ AL AH m α β) s g := by
  rw [isMinOn_iff, isMinOn_iff]; simp only [ipVariationalFunctional_eq_add_two_mul_qpObjective]
  constructor <;> intro h x hx <;> have h' := h x hx <;> linarith

end QuadraticProgram

end Papers.arxiv_2107_03535
