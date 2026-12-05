module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform

/-!
# Definitions and Forward Model for FDEM Inversion

Foundational definitions, Euclidean and cone helpers, extended-real indicator functions, and
the layered-earth Frequency-Domain Electromagnetic (FDEM) forward model for
A. Buccini and P. Díaz de Alba, *A variational non-linear constrained model for the inversion of
FDEM data* (`paper.tex`, Sections 1–2).

## Main declarations

* **Survey configuration and indexing**:
  `FDEMDevice`, `instNeZeroN`, `MeasIdx`,
  `card_measIdx`, `vacuumPermeability`,
  `vacuumPermeability_pos`.
* **Euclidean norms, cones, indicators, and matrix columns**:
  `euclidNormSq`, `complexEuclidNormSq`,
  `nonnegCone`, `colConePos`, `nonnegMatCone`,
  `indicatorEReal`, `indicatorNonneg`,
  `matCol`, `realMatCol`.
* **Layered-earth FDEM forward operator**:
  `propConst`, `charAdmAir`, `charAdmLayer`,
  `surfAdmStep`, `surfAdmLayer`,
  `reflFactorGen`, `reflFactor`,
  `fdemSingleGen`, `fdemVec`, `fdemDataMat`.

## Source correspondence

* `paper.tex`:
  - `\label{eq:model_decoupled}`, `\label{eq:model}`, `\label{eq:J}`:
    `euclidNormSq`, `complexEuclidNormSq`,
    `nonnegCone`, `nonnegMatCone`,
    `indicatorEReal`, `indicatorNonneg`,
    `matCol`, `realMatCol`, `fdemDataMat`.
  - `\label{sect:model}` (`\label{surfadm}`, `\label{nonlinmodel}`):
    `FDEMDevice`, `MeasIdx`, `vacuumPermeability`,
    `propConst`, `charAdmAir`, `charAdmLayer`,
    `surfAdmStep`, `surfAdmLayer`,
    `reflFactorGen`, `reflFactor`,
    `fdemSingleGen`, `fdemVec`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Survey configuration and free-space permeability -/

/-- Configuration of an FDEM depth-sounding survey: `n ≥ 1` horizontal soil layers with upper
layer thicknesses `d i > 0` (`i : Fin (n - 1)`, while the bottom layer `n - 1` is an infinite
half-space), free-space magnetic permeability `μ₀ > 0`, inter-coil separations `ρ t > 0`,
instrument heights `h l > 0`, and angular frequencies `ω s > 0`. -/
structure FDEMDevice where
  /-- Number of soil layers (`n ≥ 1`). -/
  n : ℕ
  /-- Positivity guard ensuring at least one bottom half-space layer. -/
  hn : 0 < n
  /-- Number of inter-coil separations. -/
  mρ : ℕ
  /-- Number of instrument heights. -/
  mh : ℕ
  /-- Number of angular operating frequencies. -/
  mω : ℕ
  /-- Thicknesses (in meters) of the upper `n - 1` layers. -/
  d : Fin (n - 1) → ℝ
  /-- Positivity of all upper layer thicknesses. -/
  hd : ∀ i, 0 < d i
  /-- Free-space magnetic permeability `μ₀` (in H/m). -/
  μ₀ : ℝ
  /-- Positivity of the free-space magnetic permeability. -/
  hμ₀ : 0 < μ₀
  /-- Inter-coil distances `ρ_t` (in meters). -/
  ρ : Fin mρ → ℝ
  /-- Positivity of all inter-coil distances. -/
  hρ : ∀ t, 0 < ρ t
  /-- Instrument heights `h_l` above the ground (in meters). -/
  h : Fin mh → ℝ
  /-- Positivity of all instrument heights. -/
  hh : ∀ l, 0 < h l
  /-- Angular frequencies `ω_s = 2π f_s` (in rad/s). -/
  ω : Fin mω → ℝ
  /-- Positivity of all angular frequencies. -/
  hω : ∀ s, 0 < ω s

/-- Every `FDEMDevice` has nonzero layer count `cfg.n`. -/
instance instNeZeroN (cfg : FDEMDevice) : NeZero cfg.n := ⟨cfg.hn.ne'⟩

/-- Physical magnetic permeability of free space `μ₀ = 4π · 10⁻⁷` H/m. -/
def vacuumPermeability : ℝ := 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)

/-- Definitional unfolding of `vacuumPermeability`. -/
theorem vacuumPermeability_def :
    vacuumPermeability = 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) := rfl

/-- Positivity of `vacuumPermeability`. -/
theorem vacuumPermeability_pos : 0 < vacuumPermeability := by
  rw [vacuumPermeability_def]; positivity

/-- Measurement index type `(ν, t, l, s)` of cardinality `2 * mρ * mh * mω`, where `ν ∈ Fin 2`
selects vertical (`0`) or horizontal (`1`) coil orientation. -/
abbrev MeasIdx (cfg : FDEMDevice) := Fin 2 × Fin cfg.mρ × Fin cfg.mh × Fin cfg.mω

/-- Total number of scalar complex measurements per sounding is `2 * cfg.mρ * cfg.mh * cfg.mω`. -/
theorem card_measIdx (cfg : FDEMDevice) :
    Fintype.card (MeasIdx cfg) = 2 * cfg.mρ * cfg.mh * cfg.mω := by
  simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-! ### Section 2: Euclidean norms, cones, extended-real indicators, and matrix columns -/

section VectorAndConeHelpers

/-- Squared Euclidean `ℓ₂` norm `∑ i, (x i)²` on `ι → ℝ` (distinct from the sup norm on `Pi`). -/
def euclidNormSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Definitional unfolding of `euclidNormSq`. -/
theorem euclidNormSq_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNormSq x = ∑ i, x i ^ 2 := rfl

/-- Nonnegativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ euclidNormSq x := by
  rw [euclidNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Value of `euclidNormSq` at zero. -/
@[simp, grind =]
theorem euclidNormSq_zero {ι : Type*} [Fintype ι] : euclidNormSq (0 : ι → ℝ) = 0 := by
  simp [euclidNormSq_def]

/-- `euclidNormSq x = 0` if and only if `x = 0`. -/
theorem euclidNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    euclidNormSq x = 0 ↔ x = 0 := by
  rw [euclidNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Scaling rule for `euclidNormSq`. -/
theorem euclidNormSq_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    euclidNormSq (c • x) = c ^ 2 * euclidNormSq x := by
  simp [euclidNormSq_def, mul_pow, Finset.mul_sum]

/-- Symmetry `euclidNormSq (x - y) = euclidNormSq (y - x)`. -/
theorem euclidNormSq_sub_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    euclidNormSq (x - y) = euclidNormSq (y - x) := by
  simp only [euclidNormSq_def, Pi.sub_apply, sub_sq_comm]

/-- `euclidNormSq` of a standard basis multiple `Pi.single i c` equals `c ^ 2`. -/
@[simp, grind =]
theorem euclidNormSq_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (c : ℝ) :
    euclidNormSq (Pi.single i c) = c ^ 2 := by
  simp [euclidNormSq_def, Pi.single_apply]

/-- `euclidNormSq x` equals `dotProduct x x`. -/
theorem euclidNormSq_eq_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNormSq x = dotProduct x x := by
  simp [euclidNormSq_def, dotProduct, sq]

/-- `euclidNormSq x` equals the squared `L^2` norm `‖WithLp.toLp 2 x‖ ^ 2`. -/
theorem euclidNormSq_eq_norm_sq_toLp {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNormSq x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [euclidNormSq_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean `ℓ₂` norm `∑ i, Complex.normSq (x i)` on `ι → ℂ`. -/
def complexEuclidNormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

/-- Definitional unfolding of `complexEuclidNormSq`. -/
theorem complexEuclidNormSq_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    complexEuclidNormSq x = ∑ i, Complex.normSq (x i) := rfl

/-- Nonnegativity of `complexEuclidNormSq`. -/
theorem complexEuclidNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ complexEuclidNormSq x := by
  rw [complexEuclidNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Value of `complexEuclidNormSq` at zero. -/
@[simp, grind =]
theorem complexEuclidNormSq_zero {ι : Type*} [Fintype ι] :
    complexEuclidNormSq (0 : ι → ℂ) = 0 := by
  simp [complexEuclidNormSq_def]

/-- `complexEuclidNormSq x = 0` if and only if `x = 0`. -/
theorem complexEuclidNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℂ} :
    complexEuclidNormSq x = 0 ↔ x = 0 := by
  rw [complexEuclidNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
  simp [funext_iff]

/-- Expression of `complexEuclidNormSq x` as `∑ i, ‖x i‖ ^ 2`. -/
theorem complexEuclidNormSq_eq_sum_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    complexEuclidNormSq x = ∑ i, ‖x i‖ ^ 2 := by
  simp [complexEuclidNormSq_def, Complex.normSq_eq_norm_sq]

/-- Complex scaling rule for `complexEuclidNormSq`. -/
theorem complexEuclidNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    complexEuclidNormSq (c • x) = Complex.normSq c * complexEuclidNormSq x := by
  simp [complexEuclidNormSq_def, map_mul, Finset.mul_sum]

/-- `complexEuclidNormSq` of a real-valued vector equals `euclidNormSq`. -/
theorem complexEuclidNormSq_ofReal {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    complexEuclidNormSq (fun i ↦ (x i : ℂ)) = euclidNormSq x := by
  simp [complexEuclidNormSq_def, euclidNormSq_def, Complex.normSq_ofReal, sq]

/-- `complexEuclidNormSq x` equals the squared `L^2` norm `‖WithLp.toLp 2 x‖ ^ 2`. -/
theorem complexEuclidNormSq_eq_norm_sq_toLp {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    complexEuclidNormSq x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  simp [complexEuclidNormSq_eq_sum_norm_sq, PiLp.norm_sq_eq_of_L2]

/-- Nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegCone (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `nonnegCone`. -/
theorem nonnegCone_def (ι : Type*) : nonnegCone ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {ι : Type*} {x : ι → ℝ} : x ∈ nonnegCone ι ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Zero lies in `nonnegCone`. -/
theorem zero_mem_nonnegCone (ι : Type*) : (0 : ι → ℝ) ∈ nonnegCone ι := fun _ ↦ le_rfl

/-- The nonnegative orthant `nonnegCone ι` is closed in the product topology. -/
theorem isClosed_nonnegCone (ι : Type*) : IsClosed (nonnegCone ι) := by
  rw [nonnegCone_def, show {x : ι → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} by
    ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Open positive orthant `{σ : Fin n → ℝ | ∀ i, 0 < σ i}` on which `fdemVec` is `C¹`. -/
def colConePos (n : ℕ) : Set (Fin n → ℝ) := {σ | ∀ i, 0 < σ i}

/-- Definitional unfolding of `colConePos`. -/
theorem colConePos_def (n : ℕ) : colConePos n = {σ : Fin n → ℝ | ∀ i, 0 < σ i} := rfl

/-- Membership characterization for `colConePos`. -/
@[simp, grind =]
theorem mem_colConePos_iff {n : ℕ} {σ : Fin n → ℝ} : σ ∈ colConePos n ↔ ∀ i, 0 < σ i :=
  Iff.rfl

/-- The open positive orthant is contained in `nonnegCone`. -/
theorem colConePos_subset_nonnegCone (n : ℕ) : colConePos n ⊆ nonnegCone (Fin n) :=
  fun _ hσ i ↦ (hσ i).le

/-- The positive orthant `colConePos n` is open in `Fin n → ℝ`. -/
theorem isOpen_colConePos (n : ℕ) : IsOpen (colConePos n) := by
  rw [colConePos_def,
    show {σ : Fin n → ℝ | ∀ i, 0 < σ i} = ⋂ i : Fin n, {σ : Fin n → ℝ | 0 < σ i} by
      ext σ; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- Entrywise nonnegative matrix cone `{S : Matrix (Fin n) (Fin N) ℝ | ∀ i j, 0 ≤ S i j}`. -/
def nonnegMatCone (n N : ℕ) : Set (Matrix (Fin n) (Fin N) ℝ) := {S | ∀ i j, 0 ≤ S i j}

/-- Definitional unfolding of `nonnegMatCone`. -/
theorem nonnegMatCone_def (n N : ℕ) :
    nonnegMatCone n N = {S : Matrix (Fin n) (Fin N) ℝ | ∀ i j, 0 ≤ S i j} := rfl

/-- Membership characterization for `nonnegMatCone`. -/
@[simp, grind =]
theorem mem_nonnegMatCone_iff {n N : ℕ} {S : Matrix (Fin n) (Fin N) ℝ} :
    S ∈ nonnegMatCone n N ↔ ∀ i j, 0 ≤ S i j :=
  Iff.rfl

/-- Zero matrix lies in `nonnegMatCone`. -/
theorem zero_mem_nonnegMatCone (n N : ℕ) : (0 : Matrix (Fin n) (Fin N) ℝ) ∈ nonnegMatCone n N :=
  fun _ _ ↦ le_rfl

/-- The nonnegative matrix cone `nonnegMatCone n N` is closed. -/
theorem isClosed_nonnegMatCone (n N : ℕ) : IsClosed (nonnegMatCone n N) := by
  rw [nonnegMatCone_def, show {S : Matrix (Fin n) (Fin N) ℝ | ∀ i j, 0 ≤ S i j} =
      ⋂ p : Fin n × Fin N, {S : Matrix (Fin n) (Fin N) ℝ | 0 ≤ S p.1 p.2} by
    ext S; simp]
  exact isClosed_iInter fun p ↦
    isClosed_le continuous_const ((continuous_apply p.2).comp (continuous_apply p.1))

/-- Extended-real indicator function of a set `S : Set α`, taking `0` on `S` and `⊤` outside `S`. -/
def indicatorEReal {α : Type*} (S : Set α) (x : α) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

/-- Definitional unfolding of `indicatorEReal`. -/
theorem indicatorEReal_def {α : Type*} (S : Set α) (x : α) :
    indicatorEReal S x = by classical exact if x ∈ S then 0 else ⊤ := rfl

/-- Value of `indicatorEReal` on `S`. -/
@[simp, grind =]
theorem indicatorEReal_of_mem {α : Type*} {S : Set α} {x : α} (hx : x ∈ S) :
    indicatorEReal S x = 0 := by
  classical simp [indicatorEReal_def, hx]

/-- Value of `indicatorEReal` outside `S`. -/
@[simp, grind =]
theorem indicatorEReal_of_notMem {α : Type*} {S : Set α} {x : α} (hx : x ∉ S) :
    indicatorEReal S x = ⊤ := by
  classical simp [indicatorEReal_def, hx]

/-- Nonnegativity of `indicatorEReal`. -/
theorem indicatorEReal_nonneg {α : Type*} (S : Set α) (x : α) : 0 ≤ indicatorEReal S x := by
  classical by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorEReal S x = 0` iff `x ∈ S`. -/
theorem indicatorEReal_eq_zero_iff {α : Type*} {S : Set α} {x : α} :
    indicatorEReal S x = 0 ↔ x ∈ S := by
  classical by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorEReal S x = ⊤` iff `x ∉ S`. -/
theorem indicatorEReal_eq_top_iff {α : Type*} {S : Set α} {x : α} :
    indicatorEReal S x = ⊤ ↔ x ∉ S := by
  classical by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorEReal S x < ⊤` iff `x ∈ S`. -/
theorem indicatorEReal_lt_top_iff {α : Type*} {S : Set α} {x : α} :
    indicatorEReal S x < ⊤ ↔ x ∈ S := by
  classical by_cases hx : x ∈ S <;> simp [hx]

/-- Extended-real indicator function `ι₀` of the nonnegative orthant `nonnegCone ι`. -/
def indicatorNonneg {ι : Type*} (x : ι → ℝ) : EReal :=
  indicatorEReal (nonnegCone ι) x

/-- Definitional unfolding of `indicatorNonneg`. -/
theorem indicatorNonneg_def {ι : Type*} (x : ι → ℝ) :
    indicatorNonneg x = indicatorEReal (nonnegCone ι) x := rfl

/-- Value of `indicatorNonneg` on `nonnegCone`. -/
@[simp, grind =]
theorem indicatorNonneg_of_mem {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    indicatorNonneg x = 0 :=
  indicatorEReal_of_mem hx

/-- Value of `indicatorNonneg` outside `nonnegCone`. -/
@[simp, grind =]
theorem indicatorNonneg_of_notMem {ι : Type*} {x : ι → ℝ} (hx : ¬ ∀ i, 0 ≤ x i) :
    indicatorNonneg x = ⊤ :=
  indicatorEReal_of_notMem hx

/-- Nonnegativity of `indicatorNonneg`. -/
theorem indicatorNonneg_nonneg {ι : Type*} (x : ι → ℝ) : 0 ≤ indicatorNonneg x :=
  indicatorEReal_nonneg _ x

/-- `indicatorNonneg x = 0` iff `∀ i, 0 ≤ x i`. -/
theorem indicatorNonneg_eq_zero_iff {ι : Type*} {x : ι → ℝ} :
    indicatorNonneg x = 0 ↔ ∀ i, 0 ≤ x i :=
  indicatorEReal_eq_zero_iff

/-- `indicatorNonneg x = ⊤` iff `¬ ∀ i, 0 ≤ x i`. -/
theorem indicatorNonneg_eq_top_iff {ι : Type*} {x : ι → ℝ} :
    indicatorNonneg x = ⊤ ↔ ¬ ∀ i, 0 ≤ x i :=
  indicatorEReal_eq_top_iff

/-- `indicatorNonneg x < ⊤` iff `∀ i, 0 ≤ x i`. -/
theorem indicatorNonneg_lt_top_iff {ι : Type*} {x : ι → ℝ} :
    indicatorNonneg x < ⊤ ↔ ∀ i, 0 ≤ x i :=
  indicatorEReal_lt_top_iff

/-- `j`-th column of a complex matrix. -/
def matCol {ι κ : Type*} (A : Matrix ι κ ℂ) (j : κ) : ι → ℂ :=
  fun i ↦ A i j

/-- Definitional unfolding of `matCol`. -/
theorem matCol_def {ι κ : Type*} (A : Matrix ι κ ℂ) (j : κ) :
    matCol A j = fun i ↦ A i j := rfl

/-- Entrywise evaluation of `matCol`. -/
@[simp, grind =]
theorem matCol_apply {ι κ : Type*} (A : Matrix ι κ ℂ) (j : κ) (i : ι) :
    matCol A j i = A i j := rfl

/-- `matCol` of zero matrix is zero. -/
@[simp]
theorem matCol_zero {ι κ : Type*} (j : κ) : matCol (0 : Matrix ι κ ℂ) j = 0 := rfl

/-- `matCol` commutes with addition. -/
theorem matCol_add {ι κ : Type*} (A B : Matrix ι κ ℂ) (j : κ) :
    matCol (A + B) j = matCol A j + matCol B j := rfl

/-- `matCol` commutes with subtraction. -/
theorem matCol_sub {ι κ : Type*} (A B : Matrix ι κ ℂ) (j : κ) :
    matCol (A - B) j = matCol A j - matCol B j := rfl

/-- `matCol` commutes with scalar multiplication. -/
theorem matCol_smul {ι κ : Type*} (c : ℂ) (A : Matrix ι κ ℂ) (j : κ) :
    matCol (c • A) j = c • matCol A j := rfl

/-- Sum of column squared Euclidean norms equals sum of entry squared norms. -/
theorem sum_complexEuclidNormSq_matCol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    ∑ j : κ, complexEuclidNormSq (matCol A j) = ∑ i : ι, ∑ j : κ, Complex.normSq (A i j) := by
  simp only [complexEuclidNormSq_def, matCol_apply]
  exact Finset.sum_comm

/-- Continuity of `A ↦ matCol A j`. -/
@[fun_prop]
theorem continuous_matCol {ι κ : Type*} (j : κ) :
    Continuous (fun A : Matrix ι κ ℂ ↦ matCol A j) :=
  continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)

/-- `j`-th column of a real matrix. -/
def realMatCol {ι κ : Type*} (S : Matrix ι κ ℝ) (j : κ) : ι → ℝ :=
  fun i ↦ S i j

/-- Definitional unfolding of `realMatCol`. -/
theorem realMatCol_def {ι κ : Type*} (S : Matrix ι κ ℝ) (j : κ) :
    realMatCol S j = fun i ↦ S i j := rfl

/-- Entrywise evaluation of `realMatCol`. -/
@[simp, grind =]
theorem realMatCol_apply {ι κ : Type*} (S : Matrix ι κ ℝ) (j : κ) (i : ι) :
    realMatCol S j i = S i j := rfl

/-- `realMatCol` of zero matrix is zero. -/
@[simp]
theorem realMatCol_zero {ι κ : Type*} (j : κ) :
    realMatCol (0 : Matrix ι κ ℝ) j = 0 := rfl

/-- `realMatCol` commutes with addition. -/
theorem realMatCol_add {ι κ : Type*} (S T : Matrix ι κ ℝ) (j : κ) :
    realMatCol (S + T) j = realMatCol S j + realMatCol T j := rfl

/-- `realMatCol` commutes with subtraction. -/
theorem realMatCol_sub {ι κ : Type*} (S T : Matrix ι κ ℝ) (j : κ) :
    realMatCol (S - T) j = realMatCol S j - realMatCol T j := rfl

/-- `realMatCol` commutes with scalar multiplication. -/
theorem realMatCol_smul {ι κ : Type*} (c : ℝ) (S : Matrix ι κ ℝ) (j : κ) :
    realMatCol (c • S) j = c • realMatCol S j := rfl

/-- Sum of column squared Euclidean norms equals sum of squared entries. -/
theorem sum_euclidNormSq_realMatCol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) :
    ∑ j : κ, euclidNormSq (realMatCol S j) = ∑ i : ι, ∑ j : κ, S i j ^ 2 := by
  simp only [euclidNormSq_def, realMatCol_apply]
  exact Finset.sum_comm

/-- Continuity of `S ↦ realMatCol S j`. -/
@[fun_prop]
theorem continuous_realMatCol {ι κ : Type*} (j : κ) :
    Continuous (fun S : Matrix ι κ ℝ ↦ realMatCol S j) :=
  continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)

/-- Matrix nonnegativity `S ∈ nonnegMatCone n N` holds iff every column lies in `nonnegCone`. -/
theorem mem_nonnegMatCone_iff_cols {n N : ℕ} {S : Matrix (Fin n) (Fin N) ℝ} :
    S ∈ nonnegMatCone n N ↔ ∀ j : Fin N, realMatCol S j ∈ nonnegCone (Fin n) := by
  simp only [mem_nonnegMatCone_iff, mem_nonnegCone_iff, realMatCol_apply]
  exact forall_comm

/-- Extended-real matrix nonnegativity indicator decomposes as the columnwise sum of
`indicatorNonneg`. -/
theorem indicatorEReal_nonnegMatCone_eq_sum {n N : ℕ} (S : Matrix (Fin n) (Fin N) ℝ) :
    indicatorEReal (nonnegMatCone n N) S = ∑ j : Fin N, indicatorNonneg (realMatCol S j) := by
  by_cases hS : S ∈ nonnegMatCone n N
  · have hcols : ∀ j : Fin N, ∀ i : Fin n, 0 ≤ realMatCol S j i :=
      fun j ↦ mem_nonnegMatCone_iff_cols.mp hS j
    simp [indicatorEReal_of_mem hS, fun j ↦ indicatorNonneg_of_mem (hcols j)]
  · rw [indicatorEReal_of_notMem hS]
    have hnot : ∃ j : Fin N, ¬ ∀ i : Fin n, 0 ≤ realMatCol S j i := by
      rw [mem_nonnegMatCone_iff_cols] at hS
      simpa [mem_nonnegCone_iff] using hS
    obtain ⟨j₀, hj₀⟩ := hnot
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      indicatorNonneg_of_notMem hj₀]
    refine EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ?_))
    exact Finset.sum_nonneg fun j _ ↦ indicatorNonneg_nonneg _

end VectorAndConeHelpers

/-! ### Section 3: Layered-earth FDEM forward operator -/

section ForwardDefinitions

/-- Propagation constant `u(λ) = (λ² + i σ μ ω)^{1/2}` with principal square root (`Re ≥ 0`). -/
def propConst (σ μ ω lam : ℝ) : ℂ :=
  (((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `propConst`. -/
theorem propConst_def (σ μ ω lam : ℝ) :
    propConst σ μ ω lam =
      (((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := rfl

/-- Characteristic admittance of free space `N₀(λ) = λ / (i μ₀ ω)`. -/
def charAdmAir (μ₀ ω lam : ℝ) : ℂ :=
  (lam : ℂ) / (Complex.I * ((μ₀ * ω : ℝ) : ℂ))

/-- Definitional unfolding of `charAdmAir`. -/
theorem charAdmAir_def (μ₀ ω lam : ℝ) :
    charAdmAir μ₀ ω lam = (lam : ℂ) / (Complex.I * ((μ₀ * ω : ℝ) : ℂ)) := rfl

/-- Characteristic admittance of a soil layer `N_i(λ) = u_i(λ) / (i μ_i ω)`. -/
def charAdmLayer (σ μ ω lam : ℝ) : ℂ :=
  propConst σ μ ω lam / (Complex.I * ((μ * ω : ℝ) : ℂ))

/-- Definitional unfolding of `charAdmLayer`. -/
theorem charAdmLayer_def (σ μ ω lam : ℝ) :
    charAdmLayer σ μ ω lam = propConst σ μ ω lam / (Complex.I * ((μ * ω : ℝ) : ℂ)) := rfl

/-- One-layer upward surface admittance recursion step (Eq. `surfadm`):
`N_i * ((yNext + N_i * tanh(d_i * u_i)) / (N_i + yNext * tanh(d_i * u_i)))`. -/
def surfAdmStep (d σ μ ω lam : ℝ) (yNext : ℂ) : ℂ :=
  let u := propConst σ μ ω lam
  let ni := charAdmLayer σ μ ω lam
  let t := Complex.tanh ((d : ℂ) * u)
  ni * ((yNext + ni * t) / (ni + yNext * t))

/-- Definitional unfolding of `surfAdmStep`. -/
theorem surfAdmStep_def (d σ μ ω lam : ℝ) (yNext : ℂ) :
    surfAdmStep d σ μ ω lam yNext =
      let u := propConst σ μ ω lam
      let ni := charAdmLayer σ μ ω lam
      let t := Complex.tanh ((d : ℂ) * u)
      ni * ((yNext + ni * t) / (ni + yNext * t)) := rfl

/-- Surface admittance `Y_k(λ)` at the top of 0-indexed layer `k : Fin n`, initialized at
the infinite bottom half-space `k = n - 1` by `Y_{n - 1}(λ) = N_{n - 1}(λ)` and computed upward
via `surfAdmStep`. -/
def surfAdmLayer (n : ℕ) (d : Fin (n - 1) → ℝ) (σ μ : Fin n → ℝ) (ω lam : ℝ)
    (k : Fin n) : ℂ :=
  if hk1 : k.1 + 1 < n then
    surfAdmStep (d ⟨k.1, by omega⟩) (σ k) (μ k) ω lam
      (surfAdmLayer n d σ μ ω lam ⟨k.1 + 1, hk1⟩)
  else
    charAdmLayer (σ k) (μ k) ω lam
termination_by n - k.1

/-- Definitional unfolding of `surfAdmLayer`. -/
theorem surfAdmLayer_def (n : ℕ) (d : Fin (n - 1) → ℝ) (σ μ : Fin n → ℝ) (ω lam : ℝ)
    (k : Fin n) :
    surfAdmLayer n d σ μ ω lam k =
      if hk1 : k.1 + 1 < n then
        surfAdmStep (d ⟨k.1, by omega⟩) (σ k) (μ k) ω lam
          (surfAdmLayer n d σ μ ω lam ⟨k.1 + 1, hk1⟩)
      else
        charAdmLayer (σ k) (μ k) ω lam := by
  rw [surfAdmLayer]

/-- Upward recursion step for `surfAdmLayer` when `k.1 + 1 < n`. -/
theorem surfAdmLayer_step {n : ℕ} (d : Fin (n - 1) → ℝ) (σ μ : Fin n → ℝ) (ω lam : ℝ)
    {k : Fin n} (hk1 : k.1 + 1 < n) :
    surfAdmLayer n d σ μ ω lam k =
      surfAdmStep (d ⟨k.1, by omega⟩) (σ k) (μ k) ω lam
        (surfAdmLayer n d σ μ ω lam ⟨k.1 + 1, hk1⟩) := by
  rw [surfAdmLayer_def]; simp [hk1]

/-- Base-layer identity `Y_{n - 1}(λ) = N_{n - 1}(λ)` when `k.1 + 1 = n`. -/
theorem surfAdmLayer_last {n : ℕ} (d : Fin (n - 1) → ℝ) (σ μ : Fin n → ℝ) (ω lam : ℝ)
    {k : Fin n} (hk : ¬ k.1 + 1 < n) :
    surfAdmLayer n d σ μ ω lam k = charAdmLayer (σ k) (μ k) ω lam := by
  rw [surfAdmLayer_def]; simp [hk]

/-- Base-layer evaluation at index `⟨n - 1, _⟩` for `0 < n`. -/
@[simp, grind =]
theorem surfAdmLayer_top_sub_one {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (σ μ : Fin n → ℝ) (ω lam : ℝ) :
    surfAdmLayer n d σ μ ω lam ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ =
      charAdmLayer (σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
        (μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ω lam :=
  surfAdmLayer_last d σ μ ω lam (by dsimp; omega)

/-- Layer-general reflection factor `R_{ω,0}(λ) = (N₀(λ) - Y₀(λ)) / (N₀(λ) + Y₀(λ))` for an
`n`-layer earth (`0 < n`) with arbitrary layer permeabilities `μ`. -/
def reflFactorGen (n : ℕ) (hn : 0 < n) (d : Fin (n - 1) → ℝ) (μ₀ : ℝ)
    (σ μ : Fin n → ℝ) (ω lam : ℝ) : ℂ :=
  (charAdmAir μ₀ ω lam - surfAdmLayer n d σ μ ω lam ⟨0, hn⟩) /
    (charAdmAir μ₀ ω lam + surfAdmLayer n d σ μ ω lam ⟨0, hn⟩)

/-- Definitional unfolding of `reflFactorGen`. -/
theorem reflFactorGen_def (n : ℕ) (hn : 0 < n) (d : Fin (n - 1) → ℝ) (μ₀ : ℝ)
    (σ μ : Fin n → ℝ) (ω lam : ℝ) :
    reflFactorGen n hn d μ₀ σ μ ω lam =
      (charAdmAir μ₀ ω lam - surfAdmLayer n d σ μ ω lam ⟨0, hn⟩) /
        (charAdmAir μ₀ ω lam + surfAdmLayer n d σ μ ω lam ⟨0, hn⟩) := rfl

/-- Reflection factor `R_{ω,0}(λ)` specialized to `FDEMDevice` under `μ ≡ cfg.μ₀`. -/
def reflFactor (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) (ω lam : ℝ) : ℂ :=
  reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) ω lam

/-- Definitional unfolding of `reflFactor`. -/
theorem reflFactor_def (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) (ω lam : ℝ) :
    reflFactor cfg σ ω lam =
      reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) ω lam := rfl

/-- Single-configuration FDEM model response `M_ν(σ, μ; h, ω, ρ)` for coil orientation `ν ∈ Fin 2`
(`0` vertical, `1` horizontal) via the order-`ν` Hankel transform. -/
def fdemSingleGen (n : ℕ) (hn : 0 < n) (d : Fin (n - 1) → ℝ) (μ₀ : ℝ) (ν : Fin 2)
    (σ μ : Fin n → ℝ) (h ω ρ : ℝ) : ℂ :=
  -((ρ : ℂ) ^ (3 - ν.1)) *
    MeasureTheory.hankelTransform (ν.1 : ℤ)
      (fun lam ↦ ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
        reflFactorGen n hn d μ₀ σ μ ω lam) ρ

/-- Definitional unfolding of `fdemSingleGen`. -/
theorem fdemSingleGen_def (n : ℕ) (hn : 0 < n) (d : Fin (n - 1) → ℝ) (μ₀ : ℝ) (ν : Fin 2)
    (σ μ : Fin n → ℝ) (h ω ρ : ℝ) :
    fdemSingleGen n hn d μ₀ ν σ μ h ω ρ =
      -((ρ : ℂ) ^ (3 - ν.1)) *
        MeasureTheory.hankelTransform (ν.1 : ℤ)
          (fun lam ↦ ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
            reflFactorGen n hn d μ₀ σ μ ω lam) ρ := rfl

/-- One-dimensional FDEM forward operator `M(σ) : MeasIdx cfg → ℂ` mapping an `n`-layer
conductivity vector `σ` to the `2 * mρ * mh * mω` predicted complex field ratios. -/
def fdemVec (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) : MeasIdx cfg → ℂ :=
  fun ⟨ν, t, l, s⟩ ↦
    fdemSingleGen cfg.n cfg.hn cfg.d cfg.μ₀ ν σ (fun _ ↦ cfg.μ₀) (cfg.h l) (cfg.ω s) (cfg.ρ t)

/-- Definitional unfolding of `fdemVec`. -/
theorem fdemVec_def (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) :
    fdemVec cfg σ = fun ⟨ν, t, l, s⟩ ↦
      fdemSingleGen cfg.n cfg.hn cfg.d cfg.μ₀ ν σ (fun _ ↦ cfg.μ₀)
        (cfg.h l) (cfg.ω s) (cfg.ρ t) := rfl

/-- Entrywise evaluation of `fdemVec`. -/
@[simp, grind =]
theorem fdemVec_apply (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ)
    (ν : Fin 2) (t : Fin cfg.mρ) (l : Fin cfg.mh) (s : Fin cfg.mω) :
    fdemVec cfg σ ⟨ν, t, l, s⟩ =
      fdemSingleGen cfg.n cfg.hn cfg.d cfg.μ₀ ν σ (fun _ ↦ cfg.μ₀)
        (cfg.h l) (cfg.ω s) (cfg.ρ t) := rfl

/-- Columnwise two-dimensional FDEM forward operator `M(Σ) = [M(σ₁), ..., M(σ_N)]` mapping an
`n × N` conductivity matrix `S` to an `m × N` complex data matrix. -/
def fdemDataMat (cfg : FDEMDevice) {N : ℕ} (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    Matrix (MeasIdx cfg) (Fin N) ℂ :=
  Matrix.of fun p j ↦ fdemVec cfg (realMatCol S j) p

/-- Definitional unfolding of `fdemDataMat`. -/
theorem fdemDataMat_def (cfg : FDEMDevice) {N : ℕ} (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemDataMat cfg S = Matrix.of fun p j ↦ fdemVec cfg (realMatCol S j) p := rfl

/-- Entrywise evaluation of `fdemDataMat`. -/
@[simp, grind =]
theorem fdemDataMat_apply (cfg : FDEMDevice) {N : ℕ} (S : Matrix (Fin cfg.n) (Fin N) ℝ)
    (p : MeasIdx cfg) (j : Fin N) :
    fdemDataMat cfg S p j = fdemVec cfg (realMatCol S j) p := rfl

/-- Each column `j` of `fdemDataMat cfg S` equals `fdemVec cfg` applied to column `j` of `S`. -/
@[simp, grind =]
theorem matCol_fdemDataMat (cfg : FDEMDevice) {N : ℕ} (S : Matrix (Fin cfg.n) (Fin N) ℝ)
    (j : Fin N) :
    matCol (fdemDataMat cfg S) j = fdemVec cfg (realMatCol S j) := rfl

end ForwardDefinitions

end Papers.arxiv_2107_00384

end

end
