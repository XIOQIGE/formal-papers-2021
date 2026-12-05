module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Hieu Thao, Oleg Soloviev, Russell
   Luke, Michel Verhaegen, "Projection methods for high numerical aperture phase retrieval",
   arXiv:2107.10062, https://arxiv.org/abs/2107.10062, DOI:
   https://doi.org/10.1088/1361-6420/ac3322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# High-NA Phase Retrieval: Hilbert Spaces, Polarization Weights, and Vectorial PSF Propagation

Canonical finite-dimensional Hilbert-space carriers, high-numerical-aperture (high-NA) vectorial
diffraction polarization weights, unitary two-dimensional discrete Fourier propagation operators,
constituent and vectorial point-spread-function (PSF) intensities, and the propagated elementwise
amplitude map for `arXiv:2107.10062`.

## Main declarations

* `Papers.arxiv_2107_10062.PolIndex`, `Papers.arxiv_2107_10062.polXX`,
  `Papers.arxiv_2107_10062.polXY`, `Papers.arxiv_2107_10062.polXZ`,
  `Papers.arxiv_2107_10062.polYX`, `Papers.arxiv_2107_10062.polYY`,
  `Papers.arxiv_2107_10062.polYZ`, `Papers.arxiv_2107_10062.polWeight`,
  `Papers.arxiv_2107_10062.polWeight_sum_sq_eq_two`: six-channel polarization index set
  $\mathcal{I}$, high-NA polarization modulation weights $E_c$, and the identity
  $\sum_{c \in \mathcal{I}} E_c^2 = 2$ for unit wave vectors.
* `Papers.arxiv_2107_10062.HighNAField`, `Papers.arxiv_2107_10062.HighNAFieldProd`,
  `Papers.arxiv_2107_10062.polModulateField`,
  `Papers.arxiv_2107_10062.norm_sq_polModulateField`: underlying Hilbert spaces
  $\mathcal{H} = (\mathbb{C}^{n \times n})^6$ and $\mathcal{H}^m$ equipped with Frobenius (`PiLp 2`)
  real inner products, together with polarization modulation $(E_c \cdot z)_{c \in \mathcal{I}}$.
* `Papers.arxiv_2107_10062.propOp`, `Papers.arxiv_2107_10062.propOpInv`,
  `Papers.arxiv_2107_10062.propOpLIE`, `Papers.arxiv_2107_10062.constituentPSF`,
  `Papers.arxiv_2107_10062.vectorialPSF`, `Papers.arxiv_2107_10062.propAmp`,
  `Papers.arxiv_2107_10062.continuous_propOp`, `Papers.arxiv_2107_10062.continuous_propAmp`:
  phase-diversity unitary 2D Fourier propagation $M_d$, inverse $M_d^{-1}$, bundled real linear
  isometric equivalence, constituent and vectorial PSFs, and propagated amplitude $\mathcal{G}_d$
  with continuity (``).

## Source correspondence

`manuscript.tex` (`arXiv:2107.10062`):
* Section 1.1 (``): `HighNAField`, `HighNAFieldProd`, `norm_sq_highNAField`,
  `inner_highNAField`, `norm_sq_highNAFieldProd`, `inner_highNAFieldProd`.
* Section 1.2 (``, ``, ``,
  ``, ``, ``): `PolIndex`, `polXX`, `polXY`, `polXZ`,
  `polYX`, `polYY`, `polYZ`, `polWeight`, `polWeight_sum_sq_eq_two_at`, `polWeight_sum_sq_eq_two`,
  `constituentPSF`, `vectorialPSF`, `vectorialPSF_eq_sum_norm_sq_propOp`.
* Section 3 (``, ``, ``, ``,
  ``): `propOp`, `propOpInv`, `propOpLIE`, `propAmp`,
  `continuous_propOp`, `continuous_propAmp`, `propAmp_eq_zero_iff`, `sum_norm_sq_propOp`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2107_10062

/-! ### 1. Polarization Channel Weights and High-NA Hilbert Spaces -/

/-- Six-element polarization channel index set
$\mathcal{I} = \{\mathrm{XX}, \mathrm{XY}, \mathrm{XZ}, \mathrm{YX}, \mathrm{YY}, \mathrm{YZ}\}$. -/
abbrev PolIndex : Type := Fin 6
theorem polIndex_def : PolIndex = Fin 6 := by rfl

/-- Polarization channel index $\mathrm{XX}$ (`0 : Fin 6`). -/
def polXX : PolIndex := 0
theorem polXX_def : polXX = (0 : PolIndex) := by rfl
@[simp, grind =] theorem val_polXX : polXX.val = 0 := by rfl

/-- Polarization channel index $\mathrm{XY}$ (`1 : Fin 6`). -/
def polXY : PolIndex := 1
theorem polXY_def : polXY = (1 : PolIndex) := by rfl
@[simp, grind =] theorem val_polXY : polXY.val = 1 := by rfl

/-- Polarization channel index $\mathrm{XZ}$ (`2 : Fin 6`). -/
def polXZ : PolIndex := 2
theorem polXZ_def : polXZ = (2 : PolIndex) := by rfl
@[simp, grind =] theorem val_polXZ : polXZ.val = 2 := by rfl

/-- Polarization channel index $\mathrm{YX}$ (`3 : Fin 6`). -/
def polYX : PolIndex := 3
theorem polYX_def : polYX = (3 : PolIndex) := by rfl
@[simp, grind =] theorem val_polYX : polYX.val = 3 := by rfl

/-- Polarization channel index $\mathrm{YY}$ (`4 : Fin 6`). -/
def polYY : PolIndex := 4
theorem polYY_def : polYY = (4 : PolIndex) := by rfl
@[simp, grind =] theorem val_polYY : polYY.val = 4 := by rfl

/-- Polarization channel index $\mathrm{YZ}$ (`5 : Fin 6`). -/
def polYZ : PolIndex := 5
theorem polYZ_def : polYZ = (5 : PolIndex) := by rfl
@[simp, grind =] theorem val_polYZ : polYZ.val = 5 := by rfl

/-- Expansion of a finite sum over `PolIndex` into the six named polarization channels. -/
theorem sum_polIndex {M : Type*} [AddCommMonoid M] (f : PolIndex → M) :
    ∑ c : PolIndex, f c = f polXX + f polXY + f polXZ + f polYX + f polYY + f polYZ := by
  rw [Fin.sum_univ_six]; rfl

/-- High-NA polarization amplitude modulation $E_c(\xi)$ for channel $c \in \mathcal{I}$ and wave
vector components $(k_{\mathrm{X}}, k_{\mathrm{Y}}, k_{\mathrm{Z}})$ on the $n \times n$ grid. -/
noncomputable def polWeight {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) : ℝ :=
  match c with
  | ⟨0, _⟩ => 1 - kX ξ ^ 2 / (1 + kZ ξ)
  | ⟨1, _⟩ => -(kX ξ * kY ξ / (1 + kZ ξ))
  | ⟨2, _⟩ => -kX ξ
  | ⟨3, _⟩ => -(kY ξ * kX ξ / (1 + kZ ξ))
  | ⟨4, _⟩ => 1 - kY ξ ^ 2 / (1 + kZ ξ)
  | ⟨5, _⟩ => -kY ξ

theorem polWeight_def {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) :
    polWeight kX kY kZ c ξ =
      match c with
      | ⟨0, _⟩ => 1 - kX ξ ^ 2 / (1 + kZ ξ)
      | ⟨1, _⟩ => -(kX ξ * kY ξ / (1 + kZ ξ))
      | ⟨2, _⟩ => -kX ξ
      | ⟨3, _⟩ => -(kY ξ * kX ξ / (1 + kZ ξ))
      | ⟨4, _⟩ => 1 - kY ξ ^ 2 / (1 + kZ ξ)
      | ⟨5, _⟩ => -kY ξ := by rfl

@[simp, grind =] theorem polWeight_polXX {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polXX ξ = 1 - kX ξ ^ 2 / (1 + kZ ξ) := by rfl
@[simp, grind =] theorem polWeight_polXY {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polXY ξ = -(kX ξ * kY ξ / (1 + kZ ξ)) := by rfl
@[simp, grind =] theorem polWeight_polXZ {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polXZ ξ = -kX ξ := by rfl
@[simp, grind =] theorem polWeight_polYX {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polYX ξ = -(kY ξ * kX ξ / (1 + kZ ξ)) := by rfl
@[simp, grind =] theorem polWeight_polYY {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polYY ξ = 1 - kY ξ ^ 2 / (1 + kZ ξ) := by rfl
@[simp, grind =] theorem polWeight_polYZ {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : polWeight kX kY kZ polYZ ξ = -kY ξ := by rfl

/-- Pointwise sum-of-squares identity $\sum_{c \in \mathcal{I}} E_c(\xi)^2 = 2$ at a pupil grid
point $\xi$ where $(k_{\mathrm{X}}(\xi), k_{\mathrm{Y}}(\xi), k_{\mathrm{Z}}(\xi))$ has unit
Euclidean norm and $1 + k_{\mathrm{Z}}(\xi) \neq 0$. -/
theorem polWeight_sum_sq_eq_two_at {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ} {ξ : Fin n × Fin n}
    (h_unit : kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (h_den : 1 + kZ ξ ≠ 0) :
    ∑ c : PolIndex, polWeight kX kY kZ c ξ ^ 2 = 2 := by
  rw [sum_polIndex]
  simp only [polWeight_polXX, polWeight_polXY, polWeight_polXZ, polWeight_polYX,
    polWeight_polYY, polWeight_polYZ]
  field_simp [h_den]
  linear_combination (kX ξ ^ 2 + kY ξ ^ 2) * h_unit

/-- Uniform sum-of-squares identity $\sum_{c \in \mathcal{I}} E_c(\xi)^2 = 2$ across the pupil grid
for a unit wave vector field with $1 + k_{\mathrm{Z}}(\xi) \neq 0$. -/
theorem polWeight_sum_sq_eq_two {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (ξ : Fin n × Fin n) :
    ∑ c : PolIndex, polWeight kX kY kZ c ξ ^ 2 = 2 :=
  polWeight_sum_sq_eq_two_at (hk_unit ξ) (hk_den ξ)

/-- Underlying six-component complex array Hilbert space
$\mathcal{H} = (\mathbb{C}^{n \times n})^6$ equipped with the Frobenius ($\ell^2$) norm and real
inner product. -/
abbrev HighNAField (n : ℕ) : Type :=
  PiLp 2 (fun _ : PolIndex ↦ EuclideanSpace ℂ (Fin n × Fin n))
theorem highNAField_def (n : ℕ) :
    HighNAField n = PiLp 2 (fun _ : PolIndex ↦ EuclideanSpace ℂ (Fin n × Fin n)) := by rfl

/-- Product Hilbert space $\mathcal{H}^m$ of $m$-tuples of high-NA fields equipped with the $\ell^2$
product norm and real inner product. -/
abbrev HighNAFieldProd (n m : ℕ) : Type := PiLp 2 (fun _ : Fin m ↦ HighNAField n)
theorem highNAFieldProd_def (n m : ℕ) :
    HighNAFieldProd n m = PiLp 2 (fun _ : Fin m ↦ HighNAField n) := by rfl

/-- Coordinatewise extensionality for `HighNAField`. -/
theorem highNAField_ext {n : ℕ} {x y : HighNAField n} (h : ∀ c ξ, x c ξ = y c ξ) : x = y :=
  PiLp.ext fun c ↦ PiLp.ext fun ξ ↦ h c ξ

/-- Componentwise extensionality for `HighNAFieldProd`. -/
theorem highNAFieldProd_ext {n m : ℕ} {u v : HighNAFieldProd n m} (h : ∀ d, u d = v d) : u = v :=
  PiLp.ext h

/-- Squared Frobenius norm on `HighNAField n`:
$\|x\|^2 = \sum_{c \in \mathcal{I}} \sum_{\xi} |x_c[\xi]|^2$. -/
theorem norm_sq_highNAField {n : ℕ} (x : HighNAField n) :
    ‖x‖ ^ 2 = ∑ c : PolIndex, ∑ ξ : Fin n × Fin n, ‖x c ξ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun c _ ↦ EuclideanSpace.norm_sq_eq (x c)

/-- Real inner product on `HighNAField n`:
$\langle x, y \rangle_{\mathbb{R}} =
  \sum_{c \in \mathcal{I}} \sum_{\xi} \mathrm{Re}(x_c[\xi] \overline{y_c[\xi]})$. -/
theorem inner_highNAField {n : ℕ} (x y : HighNAField n) :
    ⟪x, y⟫_ℝ = ∑ c : PolIndex, ∑ ξ : Fin n × Fin n, (x c ξ * star (y c ξ)).re := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Complex.inner, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Real inner product on `HighNAField n` expressed via pointwise real inner products on `ℂ`. -/
theorem inner_highNAField_eq_sum_inner {n : ℕ} (x y : HighNAField n) :
    ⟪x, y⟫_ℝ = ∑ c : PolIndex, ∑ ξ : Fin n × Fin n, ⟪x c ξ, y c ξ⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ ↦ PiLp.inner_apply (x c) (y c)

/-- Squared norm on `HighNAFieldProd n m`: $\|w\|^2 = \sum_{d=0}^{m-1} \|w_d\|^2$. -/
theorem norm_sq_highNAFieldProd {n m : ℕ} (w : HighNAFieldProd n m) :
    ‖w‖ ^ 2 = ∑ d : Fin m, ‖w d‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ w

/-- Real inner product on `HighNAFieldProd n m`:
$\langle u, v \rangle_{\mathbb{R}} = \sum_{d=0}^{m-1} \langle u_d, v_d \rangle_{\mathbb{R}}$. -/
theorem inner_highNAFieldProd {n m : ℕ} (u v : HighNAFieldProd n m) :
    ⟪u, v⟫_ℝ = ∑ d : Fin m, ⟪u d, v d⟫_ℝ :=
  PiLp.inner_apply u v

private lemma continuous_sum_univ {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : ι → X → M}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

/-- Polarization-modulated field $(E_c \cdot z)_{c \in \mathcal{I}} \in \mathcal{H}$ induced by a
scalar pupil field $z \in \mathbb{C}^{n \times n}$. -/
noncomputable def polModulateField {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (z : Fin n × Fin n → ℂ) : HighNAField n :=
  WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦ (polWeight kX kY kZ c ξ : ℂ) * z ξ

theorem polModulateField_def {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) (z : Fin n × Fin n → ℂ) :
    polModulateField kX kY kZ z =
      WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦ (polWeight kX kY kZ c ξ : ℂ) * z ξ := by rfl

@[simp, grind =] theorem polModulateField_apply {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (z : Fin n × Fin n → ℂ) (c : PolIndex) (ξ : Fin n × Fin n) :
    polModulateField kX kY kZ z c ξ = (polWeight kX kY kZ c ξ : ℂ) * z ξ := by rfl

@[simp] theorem polModulateField_zero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    polModulateField kX kY kZ (0 : Fin n × Fin n → ℂ) = 0 := by
  apply highNAField_ext; intro c ξ; simp

theorem polModulateField_add {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (z₁ z₂ : Fin n × Fin n → ℂ) :
    polModulateField kX kY kZ (z₁ + z₂) =
      polModulateField kX kY kZ z₁ + polModulateField kX kY kZ z₂ := by
  apply highNAField_ext; intro c ξ; simp [mul_add]

theorem polModulateField_smul_real {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (a : ℝ) (z : Fin n × Fin n → ℂ) :
    polModulateField kX kY kZ (a • z) = a • polModulateField kX kY kZ z := by
  apply highNAField_ext; intro c ξ; simp [Complex.real_smul, mul_left_comm]

/-- Continuity of `polModulateField kX kY kZ` on $\mathbb{C}^{n \times n}$. -/
theorem continuous_polModulateField {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    Continuous (polModulateField kX kY kZ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ξ ↦ ?_)
  exact continuous_const.mul (continuous_apply ξ)

/-- Real inner product of $x \in \mathcal{H}$ with a polarization-modulated field
$(E_c \cdot z)_{c \in \mathcal{I}}$. -/
theorem inner_polModulateField_right {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (x : HighNAField n) (z : Fin n × Fin n → ℂ) :
    ⟪x, polModulateField kX kY kZ z⟫_ℝ =
      ∑ ξ : Fin n × Fin n,
        ((∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * x c ξ) * star (z ξ)).re := by
  rw [inner_highNAField, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Finset.sum_mul, ← Complex.re_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [polModulateField_apply, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  ring

/-- Squared norm identity $\|(E_c \cdot z)_{c \in \mathcal{I}}\|^2 = 2 \sum_{\xi} |z[\xi]|^2$ when
the wave vector field has unit Euclidean norm and $1 + k_{\mathrm{Z}} \neq 0$. -/
theorem norm_sq_polModulateField {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (z : Fin n × Fin n → ℂ) :
    ‖polModulateField kX kY kZ z‖ ^ 2 = 2 * ∑ ξ : Fin n × Fin n, ‖z ξ‖ ^ 2 := by
  rw [norm_sq_highNAField, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hterm : ∀ c : PolIndex,
      ‖polModulateField kX kY kZ z c ξ‖ ^ 2 = polWeight kX kY kZ c ξ ^ 2 * ‖z ξ‖ ^ 2 := fun c ↦ by
    rw [polModulateField_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.sum_mul, polWeight_sum_sq_eq_two hk_unit hk_den ξ]

/-! ### 2. Unitary Fourier Propagation, Vectorial PSF, and Propagated Amplitude -/

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- Phase-diversity 2D unitary Fourier propagation operator
$M_\varphi(x) = (\mathcal{F}(x_c \cdot e^{j\varphi}))_{c \in \mathcal{I}}$ on `HighNAField n`. -/
noncomputable def propOp {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n) : HighNAField n :=
  WithLp.toLp 2 fun c ↦ WithLp.toLp 2
    (Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦ x c ζ * Complex.exp (Complex.I * (φ ζ : ℂ)))

theorem propOp_def {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    propOp φ x = WithLp.toLp 2 fun c ↦ WithLp.toLp 2
      (Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦ x c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) := by rfl

@[simp, grind =] theorem propOp_apply {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (c : PolIndex) (ξ : Fin n × Fin n) :
    propOp φ x c ξ =
      (Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦ x c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) ξ := by rfl

@[simp] theorem propOp_zero {n : ℕ} (φ : Fin n × Fin n → ℝ) :
    propOp φ (0 : HighNAField n) = 0 := by
  apply highNAField_ext; intro c ξ
  have h0 : (fun _ : Fin n × Fin n ↦ (0 : ℂ)) = 0 := rfl
  simp [propOp_apply, h0]

theorem propOp_add {n : ℕ} (φ : Fin n × Fin n → ℝ) (x y : HighNAField n) :
    propOp φ (x + y) = propOp φ x + propOp φ y := by
  apply highNAField_ext; intro c ξ
  simp only [propOp_apply, PiLp.add_apply]
  have hfun : (fun ζ ↦ (x c ζ + y c ζ) * Complex.exp (Complex.I * (φ ζ : ℂ))) =
      (fun ζ ↦ x c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) +
        (fun ζ ↦ y c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) := by
    ext ζ; exact add_mul _ _ _
  rw [hfun, Matrix.mulVec_add, Pi.add_apply]

theorem propOp_smul_real {n : ℕ} (φ : Fin n × Fin n → ℝ) (a : ℝ) (x : HighNAField n) :
    propOp φ (a • x) = a • propOp φ x := by
  apply highNAField_ext; intro c ξ
  simp only [propOp_apply, PiLp.smul_apply]
  have hfun : (fun ζ ↦ (a • x c ζ) * Complex.exp (Complex.I * (φ ζ : ℂ))) =
      (a : ℂ) • (fun ζ ↦ x c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) := by
    ext ζ; simp [Complex.real_smul, mul_assoc]
  rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]

/-- Inverse phase-diversity 2D unitary Fourier propagation operator
$M_\varphi^{-1}(y) = (\mathcal{F}^{\mathrm{H}}(y_c) \cdot e^{-j\varphi})_{c \in \mathcal{I}}$. -/
noncomputable def propOpInv {n : ℕ} (φ : Fin n × Fin n → ℝ) (y : HighNAField n) : HighNAField n :=
  WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦
    ((Matrix.unitaryDFT2D n n)ᴴ *ᵥ fun ζ ↦ y c ζ) ξ * Complex.exp (-(Complex.I * (φ ξ : ℂ)))

theorem propOpInv_def {n : ℕ} (φ : Fin n × Fin n → ℝ) (y : HighNAField n) :
    propOpInv φ y = WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦
      ((Matrix.unitaryDFT2D n n)ᴴ *ᵥ fun ζ ↦ y c ζ) ξ *
        Complex.exp (-(Complex.I * (φ ξ : ℂ))) := by rfl

@[simp, grind =] theorem propOpInv_apply {n : ℕ} (φ : Fin n × Fin n → ℝ) (y : HighNAField n)
    (c : PolIndex) (ξ : Fin n × Fin n) :
    propOpInv φ y c ξ =
      ((Matrix.unitaryDFT2D n n)ᴴ *ᵥ fun ζ ↦ y c ζ) ξ *
        Complex.exp (-(Complex.I * (φ ξ : ℂ))) := by rfl

/-- Left inverse identity $M_\varphi^{-1}(M_\varphi(x)) = x$ for `[NeZero n]`. -/
@[simp] theorem propOpInv_propOp {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    propOpInv φ (propOp φ x) = x := by
  apply highNAField_ext; intro c ξ
  rw [propOpInv_apply]; simp_rw [propOp_apply]
  rw [Matrix.unitaryDFT2D_conjTranspose_mulVec_self, mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one]

/-- Right inverse identity $M_\varphi(M_\varphi^{-1}(y)) = y$ for `[NeZero n]`. -/
@[simp] theorem propOp_propOpInv {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) (y : HighNAField n) :
    propOp φ (propOpInv φ y) = y := by
  apply highNAField_ext; intro c ξ
  rw [propOp_apply]
  have hfun : (fun ζ ↦ propOpInv φ y c ζ * Complex.exp (Complex.I * (φ ζ : ℂ))) =
      (Matrix.unitaryDFT2D n n)ᴴ *ᵥ fun ω ↦ y c ω := by
    ext ζ
    rw [propOpInv_apply, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hfun, Matrix.unitaryDFT2D_mulVec_conjTranspose_self]

/-- Parseval norm-square identity for `propOp`:
$\sum_{\xi} \sum_{c \in \mathcal{I}} |M_\varphi(x)_c[\xi]|^2 = \|x\|^2$. -/
theorem sum_norm_sq_propOp {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    ∑ ξ : Fin n × Fin n, ∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Finset.sum_comm, norm_sq_highNAField]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [propOp_apply]
  rw [Matrix.sum_norm_sq_unitaryDFT2D_mulVec]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]

/-- Norm preservation $\|M_\varphi(x)\| = \|x\|$ for `[NeZero n]`. -/
@[simp] theorem norm_propOp {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    ‖propOp φ x‖ = ‖x‖ := by
  have hsq : ‖propOp φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_highNAField, ← Finset.sum_comm]; exact sum_norm_sq_propOp φ x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Real linear isometric equivalence $M_\varphi \colon \mathcal{H} \simeq_{\ell i} \mathcal{H}$
bundling `propOp` and `propOpInv` for `[NeZero n]`. -/
noncomputable def propOpLIE {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) :
    HighNAField n ≃ₗᵢ[ℝ] HighNAField n where
  toFun := propOp φ
  invFun := propOpInv φ
  map_add' := propOp_add φ
  map_smul' := propOp_smul_real φ
  left_inv := propOpInv_propOp φ
  right_inv := propOp_propOpInv φ
  norm_map' := norm_propOp φ

theorem propOpLIE_def {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) :
    (propOpLIE φ : HighNAField n → HighNAField n) = propOp φ := by rfl
@[simp, grind =] theorem propOpLIE_apply {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ)
    (x : HighNAField n) : propOpLIE φ x = propOp φ x := by rfl
@[simp, grind =] theorem propOpLIE_symm_apply {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ)
    (y : HighNAField n) : (propOpLIE φ).symm y = propOpInv φ y := by rfl
@[simp] theorem norm_propOpInv {n : ℕ} [NeZero n] (φ : Fin n × Fin n → ℝ) (y : HighNAField n) :
    ‖propOpInv φ y‖ = ‖y‖ := (propOpLIE φ).symm.norm_map y

/-- Continuity of `propOp φ` on `HighNAField n` for every $n \in \mathbb{N}$. -/
theorem continuous_propOp {n : ℕ} (φ : Fin n × Fin n → ℝ) : Continuous (propOp φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ξ ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_sum_univ fun ζ ↦ continuous_const.mul ?_
  have hζ : Continuous fun f : EuclideanSpace ℂ (Fin n × Fin n) ↦ f ζ :=
    PiLp.continuous_apply 2 (fun _ : Fin n × Fin n ↦ ℂ) ζ
  have hc : Continuous fun x : HighNAField n ↦ x c :=
    PiLp.continuous_apply 2 (fun _ : PolIndex ↦ EuclideanSpace ℂ (Fin n × Fin n)) c
  exact (hζ.comp hc).mul continuous_const

/-- Constituent Fresnel diffraction point-spread function
$p_c(\mathcal{A}, \Phi) = |\mathcal{F}(E_c \cdot \mathcal{A} \cdot e^{j\Phi})|^2$ for polarization
channel $c \in \mathcal{I}$. -/
noncomputable def constituentPSF {n : ℕ} (kX kY kZ amp Φ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) : ℝ :=
  ‖(Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦
    (polWeight kX kY kZ c ζ : ℂ) * (amp ζ : ℂ) * Complex.exp (Complex.I * (Φ ζ : ℂ))) ξ‖ ^ 2

theorem constituentPSF_def {n : ℕ} (kX kY kZ amp Φ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) :
    constituentPSF kX kY kZ amp Φ c ξ =
      ‖(Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦
        (polWeight kX kY kZ c ζ : ℂ) * (amp ζ : ℂ) *
          Complex.exp (Complex.I * (Φ ζ : ℂ))) ξ‖ ^ 2 := by rfl

@[simp, grind =] theorem constituentPSF_apply {n : ℕ} (kX kY kZ amp Φ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) :
    constituentPSF kX kY kZ amp Φ c ξ =
      ‖(Matrix.unitaryDFT2D n n *ᵥ fun ζ ↦
        (polWeight kX kY kZ c ζ : ℂ) * (amp ζ : ℂ) *
          Complex.exp (Complex.I * (Φ ζ : ℂ))) ξ‖ ^ 2 := by rfl

theorem constituentPSF_nonneg {n : ℕ} (kX kY kZ amp Φ : Fin n × Fin n → ℝ)
    (c : PolIndex) (ξ : Fin n × Fin n) : 0 ≤ constituentPSF kX kY kZ amp Φ c ξ := sq_nonneg _

/-- Vectorial point-spread function with phase diversity $\varphi$:
$I(\mathcal{A}, \Phi, \varphi) =
  \sum_{c \in \mathcal{I}} |\mathcal{F}(E_c \cdot \mathcal{A} \cdot e^{j(\Phi + \varphi)})|^2$. -/
noncomputable def vectorialPSF {n : ℕ} (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : ℝ :=
  ∑ c : PolIndex, constituentPSF kX kY kZ amp (fun ζ ↦ Φ ζ + φ ζ) c ξ

theorem vectorialPSF_def {n : ℕ} (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ) :
    vectorialPSF kX kY kZ amp Φ φ =
      fun ξ ↦ ∑ c : PolIndex, constituentPSF kX kY kZ amp (fun ζ ↦ Φ ζ + φ ζ) c ξ := by rfl

@[simp, grind =] theorem vectorialPSF_apply {n : ℕ} (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) :
    vectorialPSF kX kY kZ amp Φ φ ξ =
      ∑ c : PolIndex, constituentPSF kX kY kZ amp (fun ζ ↦ Φ ζ + φ ζ) c ξ := by rfl

theorem vectorialPSF_nonneg {n : ℕ} (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) : 0 ≤ vectorialPSF kX kY kZ amp Φ φ ξ :=
  Finset.sum_nonneg fun c _ ↦ constituentPSF_nonneg kX kY kZ amp (fun ζ ↦ Φ ζ + φ ζ) c ξ

/-- Agreement between `vectorialPSF` and the summed squared modulus of `propOp φ` applied to the
polarization-modulated pupil field $(E_c \cdot \mathcal{A} e^{j\Phi})_{c \in \mathcal{I}}$. -/
theorem vectorialPSF_eq_sum_norm_sq_propOp {n : ℕ} (kX kY kZ amp Φ φ : Fin n × Fin n → ℝ)
    (ξ : Fin n × Fin n) :
    vectorialPSF kX kY kZ amp Φ φ ξ =
      ∑ c : PolIndex,
        ‖propOp φ (polModulateField kX kY kZ
          (fun ζ ↦ (amp ζ : ℂ) * Complex.exp (Complex.I * (Φ ζ : ℂ)))) c ξ‖ ^ 2 := by
  rw [vectorialPSF_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [constituentPSF_apply, propOp_apply]
  have hfun : (fun ζ ↦ (polWeight kX kY kZ c ζ : ℂ) * (amp ζ : ℂ) *
        Complex.exp (Complex.I * ((Φ ζ + φ ζ : ℝ) : ℂ))) =
      fun ζ ↦ polModulateField kX kY kZ
        (fun ω ↦ (amp ω : ℂ) * Complex.exp (Complex.I * (Φ ω : ℂ))) c ζ *
          Complex.exp (Complex.I * (φ ζ : ℂ)) := by
    ext ζ
    rw [polModulateField_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [hfun]

/-- Propagated elementwise amplitude map
$\mathcal{G}_\varphi(x)[\xi] = \sqrt{\sum_{c \in \mathcal{I}} |M_\varphi(x)_c[\xi]|^2}$. -/
noncomputable def propAmp {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) : ℝ :=
  Real.sqrt (∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2)

theorem propAmp_def {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    propAmp φ x = fun ξ ↦ Real.sqrt (∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2) := by rfl

@[simp, grind =] theorem propAmp_apply {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) :
    propAmp φ x ξ = Real.sqrt (∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2) := by rfl

theorem propAmp_nonneg {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) : 0 ≤ propAmp φ x ξ := Real.sqrt_nonneg _

theorem propAmp_sq {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) : propAmp φ x ξ ^ 2 = ∑ c : PolIndex, ‖propOp φ x c ξ‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of the matrix-valued amplitude map $\mathcal{G}_\varphi$ on `HighNAField n`. -/
theorem continuous_propAmp {n : ℕ} (φ : Fin n × Fin n → ℝ) : Continuous (propAmp φ) := by
  refine continuous_pi fun ξ ↦ Real.continuous_sqrt.comp ?_
  refine continuous_sum_univ fun c ↦ ?_
  exact (((PiLp.continuous_apply 2 _ ξ).comp
    ((PiLp.continuous_apply 2 _ c).comp (continuous_propOp φ))).norm).pow 2

/-- Characterization of zeros of $\mathcal{G}_\varphi(x)[\xi]$: the propagated amplitude at $\xi$
vanishes if and only if every polarization component $M_\varphi(x)_c[\xi]$ vanishes. -/
theorem propAmp_eq_zero_iff {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) :
    propAmp φ x ξ = 0 ↔ ∀ c : PolIndex, propOp φ x c ξ = 0 := by
  rw [propAmp_apply, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

end Papers.arxiv_2107_10062
