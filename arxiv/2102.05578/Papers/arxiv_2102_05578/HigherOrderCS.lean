module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Higher-Order Chern–Simons Reduction, BRST Symmetry, and Residual Gauge Invariance

Formalizes Section 1 (`main.tex` L345–365) and the first half of Section 4 (`main.tex` L1234–1268)
of Hu–Zong (`arXiv:2102.05578v1`); the Fourier mode expansion, Hodge–Laplacian decomposition, and
$G_2$ smooth-form subspaces follow in `Papers.«arxiv-2102.05578».HigherOrderCSPartition`.

## Main declarations

- Real and complex smooth top-form integration on compact oriented manifolds:
  `smoothIntegralTopForm`, `smoothIntegralTopForm_mextDerivₗ`, `complexSmoothIntegralTopForm`,
  `complexSmoothIntegralTopForm_mextDerivₗ`, `complexSmoothIntegralTopForm_ofReal`.
- Temporal–spatial `dt`-decomposition on `M × L` (`main.tex` L345–365):
  `SplitPosForm`, `abelianHCSIntegrand`, `abelianHCSDensity`,
  `abelianHCSIntegrand_add_mextDeriv_eq`, `integral_abelianHCSIntegrand_eq`,
  `SplitMatForm`, `matrixWedge`, `matrixExtDeriv`, `matrixCurvature`, `cs5SpatialCoeff`,
  `nonAbelianHCSDensity`, `cs5SpatialCoeff_add_mextDeriv_eq`, `integral_cs5WedgePhi_eq`.
- Complex wedge product, BRST symmetry, and residual gauge invariance (`main.tex` L1236–1268):
  `cWedge`, `cWedge_apply`, `riemannianVolumeSmoothForm`, `BRSTFields`, `brstDelta`,
  `brstDelta_brstDelta`, `brstGaugeGhostTerm`, `brstGaugeGhostVar`, `brstGaugeGhostVar_eq_zero`,
  `complexHCSDensity`, `brstVarHCSDensity`, `brstVarHCSDensity_eq`, `gaugeFixedActionDensity`,
  `integral_dB_wedge_dB_wedge_phi_eq_zero`, `gaugeFixedActionDensity_shift_A0`,
  `gaugeFixedActionDensity_shift_B`.

## Source correspondence

- `main.tex` L345–365, `\eqref{aaa}`, `\eqref{mv}`: `SplitPosForm`, `abelianHCSIntegrand`,
  `integral_abelianHCSIntegrand_eq`, `SplitMatForm`, `cs5SpatialCoeff`,
  `integral_cs5WedgePhi_eq`.
- `main.tex` L1236–1268: `BRSTFields`, `brstDelta`, `brstDelta_brstDelta`,
  `brstGaugeGhostVar_eq_zero`, `brstVarHCSDensity_eq`, `gaugeFixedActionDensity`,
  `gaugeFixedActionDensity_shift_A0`, `gaugeFixedActionDensity_shift_B`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Real and complex smooth top-form integration on compact manifolds -/

section SmoothIntegration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Linear top-form integration map on a compact oriented manifold. -/
def smoothIntegralTopForm [CompactSpace M] {k : ℕ} (o : Manifold.Orientation I M (Fin k)) :
    SmoothForm I M ℝ k →ₗ[ℝ] ℝ where
  toFun := fun η ↦ integralTopForm o η.1
  map_add' η₁ η₂ :=
    integralTopForm_add_of_compactSpace o (η₁.isSmoothForm.of_le (by simp))
      (η₂.isSmoothForm.of_le (by simp))
  map_smul' c η := by
    rw [SmoothForm.smul_toRoughForm, integralTopForm_smul, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem smoothIntegralTopForm_apply [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (η : SmoothForm I M ℝ k) :
    smoothIntegralTopForm o η = integralTopForm o η.1 := by
  rw [smoothIntegralTopForm]; rfl

/-- Stokes' theorem on a closed oriented manifold for bundled `SmoothForm` exterior derivatives. -/
theorem smoothIntegralTopForm_mextDerivₗ [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] {k : ℕ} (o : Manifold.Orientation I M (Fin (k + 1)))
    (η : SmoothForm I M ℝ k) :
    smoothIntegralTopForm o (mextDerivₗ I k η) = 0 := by
  rw [smoothIntegralTopForm_apply, mextDerivₗ_apply]
  exact TauCeti.integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η.1).isCompact

/-- `ℂ`-linear top-form integration of complex-valued smooth forms on a compact oriented
manifold. -/
def complexSmoothIntegralTopForm [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) : SmoothForm I M ℂ k →ₗ[ℂ] ℂ where
  toFun := fun η ↦
    (smoothIntegralTopForm o (SmoothForm.mapCoeff Complex.reCLM η) : ℂ) +
      Complex.I * (smoothIntegralTopForm o (SmoothForm.mapCoeff Complex.imCLM η) : ℂ)
  map_add' η₁ η₂ := by simp only [map_add, Complex.ofReal_add]; ring
  map_smul' c η := by
    have hre : SmoothForm.mapCoeff Complex.reCLM (c • η) =
        c.re • SmoothForm.mapCoeff Complex.reCLM η -
          c.im • SmoothForm.mapCoeff Complex.imCLM η := by
      apply Subtype.ext; funext x; ext v
      simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.smul_toRoughForm,
        Complex.mul_re]
    have him : SmoothForm.mapCoeff Complex.imCLM (c • η) =
        c.re • SmoothForm.mapCoeff Complex.imCLM η +
          c.im • SmoothForm.mapCoeff Complex.reCLM η := by
      apply Subtype.ext; funext x; ext v
      simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.smul_toRoughForm,
        Complex.mul_im]
    rw [RingHom.id_apply, smul_eq_mul, hre, him]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      -(c.im : ℂ) * (smoothIntegralTopForm o (SmoothForm.mapCoeff Complex.imCLM η) : ℂ) * hI2

@[simp]
theorem complexSmoothIntegralTopForm_apply [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (η : SmoothForm I M ℂ k) :
    complexSmoothIntegralTopForm o η =
      (smoothIntegralTopForm o (SmoothForm.mapCoeff Complex.reCLM η) : ℂ) +
        Complex.I * (smoothIntegralTopForm o (SmoothForm.mapCoeff Complex.imCLM η) : ℂ) := by
  rw [complexSmoothIntegralTopForm]; rfl

/-- Complex Stokes' theorem on a closed oriented manifold: exact complex top-forms integrate to
zero. -/
theorem complexSmoothIntegralTopForm_mextDerivₗ [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] {k : ℕ} (o : Manifold.Orientation I M (Fin (k + 1)))
    (η : SmoothForm I M ℂ k) :
    complexSmoothIntegralTopForm o (mextDerivₗ I k η) = 0 := by
  rw [complexSmoothIntegralTopForm_apply, ← SmoothForm.mextDerivₗ_mapCoeff,
    ← SmoothForm.mextDerivₗ_mapCoeff, smoothIntegralTopForm_mextDerivₗ,
    smoothIntegralTopForm_mextDerivₗ]
  simp

/-- Complex top-form integration extends real top-form integration along `Complex.ofRealCLM`. -/
theorem complexSmoothIntegralTopForm_ofReal [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (η : SmoothForm I M ℝ k) :
    complexSmoothIntegralTopForm o (SmoothForm.mapCoeff Complex.ofRealCLM η) =
      (smoothIntegralTopForm o η : ℂ) := by
  have hre : SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mapCoeff Complex.ofRealCLM η) = η := by
    apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have him : SmoothForm.mapCoeff Complex.imCLM (SmoothForm.mapCoeff Complex.ofRealCLM η) = 0 := by
    apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [complexSmoothIntegralTopForm_apply, hre, him, map_zero]
  simp

end SmoothIntegration

/-! ### Section 1: Higher-order Chern–Simons reduction (`main.tex` L345–365) -/

section SplitFormDecls

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- A positive-degree `(k + 1)`-form on `M × L` decomposed at time `t` into `spatial + dt ∧ dtCoeff`
(`main.tex` L349), where `dt ∧ dt = 0`. -/
structure SplitPosForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) where
  /-- Purely spatial `(k + 1)`-form component on `M`. -/
  spatial : SmoothForm I M F (k + 1)
  /-- Coefficient `k`-form of `dt ∧ ·` on `M`. -/
  dtCoeff : SmoothForm I M F k

/-- A positive-degree `(k + 1)`-form on `M × L` with values in `Matrix (Fin n) (Fin n) ℝ`,
decomposed at time `t` into `spatial + dt ∧ dtCoeff` (`main.tex` L346–354). -/
structure SplitMatForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (n k : ℕ) where
  /-- Purely spatial matrix-valued `(k + 1)`-form on `M`. -/
  spatial : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + 1))
  /-- Matrix-valued `k`-form coefficient of `dt ∧ ·` on `M`. -/
  dtCoeff : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)

end SplitFormDecls

section HigherOrderCSReduction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private abbrev scast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ} (h : p = q) :
    SmoothForm I M F p ≃ₗ[ℝ] SmoothForm I M F q :=
  LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M F r) h

omit [FiniteDimensional ℝ E] in
@[simp]
private lemma scast_rfl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    (η : SmoothForm I M F p) : scast (I := I) (M := M) (rfl : p = p) η = η :=
  rfl

omit [FiniteDimensional ℝ E] in
private lemma scast_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    (h : p = q) : scast (I := I) (M := M) (F := F) h 0 = 0 := by
  subst h; rfl

omit [FiniteDimensional ℝ E] in
private lemma scast_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    (h : p = q) (α β : SmoothForm I M F p) :
    scast h (α + β) = scast h α + scast h β := by
  subst h; rfl

omit [FiniteDimensional ℝ E] in
private lemma scast_wedgeWith_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : F →L[ℝ] F →L[ℝ] F) (hμ : ∀ a b, μ a b = μ b a) {k l : ℕ}
    (α : SmoothForm I M F k) (β : SmoothForm I M F l) :
    SmoothForm.wedgeWith μ α β =
      (-1 : ℝ) ^ (k * l) • scast (Nat.add_comm l k) (SmoothForm.wedgeWith μ β α) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.wedgeWith_comm μ hμ α β x v, SmoothForm.smul_toRoughForm]
  exact (SmoothForm.cast_apply (Nat.add_comm l k) (SmoothForm.wedgeWith μ β α) x v).symm ▸ rfl

namespace SplitPosForm

/-- Graded wedge product `(α_s + dt ∧ α_t) ∧_μ (β_s + dt ∧ β_t)` of split positive-degree forms. -/
def wedgeWith {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {k l : ℕ}
    (α : SplitPosForm I M F₁ k) (β : SplitPosForm I M F₂ l) :
    SplitPosForm I M F₃ (k + l + 1) where
  spatial := scast (by omega) (SmoothForm.wedgeWith μ α.spatial β.spatial)
  dtCoeff := scast (by omega) (SmoothForm.wedgeWith μ α.dtCoeff β.spatial) +
    (-1 : ℝ) ^ (k + 1) • scast (by omega) (SmoothForm.wedgeWith μ α.spatial β.dtCoeff)

/-- Map coefficients of a `SplitPosForm` along a continuous linear map. -/
def mapCoeff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂) {k : ℕ}
    (α : SplitPosForm I M F₁ k) : SplitPosForm I M F₂ k where
  spatial := SmoothForm.mapCoeff L α.spatial
  dtCoeff := SmoothForm.mapCoeff L α.dtCoeff

/-- Addition of `SplitPosForm`s. -/
instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} :
    Add (SplitPosForm I M F k) where
  add α β := ⟨α.spatial + β.spatial, α.dtCoeff + β.dtCoeff⟩

/-- Real scalar multiplication on `SplitPosForm`s. -/
instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} :
    SMul ℝ (SplitPosForm I M F k) where
  smul c α := ⟨c • α.spatial, c • α.dtCoeff⟩

/-- Spatial `(k + 1)`-form lifted to `M × L` with zero `dt`-component. -/
def ofSpatial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (η : SmoothForm I M F (k + 1)) : SplitPosForm I M F k := ⟨η, 0⟩

/-- Decomposed connection $1$-form `\mathcal{A} = \mathcal{A}_0 dt + B = B + dt ∧ \mathcal{A}_0`
(`main.tex` L349). -/
def connSplit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₀ : SmoothForm I M F 0) (B : SmoothForm I M F 1) : SplitPosForm I M F 0 := ⟨B, A₀⟩

/-- Decomposed exterior derivative `d\mathcal{A} = d_M B + dt ∧ (Ḃ - d_M \mathcal{A}_0)` of
`\mathcal{A} = \mathcal{A}_0 dt + B` (`main.tex` L349–354). -/
def curvSplit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₀ : SmoothForm I M F 0) (B Bdot : SmoothForm I M F 1) : SplitPosForm I M F 1 :=
  ⟨mextDerivₗ I 1 B, Bdot - mextDerivₗ I 0 A₀⟩

end SplitPosForm

/-- The `dt`-component $7$-form on `M` of the abelian higher-order Chern–Simons $8$-form
`\mathcal{A} ∧ d\mathcal{A} ∧ d\mathcal{A} ∧ φ` (`main.tex` L359). -/
def abelianHCSIntegrand (A₀ : SmoothForm I M ℝ 0) (B Bdot : SmoothForm I M ℝ 1)
    (φ : SmoothForm I M ℝ 3) : SmoothForm I M ℝ 7 :=
  let μ := ContinuousLinearMap.mul ℝ ℝ
  let cA := SplitPosForm.connSplit A₀ B
  let dA := SplitPosForm.curvSplit A₀ B Bdot
  (SplitPosForm.wedgeWith μ (SplitPosForm.wedgeWith μ (SplitPosForm.wedgeWith μ cA dA) dA)
    (SplitPosForm.ofSpatial φ)).dtCoeff

/-- Reduced abelian higher-order Chern–Simons spatial integral density at time `t`
(`main.tex` L351–353, L1261):
`-2 ∫_M B ∧ d_M B ∧ Ḃ ∧ φ + 3 ∫_M \mathcal{A}_0 d_M B ∧ d_M B ∧ φ`. -/
def abelianHCSDensity [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℝ 0) (B Bdot : SmoothForm I M ℝ 1) : ℝ :=
  -2 * smoothIntegralTopForm o
      (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B (mextDerivₗ I 1 B)) Bdot) φ) +
    3 * smoothIntegralTopForm o
      (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge A₀ (mextDerivₗ I 1 B))
        (mextDerivₗ I 1 B)) φ)

omit [FiniteDimensional ℝ E] in
private lemma wedge_comm_2_1 (α : SmoothForm I M ℝ 2) (β : SmoothForm I M ℝ 1) :
    SmoothForm.wedge α β = SmoothForm.wedge β α := by
  have h := scast_wedgeWith_comm (ContinuousLinearMap.mul ℝ ℝ) mul_comm α β
  simpa only [SmoothForm.wedge_def, show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul,
    scast_rfl] using h

omit [FiniteDimensional ℝ E] in
private lemma wedge_comm_1_2 (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2) :
    SmoothForm.wedge α β = SmoothForm.wedge β α :=
  (wedge_comm_2_1 β α).symm

omit [FiniteDimensional ℝ E] in
private lemma wedge_comm_1_1 (α β : SmoothForm I M ℝ 1) :
    SmoothForm.wedge α β = -(SmoothForm.wedge β α) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.wedge_def, SmoothForm.wedge_def,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℝ) mul_comm α β x v,
    SmoothForm.neg_toRoughForm]
  simp

omit [FiniteDimensional ℝ E] in
private lemma wedge_assoc_1_1_2 (α β : SmoothForm I M ℝ 1) (γ : SmoothForm I M ℝ 2) :
    SmoothForm.wedge (SmoothForm.wedge α β) γ = SmoothForm.wedge α (SmoothForm.wedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact SmoothForm.wedge_assoc_apply α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma wedge_assoc_1_2_1 (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2)
    (γ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge (SmoothForm.wedge α β) γ = SmoothForm.wedge α (SmoothForm.wedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact SmoothForm.wedge_assoc_apply α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma wedge_1_1_2_swap (α β : SmoothForm I M ℝ 1) (γ : SmoothForm I M ℝ 2) :
    SmoothForm.wedge (SmoothForm.wedge α β) γ = SmoothForm.wedge (SmoothForm.wedge α γ) β := by
  rw [wedge_assoc_1_1_2 α β γ, wedge_comm_1_2 β γ]
  exact (wedge_assoc_1_2_1 α γ β).symm

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_wedge_0_1 (α : SmoothForm I M ℝ 0) (β : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (SmoothForm.wedge α β) =
      SmoothForm.wedge (mextDerivₗ I 0 α) β + SmoothForm.wedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_wedge, mextDerivₗ_apply, pow_zero, one_smul]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_wedge_closed_right {k l : ℕ} (α : SmoothForm I M ℝ k)
    {β : SmoothForm I M ℝ l} (hβ : mextDerivₗ I l β = 0) :
    mextDerivₗ I (k + l) (SmoothForm.wedge α β) =
      scast (show k + 1 + l = k + l + 1 by omega) (SmoothForm.wedge (mextDerivₗ I k α) β) := by
  apply Subtype.ext; funext x; ext v
  have h0 : mextDeriv β.1 = 0 := by simpa [mextDerivₗ_apply] using congrArg Subtype.val hβ
  have hz : ∀ w, (0 : TangentSpace I x [⋀^Fin (k + (l + 1))]→L[ℝ] ℝ) w = 0 := fun _ ↦ rfl
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, h0]
  simp only [RoughForm.wedge_def, RoughForm.wedgeWith_zero_right, Pi.zero_apply, hz, smul_zero,
    add_zero]
  dsimp only [scast]
  rw [SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, mextDerivₗ_apply]

private lemma abelianHCS_alg {V : Type*} [AddCommGroup V] [Module ℝ V] (x y z : V) :
    x + (-1 : ℝ) • (y - z) + (-1 : ℝ) • (y - z) + ((2 : ℝ) • -z + (2 : ℝ) • x) =
      (-2 : ℝ) • y + (3 : ℝ) • x := by
  module

omit [FiniteDimensional ℝ E] in
private lemma abelianHCSIntegrand_eq (A₀ : SmoothForm I M ℝ 0)
    (B Bdot : SmoothForm I M ℝ 1) (φ : SmoothForm I M ℝ 3) :
    let dA₀ := mextDerivₗ I 0 A₀
    let dB := mextDerivₗ I 1 B
    abelianHCSIntegrand A₀ B Bdot φ =
      SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge A₀ dB) dB) φ +
        (-1 : ℝ) • (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B dB) Bdot) φ -
          SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B dB) dA₀) φ) +
        (-1 : ℝ) • (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B dB) Bdot) φ -
          SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B dB) dA₀) φ) := by
  intro dA₀ dB
  have h_B_dA0 : SmoothForm.wedge (SmoothForm.wedge B dA₀) dB =
      SmoothForm.wedge (SmoothForm.wedge B dB) dA₀ :=
    wedge_1_1_2_swap B dA₀ dB
  have h_B_Bdot : SmoothForm.wedge (SmoothForm.wedge B Bdot) dB =
      SmoothForm.wedge (SmoothForm.wedge B dB) Bdot :=
    wedge_1_1_2_swap B Bdot dB
  dsimp only [abelianHCSIntegrand, SplitPosForm.wedgeWith, SplitPosForm.connSplit,
    SplitPosForm.curvSplit, SplitPosForm.ofSpatial]
  simp only [← SmoothForm.wedge_def, scast_rfl, map_zero, zero_add, add_zero, pow_one,
    show (-1 : ℝ) ^ (1 + 1 + 1) = -1 by norm_num, smul_zero,
    map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    show mextDerivₗ I 0 A₀ = dA₀ from rfl, show mextDerivₗ I 1 B = dB from rfl,
    h_B_dA0, h_B_Bdot]

omit [FiniteDimensional ℝ E] in
/-- Exact differential identity before integration for `abelianHCSIntegrand`: when `d_M φ = 0`,
`abelianHCSIntegrand` differs from `-2 B ∧ d_M B ∧ Ḃ ∧ φ + 3 \mathcal{A}_0 d_M B ∧ d_M B ∧ φ` by
the exact $7$-form `d_M (2 \mathcal{A}_0 B ∧ d_M B ∧ φ)`. -/
theorem abelianHCSIntegrand_add_mextDeriv_eq (A₀ : SmoothForm I M ℝ 0)
    (B Bdot : SmoothForm I M ℝ 1) {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0) :
    abelianHCSIntegrand A₀ B Bdot φ +
      mextDerivₗ I 6
        ((2 : ℝ) • SmoothForm.wedge
          (SmoothForm.wedge (SmoothForm.wedge A₀ B) (mextDerivₗ I 1 B)) φ) =
      (-2 : ℝ) •
          SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B (mextDerivₗ I 1 B)) Bdot) φ +
        (3 : ℝ) • SmoothForm.wedge
          (SmoothForm.wedge (SmoothForm.wedge A₀ (mextDerivₗ I 1 B)) (mextDerivₗ I 1 B)) φ := by
  have hddB : mextDerivₗ I 2 (mextDerivₗ I 1 B) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) B
  set dA₀ := mextDerivₗ I 0 A₀
  set dB := mextDerivₗ I 1 B
  have h_d_A0B : mextDerivₗ I 1 (SmoothForm.wedge A₀ B) =
      SmoothForm.wedge dA₀ B + SmoothForm.wedge A₀ dB :=
    mextDerivₗ_wedge_0_1 A₀ B
  have h_d_A0BdB : mextDerivₗ I 3 (SmoothForm.wedge (SmoothForm.wedge A₀ B) dB) =
      SmoothForm.wedge (SmoothForm.wedge dA₀ B) dB +
        SmoothForm.wedge (SmoothForm.wedge A₀ dB) dB := by
    have h := mextDerivₗ_wedge_closed_right (SmoothForm.wedge A₀ B) hddB
    rw [scast_rfl, h_d_A0B, map_add, LinearMap.add_apply] at h
    exact h
  have hexact :
      mextDerivₗ I 6 ((2 : ℝ) • SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge A₀ B) dB) φ) =
        (2 : ℝ) • SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge dA₀ B) dB) φ +
          (2 : ℝ) • SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge A₀ dB) dB) φ := by
    have h := mextDerivₗ_wedge_closed_right (SmoothForm.wedge (SmoothForm.wedge A₀ B) dB) hφ
    rw [scast_rfl, h_d_A0BdB, map_add, LinearMap.add_apply] at h
    rw [map_smul, h, smul_add]
  have h_dA0_B : SmoothForm.wedge (SmoothForm.wedge dA₀ B) dB =
      -(SmoothForm.wedge (SmoothForm.wedge B dB) dA₀) := by
    rw [wedge_comm_1_1 dA₀ B, map_neg, LinearMap.neg_apply]
    exact congrArg Neg.neg (wedge_1_1_2_swap B dA₀ dB)
  rw [abelianHCSIntegrand_eq A₀ B Bdot φ, hexact, h_dA0_B]
  simp only [map_neg, LinearMap.neg_apply]
  exact abelianHCS_alg _ _ _

/-- **Abelian $U(1)$ higher-order Chern–Simons reduction (`main.tex` L351–353, L359, L1261)**:
on a closed oriented $7$-manifold `M` with `d_M φ = 0`, integrating the `dt`-component of
`\mathcal{A} ∧ d\mathcal{A} ∧ d\mathcal{A} ∧ φ` yields
`-2 ∫_M B ∧ d_M B ∧ Ḃ ∧ φ + 3 ∫_M \mathcal{A}_0 d_M B ∧ d_M B ∧ φ`. -/
theorem integral_abelianHCSIntegrand_eq [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (A₀ : SmoothForm I M ℝ 0) (B Bdot : SmoothForm I M ℝ 1) {φ : SmoothForm I M ℝ 3}
    (hφ : mextDerivₗ I 3 φ = 0) :
    smoothIntegralTopForm o (abelianHCSIntegrand A₀ B Bdot φ) =
      abelianHCSDensity o φ A₀ B Bdot := by
  have hid := congrArg (smoothIntegralTopForm o)
    (abelianHCSIntegrand_add_mextDeriv_eq A₀ B Bdot hφ)
  rw [map_add, smoothIntegralTopForm_mextDerivₗ, add_zero, map_add, map_smul, map_smul] at hid
  simpa only [abelianHCSDensity, smul_eq_mul] using hid

/-! #### Non-abelian matrix-valued Chern–Simons $5$-form reduction (`main.tex` L346–354) -/

/-- Matrix-valued wedge product `(α ∧ β)_{ij} = ∑_m α_{im} ∧ β_{mj}` of matrix-valued smooth
forms (`main.tex` L346). -/
def matrixWedge {n k l : ℕ} (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + l)) :=
  fun i j ↦ ∑ m : Fin n, SmoothForm.wedge (α i m) (β m j)

/-- Entrywise exterior derivative `d_M` on matrix-valued smooth forms (`main.tex` L354). -/
def matrixExtDeriv {n : ℕ} (k : ℕ) (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + 1)) :=
  fun i j ↦ mextDerivₗ I k (α i j)

/-- Spatial curvature `F_B = d_M B + B ∧ B` of a matrix-valued $1$-form `B` (`main.tex` L354). -/
def matrixCurvature {n : ℕ} (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2) :=
  matrixExtDeriv 1 B + matrixWedge B B

private def mcast {n p q : ℕ} (h : p = q) (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ p)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ q) :=
  fun i j ↦ scast h (A i j)

omit [FiniteDimensional ℝ E] in
@[simp]
private lemma mcast_rfl {n p : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ p)) :
    mcast (I := I) (M := M) (rfl : p = p) A = A :=
  rfl

namespace SplitMatForm

/-- Graded wedge product `(α_s + dt ∧ α_t) ∧ (β_s + dt ∧ β_t)` of matrix-valued split forms. -/
def wedge {n k l : ℕ} (α : SplitMatForm I M n k) (β : SplitMatForm I M n l) :
    SplitMatForm I M n (k + l + 1) where
  spatial := mcast (by omega) (matrixWedge α.spatial β.spatial)
  dtCoeff := mcast (by omega) (matrixWedge α.dtCoeff β.spatial) +
    (-1 : ℝ) ^ (k + 1) • mcast (by omega) (matrixWedge α.spatial β.dtCoeff)

/-- Addition of matrix-valued split forms. -/
instance {n k : ℕ} : Add (SplitMatForm I M n k) where
  add α β := ⟨α.spatial + β.spatial, α.dtCoeff + β.dtCoeff⟩

/-- Real scalar multiplication on matrix-valued split forms. -/
instance {n k : ℕ} : SMul ℝ (SplitMatForm I M n k) where
  smul c α := ⟨c • α.spatial, c • α.dtCoeff⟩

/-- Decomposed connection $1$-form `\mathcal{A} = \mathcal{A}_0 dt + B = B + dt ∧ \mathcal{A}_0`
(`main.tex` L349). -/
def connSplit {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : SplitMatForm I M n 0 :=
  ⟨B, A₀⟩

/-- Decomposed exterior derivative `d\mathcal{A} = d_M B + dt ∧ (Ḃ - d_M \mathcal{A}_0)`
(`main.tex` L349–354). -/
def curvSplit {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B Bdot : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : SplitMatForm I M n 1 :=
  ⟨matrixExtDeriv 1 B, Bdot - matrixExtDeriv 0 A₀⟩

end SplitMatForm

/-- The `dt`-component $4$-form on `M` of the non-abelian Chern–Simons $5$-form
`CS₅(\mathcal{A}) = Tr(\mathcal{A} d\mathcal{A} d\mathcal{A} + \frac{3}{2} \mathcal{A}³ d\mathcal{A}
+ \frac{3}{5} \mathcal{A}⁵)` (`main.tex` L346) for `\mathcal{A} = \mathcal{A}_0 dt + B`. -/
def cs5SpatialCoeff {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B Bdot : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    SmoothForm I M ℝ 4 :=
  let cA := SplitMatForm.connSplit A₀ B
  let dA := SplitMatForm.curvSplit A₀ B Bdot
  let cA2 := SplitMatForm.wedge cA cA
  let cA3 := SplitMatForm.wedge cA2 cA
  let term1 := SplitMatForm.wedge (SplitMatForm.wedge cA dA) dA
  let term2 := (3 / 2 : ℝ) • SplitMatForm.wedge cA3 dA
  let term3 := (3 / 5 : ℝ) • SplitMatForm.wedge cA3 cA2
  Matrix.trace (term1 + term2 + term3).dtCoeff

/-- Reduced non-abelian higher-order Chern–Simons spatial integral density (`main.tex` L351–353):
`-∫_M Tr((B d_M B + d_M B B + \frac{3}{2} B³) Ḃ) ∧ φ + 3 ∫_M Tr(\mathcal{A}_0 F_B²) ∧ φ`. -/
def nonAbelianHCSDensity [CompactSpace M] {n : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B Bdot : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : ℝ :=
  let B2 := matrixWedge B B
  let B3 := matrixWedge B2 B
  let FB := matrixCurvature B
  let kin3 := matrixWedge B (matrixExtDeriv 1 B) + matrixWedge (matrixExtDeriv 1 B) B +
    (3 / 2 : ℝ) • B3
  (0 : ℝ) - smoothIntegralTopForm o (SmoothForm.wedge (Matrix.trace (matrixWedge kin3 Bdot)) φ) +
    3 * smoothIntegralTopForm o
      (SmoothForm.wedge (Matrix.trace (matrixWedge A₀ (matrixWedge FB FB))) φ)

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_add_left {n k l : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge (A₁ + A₂) B = matrixWedge A₁ B + matrixWedge A₂ B := by
  funext i j; simp [matrixWedge, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_add_right {n k l : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge A (B₁ + B₂) = matrixWedge A B₁ + matrixWedge A B₂ := by
  funext i j; simp [matrixWedge, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_sub_left {n k l : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge (A₁ - A₂) B = matrixWedge A₁ B - matrixWedge A₂ B := by
  funext i j; simp [matrixWedge, Finset.sum_sub_distrib]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_sub_right {n k l : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge A (B₁ - B₂) = matrixWedge A B₁ - matrixWedge A B₂ := by
  funext i j; simp [matrixWedge, Finset.sum_sub_distrib]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_smul_left {n k l : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge (c • A) B = c • matrixWedge A B := by
  funext i j; simp [matrixWedge, Finset.smul_sum]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_smul_right {n k l : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixWedge A (c • B) = c • matrixWedge A B := by
  funext i j; simp [matrixWedge, Finset.smul_sum]

omit [FiniteDimensional ℝ E] in
private lemma matrixWedge_assoc_apply {n k l m : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ m))
    (i j : Fin n) (x : M) (v : Fin (k + l + m) → TangentSpace I x) :
    (matrixWedge (matrixWedge A B) C i j).1 x v =
      (matrixWedge A (matrixWedge B C) i j).1 x (v ∘ Fin.cast (Nat.add_assoc k l m).symm) := by
  simp only [matrixWedge, map_sum, LinearMap.sum_apply, Finset.sum_apply, Submodule.coe_sum,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    SmoothForm.wedge_assoc_apply (A i p) (B p q) (C q j) x v

omit [FiniteDimensional ℝ E] in
private lemma trace_matrixWedge_comm_apply {n k l : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l))
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (Matrix.trace (matrixWedge A B)).1 x v =
      (-1 : ℝ) ^ (k * l) •
        (Matrix.trace (matrixWedge B A)).1 x (v ∘ Fin.cast (Nat.add_comm l k)) := by
  simp only [Matrix.trace, Matrix.diag, matrixWedge, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    SmoothForm.wedge_comm (A i j) (B j i) x v

omit [FiniteDimensional ℝ E] in
private lemma trace_matrixExtDeriv {n k : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    Matrix.trace (matrixExtDeriv k A) = mextDerivₗ I k (Matrix.trace A) := by
  simp [Matrix.trace, Matrix.diag, matrixExtDeriv]

omit [FiniteDimensional ℝ E] in
private lemma matrixExtDeriv_add {n k : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matrixExtDeriv k (A + B) = matrixExtDeriv k A + matrixExtDeriv k B := by
  funext i j; simp [matrixExtDeriv]

omit [FiniteDimensional ℝ E] in
private lemma matrixExtDeriv_smul {n k : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matrixExtDeriv k (c • A) = c • matrixExtDeriv k A := by
  funext i j; simp [matrixExtDeriv]

omit [FiniteDimensional ℝ E] in
private lemma matrixExtDeriv_matrixExtDeriv {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matrixExtDeriv (k + 1) (matrixExtDeriv k A) = 0 := by
  funext i j; apply Subtype.ext; simp [matrixExtDeriv]

omit [FiniteDimensional ℝ E] in
private lemma matrixExtDeriv_matrixWedge {n k l : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matrixExtDeriv (k + l) (matrixWedge A B) =
      mcast (show k + 1 + l = k + l + 1 by omega) (matrixWedge (matrixExtDeriv k A) B) +
      (-1 : ℝ) ^ k •
        mcast (show k + (l + 1) = k + l + 1 by omega) (matrixWedge A (matrixExtDeriv l B)) := by
  funext i j
  simp only [matrixExtDeriv, matrixWedge, mcast, map_sum, Matrix.add_apply, Matrix.smul_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ SmoothForm.mextDerivₗ_wedge (A i m) (B m j)

omit [FiniteDimensional ℝ E] in
/-- Exact $4$-form identity on `M` for the non-abelian `CS₅(\mathcal{A})` `dt`-coefficient
(`main.tex` L346–353): adding `d_M Tr(\mathcal{A}_0 (B d_M B + d_M B B + \frac{3}{2} B³))`
produces `-Tr((B d_M B + d_M B B + \frac{3}{2} B³) Ḃ) + 3 Tr(\mathcal{A}_0 F_B²)`. -/
theorem cs5SpatialCoeff_add_mextDeriv_eq {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B Bdot : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    let B2 := matrixWedge B B
    let B3 := matrixWedge B2 B
    let FB := matrixCurvature B
    let kin3 := matrixWedge B (matrixExtDeriv 1 B) + matrixWedge (matrixExtDeriv 1 B) B +
      (3 / 2 : ℝ) • B3
    cs5SpatialCoeff A₀ B Bdot + mextDerivₗ I 3 (Matrix.trace (matrixWedge A₀ kin3)) =
      -Matrix.trace (matrixWedge kin3 Bdot) +
        (3 : ℝ) • Matrix.trace (matrixWedge A₀ (matrixWedge FB FB)) := by
  intro B2 B3 FB kin3
  have hddB : matrixExtDeriv 2 (matrixExtDeriv 1 B) = 0 := matrixExtDeriv_matrixExtDeriv B
  set dA₀ := matrixExtDeriv 0 A₀
  set dB := matrixExtDeriv 1 B
  have hdB2 : matrixExtDeriv 2 B2 = matrixWedge dB B - matrixWedge B dB := by
    have h := matrixExtDeriv_matrixWedge B B
    rw [mcast_rfl, mcast_rfl, pow_one] at h
    have hsub : ∀ X Y : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3),
        X + (-1 : ℝ) • Y = X - Y := by
      intro X Y; module
    exact h.trans (hsub _ _)
  have hdB3 : matrixExtDeriv 3 B3 =
      matrixWedge (matrixWedge dB B) B - matrixWedge (matrixWedge B dB) B +
        matrixWedge B2 dB := by
    have h := matrixExtDeriv_matrixWedge B2 B
    rw [mcast_rfl, mcast_rfl, hdB2, matrixWedge_sub_left,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul] at h
    exact h
  have hd_kin3 : matrixExtDeriv 3 kin3 =
      (2 : ℝ) • matrixWedge dB dB + (3 / 2 : ℝ) •
        (matrixWedge (matrixWedge dB B) B - matrixWedge (matrixWedge B dB) B +
          matrixWedge B2 dB) := by
    dsimp only [kin3]
    rw [matrixExtDeriv_add, matrixExtDeriv_add, matrixExtDeriv_smul, hdB3]
    have h1 : matrixExtDeriv 3 (matrixWedge B dB) = matrixWedge dB dB := by
      have h := matrixExtDeriv_matrixWedge B dB
      rw [mcast_rfl, mcast_rfl, hddB] at h
      have hz : matrixWedge B (0 : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3)) = 0 := by
        funext i j; simp [matrixWedge]
      rw [hz, smul_zero, add_zero] at h
      exact h
    have h2 : matrixExtDeriv 3 (matrixWedge dB B) = matrixWedge dB dB := by
      have h := matrixExtDeriv_matrixWedge dB B
      rw [mcast_rfl, mcast_rfl, hddB] at h
      have hz : matrixWedge (0 : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3)) B = 0 := by
        funext i j; simp [matrixWedge]
      rw [hz, zero_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul] at h
      exact h
    rw [h1, h2]; module
  have hexact : mextDerivₗ I 3 (Matrix.trace (matrixWedge A₀ kin3)) =
      Matrix.trace (matrixWedge dA₀ kin3) +
        Matrix.trace (matrixWedge A₀ (matrixExtDeriv 3 kin3)) := by
    rw [← trace_matrixExtDeriv]
    have h := matrixExtDeriv_matrixWedge A₀ kin3
    rw [mcast_rfl, mcast_rfl, pow_zero, one_smul] at h
    rw [h, Matrix.trace_add]
  have mw_011 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (β γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_012 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_021 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_022 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (β γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_031 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_101 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_102 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_111 (α β γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_112 (α β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_121 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_201 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_202 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_211 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
      (β γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have mw_301 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
      (γ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      matrixWedge (matrixWedge α β) γ = matrixWedge α (matrixWedge β γ) := by
    funext i j; apply Subtype.ext; funext x; ext v; exact matrixWedge_assoc_apply α β γ i j x v
  have tr_13 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3)) :
      Matrix.trace (matrixWedge α β) = -Matrix.trace (matrixWedge β α) := by
    apply Subtype.ext; funext x; ext v
    simpa [show (-1 : ℝ) ^ (1 * 3) = -1 by norm_num, neg_one_smul] using
      trace_matrixWedge_comm_apply α β x v
  have tr_31 (α : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3))
      (β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
      Matrix.trace (matrixWedge α β) = -Matrix.trace (matrixWedge β α) := by
    apply Subtype.ext; funext x; ext v
    simpa [show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num, neg_one_smul] using
      trace_matrixWedge_comm_apply α β x v
  have tr_22 (α β : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
      Matrix.trace (matrixWedge α β) = Matrix.trace (matrixWedge β α) := by
    apply Subtype.ext; funext x; ext v
    simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using
      trace_matrixWedge_comm_apply α β x v
  have tr_dA0_BdB : Matrix.trace (matrixWedge dA₀ (matrixWedge B dB)) =
      -Matrix.trace (matrixWedge (matrixWedge B dB) dA₀) := tr_13 dA₀ (matrixWedge B dB)
  have tr_dA0_dBB : Matrix.trace (matrixWedge dA₀ (matrixWedge dB B)) =
      -Matrix.trace (matrixWedge (matrixWedge dB B) dA₀) := tr_13 dA₀ (matrixWedge dB B)
  have tr_dA0_B3 : Matrix.trace (matrixWedge dA₀ B3) =
      -Matrix.trace (matrixWedge B3 dA₀) := tr_13 dA₀ B3
  have tr_B_dA0_dB : Matrix.trace (matrixWedge (matrixWedge B dA₀) dB) =
      Matrix.trace (matrixWedge (matrixWedge dB B) dA₀) := by
    rw [tr_22, ← mw_211]
  have tr_B_Bdot_dB : Matrix.trace (matrixWedge (matrixWedge B Bdot) dB) =
      Matrix.trace (matrixWedge (matrixWedge dB B) Bdot) := by
    rw [tr_22, ← mw_211]
  have tr_B2A0_dB :
      Matrix.trace (matrixWedge (matrixWedge B2 A₀) dB) =
        Matrix.trace (matrixWedge A₀ (matrixWedge dB B2)) := by
    rw [mw_202, tr_22, mw_022]
  have tr_A0B_B_dB :
      Matrix.trace (matrixWedge (matrixWedge (matrixWedge A₀ B) B) dB) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B2 dB)) := by
    rw [mw_011, mw_022]
  have tr_A0_B_dB_B :
      Matrix.trace (matrixWedge A₀ (matrixWedge (matrixWedge B dB) B)) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B (matrixWedge dB B))) := by
    rw [mw_121]
  have tr_A0_dB_B_B :
      Matrix.trace (matrixWedge A₀ (matrixWedge (matrixWedge dB B) B)) =
        Matrix.trace (matrixWedge A₀ (matrixWedge dB B2)) := by
    rw [mw_211]
  have tr_A0B4_3 :
      Matrix.trace (matrixWedge (matrixWedge B2 A₀) B2) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    rw [mw_202, tr_22, mw_022]
  have tr_A0B4_5 :
      Matrix.trace (matrixWedge (matrixWedge (matrixWedge A₀ B) B) B2) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    rw [mw_011, mw_022]
  have tr_A0B4_2 :
      Matrix.trace (matrixWedge (matrixWedge (matrixWedge B A₀) B) B2) =
        -Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    rw [mw_101, mw_112, tr_13, mw_012, mw_031, ← mw_111, mw_211]
  have tr_A0B4_4 :
      Matrix.trace (matrixWedge (matrixWedge B3 A₀) B) =
        -Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    rw [mw_301, tr_31]
    have h013 : matrixWedge (matrixWedge A₀ B) B3 = matrixWedge A₀ (matrixWedge B B3) := by
      funext i j; apply Subtype.ext; funext x; ext v
      exact matrixWedge_assoc_apply A₀ B B3 i j x v
    have h121 : matrixWedge B B3 = matrixWedge B2 B2 := by
      dsimp only [B3, B2]; rw [mw_111, ← mw_112]
    rw [h013, h121]
  have tr_A0B4_6 :
      Matrix.trace (matrixWedge B3 (matrixWedge A₀ B)) =
        -Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    rw [← mw_301, tr_A0B4_4]
  have tr_A0B4_7 :
      Matrix.trace (matrixWedge B3 (matrixWedge B A₀)) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B2 B2)) := by
    have h04 : Matrix.trace (matrixWedge (matrixWedge B3 B) A₀) =
        Matrix.trace (matrixWedge A₀ (matrixWedge B3 B)) := by
      apply Subtype.ext; funext x; ext v
      simpa [show (-1 : ℝ) ^ (4 * 0) = 1 by norm_num] using
        trace_matrixWedge_comm_apply (matrixWedge B3 B) A₀ x v
    have h310 : matrixWedge B3 (matrixWedge B A₀) = matrixWedge (matrixWedge B3 B) A₀ := by
      funext i j; apply Subtype.ext; funext x; ext v
      exact (matrixWedge_assoc_apply B3 B A₀ i j x v).symm
    rw [h310, h04]; dsimp only [B3]; rw [mw_211]
  have tr_BA0_BdB_neg :
      Matrix.trace (matrixWedge (matrixWedge (matrixWedge B A₀) B) dB) =
        -Matrix.trace (matrixWedge A₀ (matrixWedge B (matrixWedge dB B))) := by
    rw [mw_101, mw_112, tr_13, mw_012, mw_031, mw_121]
  have hadd_dt {k : ℕ} (a b : SplitMatForm I M n k) :
      (a + b).dtCoeff = a.dtCoeff + b.dtCoeff := rfl
  have hsmul_dt {k : ℕ} (r : ℝ) (a : SplitMatForm I M n k) :
      (r • a).dtCoeff = r • a.dtCoeff := rfl
  rw [hexact, hd_kin3]
  dsimp only [cs5SpatialCoeff]
  rw [hadd_dt, hadd_dt, hsmul_dt, hsmul_dt]
  dsimp only [SplitMatForm.wedge, SplitMatForm.connSplit, SplitMatForm.curvSplit,
    FB, matrixCurvature, kin3]
  simp only [mcast_rfl, show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num,
    show (-1 : ℝ) ^ (0 + 1 + 1 + 1) = -1 by norm_num,
    show (-1 : ℝ) ^ (0 + 0 + 1 + 1) = 1 by norm_num, one_smul,
    matrixWedge_add_left, matrixWedge_add_right, matrixWedge_sub_left, matrixWedge_sub_right,
    matrixWedge_smul_left, matrixWedge_smul_right,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
  change _ = _
  simp only [show matrixExtDeriv 1 B = dB from rfl, show matrixExtDeriv 0 A₀ = dA₀ from rfl,
    show matrixWedge B B = B2 from rfl, show matrixWedge B2 B = B3 from rfl,
    tr_dA0_BdB, tr_dA0_dBB, tr_dA0_B3, tr_B_dA0_dB, tr_B_Bdot_dB,
    tr_BA0_BdB_neg, tr_B2A0_dB, tr_A0B_B_dB, tr_A0_B_dB_B, tr_A0_dB_B_B,
    tr_A0B4_2, tr_A0B4_3, tr_A0B4_5, tr_A0B4_6, tr_A0B4_7, mw_022]
  module

/-- **Non-abelian higher-order Chern–Simons reduction (`main.tex` L346–353, `\eqref{mv}`)**:
on a closed oriented $7$-manifold `M` with `d_M φ = 0`, integrating `CS₅(\mathcal{A})|_{dt} ∧ φ`
yields `-∫_M Tr((B d_M B + d_M B B + \frac{3}{2} B³) Ḃ) ∧ φ + 3 ∫_M Tr(\mathcal{A}_0 F_B²) ∧ φ`. -/
theorem integral_cs5WedgePhi_eq [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (A₀ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B Bdot : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0) :
    smoothIntegralTopForm o (SmoothForm.wedge (cs5SpatialCoeff A₀ B Bdot) φ) =
      nonAbelianHCSDensity o φ A₀ B Bdot := by
  let B2 := matrixWedge B B
  let B3 := matrixWedge B2 B
  let kin3 := matrixWedge B (matrixExtDeriv 1 B) + matrixWedge (matrixExtDeriv 1 B) B +
    (3 / 2 : ℝ) • B3
  have hexact :
      mextDerivₗ I 6 (SmoothForm.wedge (Matrix.trace (matrixWedge A₀ kin3)) φ) =
        SmoothForm.wedge (mextDerivₗ I 3 (Matrix.trace (matrixWedge A₀ kin3))) φ :=
    mextDerivₗ_wedge_closed_right (Matrix.trace (matrixWedge A₀ kin3)) hφ
  have h4 := congrArg (fun η : SmoothForm I M ℝ 4 ↦ SmoothForm.wedge η φ)
    (cs5SpatialCoeff_add_mextDeriv_eq A₀ B Bdot)
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply] at h4
  rw [← hexact] at h4
  have hint := congrArg (smoothIntegralTopForm o) h4
  rw [map_add, smoothIntegralTopForm_mextDerivₗ, add_zero, map_add, map_neg, map_smul] at hint
  simpa only [nonAbelianHCSDensity, smul_eq_mul, zero_sub] using hint

end HigherOrderCSReduction

/-! ### Complex wedge product and Section 4 BRST / residual gauge invariance -/

section BRSTFieldsDecl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Ghost/bosonic field configuration `(A₀, B, Ḃ, c, ċ, c̄, φ_lm)` for the BRST symmetry of
Section 4 (`main.tex` L1236–1245). -/
structure BRSTFields (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Temporal gauge component `\mathcal{A}_0`. -/
  A₀ : SmoothForm I M ℂ 0
  /-- Spatial $1$-form gauge field `B`. -/
  B : SmoothForm I M ℂ 1
  /-- Time derivative `Ḃ = ∂_t B`. -/
  Bdot : SmoothForm I M ℂ 1
  /-- Faddeev–Popov ghost `c`. -/
  c : SmoothForm I M ℂ 0
  /-- Time derivative `ċ = ∂_t c`. -/
  cdot : SmoothForm I M ℂ 0
  /-- Antighost `c̄`. -/
  cbar : SmoothForm I M ℂ 0
  /-- Lagrange multiplier `φ` enforcing gauge fixing (`main.tex` L1236). -/
  phiLM : SmoothForm I M ℂ 0

end BRSTFieldsDecl

section BRSTAndResidualGauge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Complex-valued wedge product `α ∧ β` on `SmoothForm I M ℂ`. -/
def cWedge {k l : ℕ} :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ l →ₗ[ℂ] SmoothForm I M ℂ (k + l) where
  toFun := fun α ↦
    { toFun := fun β ↦ SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β
      map_add' := fun β₁ β₂ ↦ map_add _ β₁ β₂
      map_smul' := fun c β ↦ by
        rw [RingHom.id_apply]
        exact SmoothForm.wedgeWith_smul_right_of_map_smul (ContinuousLinearMap.mul ℝ ℂ)
          (fun a b ↦ by
            simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
            ring) α β }
  map_add' α₁ α₂ := by
    ext β : 1
    exact LinearMap.congr_fun
      (map_add (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)) α₁ α₂) β
  map_smul' c α := by
    ext β : 1
    rw [RingHom.id_apply, LinearMap.smul_apply]
    exact SmoothForm.wedgeWith_smul_left_of_map_smul (ContinuousLinearMap.mul ℝ ℂ)
      (fun a b ↦ by
        simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
        ring) α β

omit [FiniteDimensional ℝ E] in
@[simp]
theorem cWedge_apply {k l : ℕ} (α : SmoothForm I M ℂ k) (β : SmoothForm I M ℂ l) :
    cWedge α β = SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β := by
  rw [cWedge]; rfl

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_1_1 (α β : SmoothForm I M ℂ 1) : cWedge α β = -cWedge β α := by
  apply Subtype.ext; funext x; ext v
  rw [cWedge_apply, cWedge_apply,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm α β x v,
    SmoothForm.neg_toRoughForm]
  simp

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_2_1 (α : SmoothForm I M ℂ 2) (β : SmoothForm I M ℂ 1) :
    cWedge α β = cWedge β α := by
  apply Subtype.ext; funext x; ext v
  rw [cWedge_apply, cWedge_apply,
    SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm α β x v]
  simp

omit [FiniteDimensional ℝ E] in
private lemma cWedge_comm_1_2 (α : SmoothForm I M ℂ 1) (β : SmoothForm I M ℂ 2) :
    cWedge α β = cWedge β α :=
  (cWedge_comm_2_1 β α).symm

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_apply {a b c : ℕ} (α : SmoothForm I M ℂ a)
    (β : SmoothForm I M ℂ b) (γ : SmoothForm I M ℂ c)
    (x : M) (v : Fin (a + b + c) → TangentSpace I x) :
    (cWedge (cWedge α β) γ).1 x v =
      (cWedge α (cWedge β γ)).1 x (v ∘ Fin.cast (Nat.add_assoc a b c).symm) := by
  rw [cWedge_apply, cWedge_apply, cWedge_apply, cWedge_apply]
  exact SmoothForm.wedgeWith_assoc_apply (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.mul ℝ ℂ) (fun x y z ↦ by
      simp only [ContinuousLinearMap.mul_apply']; ring) α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_1_2_1 (α : SmoothForm I M ℂ 1) (β : SmoothForm I M ℂ 2)
    (γ : SmoothForm I M ℂ 1) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma cWedge_assoc_1_1_2 (α β : SmoothForm I M ℂ 1) (γ : SmoothForm I M ℂ 2) :
    cWedge (cWedge α β) γ = cWedge α (cWedge β γ) := by
  apply Subtype.ext; funext x; ext v; exact cWedge_assoc_apply α β γ x v

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_0_1 (α : SmoothForm I M ℂ 0) (β : SmoothForm I M ℂ 1) :
    mextDerivₗ I 1 (cWedge α β) =
      cWedge (mextDerivₗ I 0 α) β + cWedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply, pow_zero, one_smul]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_2_1 (α : SmoothForm I M ℂ 2) (β : SmoothForm I M ℂ 1) :
    mextDerivₗ I 3 (cWedge α β) =
      cWedge (mextDerivₗ I 2 α) β + cWedge α (mextDerivₗ I 1 β) := by
  apply Subtype.ext; funext x; ext v
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  congr 1

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right {k l : ℕ} (α : SmoothForm I M ℂ k)
    {β : SmoothForm I M ℂ l} (hβ : mextDerivₗ I l β = 0) :
    mextDerivₗ I (k + l) (cWedge α β) =
      scast (show k + 1 + l = k + l + 1 by omega) (cWedge (mextDerivₗ I k α) β) := by
  apply Subtype.ext; funext x; ext v
  have h0 : mextDeriv β.1 = 0 := by simpa [mextDerivₗ_apply] using congrArg Subtype.val hβ
  have hz : ∀ w, (0 : TangentSpace I x [⋀^Fin (k + (l + 1))]→L[ℝ] ℂ) w = 0 := fun _ ↦ rfl
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply, h0, RoughForm.wedgeWith_zero_right]
  simp only [Pi.zero_apply, hz, smul_zero, add_zero]
  dsimp only [scast]
  rw [SmoothForm.cast_apply, cWedge_apply, SmoothForm.coe_wedgeWith, mextDerivₗ_apply]

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_0_2 (α : SmoothForm I M ℂ 0)
    {β : SmoothForm I M ℂ 2} (hβ : mextDerivₗ I 2 β = 0) :
    mextDerivₗ I 2 (cWedge α β) = cWedge (mextDerivₗ I 0 α) β :=
  mextDerivₗ_cWedge_closed_right α hβ

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_1_2 (α : SmoothForm I M ℂ 1)
    {β : SmoothForm I M ℂ 2} (hβ : mextDerivₗ I 2 β = 0) :
    mextDerivₗ I 3 (cWedge α β) = cWedge (mextDerivₗ I 1 α) β :=
  mextDerivₗ_cWedge_closed_right α hβ

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_cWedge_closed_right_3_3 (α β : SmoothForm I M ℂ 3)
    (hβ : mextDerivₗ I 3 β = 0) :
    mextDerivₗ I 6 (cWedge α β) = cWedge (mextDerivₗ I 3 α) β :=
  mextDerivₗ_cWedge_closed_right α hβ

/-- BRST differential `δ` (`main.tex` L1238–1240):
`δ\mathcal{A}_0 = -ċ`, `δB = -d_M c`, `δḂ = -d_M ċ`, `δc̄ = i φ`, `δφ = δc = δċ = 0`. -/
def brstDelta (f : BRSTFields I M) : BRSTFields I M where
  A₀ := -f.cdot
  B := -mextDerivₗ I 0 f.c
  Bdot := -mextDerivₗ I 0 f.cdot
  c := 0
  cdot := 0
  cbar := Complex.I • f.phiLM
  phiLM := 0

omit [FiniteDimensional ℝ E] in
/-- Nilpotency `δ² = 0` of the BRST transformation (`main.tex` L1238–1240). -/
theorem brstDelta_brstDelta (f : BRSTFields I M) :
    brstDelta (brstDelta f) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  dsimp only [brstDelta]
  simp only [map_zero, neg_zero, smul_zero]

/-- Pointwise gauge-fixing and ghost Lagrangian `\mathcal{A}_0 φ - i c̄ ċ` (`main.tex` L1243). -/
def brstGaugeGhostTerm (f : BRSTFields I M) (x : M) : ℂ :=
  f.A₀.1 x 0 * f.phiLM.1 x 0 - Complex.I * (f.cbar.1 x 0 * f.cdot.1 x 0)

/-- Super-graded BRST variation of `\mathcal{A}_0 φ - i c̄ ċ` (`main.tex` L1238–1243), accounting
for the odd Grassmann parity of `δ` and `c̄` (`δ(c̄ ċ) = (δc̄) ċ - c̄ (δċ)`). -/
def brstGaugeGhostVar (f : BRSTFields I M) (x : M) : ℂ :=
  let df := brstDelta f
  (df.A₀.1 x 0 * f.phiLM.1 x 0 + f.A₀.1 x 0 * df.phiLM.1 x 0) -
    Complex.I * (df.cbar.1 x 0 * f.cdot.1 x 0 - f.cbar.1 x 0 * df.cdot.1 x 0)

omit [FiniteDimensional ℝ E] in
/-- **BRST invariance of the gauge-fixing + ghost term (`main.tex` L1238–1243)**:
`δ(\mathcal{A}_0 φ - i c̄ ċ) = -ċ φ - i (i φ) ċ = 0`. -/
theorem brstGaugeGhostVar_eq_zero (f : BRSTFields I M) (x : M) :
    brstGaugeGhostVar f x = 0 := by
  have hzero : ((0 : SmoothForm I M ℂ 0).1 x 0 : ℂ) = 0 := rfl
  dsimp only [brstGaugeGhostVar, brstDelta]
  rw [hzero]
  simp only [SmoothForm.neg_toRoughForm, SmoothForm.smul_toRoughForm, Pi.neg_apply, Pi.smul_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_zero, add_zero, sub_zero]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(f.phiLM.1 x 0) * (f.cdot.1 x 0) * hI2

/-- Complexified higher-order Chern–Simons spatial integral density (`main.tex` L1243, L1261). -/
def complexHCSDensity [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0) (B Bdot : SmoothForm I M ℂ 1) : ℂ :=
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  (-2 : ℂ) * complexSmoothIntegralTopForm o
      (cWedge (cWedge (cWedge B (mextDerivₗ I 1 B)) Bdot) φℂ) +
    3 * complexSmoothIntegralTopForm o
      (cWedge (cWedge (cWedge A₀ (mextDerivₗ I 1 B)) (mextDerivₗ I 1 B)) φℂ)

/-- First-order BRST variation of `complexHCSDensity` under `δ\mathcal{A}_0 = -ċ`,
`δB = -d_M c`, `δḂ = -d_M ċ` (`main.tex` L1238–1247); the `A₀`-dependent terms vanish
identically since `d_M(δB) = -d_M² c = 0`. -/
def brstVarHCSDensity [CompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B Bdot : SmoothForm I M ℂ 1)
    (c cdot : SmoothForm I M ℂ 0) : ℂ :=
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  let dB := mextDerivₗ I 1 B
  let dc := mextDerivₗ I 0 c
  let dcdot := mextDerivₗ I 0 cdot
  (-2 : ℂ) * complexSmoothIntegralTopForm o (cWedge (cWedge (cWedge (-dc) dB) Bdot) φℂ) +
    (-2 : ℂ) * complexSmoothIntegralTopForm o (cWedge (cWedge (cWedge B dB) (-dcdot)) φℂ) +
    3 * complexSmoothIntegralTopForm o (cWedge (cWedge (cWedge (-cdot) dB) dB) φℂ)

/-- **BRST variation of $S_{\mathrm{HCS}}$ (`main.tex` L1247)**: on a closed oriented $7$-manifold
`M` with `d_M φ = 0`, integrating by parts reduces the BRST variation of `S_HCS` to the total
time-derivative integrand `-∫_M (ċ d_M B ∧ d_M B + 2 c d_M B ∧ d_M Ḃ) ∧ φ`. -/
theorem brstVarHCSDensity_eq [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    (B Bdot : SmoothForm I M ℂ 1) (c cdot : SmoothForm I M ℂ 0) :
    brstVarHCSDensity o φ B Bdot c cdot =
      -complexSmoothIntegralTopForm o
        (cWedge
          (cWedge (cWedge cdot (mextDerivₗ I 1 B)) (mextDerivₗ I 1 B) +
            (2 : ℂ) • cWedge (cWedge c (mextDerivₗ I 1 B)) (mextDerivₗ I 1 Bdot))
          (SmoothForm.mapCoeff Complex.ofRealCLM φ)) := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  have hφℂ : mextDerivₗ I 3 φℂ = 0 := by
    dsimp only [φℂ]; rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, map_zero]
  set dB := mextDerivₗ I 1 B
  set dBdot := mextDerivₗ I 1 Bdot
  set dc := mextDerivₗ I 0 c
  set dcdot := mextDerivₗ I 0 cdot
  have hddB : mextDerivₗ I 2 dB = 0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) B
  have hd1 : mextDerivₗ I 6 (cWedge (cWedge (cWedge c dB) Bdot) φℂ) =
      cWedge (cWedge (cWedge dc dB) Bdot) φℂ + cWedge (cWedge (cWedge c dB) dBdot) φℂ := by
    rw [mextDerivₗ_cWedge_closed_right_3_3 _ _ hφℂ, mextDerivₗ_cWedge_2_1,
      mextDerivₗ_cWedge_closed_right_0_2 _ hddB, map_add, LinearMap.add_apply]
  have hd2 : mextDerivₗ I 6 (cWedge (cWedge (cWedge cdot B) dB) φℂ) =
      cWedge (cWedge (cWedge dcdot B) dB) φℂ + cWedge (cWedge (cWedge cdot dB) dB) φℂ := by
    rw [mextDerivₗ_cWedge_closed_right_3_3 _ _ hφℂ, mextDerivₗ_cWedge_closed_right_1_2 _ hddB,
      mextDerivₗ_cWedge_0_1]
    simp only [map_add, LinearMap.add_apply, dcdot, dB]
  have hcomm : cWedge (cWedge (cWedge B dB) dcdot) φℂ =
      -(cWedge (cWedge (cWedge dcdot B) dB) φℂ) := by
    rw [cWedge_assoc_1_2_1 B dB dcdot, cWedge_comm_2_1 dB dcdot, ← cWedge_assoc_1_1_2 B dcdot dB,
      cWedge_comm_1_1 B dcdot]
    simp only [map_neg, LinearMap.neg_apply]
  have hs1 := congrArg (complexSmoothIntegralTopForm o) hd1
  rw [complexSmoothIntegralTopForm_mextDerivₗ, map_add] at hs1
  have hs2 := congrArg (complexSmoothIntegralTopForm o) hd2
  rw [complexSmoothIntegralTopForm_mextDerivₗ, map_add] at hs2
  dsimp only [brstVarHCSDensity]
  simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hcomm, neg_neg, φℂ, dB, dc, dcdot, dBdot] at hs1 hs2 ⊢
  linear_combination -2 * hs1 + 2 * hs2

/-- Bundled smooth Riemannian volume $7$-form on an oriented Riemannian $7$-manifold. -/
def riemannianVolumeSmoothForm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7)) : SmoothForm I M ℝ 7 :=
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  ⟨TauCeti.riemannianVolumeForm o,
    (TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o).mem_smoothBundleForms⟩

/-- Gauge-fixed action density `\mathbf{S}` on `M` (`main.tex` L1261–1262):
`-2 ∫_M B ∧ d_M B ∧ Ḃ ∧ φ + 3 ∫_M \mathcal{A}_0 d_M B ∧ d_M B ∧ φ - i ∫_M dVol_{g_φ} c̄ ċ`. -/
def gaugeFixedActionDensity [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (A₀ : SmoothForm I M ℂ 0) (B Bdot : SmoothForm I M ℂ 1)
    (cbar cdot : SmoothForm I M ℂ 0) : ℂ :=
  let volℂ := SmoothForm.mapCoeff Complex.ofRealCLM (riemannianVolumeSmoothForm o)
  complexHCSDensity o φ A₀ B Bdot -
    Complex.I * complexSmoothIntegralTopForm o (cWedge (cWedge cbar cdot) volℂ)

/-- On closed `M` with `d_M φ = 0`, `∫_M d_M B ∧ d_M B ∧ φ = 0` by Stokes' theorem. -/
theorem integral_dB_wedge_dB_wedge_phi_eq_zero [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0) (B : SmoothForm I M ℂ 1) :
    complexSmoothIntegralTopForm o
      (cWedge (cWedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 B))
        (SmoothForm.mapCoeff Complex.ofRealCLM φ)) = 0 := by
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  have hφℂ : mextDerivₗ I 3 φℂ = 0 := by
    dsimp only [φℂ]; rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, map_zero]
  have hddB : mextDerivₗ I 2 (mextDerivₗ I 1 B) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) B
  have hex : mextDerivₗ I 6 (cWedge (cWedge B (mextDerivₗ I 1 B)) φℂ) =
      cWedge (cWedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 B)) φℂ := by
    rw [mextDerivₗ_cWedge_closed_right_3_3 _ _ hφℂ, mextDerivₗ_cWedge_closed_right_1_2 _ hddB]
  rw [← hex, complexSmoothIntegralTopForm_mextDerivₗ]

/-- **Residual gauge invariance under `\mathcal{A}_0 ↦ \mathcal{A}_0 + c₀` (`main.tex` L1266)**:
for any constant `c₀ : ℂ`, `gaugeFixedActionDensity` is identically invariant on closed `M`. -/
theorem gaugeFixedActionDensity_shift_A0 [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    (A₀ : SmoothForm I M ℂ 0) (B Bdot : SmoothForm I M ℂ 1)
    (cbar cdot : SmoothForm I M ℂ 0) (c₀ : ℂ) :
    let const₀ : SmoothForm I M ℂ 0 :=
      c₀ • SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ)))
    gaugeFixedActionDensity o φ (A₀ + const₀) B Bdot cbar cdot =
      gaugeFixedActionDensity o φ A₀ B Bdot cbar cdot := by
  intro const₀
  let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
  let dB := mextDerivₗ I 1 B
  have hconst_val : ∀ x : M, ∀ v : Fin 0 → TangentSpace I x, const₀.1 x v = c₀ := by
    intro x v
    dsimp only [const₀]
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply]
    simp [ContMDiffMap.const]
  have hconst_smul :
      cWedge (cWedge (cWedge const₀ dB) dB) φℂ = c₀ • cWedge (cWedge dB dB) φℂ := by
    have h1 : cWedge const₀ dB = c₀ • dB := by
      apply Subtype.ext; funext x; ext v
      rw [cWedge_apply, SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) mul_comm,
        SmoothForm.wedgeWith_apply_zero_right]
      have hpow : (-1 : ℝ) ^ ((1 + 1) * 0) = 1 := by norm_num
      rw [hpow, one_smul]
      simp only [ContinuousLinearMap.mul_apply', hconst_val, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [mul_comm]
      congr 2
    rw [h1, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
  dsimp only [gaugeFixedActionDensity, complexHCSDensity]
  simp only [map_add, LinearMap.add_apply, hconst_smul, map_smul, smul_eq_mul,
    integral_dB_wedge_dB_wedge_phi_eq_zero o hφ B, mul_zero, add_zero, φℂ, dB]

/-- **Residual gauge variation under `B ↦ B + d_M f` (`main.tex` L1266–1268)**:
for a time-independent smooth function `f : C^∞(M)`, shifting `B` by `d_M f` changes the spatial
action density `gaugeFixedActionDensity` by
`2 ∫_M f d_M B ∧ d_M Ḃ ∧ φ = ∂_t ∫_M f d_M B ∧ d_M B ∧ φ`,
an exact total time derivative that vanishes upon integrating over `S¹`. -/
theorem gaugeFixedActionDensity_shift_B [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 7))
    {φ : SmoothForm I M ℝ 3} (hφ : mextDerivₗ I 3 φ = 0)
    (A₀ : SmoothForm I M ℂ 0) (B Bdot : SmoothForm I M ℂ 1)
    (cbar cdot : SmoothForm I M ℂ 0) (f : C^∞⟮I, M; ℝ⟯) :
    let fℂ : SmoothForm I M ℂ 0 := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)
    let df : SmoothForm I M ℂ 1 := mextDerivₗ I 0 fℂ
    let φℂ := SmoothForm.mapCoeff Complex.ofRealCLM φ
    gaugeFixedActionDensity o φ A₀ (B + df) Bdot cbar cdot -
        gaugeFixedActionDensity o φ A₀ B Bdot cbar cdot =
      (2 : ℂ) * complexSmoothIntegralTopForm o
        (cWedge (cWedge (cWedge fℂ (mextDerivₗ I 1 B)) (mextDerivₗ I 1 Bdot)) φℂ) := by
  intro fℂ df φℂ
  have hφℂ : mextDerivₗ I 3 φℂ = 0 := by
    dsimp only [φℂ]; rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, map_zero]
  have hddf : mextDerivₗ I 1 df = 0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) fℂ
  have hd_shift : mextDerivₗ I 1 (B + df) = mextDerivₗ I 1 B := by rw [map_add, hddf, add_zero]
  set dB := mextDerivₗ I 1 B
  set dBdot := mextDerivₗ I 1 Bdot
  have hddB : mextDerivₗ I 2 dB = 0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) B
  have hex : mextDerivₗ I 6 (cWedge (cWedge (cWedge fℂ dB) Bdot) φℂ) =
      cWedge (cWedge (cWedge df dB) Bdot) φℂ + cWedge (cWedge (cWedge fℂ dB) dBdot) φℂ := by
    rw [mextDerivₗ_cWedge_closed_right_3_3 _ _ hφℂ, mextDerivₗ_cWedge_2_1,
      mextDerivₗ_cWedge_closed_right_0_2 _ hddB, map_add, LinearMap.add_apply]
  have hstokes := congrArg (complexSmoothIntegralTopForm o) hex
  rw [complexSmoothIntegralTopForm_mextDerivₗ, map_add] at hstokes
  dsimp only [gaugeFixedActionDensity, complexHCSDensity]
  rw [hd_shift]
  simp only [map_add, LinearMap.add_apply, dB, dBdot, φℂ] at hstokes ⊢
  linear_combination 2 * hstokes

end BRSTAndResidualGauge

end Papers.arxiv_2102_05578
end
end
