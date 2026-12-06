module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Definitions for Optimal Design of Responsive Structures

Canonical carriers and problem definitions for Akerson--Bourdin--Bhattacharya,
*Optimal Design of Responsive Structures* (`arXiv:2107.08895v1`), built over
`TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.MixedDirichletH1Vec`, `TauCeti.PDE.sobolevSymmStrainL`,
`TauCeti.PDE.vecPartialBoundaryTraceL`, and `Elasticity.FourthOrderTensor`.

## Main declarations

* `Papers.«arxiv-2107.08895».ElasticDomain`: bounded connected Lipschitz domain with Dirichlet
  clamping boundary `ΓD` (positive surface measure) and traction boundary `Γf`.
* `Papers.«arxiv-2107.08895».HookeModulus`: non-degenerate fourth-order Hooke elasticity tensor
  on `Fin d` satisfying minor/major symmetries and uniform coercivity/boundedness bounds.
* `Papers.«arxiv-2107.08895».L2TensorField`, `Papers.«arxiv-2107.08895».IsSymmStrain`,
  `Papers.«arxiv-2107.08895».weightedHookeBilin`: weighted Hooke bilinear pairings on `L²` strains.

## Source correspondence

* `responsive.tex`, Sections 3.1--3.2 (`eq:NonDegenerateHookesLaws`,
  `eq:ElastEnergy`, `eq:u_min`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Domain and Boundary Partition -/

/-- Bounded connected Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) equipped with a measurable Dirichlet
clamping boundary `ΓD ⊆ ∂Ω` of positive surface measure and a measurable traction boundary
`Γf ⊆ ∂Ω`. -/
structure ElasticDomain (d : ℕ) where
  /-- Dimension positivity `0 < d`. -/
  hd : 0 < d
  /-- Open reference domain `Ω ⊆ ℝ^d`. -/
  dom : Opens (EuclideanSpace ℝ (Fin d))
  /-- Bounded Lipschitz boundary regularity of `Ω`. -/
  hLip : MeasureTheory.IsBoundedLipschitzDomain (dom : Set (EuclideanSpace ℝ (Fin d)))
  /-- Connectedness of `Ω`. -/
  hconn : IsConnected (dom : Set (EuclideanSpace ℝ (Fin d)))
  /-- Dirichlet clamping subset `∂_u Ω ⊆ ∂Ω`. -/
  dirichletBdry : Set (EuclideanSpace ℝ (Fin d))
  /-- Measurability of `∂_u Ω`. -/
  hDirMeas : MeasurableSet dirichletBdry
  /-- Inclusion `∂_u Ω ⊆ ∂Ω`. -/
  hDirSub : dirichletBdry ⊆ frontier (dom : Set (EuclideanSpace ℝ (Fin d)))
  /-- Positive surface measure `σ_∂(∂_u Ω) > 0` ensuring clamped Korn's inequality. -/
  hDirPos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
    (dom : Set (EuclideanSpace ℝ (Fin d))) dirichletBdry
  /-- Traction boundary subset `∂_f Ω ⊆ ∂Ω`. -/
  tractionBdry : Set (EuclideanSpace ℝ (Fin d))
  /-- Measurability of `∂_f Ω`. -/
  hTracMeas : MeasurableSet tractionBdry
  /-- Inclusion `∂_f Ω ⊆ ∂Ω`. -/
  hTracSub : tractionBdry ⊆ frontier (dom : Set (EuclideanSpace ℝ (Fin d)))

section DomainAPI

variable {d : ℕ} (D : ElasticDomain d)

/-- Lebesgue measure of a bounded domain `Ω` is finite. -/
theorem ElasticDomain.volume_lt_top :
    volume (D.dom : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
  (isBoundedLipschitzDomain_iff.mp D.hLip).1.measure_lt_top

/-- The restricted Lebesgue measure on `D.dom` is finite. -/
theorem ElasticDomain.isFiniteMeasure :
    IsFiniteMeasure (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.volume_lt_top⟩

/-- The real volume `V = |Ω|` of `D.dom`. -/
def ElasticDomain.vol : ℝ := (volume (D.dom : Set (EuclideanSpace ℝ (Fin d)))).toReal

theorem ElasticDomain.vol_def :
    D.vol = (volume (D.dom : Set (EuclideanSpace ℝ (Fin d)))).toReal := by rfl

theorem ElasticDomain.vol_nonneg : 0 ≤ D.vol := ENNReal.toReal_nonneg

theorem ElasticDomain.vol_pos : 0 < D.vol := by
  have hne : (D.dom : Set (EuclideanSpace ℝ (Fin d))).Nonempty := D.hconn.nonempty
  exact ENNReal.toReal_pos (D.dom.isOpen.measure_pos volume hne).ne' D.volume_lt_top.ne

/-- Homogeneous Dirichlet Sobolev subspace `U₀ = H¹_{Γ_D}(Ω; ℝ^d)`. -/
abbrev ElasticDomain.TestSpace : Type _ :=
  TauCeti.PDE.MixedDirichletH1Vec D.hd D.hLip D.dirichletBdry

/-- The closed submodule `U₀ ≤ H¹(Ω; ℝ^d)`. -/
abbrev ElasticDomain.testSubmodule : Submodule ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
  TauCeti.PDE.mixedDirichletSubmodule D.hd D.hLip D.dirichletBdry

/-- Affine space predicate `u ∈ U` meaning `u - u₀ ∈ U₀`. -/
def ElasticDomain.InAdmissibleDisp (u₀ u : TauCeti.PDE.SobolevH1Vec D.dom) : Prop :=
  u - u₀ ∈ D.testSubmodule

theorem ElasticDomain.inAdmissibleDisp_def (u₀ u : TauCeti.PDE.SobolevH1Vec D.dom) :
    D.InAdmissibleDisp u₀ u = (u - u₀ ∈ D.testSubmodule) := by rfl

@[simp]
theorem ElasticDomain.inAdmissibleDisp_iff (u₀ u : TauCeti.PDE.SobolevH1Vec D.dom) :
    D.InAdmissibleDisp u₀ u ↔ u - u₀ ∈ D.testSubmodule := by rw [inAdmissibleDisp_def]

theorem ElasticDomain.inAdmissibleDisp_self (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    D.InAdmissibleDisp u₀ u₀ := by simp

theorem ElasticDomain.sub_mem_testSubmodule {u₀ u₁ u₂ : TauCeti.PDE.SobolevH1Vec D.dom}
    (h₁ : D.InAdmissibleDisp u₀ u₁) (h₂ : D.InAdmissibleDisp u₀ u₂) :
    u₁ - u₂ ∈ D.testSubmodule := by
  rw [ElasticDomain.inAdmissibleDisp_iff] at h₁ h₂
  have heq : u₁ - u₂ = (u₁ - u₀) - (u₂ - u₀) := by abel
  rw [heq]
  exact Submodule.sub_mem _ h₁ h₂

/-- Boundary traction Hilbert space `L²(∂_f Ω, σ_∂; ℝ^d)`. -/
abbrev ElasticDomain.TractionSpace : Type _ :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
    ((TauCeti.PDE.euclideanSurfaceMeasure (D.dom : Set (EuclideanSpace ℝ (Fin d)))).restrict
      D.tractionBdry))

/-- Continuous linear traction pairing `ℓ_f(v) = ∫_{∂_f Ω} f · v ds` on `H¹(Ω; ℝ^d)`. -/
def ElasticDomain.tractionFunctional (f : D.TractionSpace) :
    StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
  (innerSL ℝ f).comp (TauCeti.PDE.vecPartialBoundaryTraceL D.hd D.hLip D.tractionBdry)

theorem ElasticDomain.tractionFunctional_def (f : D.TractionSpace) :
    D.tractionFunctional f =
      (innerSL ℝ f).comp (TauCeti.PDE.vecPartialBoundaryTraceL D.hd D.hLip D.tractionBdry) := by
  rfl

@[simp]
theorem ElasticDomain.tractionFunctional_apply (f : D.TractionSpace)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    D.tractionFunctional f u =
      ⟪f, TauCeti.PDE.vecPartialBoundaryTraceL D.hd D.hLip D.tractionBdry u⟫_ℝ := by rfl

/-- The clamped Korn inequality constant on `D.testSubmodule`. -/
theorem ElasticDomain.exists_korn_clamped :
    ∃ cK : ℝ, 0 < cK ∧ ∀ u : D.TestSpace,
      cK * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
  TauCeti.PDE.korn_first_clamped_inequality D.hd D.hLip D.hconn D.hDirMeas D.hDirSub D.hDirPos

/-- Canonical clamped Korn constant `c_K > 0` depending only on `D : ElasticDomain d`. -/
def ElasticDomain.kornConst : ℝ :=
  D.exists_korn_clamped.choose

theorem ElasticDomain.kornConst_def :
    D.kornConst = D.exists_korn_clamped.choose := by rfl

theorem ElasticDomain.kornConst_pos : 0 < D.kornConst :=
  D.exists_korn_clamped.choose_spec.1

theorem ElasticDomain.korn_clamped (u : D.TestSpace) :
    D.kornConst * ‖u‖ ^ 2 ≤
      ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
  D.exists_korn_clamped.choose_spec.2 u

end DomainAPI

/-! ### 2. Non-Degenerate Hooke Elasticity Tensors and `L²` Strain Forms -/

/-- Non-degenerate fourth-order Hooke tensor `ℂ` on `ℝ^d` satisfying minor and major symmetries
and `m ‖η‖² ≤ ⟪ℂ : η, η⟫ ≤ M ‖η‖²` for all symmetric matrices `η` (`eq:NonDegenerateHookesLaws`). -/
structure HookeModulus (d : ℕ) where
  /-- Fourth-order elasticity tensor `ℂ_{ijkl}`. -/
  tensor : Elasticity.FourthOrderTensor (Fin d)
  /-- Minor and major symmetries of `ℂ`. -/
  isHooke : Elasticity.IsHookeTensor tensor
  /-- Lower ellipticity constant `m > 0`. -/
  lowerBound : ℝ
  /-- Upper boundedness constant `M`. -/
  upperBound : ℝ
  /-- Positivity `0 < m`. -/
  lower_pos : 0 < lowerBound
  /-- Ordering `m ≤ M` (holds whenever `d > 0`). -/
  lower_le_upper : lowerBound ≤ upperBound
  /-- Coercivity on symmetric second-order tensors. -/
  coercive : ∀ η : Matrix (Fin d) (Fin d) ℝ, η.IsSymm →
    lowerBound * ‖η‖ ^ 2 ≤ ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ
  /-- Upper quadratic bound on symmetric second-order tensors. -/
  bounded : ∀ η : Matrix (Fin d) (Fin d) ℝ, η.IsSymm →
    ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ ≤ upperBound * ‖η‖ ^ 2

section HookeAPI

variable {d : ℕ}

/-- Symmetry of the Hooke bilinear pairing on matrices. -/
theorem HookeModulus.inner_comm (C : HookeModulus d) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ = ⟪Elasticity.applyMatrix C.tensor B, A⟫_ℝ :=
  Elasticity.frobenius_inner_applyMatrix_comm (Elasticity.isHookeTensor_iff.mp C.isHooke).2 A B

private lemma HookeModulus.abs_inner_symm_le (C : HookeModulus d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    |⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ| ≤ C.upperBound * ‖A‖ * ‖B‖ := by
  have hpos : ∀ X : Matrix (Fin d) (Fin d) ℝ, X.IsSymm →
      0 ≤ ⟪Elasticity.applyMatrix C.tensor X, X⟫_ℝ := fun X hX ↦
    (mul_nonneg C.lower_pos.le (sq_nonneg ‖X‖)).trans (C.coercive X hX)
  have hsr : ∀ (X Y : Matrix (Fin d) (Fin d) ℝ) (s : ℝ),
      ⟪X, s • Y⟫_ℝ = s * ⟪X, Y⟫_ℝ := fun X Y s ↦ by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have hcs : ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ ^ 2 ≤
      ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ * ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ := by
    by_cases hB0 : ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ = 0
    · have h0 : ∀ t : ℝ, 0 ≤ ⟪Elasticity.applyMatrix C.tensor (A + t • B), A + t • B⟫_ℝ :=
        fun t ↦ hpos _ (hA.add (hB.smul t))
      have hexp : ∀ t : ℝ, ⟪Elasticity.applyMatrix C.tensor (A + t • B), A + t • B⟫_ℝ =
          ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ +
            2 * t * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ := fun t ↦ by
        rw [Elasticity.applyMatrix_add_right, Elasticity.applyMatrix_smul_right,
          inner_add_left, inner_add_right, inner_add_right,
          hsr (Elasticity.applyMatrix C.tensor A) B t,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          hsr (Elasticity.applyMatrix C.tensor B) B t,
          C.inner_comm B A, hB0]
        ring
      have hab0 : ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ = 0 := by
        by_contra hne
        let t : ℝ := -(⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ + 1) /
          (2 * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ)
        have hlt := h0 t
        rw [hexp t] at hlt
        have h2ne : 2 * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne
        have : ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ +
            2 * t * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ = -1 := by
          dsimp [t]; field_simp [h2ne]; ring
        linarith
      rw [hab0, zero_pow two_ne_zero, hB0, mul_zero]
    · have hBpos : 0 < ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ :=
        lt_of_le_of_ne (hpos B hB) (Ne.symm hB0)
      let t : ℝ := -⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ /
        ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ
      have hnonneg : 0 ≤ ⟪Elasticity.applyMatrix C.tensor (A + t • B), A + t • B⟫_ℝ :=
        hpos _ (hA.add (hB.smul t))
      have hexp : ⟪Elasticity.applyMatrix C.tensor (A + t • B), A + t • B⟫_ℝ =
          ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ +
            2 * t * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ +
            t ^ 2 * ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ := by
        rw [Elasticity.applyMatrix_add_right, Elasticity.applyMatrix_smul_right,
          inner_add_left, inner_add_right, inner_add_right,
          hsr (Elasticity.applyMatrix C.tensor A) B t,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          hsr (Elasticity.applyMatrix C.tensor B) B t,
          C.inner_comm B A]
        ring
      rw [hexp] at hnonneg
      have hmul := mul_nonneg hBpos.le hnonneg
      have hid : ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ *
          (⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ +
            2 * t * ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ +
            t ^ 2 * ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ) =
          ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ * ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ -
            ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ ^ 2 := by
        dsimp [t]; field_simp [hBpos.ne']; ring
      linarith
  have hM : 0 ≤ C.upperBound := C.lower_pos.le.trans C.lower_le_upper
  have hbd : ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ ^ 2 ≤ (C.upperBound * ‖A‖ * ‖B‖) ^ 2 := by
    calc ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ ^ 2
        ≤ ⟪Elasticity.applyMatrix C.tensor A, A⟫_ℝ * ⟪Elasticity.applyMatrix C.tensor B, B⟫_ℝ := hcs
      _ ≤ (C.upperBound * ‖A‖ ^ 2) * (C.upperBound * ‖B‖ ^ 2) :=
          mul_le_mul (C.bounded A hA) (C.bounded B hB) (hpos B hB) (by positivity)
      _ = (C.upperBound * ‖A‖ * ‖B‖) ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbd (by positivity))

/-- Cauchy--Schwarz and operator-type quadratic bound for `HookeModulus` on arbitrary matrices. -/
theorem HookeModulus.abs_inner_le (C : HookeModulus d) (A B : Matrix (Fin d) (Fin d) ℝ) :
    |⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ| ≤ C.upperBound * ‖A‖ * ‖B‖ := by
  let SA := Matrix.infinitesimalStrain A
  let SB := Matrix.infinitesimalStrain B
  have hid : ⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ =
      ⟪Elasticity.applyMatrix C.tensor SA, SB⟫_ℝ := by
    have hm : Elasticity.HasMinorSymm C.tensor := (Elasticity.isHookeTensor_iff.mp C.isHooke).1
    rw [← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hm A,
      C.inner_comm, ← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hm B,
      C.inner_comm]
  have hSA : ‖SA‖ ≤ ‖A‖ := le_of_sq_le_sq (by
    rw [Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation A]
    linarith [sq_nonneg ‖Matrix.infinitesimalRotation A‖]) (norm_nonneg A)
  have hSB : ‖SB‖ ≤ ‖B‖ := le_of_sq_le_sq (by
    rw [Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation B]
    linarith [sq_nonneg ‖Matrix.infinitesimalRotation B‖]) (norm_nonneg B)
  have hM : 0 ≤ C.upperBound := C.lower_pos.le.trans C.lower_le_upper
  have hsym := C.abs_inner_symm_le (Matrix.isSymm_infinitesimalStrain A)
    (Matrix.isSymm_infinitesimalStrain B)
  calc |⟪Elasticity.applyMatrix C.tensor A, B⟫_ℝ|
      = |⟪Elasticity.applyMatrix C.tensor SA, SB⟫_ℝ| := by rw [hid]
    _ ≤ C.upperBound * ‖SA‖ * ‖SB‖ := hsym
    _ ≤ C.upperBound * ‖A‖ * ‖B‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSA hM) hSB (norm_nonneg SB) (by positivity)

/-- Construct `HookeModulus` from the paper's unit-norm symmetric-tensor bounds
`eq:NonDegenerateHookesLaws`. -/
def HookeModulus.ofUnitNorm {d : ℕ} (tensor : Elasticity.FourthOrderTensor (Fin d))
    (isHooke : Elasticity.IsHookeTensor tensor) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hunit : ∀ η : Matrix (Fin d) (Fin d) ℝ, η.IsSymm → ‖η‖ = 1 →
      m ≤ ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ ∧
        ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ ≤ M) :
    HookeModulus d where
  tensor := tensor
  isHooke := isHooke
  lowerBound := m
  upperBound := M
  lower_pos := hm
  lower_le_upper := hmM
  coercive η hη := by
    by_cases h0 : ‖η‖ = 0
    · have hη0 : η = 0 := norm_eq_zero.mp h0
      subst hη0; simp
    · have hpos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm h0)
      let η₁ : Matrix (Fin d) (Fin d) ℝ := (‖η‖⁻¹) • η
      have hη₁_symm : η₁.IsSymm := hη.smul _
      have hη₁_norm : ‖η₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have h1 := (hunit η₁ hη₁_symm hη₁_norm).1
      have hid : ⟪Elasticity.applyMatrix tensor η₁, η₁⟫_ℝ =
          (‖η‖ ^ 2)⁻¹ * ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ := by
        dsimp [η₁]
        rw [Elasticity.applyMatrix_smul_right, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_comm, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_comm]
        ring
      rw [hid] at h1
      calc m * ‖η‖ ^ 2 ≤ (‖η‖ ^ 2)⁻¹ * ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ * ‖η‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ := by field_simp [pow_ne_zero 2 hpos.ne']
  bounded η hη := by
    by_cases h0 : ‖η‖ = 0
    · have hη0 : η = 0 := norm_eq_zero.mp h0
      subst hη0; simp
    · have hpos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm h0)
      let η₁ : Matrix (Fin d) (Fin d) ℝ := (‖η‖⁻¹) • η
      have hη₁_symm : η₁.IsSymm := hη.smul _
      have hη₁_norm : ‖η₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have h2 := (hunit η₁ hη₁_symm hη₁_norm).2
      have hid : ⟪Elasticity.applyMatrix tensor η₁, η₁⟫_ℝ =
          (‖η‖ ^ 2)⁻¹ * ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ := by
        dsimp [η₁]
        rw [Elasticity.applyMatrix_smul_right, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_comm, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_comm]
        ring
      rw [hid] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖η‖)
      have h4 : (‖η‖ ^ 2)⁻¹ * ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ * ‖η‖ ^ 2 =
          ⟪Elasticity.applyMatrix tensor η, η⟫_ℝ := by field_simp [pow_ne_zero 2 hpos.ne']
      linarith

end HookeAPI

/-! ### 3. `L²(Ω; ℝ^{d×d})` Symmetric Strain Fields and Weighted Hooke Pairings -/

section StrainFields

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Carrier `L²(Ω; ℝ^{d×d})` matching the codomain of `TauCeti.PDE.sobolevSymmStrainL`. -/
abbrev L2TensorField (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  PiLp 2 (fun _ : Fin d ↦
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

/-- Symmetry predicate `E i j = E j i` for `E : L2TensorField Ω`. -/
def IsSymmStrain (E : L2TensorField Ω) : Prop :=
  ∀ i j : Fin d, E i j = E j i

theorem isSymmStrain_def (E : L2TensorField Ω) :
    IsSymmStrain E = (∀ i j : Fin d, E i j = E j i) := by rfl

@[simp]
theorem isSymmStrain_iff (E : L2TensorField Ω) :
    IsSymmStrain E ↔ ∀ i j : Fin d, E i j = E j i := by rw [isSymmStrain_def]

/-- Weak symmetric strain `ε(u)` is symmetric. -/
theorem isSymmStrain_sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec Ω) :
    IsSymmStrain (TauCeti.PDE.sobolevSymmStrainL u) :=
  fun i j ↦ TauCeti.PDE.sobolevSymmStrainL_symm u i j

/-- Sum of symmetric strain fields is symmetric. -/
theorem isSymmStrain_add {A B : L2TensorField Ω} (hA : IsSymmStrain A) (hB : IsSymmStrain B) :
    IsSymmStrain (A + B) := fun i j ↦ by
  simp only [PiLp.add_apply, hA i j, hB i j]

/-- Difference of symmetric strain fields is symmetric. -/
theorem isSymmStrain_sub {A B : L2TensorField Ω} (hA : IsSymmStrain A) (hB : IsSymmStrain B) :
    IsSymmStrain (A - B) := fun i j ↦ by
  simp only [PiLp.sub_apply, hA i j, hB i j]

/-- Negation of a symmetric strain field is symmetric. -/
theorem isSymmStrain_neg {A : L2TensorField Ω} (hA : IsSymmStrain A) :
    IsSymmStrain (-A) := fun i j ↦ by
  simp only [PiLp.neg_apply, hA i j]

/-- Scalar multiple of a symmetric strain field is symmetric. -/
theorem isSymmStrain_smul (c : ℝ) {A : L2TensorField Ω} (hA : IsSymmStrain A) :
    IsSymmStrain (c • A) := fun i j ↦ by
  simp only [PiLp.smul_apply, hA i j]

/-- Pointwise matrix at `x ∈ Ω` extracted from an `L²` tensor field `E`. -/
def L2TensorField.atPoint (E : L2TensorField Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ E i j x

@[simp]
theorem L2TensorField.atPoint_apply (E : L2TensorField Ω) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : E.atPoint x i j = E i j x := by rfl

/-- Pointwise evaluation of a symmetric strain field is a symmetric matrix. -/
theorem L2TensorField.atPoint_isSymm {E : L2TensorField Ω} (hE : IsSymmStrain E)
    (x : EuclideanSpace ℝ (Fin d)) : (E.atPoint x).IsSymm := by
  ext i j; simp [hE i j]

/-- Squared `L²(Ω)` norm of `E : L2TensorField Ω` as an integral of pointwise Frobenius norm². -/
theorem norm_sq_L2TensorField_eq_integral (E : L2TensorField Ω) :
    ‖E‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖E.atPoint x‖ ^ 2 := by
  have hint : ∀ i j : Fin d, Integrable (fun x ↦ (E i j x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    ((Lp.memLp (E i j)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hnorm_ij (i j : Fin d) : ‖E i j‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (E i j x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (E i j)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ i : Fin d, ‖E i‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (E i j x) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ hnorm_ij i j
  rw [hsum]
  have hprod : ∑ i : Fin d, ∑ j : Fin d,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (E i j x) ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, (E i j x) ^ 2 := by
    symm
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ (fun j _ ↦ hint i j)
  have hfrob : ∀ x, ‖E.atPoint x‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (E i j x) ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  rw [hprod]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hfrob x).symm)

/-- Pointwise Frobenius inner product `⟪ℂ : A(x), B(x)⟫_ℝ` weighted by `w : E → ℝ` integrated
over `Ω`. -/
def weightedHookePairing (C : Elasticity.FourthOrderTensor (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (A B : L2TensorField Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    w x * ⟪Elasticity.applyMatrix C (A.atPoint x), B.atPoint x⟫_ℝ

theorem weightedHookePairing_def (C : Elasticity.FourthOrderTensor (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (A B : L2TensorField Ω) :
    weightedHookePairing C w A B =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w x * ⟪Elasticity.applyMatrix C (A.atPoint x), B.atPoint x⟫_ℝ := by rfl

/-- Integrability of weighted entrywise products of two `L²` tensor fields. -/
theorem integrable_L2TensorField_mul (A B : L2TensorField Ω) (i j k l : Fin d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ M) :
    Integrable (fun x ↦ w x * (A k l x * B i j x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hab : Integrable (fun x ↦ A k l x * B i j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (A k l)).integrable_mul (Lp.memLp (B i j))
  exact hab.bdd_mul hw_meas (by simpa [Real.norm_eq_abs] using hw_bdd)

/-- Integrability of the weighted Hooke inner product integrand over `Ω`. -/
theorem integrable_weightedHookeIntegrand (C : Elasticity.FourthOrderTensor (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ M)
    (A B : L2TensorField Ω) :
    Integrable (fun x ↦ w x * ⟪Elasticity.applyMatrix C (A.atPoint x), B.atPoint x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have heq : (fun x ↦ w x * ⟪Elasticity.applyMatrix C (A.atPoint x), B.atPoint x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * (w x * (A k l x * B i j x)) := by
    ext x
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Elasticity.applyMatrix_apply, L2TensorField.atPoint_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          (integrable_L2TensorField_mul A B i j k l hw_meas hw_bdd).const_mul _

/-- Expansion of `weightedHookePairing` as a finite coordinate sum of `L²` inner products. -/
theorem weightedHookePairing_eq_sum (C : Elasticity.FourthOrderTensor (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ M)
    (A B : L2TensorField Ω) :
    weightedHookePairing C w A B = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      C i j k l * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * (A k l x * B i j x) := by
  rw [weightedHookePairing_def]
  have heq : (fun x ↦ w x * ⟪Elasticity.applyMatrix C (A.atPoint x), B.atPoint x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * (w x * (A k l x * B i j x)) := by
    ext x
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Elasticity.applyMatrix_apply, L2TensorField.atPoint_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          (integrable_L2TensorField_mul A B i j k l hw_meas hw_bdd).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_L2TensorField_mul A B i j k l hw_meas hw_bdd).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_L2TensorField_mul A B i j k l hw_meas hw_bdd).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦
    (integrable_L2TensorField_mul A B i j k l hw_meas hw_bdd).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

/-- Symmetry of `weightedHookePairing` under major symmetry of `C`. -/
theorem weightedHookePairing_comm {C : Elasticity.FourthOrderTensor (Fin d)}
    (hC : Elasticity.HasMajorSymm C) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : L2TensorField Ω) :
    weightedHookePairing C w A B = weightedHookePairing C w B A := by
  simp only [weightedHookePairing_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Elasticity.frobenius_inner_applyMatrix_comm hC]

/-- Boundedness of `weightedHookePairing` on `L²` tensor fields. -/
theorem abs_weightedHookePairing_le (C : HookeModulus d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    (A B : L2TensorField Ω) :
    |weightedHookePairing C.tensor w A B| ≤ K * C.upperBound * ‖A‖ * ‖B‖ := by
  have hint : Integrable (fun x ↦ w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
      B.atPoint x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A B
  have hnormA : Integrable (fun x ↦ ‖A.atPoint x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ ‖A.atPoint x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 := by
      ext x; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (A i j)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hnormB : Integrable (fun x ↦ ‖B.atPoint x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ ‖B.atPoint x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (B i j x) ^ 2 := by
      ext x; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (B i j)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have ha_meas : AEStronglyMeasurable (fun x ↦ ‖A.atPoint x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Measurable.sqrt (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Lp.stronglyMeasurable (A i j)).measurable.pow_const 2))).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [← Real.sqrt_sq (norm_nonneg (A.atPoint x)), ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq])
  have hb_meas : AEStronglyMeasurable (fun x ↦ ‖B.atPoint x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Measurable.sqrt (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Lp.stronglyMeasurable (B i j)).measurable.pow_const 2))).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [← Real.sqrt_sq (norm_nonneg (B.atPoint x)), ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq])
  have ha_mem : MemLp (fun x ↦ ‖A.atPoint x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_two_iff_integrable_sq ha_meas).mpr hnormA
  have hb_mem : MemLp (fun x ↦ ‖B.atPoint x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_two_iff_integrable_sq hb_meas).mpr hnormB
  have hmul_int : Integrable (fun x ↦ ‖A.atPoint x‖ * ‖B.atPoint x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine Integrable.mono' ((hnormA.add hnormB).const_mul (1 / 2 : ℝ)) (ha_meas.mul hb_meas) ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖A.atPoint x‖ - ‖B.atPoint x‖)]
  have hle1 : |weightedHookePairing C.tensor w A B| ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        K * C.upperBound * (‖A.atPoint x‖ * ‖B.atPoint x‖) := by
    rw [weightedHookePairing_def]
    calc |∫ x in (Ω : Set _), w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
          B.atPoint x⟫_ℝ|
        = ‖∫ x in (Ω : Set _), w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
            B.atPoint x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set _), ‖w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
            B.atPoint x⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ = ∫ x in (Ω : Set _), |w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
            B.atPoint x⟫_ℝ| := by simp only [Real.norm_eq_abs]
      _ ≤ ∫ x in (Ω : Set _), K * C.upperBound * (‖A.atPoint x‖ * ‖B.atPoint x‖) := by
          refine integral_mono_ae hint.abs (hmul_int.const_mul _) ?_
          filter_upwards [hw_bdd] with x hx
          rw [abs_mul]
          have hc := C.abs_inner_le (A.atPoint x) (B.atPoint x)
          calc |w x| * |⟪Elasticity.applyMatrix C.tensor (A.atPoint x), B.atPoint x⟫_ℝ|
              ≤ K * (C.upperBound * ‖A.atPoint x‖ * ‖B.atPoint x‖) :=
                  mul_le_mul hx hc (abs_nonneg _) hK
            _ = K * C.upperBound * (‖A.atPoint x‖ * ‖B.atPoint x‖) := by ring
  have hcs_sqrt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A.atPoint x‖ * ‖B.atPoint x‖ ≤
      ‖A‖ * ‖B‖ := by
    let fA := ha_mem.toLp (fun x ↦ ‖A.atPoint x‖)
    let fB := hb_mem.toLp (fun x ↦ ‖B.atPoint x‖)
    have hfA_norm : ‖fA‖ = ‖A‖ := by
      refine (sq_eq_sq₀ (norm_nonneg fA) (norm_nonneg A)).mp ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq fA, norm_sq_L2TensorField_eq_integral A]
      refine integral_congr_ae ?_
      filter_upwards [ha_mem.coeFn_toLp] with x hx
      rw [Real.norm_eq_abs, hx, abs_of_nonneg (norm_nonneg _)]
    have hfB_norm : ‖fB‖ = ‖B‖ := by
      refine (sq_eq_sq₀ (norm_nonneg fB) (norm_nonneg B)).mp ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq fB, norm_sq_L2TensorField_eq_integral B]
      refine integral_congr_ae ?_
      filter_upwards [hb_mem.coeFn_toLp] with x hx
      rw [Real.norm_eq_abs, hx, abs_of_nonneg (norm_nonneg _)]
    have hinner : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A.atPoint x‖ * ‖B.atPoint x‖ =
        ⟪fA, fB⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha_mem.coeFn_toLp, hb_mem.coeFn_toLp] with x hxa hxb
      rw [RCLike.inner_apply', conj_trivial, hxa, hxb, mul_comm]
    rw [hinner, ← hfA_norm, ← hfB_norm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm fA fB)
  have hM : 0 ≤ C.upperBound := C.lower_pos.le.trans C.lower_le_upper
  calc |weightedHookePairing C.tensor w A B|
      ≤ ∫ x in (Ω : Set _), K * C.upperBound * (‖A.atPoint x‖ * ‖B.atPoint x‖) := hle1
    _ = K * C.upperBound * ∫ x in (Ω : Set _), ‖A.atPoint x‖ * ‖B.atPoint x‖ :=
        integral_const_mul _ _
    _ ≤ K * C.upperBound * (‖A‖ * ‖B‖) := mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
    _ = K * C.upperBound * ‖A‖ * ‖B‖ := by ring

/-- Lower ellipticity bound for `weightedHookePairing` on symmetric `L²` strains. -/
theorem weightedHookePairing_self_ge (C : HookeModulus d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hw_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ w x)
    {A : L2TensorField Ω} (hA : IsSymmStrain A) :
    c₀ * C.lowerBound * ‖A‖ ^ 2 ≤ weightedHookePairing C.tensor w A A := by
  have hint : Integrable (fun x ↦ w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x),
      A.atPoint x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A A
  have hnormA : Integrable (fun x ↦ ‖A.atPoint x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ ‖A.atPoint x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 := by
      ext x; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (A i j)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [norm_sq_L2TensorField_eq_integral A, weightedHookePairing_def, ← integral_const_mul]
  refine integral_mono_ae (hnormA.const_mul _) hint ?_
  filter_upwards [hw_ge] with x hwx
  have hcoerc := C.coercive (A.atPoint x) (L2TensorField.atPoint_isSymm hA x)
  calc c₀ * C.lowerBound * ‖A.atPoint x‖ ^ 2
      = c₀ * (C.lowerBound * ‖A.atPoint x‖ ^ 2) := by ring
    _ ≤ w x * ⟪Elasticity.applyMatrix C.tensor (A.atPoint x), A.atPoint x⟫_ℝ :=
        mul_le_mul hwx hcoerc (mul_nonneg C.lower_pos.le (sq_nonneg _)) (hc₀.trans hwx)

/-- Bundled continuous bilinear form `(A, B) ↦ weightedHookePairing C w A B` on
`L2TensorField Ω`. -/
def weightedHookeBilin (C : HookeModulus d) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K) :
    L2TensorField Ω →L[ℝ] L2TensorField Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ weightedHookePairing C.tensor w A B
          map_add' := fun B₁ B₂ ↦ by
            simp only [weightedHookePairing_def]
            have h1 := integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A B₁
            have h2 := integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A B₂
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            have hae : ∀ i j, B₁ i j + B₂ i j =ᵐ[volume.restrict (Ω : Set _)]
                fun x ↦ B₁ i j x + B₂ i j x := fun i j ↦ Lp.coeFn_add (B₁ i j) (B₂ i j)
            filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ hae p.1 p.2] with x hx
            have hat : (B₁ + B₂).atPoint x = B₁.atPoint x + B₂.atPoint x := by
              ext i j; exact hx (i, j)
            rw [hat, inner_add_right, mul_add]
          map_smul' := fun r B ↦ by
            simp only [weightedHookePairing_def, RingHom.id_apply, smul_eq_mul,
              ← integral_const_mul]
            refine integral_congr_ae ?_
            have hae : ∀ i j, (r • B) i j =ᵐ[volume.restrict (Ω : Set _)]
                fun x ↦ r * B i j x := fun i j ↦ Lp.coeFn_smul r (B i j)
            filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ hae p.1 p.2] with x hx
            have hat : (r • B).atPoint x = r • B.atPoint x := by
              ext i j; exact hx (i, j)
            rw [hat, real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
              real_inner_comm]
            ring }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, weightedHookePairing_def]
        have h1 := integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A₁ B
        have h2 := integrable_weightedHookeIntegrand C.tensor hw_meas hw_bdd A₂ B
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        have hae : ∀ i j, A₁ i j + A₂ i j =ᵐ[volume.restrict (Ω : Set _)]
            fun x ↦ A₁ i j x + A₂ i j x := fun i j ↦ Lp.coeFn_add (A₁ i j) (A₂ i j)
        filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ hae p.1 p.2] with x hx
        have hat : (A₁ + A₂).atPoint x = A₁.atPoint x + A₂.atPoint x := by
          ext i j; exact hx (i, j)
        rw [hat, Elasticity.applyMatrix_add_right, inner_add_left, mul_add]
      map_smul' := fun r A ↦ LinearMap.ext fun B ↦ by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, weightedHookePairing_def,
          RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hae : ∀ i j, (r • A) i j =ᵐ[volume.restrict (Ω : Set _)]
            fun x ↦ r * A i j x := fun i j ↦ Lp.coeFn_smul r (A i j)
        filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ hae p.1 p.2] with x hx
        have hat : (r • A).atPoint x = r • A.atPoint x := by
          ext i j; exact hx (i, j)
        rw [hat, Elasticity.applyMatrix_smul_right, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real]; ring }
    (K * C.upperBound) fun A B ↦ by
      simpa [Real.norm_eq_abs, mul_assoc] using
        abs_weightedHookePairing_le C hw_meas hK hw_bdd A B

@[simp]
theorem weightedHookeBilin_apply (C : HookeModulus d) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    (A B : L2TensorField Ω) :
    weightedHookeBilin C hw_meas hK hw_bdd A B = weightedHookePairing C.tensor w A B := by rfl

/-- Symmetry of the bundled continuous bilinear form `weightedHookeBilin`. -/
theorem weightedHookeBilin_symm (C : HookeModulus d) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    (A B : L2TensorField Ω) :
    weightedHookeBilin C hw_meas hK hw_bdd A B =
      weightedHookeBilin C hw_meas hK hw_bdd B A :=
  weightedHookePairing_comm (Elasticity.isHookeTensor_iff.mp C.isHooke).2 w A B

end StrainFields

end Papers.arxiv_2107_08895
