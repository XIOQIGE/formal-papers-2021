module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symplectic Symmetry, Potential, Hill's Regions, and Scaling of the Langmuir Problem

Formalization of Section 2 (`\label{setup}`), Subsections 2.1--2.4 of Cieliebak--Frauenfelder--
Schwingenheuer, *On Langmuir's periodic orbit* (`arXiv:2108.13762`):

- **Eight-dimensional helium phase space & symplectic involution** (`Langmuir.HeliumConfig`,
  `Langmuir.HeliumPhase`, `Langmuir.heliumSymplectic`, `Langmuir.heliumHamiltonian`,
  `Langmuir.tauInvolution`): the planar two-electron Coulomb Hamiltonian on `ℝ⁸`, its canonical
  symplectic form `ω = ∑ dpᵢ ∧ dqᵢ`, and the symplectic involution
  `τ(q₁, q₂, p₁, p₂) = (q̄₂, q̄₁, p̄₂, p̄₁)` leaving the Hamiltonian invariant and tangent to its
  fixed-point subspace `Fix(τ)`.
- **Reduced Langmuir Hamiltonian & equations of motion** (`Langmuir.Plane`, `Langmuir.Phase`,
  `Langmuir.domain`, `Langmuir.potential`, `Langmuir.hamiltonian`, `Langmuir.vectorField`): the
  Hamiltonian `H(x, y, p) = |p|² - 4/√(x² + y²) + 1/(2y)` on `{y > 0}` and its Hamiltonian flow
  yielding the second-order ODE `x'' = -8x/r³`, `y'' = -8y/r³ + 1/y²`. Restricting the
  8-dimensional symplectic form to `Fix(τ)` pulls back to `2 ω_red`, so the 8D Hamiltonian vector
  field on `Fix(τ)` agrees with `½ X_H` in reduced coordinates.
- **Hill's regions** (`Langmuir.hillRegion`): explicit bounds for `E < 0`
  (`0 < y ≤ 7/(2|E|)`, `|x| ≤ 7/(2|E|)`, `‖q‖ < 8y`) and the zero-energy cone `y ≥ |x|/√63`.
- **Scaling invariance** (`Langmuir.scaleEquiv`): homogeneity of `V`, conformally symplectic
  scaling `β_a(q, p) = (aq, a^{-1/2} p)` (`β_a^* ω = √a ω`, `H ∘ β_a = a⁻¹ H`), and vector-field
  equivariance.
- **The magical line** (`Langmuir.magicalLine`, `Langmuir.accelY`): the vertical acceleration
  sign trichotomy relative to `√3 y = |x|`.

## Main declarations

* `Langmuir.Plane`, `Langmuir.Phase`, `Langmuir.mkPlane`, `Langmuir.mkPhase`,
  `Langmuir.plane_norm_sq`, `Langmuir.plane_norm_eq`, `Langmuir.plane_inner_eq`,
  `Langmuir.contDiff_mkPlane`, `Langmuir.contDiffOn_mkPlane`, `Langmuir.domain`,
  `Langmuir.isOpen_domain`
* `Langmuir.HeliumConfig`, `Langmuir.HeliumPhase`, `Langmuir.heliumSymplectic`,
  `Langmuir.heliumHamiltonian`, `Langmuir.tauInvolution`, `Langmuir.tauInvolution_symplectic`,
  `Langmuir.heliumHamiltonian_tauInvolution`, `Langmuir.heliumSymplectic_embedPhase`,
  `Langmuir.heliumX_H_embedPhase`
* `Langmuir.potential`, `Langmuir.hamiltonian`, `Langmuir.vectorField`,
  `Langmuir.hamiltonianVectorField_eq_vectorField`, `Langmuir.contDiffOn_vectorField`
* `Langmuir.hillRegion`, `Langmuir.mem_hillRegion_bounds`, `Langmuir.mem_hillRegion_zero_iff`
* `Langmuir.scaleEquiv`, `Langmuir.hamiltonian_scaleEquiv`,
  `Langmuir.langmuirSymplectic_scaleEquiv`, `Langmuir.vectorField_scaleEquiv`
* `Langmuir.accelX`, `Langmuir.accelY`, `Langmuir.magicalLine`, `Langmuir.accelY_neg_iff`,
  `Langmuir.accelY_eq_zero_iff`, `Langmuir.accelY_pos_iff`

## Source correspondence

* Section 2, Subsection 2.1 (Setup): `Langmuir.heliumSymplectic`,
  `Langmuir.heliumHamiltonian`, `Langmuir.tauInvolution_symplectic`,
  `Langmuir.heliumHamiltonian_tauInvolution`, `Langmuir.heliumSymplectic_embedPhase`,
  `Langmuir.heliumX_H_embedPhase`
* Section 2, Subsection 2.1 (Eq. (1)): `Langmuir.potential`, `Langmuir.hamiltonian`,
  `Langmuir.vectorField`, `Langmuir.hamiltonianVectorField_eq_vectorField`
* Section 2, Subsection 2.2 (Hill's regions): `Langmuir.hillRegion`,
  `Langmuir.mem_hillRegion_bounds`, `Langmuir.mem_hillRegion_zero_iff`
* Section 2, Subsection 2.3 (Scaling invariance) and Subsection 2.4 (The magical line):
  `Langmuir.scaleEquiv`, `Langmuir.hamiltonian_scaleEquiv`,
  `Langmuir.langmuirSymplectic_scaleEquiv`, `Langmuir.vectorField_scaleEquiv`,
  `Langmuir.magicalLine`

## Formalization notes

None.
-/

@[expose] public section

open Real Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2108_13762

namespace Langmuir

/-! ### 1. Canonical Plane and Phase-Space Coordinates -/

/-- The planar configuration space `ℝ²` with standard Euclidean inner product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The 4-dimensional reduced Langmuir phase space `(q, p) ∈ ℝ² × ℝ²`. -/
abbrev Phase : Type := Plane × Plane

/-- Constructs a planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPlane (x y : ℝ) : Plane := !₂[x, y]

/-- Constructs a point `(x, y, px, py)` in the reduced Langmuir phase space `Phase`. -/
noncomputable def mkPhase (x y px py : ℝ) : Phase := (mkPlane x y, mkPlane px py)

@[simp] theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := rfl

@[ext]
theorem plane_ext {q₁ q₂ : Plane} (h0 : q₁ 0 = q₂ 0) (h1 : q₁ 1 = q₂ 1) : q₁ = q₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp]
theorem mkPlane_components (q : Plane) : mkPlane (q 0) (q 1) = q := by
  ext <;> rfl

/-- Squared Euclidean norm on `Plane` in Cartesian coordinates. -/
theorem plane_norm_sq (q : Plane) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Euclidean norm on `Plane` in Cartesian coordinates. -/
theorem plane_norm_eq (q : Plane) : ‖q‖ = √(q 0 ^ 2 + q 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Standard Euclidean inner product on `Plane` in Cartesian coordinates. -/
theorem plane_inner_eq (q₁ q₂ : Plane) : ⟪q₁, q₂⟫_ℝ = q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- A map into `Plane` is `C^n` whenever both Cartesian components are `C^n`. -/
theorem contDiff_mkPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun z ↦ mkPlane (f z) (g z)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- A map into `Plane` is `C^n` on `s` whenever both Cartesian components are `C^n` on `s`. -/
theorem contDiffOn_mkPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun z ↦ mkPlane (f z) (g z)) s := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Planar reflection across the horizontal axis, `(x, y) ↦ (x, -y)`. -/
noncomputable def conjPlane : Plane ≃ₗᵢ[ℝ] Plane where
  toFun q := mkPlane (q 0) (-(q 1))
  invFun q := mkPlane (q 0) (-(q 1))
  left_inv q := by apply plane_ext <;> simp
  right_inv q := by apply plane_ext <;> simp
  map_add' q₁ q₂ := by apply plane_ext <;> simp [add_comm]
  map_smul' c q := by apply plane_ext <;> simp
  norm_map' q := by
    change ‖mkPlane (q 0) (-(q 1))‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), plane_norm_sq, plane_norm_sq]
    simp

@[simp] theorem conjPlane_apply_zero (q : Plane) : conjPlane q 0 = q 0 := by simp [conjPlane]
@[simp] theorem conjPlane_apply_one (q : Plane) : conjPlane q 1 = -(q 1) := by simp [conjPlane]

@[simp]
theorem conjPlane_conjPlane (q : Plane) : conjPlane (conjPlane q) = q := by
  apply plane_ext <;> simp

@[simp]
theorem conjPlane_mkPlane (x y : ℝ) : conjPlane (mkPlane x y) = mkPlane x (-y) := by
  apply plane_ext <;> simp

theorem inner_conjPlane (q₁ q₂ : Plane) : ⟪conjPlane q₁, conjPlane q₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ :=
  conjPlane.inner_map_map q₁ q₂

/-- Continuous linear functional projecting to `x`-coordinate of position. -/
noncomputable def posXCLM : Phase →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Plane Plane)

/-- Continuous linear functional projecting to `y`-coordinate of position. -/
noncomputable def posYCLM : Phase →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Plane Plane)

/-- Continuous linear functional projecting to `x`-coordinate of momentum. -/
noncomputable def momXCLM : Phase →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ Plane Plane)

/-- Continuous linear functional projecting to `y`-coordinate of momentum. -/
noncomputable def momYCLM : Phase →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ Plane Plane)

/-- Position `x`-coordinate of a point in `Phase`. -/
def posX (z : Phase) : ℝ := z.1 0

/-- Position `y`-coordinate of a point in `Phase`. -/
def posY (z : Phase) : ℝ := z.1 1

/-- Momentum `x`-coordinate of a point in `Phase`. -/
def momX (z : Phase) : ℝ := z.2 0

/-- Momentum `y`-coordinate of a point in `Phase`. -/
def momY (z : Phase) : ℝ := z.2 1

@[simp] theorem posXCLM_apply (z : Phase) : posXCLM z = posX z := rfl
@[simp] theorem posYCLM_apply (z : Phase) : posYCLM z = posY z := rfl
@[simp] theorem momXCLM_apply (z : Phase) : momXCLM z = momX z := rfl
@[simp] theorem momYCLM_apply (z : Phase) : momYCLM z = momY z := rfl

@[simp] theorem posX_mkPhase (x y px py : ℝ) : posX (mkPhase x y px py) = x := rfl
@[simp] theorem posY_mkPhase (x y px py : ℝ) : posY (mkPhase x y px py) = y := rfl
@[simp] theorem momX_mkPhase (x y px py : ℝ) : momX (mkPhase x y px py) = px := rfl
@[simp] theorem momY_mkPhase (x y px py : ℝ) : momY (mkPhase x y px py) = py := rfl

/-- Componentwise extensionality for reduced Langmuir phase space `Phase`. -/
@[ext]
theorem phase_ext {z₁ z₂ : Phase} (hx : posX z₁ = posX z₂) (hy : posY z₁ = posY z₂)
    (hpx : momX z₁ = momX z₂) (hpy : momY z₁ = momY z₂) : z₁ = z₂ :=
  Prod.ext (plane_ext hx hy) (plane_ext hpx hpy)

@[simp]
theorem mkPhase_components (z : Phase) :
    mkPhase (posX z) (posY z) (momX z) (momY z) = z :=
  phase_ext rfl rfl rfl rfl

/-- The open collision-free domain `{ (q, p) ∈ Phase | y > 0 }` for the Langmuir problem. -/
def domain : Set Phase := { z | 0 < posY z }

@[simp] theorem mem_domain_iff {z : Phase} : z ∈ domain ↔ 0 < posY z := Iff.rfl

/-- The reduced Langmuir phase-space domain `{y > 0}` is open. -/
theorem isOpen_domain : IsOpen domain :=
  isOpen_lt continuous_const posYCLM.continuous

/-! ### 2. Eight-Dimensional Helium Problem and Symplectic Involution `τ` -/

/-- Two-electron planar configuration space `ℝ² × ℝ²` equipped with the `L²` inner product. -/
abbrev HeliumConfig : Type := WithLp 2 (Plane × Plane)

/-- Full 8-dimensional helium phase space `(q₁, q₂, p₁, p₂)`. -/
abbrev HeliumPhase : Type := HeliumConfig × HeliumConfig

/-- The canonical symplectic form `ω = ∑ dpᵢ ∧ dqᵢ = -ω_std` used in the paper. -/
noncomputable def heliumSymplectic : TauCeti.SymplecticForm HeliumPhase :=
  (TauCeti.stdSymplecticForm (V := HeliumConfig)).rescale (-1) (by norm_num)

/-- The canonical reduced symplectic form `ω = ∑ dpᵢ ∧ dqᵢ` on `Phase`. -/
noncomputable def langmuirSymplectic : TauCeti.SymplecticForm Phase :=
  (TauCeti.stdSymplecticForm (V := Plane)).rescale (-1) (by norm_num)

@[simp]
theorem heliumSymplectic_apply (u w : HeliumPhase) :
    heliumSymplectic u w = ⟪u.2, w.1⟫_ℝ - ⟪u.1, w.2⟫_ℝ := by
  simp [heliumSymplectic]

@[simp]
theorem langmuirSymplectic_apply (u w : Phase) :
    langmuirSymplectic u w = ⟪u.2, w.1⟫_ℝ - ⟪u.1, w.2⟫_ℝ := by
  simp [langmuirSymplectic]

/-- Collision-free open domain `q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₁ ≠ q₂` in `HeliumPhase`. -/
def heliumDomain : Set HeliumPhase :=
  { z | (WithLp.ofLp z.1).1 ≠ 0 ∧ (WithLp.ofLp z.1).2 ≠ 0 ∧
      (WithLp.ofLp z.1).1 ≠ (WithLp.ofLp z.1).2 }

/-- The collision-free helium domain is open in `HeliumPhase`. -/
theorem isOpen_heliumDomain : IsOpen heliumDomain := by
  have c1 : Continuous fun z : HeliumPhase ↦ (WithLp.ofLp z.1).1 :=
    (WithLp.fstL 2 ℝ Plane Plane).continuous.comp continuous_fst
  have c2 : Continuous fun z : HeliumPhase ↦ (WithLp.ofLp z.1).2 :=
    (WithLp.sndL 2 ℝ Plane Plane).continuous.comp continuous_fst
  exact (isOpen_ne.preimage c1).inter ((isOpen_ne.preimage c2).inter (isOpen_ne_fun c1 c2))

/-- The full 8-dimensional helium Hamiltonian
`H(q₁, q₂, p₁, p₂) = ½(|p₁|² + |p₂|²) - 2/|q₁| - 2/|q₂| + 1/|q₁ - q₂|`. -/
noncomputable def heliumHamiltonian (z : HeliumPhase) : ℝ :=
  (1 / 2 : ℝ) * (‖(WithLp.ofLp z.2).1‖ ^ 2 + ‖(WithLp.ofLp z.2).2‖ ^ 2) -
    2 / ‖(WithLp.ofLp z.1).1‖ - 2 / ‖(WithLp.ofLp z.1).2‖ +
    1 / ‖(WithLp.ofLp z.1).1 - (WithLp.ofLp z.1).2‖

/-- The Hamiltonian vector field of `heliumHamiltonian` defined by `ι_{X_H} ω = -dH`. -/
noncomputable def heliumVectorField : HeliumPhase → HeliumPhase :=
  (TauCeti.stdSymplecticForm (V := HeliumConfig)).hamiltonianVectorField heliumHamiltonian

/-- Defining symplectic relation `ω(X_H(z), v) = -dH(z)(v)` for the 8D helium vector field. -/
theorem heliumSymplectic_heliumVectorField (z v : HeliumPhase) :
    heliumSymplectic (heliumVectorField z) v = -fderiv ℝ heliumHamiltonian z v := by
  simp only [heliumSymplectic, TauCeti.SymplecticForm.rescale_apply, heliumVectorField,
    TauCeti.SymplecticForm.apply_hamiltonianVectorField]
  ring

private theorem heliumConfig_ext {q₁ q₂ : HeliumConfig}
    (h1 : (WithLp.ofLp q₁).1 = (WithLp.ofLp q₂).1)
    (h2 : (WithLp.ofLp q₁).2 = (WithLp.ofLp q₂).2) : q₁ = q₂ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Configuration-space factor `(q₁, q₂) ↦ (q̄₂, q̄₁)` of the symplectic involution `τ`. -/
noncomputable def tauConfigEquiv : HeliumConfig ≃ₗᵢ[ℝ] HeliumConfig where
  toFun q := WithLp.toLp 2 (conjPlane (WithLp.ofLp q).2, conjPlane (WithLp.ofLp q).1)
  invFun q := WithLp.toLp 2 (conjPlane (WithLp.ofLp q).2, conjPlane (WithLp.ofLp q).1)
  left_inv q := by apply heliumConfig_ext <;> simp
  right_inv q := by apply heliumConfig_ext <;> simp
  map_add' q₁ q₂ := by apply heliumConfig_ext <;> simp [map_add]
  map_smul' c q := by apply heliumConfig_ext <;> simp
  norm_map' q := by
    change ‖WithLp.toLp 2 (conjPlane (WithLp.ofLp q).2, conjPlane (WithLp.ofLp q).1)‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

/-- The linear symplectic involution `τ(q₁, q₂, p₁, p₂) = (q̄₂, q̄₁, p̄₂, p̄₁)`. -/
noncomputable def tauInvolution : HeliumPhase ≃ₗ[ℝ] HeliumPhase :=
  LinearEquiv.prodCongr tauConfigEquiv.toLinearEquiv tauConfigEquiv.toLinearEquiv

theorem tauInvolution_apply (z : HeliumPhase) :
    tauInvolution z =
      (WithLp.toLp 2 (conjPlane (WithLp.ofLp z.1).2, conjPlane (WithLp.ofLp z.1).1),
       WithLp.toLp 2 (conjPlane (WithLp.ofLp z.2).2, conjPlane (WithLp.ofLp z.2).1)) := by
  simp [tauInvolution, tauConfigEquiv]

@[simp]
theorem tauInvolution_sq (z : HeliumPhase) : tauInvolution (tauInvolution z) = z := by
  rw [tauInvolution_apply, tauInvolution_apply]
  apply Prod.ext <;> apply heliumConfig_ext <;> simp

/-- The involution `τ` preserves the canonical 8-dimensional symplectic form `heliumSymplectic`. -/
theorem tauInvolution_symplectic :
    TauCeti.SymplecticForm.IsSymplectomorphism heliumSymplectic heliumSymplectic tauInvolution := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u w
  simp only [tauInvolution, heliumSymplectic_apply]
  change ⟪tauConfigEquiv u.2, tauConfigEquiv w.1⟫_ℝ -
      ⟪tauConfigEquiv u.1, tauConfigEquiv w.2⟫_ℝ = ⟪u.2, w.1⟫_ℝ - ⟪u.1, w.2⟫_ℝ
  rw [tauConfigEquiv.inner_map_map, tauConfigEquiv.inner_map_map]

/-- The 8-dimensional helium Hamiltonian is invariant under `τ`. -/
theorem heliumHamiltonian_tauInvolution (z : HeliumPhase) :
    heliumHamiltonian (tauInvolution z) = heliumHamiltonian z := by
  simp only [heliumHamiltonian, tauInvolution_apply, WithLp.ofLp_toLp]
  have h1 : ‖conjPlane (WithLp.ofLp z.2).2‖ = ‖(WithLp.ofLp z.2).2‖ := conjPlane.norm_map _
  have h2 : ‖conjPlane (WithLp.ofLp z.2).1‖ = ‖(WithLp.ofLp z.2).1‖ := conjPlane.norm_map _
  have h3 : ‖conjPlane (WithLp.ofLp z.1).2‖ = ‖(WithLp.ofLp z.1).2‖ := conjPlane.norm_map _
  have h4 : ‖conjPlane (WithLp.ofLp z.1).1‖ = ‖(WithLp.ofLp z.1).1‖ := conjPlane.norm_map _
  have h5 : ‖conjPlane (WithLp.ofLp z.1).2 - conjPlane (WithLp.ofLp z.1).1‖ =
      ‖(WithLp.ofLp z.1).1 - (WithLp.ofLp z.1).2‖ := by
    rw [← map_sub, conjPlane.norm_map, norm_sub_rev]
  rw [h1, h2, h3, h4, h5]
  ring

/-- The 8-dimensional helium Hamiltonian vector field commutes with `τ`. -/
theorem heliumVectorField_tauInvolution (z : HeliumPhase) :
    heliumVectorField (tauInvolution z) = tauInvolution (heliumVectorField z) := by
  have hcomp : heliumHamiltonian ∘ tauInvolution = heliumHamiltonian :=
    funext heliumHamiltonian_tauInvolution
  have hfd : ∀ w, fderiv ℝ heliumHamiltonian (tauInvolution z) (tauInvolution w) =
      fderiv ℝ heliumHamiltonian z w := by
    intro w
    have hcont : HasFDerivAt (tauInvolution : HeliumPhase → HeliumPhase)
        (tauInvolution.toContinuousLinearEquiv (𝕜 := ℝ)).toContinuousLinearMap z :=
      (tauInvolution.toContinuousLinearEquiv (𝕜 := ℝ)).hasFDerivAt
    by_cases hH : DifferentiableAt ℝ heliumHamiltonian (tauInvolution z)
    · have hfd' := hH.hasFDerivAt.comp z hcont
      rw [hcomp] at hfd'
      simpa using (DFunLike.congr_fun hfd'.fderiv w).symm
    · have hH' : ¬ DifferentiableAt ℝ heliumHamiltonian z := by
        intro hd
        have hcomp2 : DifferentiableAt ℝ (heliumHamiltonian ∘ tauInvolution) (tauInvolution z) :=
          ((tauInvolution_sq z).symm ▸ hd).comp (tauInvolution z)
            (tauInvolution.toContinuousLinearEquiv (𝕜 := ℝ)).differentiableAt
        rw [hcomp] at hcomp2
        exact hH hcomp2
      rw [fderiv_zero_of_not_differentiableAt hH, fderiv_zero_of_not_differentiableAt hH']
      simp
  rw [eq_comm]
  change tauInvolution (heliumVectorField z) =
    (TauCeti.stdSymplecticForm (V := HeliumConfig)).hamiltonianVectorField heliumHamiltonian
      (tauInvolution z)
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  have hsym_std :
      (TauCeti.stdSymplecticForm (V := HeliumConfig)) (tauInvolution (heliumVectorField z)) v =
        (TauCeti.stdSymplecticForm (V := HeliumConfig)) (heliumVectorField z)
          (tauInvolution v) := by
    have hsym := (TauCeti.SymplecticForm.isSymplectomorphism_iff.mp tauInvolution_symplectic)
      (heliumVectorField z) (tauInvolution v)
    simp only [tauInvolution_sq, heliumSymplectic_apply] at hsym
    simp only [TauCeti.stdSymplecticForm_apply]
    linarith
  have harg : (TauCeti.stdSymplecticForm (V := HeliumConfig)) (heliumVectorField z)
      (tauInvolution v) = fderiv ℝ heliumHamiltonian z (tauInvolution v) := by
    change (TauCeti.stdSymplecticForm (V := HeliumConfig))
        ((TauCeti.stdSymplecticForm (V := HeliumConfig)).hamiltonianVectorField
          heliumHamiltonian z) (tauInvolution v) = _
    exact TauCeti.SymplecticForm.apply_hamiltonianVectorField _ _ _ _
  rw [hsym_std, harg]
  have htv := hfd (tauInvolution v)
  simp only [tauInvolution_sq] at htv
  exact htv.symm

/-- The fixed-point subspace `Fix(τ)` of the symplectic involution `τ`. -/
noncomputable def tauFixedSubspace : Submodule ℝ HeliumPhase where
  carrier := { z | tauInvolution z = z }
  zero_mem' := map_zero tauInvolution
  add_mem' {a b} ha hb := by
    change tauInvolution (a + b) = a + b
    rw [map_add, ha, hb]
  smul_mem' c {a} ha := by
    change tauInvolution (c • a) = c • a
    rw [map_smul, ha]

/-- The 8-dimensional helium Hamiltonian vector field is tangent to `Fix(τ)`. -/
theorem heliumVectorField_mem_tauFixedSubspace {z : HeliumPhase} (hz : z ∈ tauFixedSubspace) :
    heliumVectorField z ∈ tauFixedSubspace := by
  change tauInvolution (heliumVectorField z) = heliumVectorField z
  rw [← heliumVectorField_tauInvolution z, show tauInvolution z = z from hz]

/-- Symplectic embedding `(q, p) ↦ (q, q̄, p, p̄)` of `Phase` onto `Fix(τ)`. -/
noncomputable def embedPhase : Phase →L[ℝ] HeliumPhase where
  toFun z := (WithLp.toLp 2 (z.1, conjPlane z.1), WithLp.toLp 2 (z.2, conjPlane z.2))
  map_add' z₁ z₂ := by apply Prod.ext <;> apply heliumConfig_ext <;> simp [map_add]
  map_smul' c z := by apply Prod.ext <;> apply heliumConfig_ext <;> simp

theorem embedPhase_apply (z : Phase) :
    embedPhase z = (WithLp.toLp 2 (z.1, conjPlane z.1), WithLp.toLp 2 (z.2, conjPlane z.2)) := rfl

@[simp]
theorem embedPhase_mem_tauFixedSubspace (z : Phase) : embedPhase z ∈ tauFixedSubspace := by
  change tauInvolution (embedPhase z) = embedPhase z
  rw [tauInvolution_apply, embedPhase_apply]
  apply Prod.ext <;> apply heliumConfig_ext <;> simp

/-- Characterization of `Fix(τ)` as the image of `embedPhase`. -/
theorem mem_tauFixedSubspace_iff_exists_embedPhase (w : HeliumPhase) :
    w ∈ tauFixedSubspace ↔ ∃ z : Phase, embedPhase z = w := by
  constructor
  · intro hw
    change tauInvolution w = w at hw
    refine ⟨((WithLp.ofLp w.1).1, (WithLp.ofLp w.2).1), ?_⟩
    have hq := congrArg (fun u : HeliumPhase ↦ (WithLp.ofLp u.1).2) hw
    have hp := congrArg (fun u : HeliumPhase ↦ (WithLp.ofLp u.2).2) hw
    simp only [tauInvolution_apply, WithLp.ofLp_toLp] at hq hp
    exact Prod.ext (heliumConfig_ext rfl hq) (heliumConfig_ext rfl hp)
  · rintro ⟨z, rfl⟩
    exact embedPhase_mem_tauFixedSubspace z

/-- Pulling back `heliumSymplectic` along `embedPhase` gives `2 * langmuirSymplectic`. -/
theorem heliumSymplectic_embedPhase (u v : Phase) :
    heliumSymplectic (embedPhase u) (embedPhase v) = 2 * langmuirSymplectic u v := by
  simp only [heliumSymplectic_apply, langmuirSymplectic_apply, embedPhase_apply,
    WithLp.prod_inner_apply, conjPlane.inner_map_map]
  ring

/-- `embedPhase z` lies in the collision-free helium domain iff `y ≠ 0`. -/
theorem embedPhase_mem_heliumDomain_iff {z : Phase} :
    embedPhase z ∈ heliumDomain ↔ posY z ≠ 0 := by
  simp only [heliumDomain, Set.mem_ofPred_eq, embedPhase_apply]
  constructor
  · rintro ⟨_, _, hne⟩ hy
    apply hne
    apply plane_ext
    · rfl
    · simp only [conjPlane_apply_one]
      have hy0 : z.1 1 = 0 := hy
      simp [hy0]
  · intro hy
    have hq0 : z.1 ≠ 0 := fun h0 ↦ hy (by simp [posY, h0])
    have hcq0 : conjPlane z.1 ≠ 0 := fun h0 ↦ hq0 (by
      have := congrArg (fun q : Plane ↦ q 1) h0
      exact False.elim (hy (by simpa [posY] using this)))
    have hdiff : z.1 ≠ conjPlane z.1 := fun h0 ↦ hy (by
      have := congrArg (fun q : Plane ↦ q 1) h0
      simp only [conjPlane_apply_one] at this
      linarith [show z.1 1 = posY z from rfl])
    exact ⟨hq0, hcq0, hdiff⟩

/-! ### 3. Reduced Langmuir Potential, Hamiltonian, and Equations of Motion -/

/-- The Langmuir potential `V(x, y) = -4 / √(x² + y²) + 1 / (2y)` on `Plane`. -/
noncomputable def potential (q : Plane) : ℝ :=
  -4 / ‖q‖ + 1 / (2 * q 1)

theorem potential_def (q : Plane) : potential q = -4 / ‖q‖ + 1 / (2 * q 1) := rfl

/-- The reduced Langmuir Hamiltonian `H(x, y, p) = |p|² + V(x, y)` on `Phase`. -/
noncomputable def hamiltonian (z : Phase) : ℝ :=
  ‖z.2‖ ^ 2 + potential z.1

theorem hamiltonian_def (z : Phase) : hamiltonian z = ‖z.2‖ ^ 2 + potential z.1 := rfl

/-- Value of the 8-dimensional helium Hamiltonian along the embedded subspace `Fix(τ)`. -/
theorem heliumHamiltonian_embedPhase (z : Phase) :
    heliumHamiltonian (embedPhase z) = ‖z.2‖ ^ 2 - 4 / ‖z.1‖ + 1 / (2 * |posY z|) := by
  simp only [heliumHamiltonian, embedPhase_apply, WithLp.ofLp_toLp, conjPlane.norm_map]
  have hdiff : ‖z.1 - conjPlane z.1‖ = 2 * |posY z| := by
    rw [plane_norm_eq]
    have h0 : (z.1 - conjPlane z.1) 0 = 0 := by simp
    have h1 : (z.1 - conjPlane z.1) 1 = 2 * posY z := by
      simp only [PiLp.sub_apply, conjPlane_apply_one, sub_neg_eq_add, posY]
      ring
    rw [h0, h1]
    rw [show (0 : ℝ) ^ 2 + (2 * posY z) ^ 2 = (2 * |posY z|) ^ 2 by nlinarith [sq_abs (posY z)],
      Real.sqrt_sq (by positivity)]
  rw [hdiff]
  ring

/-- On the upper half-plane `{y > 0}`, the 8D helium Hamiltonian pulls back to `hamiltonian`. -/
theorem heliumHamiltonian_embedPhase_eq_hamiltonian {z : Phase} (hz : z ∈ domain) :
    heliumHamiltonian (embedPhase z) = hamiltonian z := by
  rw [heliumHamiltonian_embedPhase, hamiltonian_def, potential_def,
    abs_of_pos (mem_domain_iff.mp hz)]
  simp only [posY]
  ring

/-- The Langmuir ODE vector field `(2p, -∇V(q))` on `Phase`. -/
noncomputable def vectorField (z : Phase) : Phase :=
  ((2 : ℝ) • z.2,
    mkPlane (-(4 * posX z) / ‖z.1‖ ^ 3) (-(4 * posY z) / ‖z.1‖ ^ 3 + 1 / (2 * posY z ^ 2)))

theorem vectorField_def (z : Phase) :
    vectorField z =
      ((2 : ℝ) • z.2,
        mkPlane (-(4 * posX z) / ‖z.1‖ ^ 3)
          (-(4 * posY z) / ‖z.1‖ ^ 3 + 1 / (2 * posY z ^ 2))) := rfl

@[simp]
theorem posX_vectorField (z : Phase) : posX (vectorField z) = 2 * momX z := by
  simp [vectorField, posX, momX]

@[simp]
theorem posY_vectorField (z : Phase) : posY (vectorField z) = 2 * momY z := by
  simp [vectorField, posY, momY]

@[simp]
theorem momX_vectorField (z : Phase) : momX (vectorField z) = -(4 * posX z) / ‖z.1‖ ^ 3 := rfl

@[simp]
theorem momY_vectorField (z : Phase) :
    momY (vectorField z) = -(4 * posY z) / ‖z.1‖ ^ 3 + 1 / (2 * posY z ^ 2) := rfl

/-- The `x`-acceleration `-8x / (x² + y²)^{3/2}` in the Langmuir equations of motion. -/
noncomputable def accelX (q : Plane) : ℝ := -(8 * q 0) / ‖q‖ ^ 3

/-- The `y`-acceleration `-8y / (x² + y²)^{3/2} + 1 / y²` in the Langmuir equations of motion. -/
noncomputable def accelY (q : Plane) : ℝ := -(8 * q 1) / ‖q‖ ^ 3 + 1 / q 1 ^ 2

theorem accelX_eq (q : Plane) : accelX q = -(8 * q 0) / ‖q‖ ^ 3 := rfl
theorem accelY_eq (q : Plane) : accelY q = -(8 * q 1) / ‖q‖ ^ 3 + 1 / q 1 ^ 2 := rfl

/-- Relation `2 pₓ' = accelX q` between the first-order system and second-order `x`-ODE. -/
theorem two_mul_momX_vectorField (z : Phase) : 2 * momX (vectorField z) = accelX z.1 := by
  simp [accelX, posX]; ring

/-- Relation `2 p_y' = accelY q` between the first-order system and second-order `y`-ODE. -/
theorem two_mul_momY_vectorField (z : Phase) : 2 * momY (vectorField z) = accelY z.1 := by
  simp [accelY, posY]; ring

/-- Any planar point with `y > 0` has strictly positive Euclidean norm. -/
theorem norm_pos_of_posY {q : Plane} (hy : 0 < q 1) : 0 < ‖q‖ := by
  rw [norm_pos_iff]
  intro h0
  rw [h0] at hy
  simp at hy

private theorem hasFDerivAt_inv_norm (q : Plane) (hq : q ≠ 0) :
    HasFDerivAt (fun x : Plane ↦ ‖x‖⁻¹) (-(‖q‖ ^ 3)⁻¹ • innerSL ℝ q) q := by
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hsq : HasFDerivAt (fun x : Plane ↦ ‖x‖ ^ 2) ((2 : ℕ) • innerSL ℝ q) q :=
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have hsqrt : HasFDerivAt (fun x : Plane ↦ √(‖x‖ ^ 2))
      ((1 / (2 * √(‖q‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ q)) q :=
    hsq.sqrt (pow_ne_zero 2 hqn)
  have hsqrt_eq : (fun x : Plane ↦ √(‖x‖ ^ 2)) = fun x : Plane ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [hsqrt_eq] at hsqrt
  have hinv := (hasDerivAt_inv hqn).comp_hasFDerivAt q hsqrt
  refine hinv.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    Real.sqrt_sq (norm_nonneg q)]
  field_simp

/-- Fréchet derivative of the reduced Langmuir potential `V` on `{y > 0}`. -/
theorem hasFDerivAt_potential {q : Plane} (hy : 0 < q 1) :
    HasFDerivAt potential
      (innerSL ℝ (mkPlane (4 * q 0 / ‖q‖ ^ 3) (4 * q 1 / ‖q‖ ^ 3 - 1 / (2 * q 1 ^ 2)))) q := by
  have hq : q ≠ 0 := by
    intro h0
    rw [h0] at hy
    simp at hy
  have h1 : HasFDerivAt (fun x : Plane ↦ -4 * ‖x‖⁻¹)
      ((-4 : ℝ) • (-(‖q‖ ^ 3)⁻¹ • innerSL ℝ q)) q :=
    (hasFDerivAt_inv_norm q hq).const_mul (-4)
  have hp1 : HasFDerivAt (fun x : Plane ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Plane ↦ (2 : ℝ)⁻¹ * (x 1)⁻¹)
      ((2 : ℝ)⁻¹ • (-(q 1 ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) q :=
    ((hasDerivAt_inv hy.ne').comp_hasFDerivAt q hp1).const_mul (2 : ℝ)⁻¹
  have hpot : potential = fun x : Plane ↦ -4 * ‖x‖⁻¹ + (2 : ℝ)⁻¹ * (x 1)⁻¹ := by
    ext x
    simp only [potential, div_eq_mul_inv, mul_inv]
    ring
  rw [hpot]
  refine (h1.add h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, plane_inner_eq,
    mkPlane_apply_zero, mkPlane_apply_one, PiLp.proj_apply]
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hy0 : q 1 ≠ 0 := hy.ne'
  field_simp
  ring

/-- Fréchet derivative of the reduced Langmuir Hamiltonian `H` on `{y > 0}`. -/
theorem hasFDerivAt_hamiltonian {z : Phase} (hz : z ∈ domain) :
    HasFDerivAt hamiltonian
      ((innerSL ℝ (mkPlane (4 * posX z / ‖z.1‖ ^ 3)
          (4 * posY z / ‖z.1‖ ^ 3 - 1 / (2 * posY z ^ 2)))).coprod
        (innerSL ℝ ((2 : ℝ) • z.2))) z := by
  have hq := (hasFDerivAt_potential (mem_domain_iff.mp hz)).comp z hasFDerivAt_fst
  have hp : HasFDerivAt (fun w : Phase ↦ ‖w.2‖ ^ 2)
      ((innerSL ℝ ((2 : ℝ) • z.2)).comp (ContinuousLinearMap.snd ℝ Plane Plane)) z := by
    have hns := (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z hasFDerivAt_snd
    refine hns.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, real_inner_smul_left]
  refine (hp.add hq).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', posX, posY]
  ring

/-- On `domain`, `vectorField` coincides with the Hamiltonian vector field of `hamiltonian`. -/
theorem hamiltonianVectorField_eq_vectorField {z : Phase} (hz : z ∈ domain) :
    (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField hamiltonian z =
      vectorField z := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_hamiltonian hz)]
  refine phase_ext
    (by simp [posX, vectorField])
    (by simp [posY, vectorField])
    (by simp [momX, PiLp.neg_apply, posX, vectorField, neg_div])
    (by simp [momY, PiLp.neg_apply, posY, vectorField, neg_div]; ring)

/-- Defining symplectic identity `langmuirSymplectic (vectorField z) v = -dH(z)(v)` on `domain`. -/
theorem langmuirSymplectic_vectorField {z : Phase} (hz : z ∈ domain) (v : Phase) :
    langmuirSymplectic (vectorField z) v = -fderiv ℝ hamiltonian z v := by
  rw [← hamiltonianVectorField_eq_vectorField hz]
  simp only [langmuirSymplectic, TauCeti.SymplecticForm.rescale_apply,
    TauCeti.SymplecticForm.apply_hamiltonianVectorField]
  ring

private theorem hasFDerivAt_heliumHamiltonian {z : HeliumPhase} (hz : z ∈ heliumDomain) :
    let q₁ := (WithLp.ofLp z.1).1
    let q₂ := (WithLp.ofLp z.1).2
    let p₁ := (WithLp.ofLp z.2).1
    let p₂ := (WithLp.ofLp z.2).2
    let gq₁ := (2 / ‖q₁‖ ^ 3) • q₁ - (1 / ‖q₁ - q₂‖ ^ 3) • (q₁ - q₂)
    let gq₂ := (2 / ‖q₂‖ ^ 3) • q₂ + (1 / ‖q₁ - q₂‖ ^ 3) • (q₁ - q₂)
    HasFDerivAt heliumHamiltonian
      ((innerSL ℝ (WithLp.toLp 2 (gq₁, gq₂))).coprod
        (innerSL ℝ (WithLp.toLp 2 (p₁, p₂)))) z := by
  intro q₁ q₂ p₁ p₂ gq₁ gq₂
  rcases hz with ⟨hq1, hq2, hq12⟩
  let pi1 : HeliumConfig →L[ℝ] Plane := WithLp.fstL 2 ℝ Plane Plane
  let pi2 : HeliumConfig →L[ℝ] Plane := WithLp.sndL 2 ℝ Plane Plane
  have hq1_fd : HasFDerivAt (fun w : HeliumPhase ↦ (WithLp.ofLp w.1).1)
      (pi1 ∘L ContinuousLinearMap.fst ℝ HeliumConfig HeliumConfig) z :=
    (pi1 ∘L ContinuousLinearMap.fst ℝ HeliumConfig HeliumConfig).hasFDerivAt
  have hq2_fd : HasFDerivAt (fun w : HeliumPhase ↦ (WithLp.ofLp w.1).2)
      (pi2 ∘L ContinuousLinearMap.fst ℝ HeliumConfig HeliumConfig) z :=
    (pi2 ∘L ContinuousLinearMap.fst ℝ HeliumConfig HeliumConfig).hasFDerivAt
  have hp1_fd : HasFDerivAt (fun w : HeliumPhase ↦ (WithLp.ofLp w.2).1)
      (pi1 ∘L ContinuousLinearMap.snd ℝ HeliumConfig HeliumConfig) z :=
    (pi1 ∘L ContinuousLinearMap.snd ℝ HeliumConfig HeliumConfig).hasFDerivAt
  have hp2_fd : HasFDerivAt (fun w : HeliumPhase ↦ (WithLp.ofLp w.2).2)
      (pi2 ∘L ContinuousLinearMap.snd ℝ HeliumConfig HeliumConfig) z :=
    (pi2 ∘L ContinuousLinearMap.snd ℝ HeliumConfig HeliumConfig).hasFDerivAt
  have hk1 := (hasStrictFDerivAt_norm_sq p₁).hasFDerivAt.comp z hp1_fd
  have hk2 := (hasStrictFDerivAt_norm_sq p₂).hasFDerivAt.comp z hp2_fd
  have hkin := (hk1.add hk2).const_mul (1 / 2 : ℝ)
  have hc1 := ((hasFDerivAt_inv_norm q₁ hq1).comp z hq1_fd).const_mul (2 : ℝ)
  have hc2 := ((hasFDerivAt_inv_norm q₂ hq2).comp z hq2_fd).const_mul (2 : ℝ)
  have hc12 := (hasFDerivAt_inv_norm (q₁ - q₂) (sub_ne_zero.mpr hq12)).comp z (hq1_fd.sub hq2_fd)
  have htot := ((hkin.sub hc1).sub hc2).add hc12
  refine (htot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by
      simp [heliumHamiltonian, div_eq_mul_inv])).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
    add_apply, sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.comp_apply, smul_eq_mul, pi1, pi2, WithLp.fstL_apply, WithLp.sndL_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', WithLp.fst, WithLp.snd,
    gq₁, gq₂, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left]
  ring

/-- Along `embedPhase`, the 8D helium Hamiltonian field equals `½ embedPhase (vectorField z)`. -/
theorem heliumX_H_embedPhase {z : Phase} (hz : z ∈ domain) :
    heliumVectorField (embedPhase z) = (1 / 2 : ℝ) • embedPhase (vectorField z) := by
  have hdom : embedPhase z ∈ heliumDomain :=
    embedPhase_mem_heliumDomain_iff.mpr (mem_domain_iff.mp hz).ne'
  have hfd := hasFDerivAt_heliumHamiltonian hdom
  rw [heliumVectorField, TauCeti.stdSymplecticForm_hamiltonianVectorField hfd]
  have hy : 0 < posY z := mem_domain_iff.mp hz
  have hdiff : z.1 - conjPlane z.1 = mkPlane 0 (2 * posY z) := by
    apply plane_ext
    · simp
    · simp only [PiLp.sub_apply, conjPlane_apply_one, sub_neg_eq_add, mkPlane_apply_one, posY]
      ring
  have hndiff : ‖z.1 - conjPlane z.1‖ = 2 * posY z := by
    rw [hdiff, plane_norm_eq]
    simp only [mkPlane_apply_zero, mkPlane_apply_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    exact Real.sqrt_sq (by linarith)
  refine Prod.ext (heliumConfig_ext ?_ ?_) (heliumConfig_ext ?_ ?_)
  · simp [embedPhase, vectorField]
  · simp [embedPhase, vectorField]
  · change -((2 / ‖z.1‖ ^ 3) • z.1 -
        (1 / ‖z.1 - conjPlane z.1‖ ^ 3) • (z.1 - conjPlane z.1)) =
      (1 / 2 : ℝ) • (vectorField z).2
    apply plane_ext
    · simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        conjPlane_apply_zero, sub_self, mul_zero, sub_zero, vectorField_def, mkPlane_apply_zero,
        posX]
      ring
    · simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        conjPlane_apply_one, sub_neg_eq_add, hndiff, vectorField_def, mkPlane_apply_one, posY]
      have hy0 : z.1 1 ≠ 0 := hy.ne'
      field_simp
      ring
  · change -((2 / ‖conjPlane z.1‖ ^ 3) • conjPlane z.1 +
        (1 / ‖z.1 - conjPlane z.1‖ ^ 3) • (z.1 - conjPlane z.1)) =
      (1 / 2 : ℝ) • conjPlane (vectorField z).2
    apply plane_ext
    · simp only [conjPlane.norm_map, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, conjPlane_apply_zero, vectorField_def, conjPlane_mkPlane,
        mkPlane_apply_zero, posX]
      ring
    · simp only [conjPlane.norm_map, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, conjPlane_apply_one, sub_neg_eq_add, hndiff,
        vectorField_def, conjPlane_mkPlane, mkPlane_apply_one, posY]
      have hy0 : z.1 1 ≠ 0 := hy.ne'
      field_simp
      ring

/-- Smoothness (`C^∞`) of the reduced Langmuir vector field on `domain = {y > 0}`. -/
theorem contDiffOn_vectorField : ContDiffOn ℝ ∞ vectorField domain := by
  have hnsq : ContDiff ℝ ∞ (fun z : Phase ↦ ‖z.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hnorm_pos : ∀ z ∈ domain, 0 < ‖z.1‖ ^ 2 := fun z hz ↦
    pow_pos (norm_pos_of_posY (mem_domain_iff.mp hz)) 2
  have hnsqrt : ContDiffOn ℝ ∞ (fun z : Phase ↦ √(‖z.1‖ ^ 2)) domain :=
    hnsq.contDiffOn.sqrt (fun z hz ↦ (hnorm_pos z hz).ne')
  have hr3 : ContDiffOn ℝ ∞ (fun z : Phase ↦ ‖z.1‖ ^ 3) domain := by
    have heq : EqOn (fun z : Phase ↦ ‖z.1‖ ^ 3)
        (fun z : Phase ↦ ‖z.1‖ ^ 2 * √(‖z.1‖ ^ 2)) domain := fun z _ ↦ by
      dsimp only
      rw [Real.sqrt_sq (norm_nonneg _)]
      ring
    exact (hnsq.contDiffOn.mul hnsqrt).congr heq
  have hr3_ne : ∀ z ∈ domain, ‖z.1‖ ^ 3 ≠ 0 := fun z hz ↦
    (pow_pos (norm_pos_of_posY (mem_domain_iff.mp hz)) 3).ne'
  have hy_ne : ∀ z ∈ domain, 2 * posY z ^ 2 ≠ 0 := fun z hz ↦
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mem_domain_iff.mp hz).ne')
  have hfx : ContDiffOn ℝ ∞ (fun z : Phase ↦ -(4 * posX z) / ‖z.1‖ ^ 3) domain :=
    (contDiffOn_const.mul (posXCLM.contDiff (n := ∞)).contDiffOn).neg.div hr3 hr3_ne
  have hfy : ContDiffOn ℝ ∞ (fun z : Phase ↦ -(4 * posY z) / ‖z.1‖ ^ 3 + 1 / (2 * posY z ^ 2))
      domain :=
    ((contDiffOn_const.mul (posYCLM.contDiff (n := ∞)).contDiffOn).neg.div hr3 hr3_ne).add
      (contDiffOn_const.div (contDiffOn_const.mul ((posYCLM.contDiff (n := ∞)).pow 2).contDiffOn)
        hy_ne)
  have hf2 : ContDiffOn ℝ ∞ (fun z : Phase ↦ mkPlane
      (-(4 * posX z) / ‖z.1‖ ^ 3) (-(4 * posY z) / ‖z.1‖ ^ 3 + 1 / (2 * posY z ^ 2))) domain :=
    contDiffOn_mkPlane hfx hfy
  exact ((contDiff_snd.const_smul (2 : ℝ)).contDiffOn).prodMk hf2

/-! ### 4. Hill's Regions (Subsection 2.2) -/

/-- Hill's region `\mathcal{H}_E = { (x, y) | y > 0 ∧ V(x, y) ≤ E }` for energy `E`. -/
def hillRegion (E : ℝ) : Set Plane := { q | 0 < q 1 ∧ potential q ≤ E }

@[simp]
theorem mem_hillRegion_iff {E : ℝ} {q : Plane} :
    q ∈ hillRegion E ↔ 0 < q 1 ∧ potential q ≤ E := Iff.rfl

/-- Characterization of Hill's region `\mathcal{H}_{-1}` along the `y`-axis: `y ≤ 7 / 2`. -/
theorem mem_hillRegion_yAxis_neg_one {y : ℝ} (hy : 0 < y) :
    mkPlane 0 y ∈ hillRegion (-1) ↔ y ≤ 7 / 2 := by
  have hnorm : ‖mkPlane 0 y‖ = y := by
    rw [plane_norm_eq]
    simp only [mkPlane_apply_zero, mkPlane_apply_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    exact Real.sqrt_sq hy.le
  simp only [mem_hillRegion_iff, mkPlane_apply_one, hy, true_and, potential_def, hnorm]
  rw [show -4 / y + 1 / (2 * y) = -(7 : ℝ) / (2 * y) by field_simp; ring]
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Explicit uniform bounds in Hill's region `\mathcal{H}_E` for any negative energy `E < 0`:
`0 < y ≤ 7 / (2|E|)`, `|x| ≤ 7 / (2|E|)`, and `‖q‖ < 8y`. -/
theorem mem_hillRegion_bounds {E : ℝ} (hE : E < 0) {q : Plane} (hq : q ∈ hillRegion E) :
    0 < q 1 ∧ q 1 ≤ 7 / (2 * (-E)) ∧ |q 0| ≤ 7 / (2 * (-E)) ∧ ‖q‖ < 8 * q 1 := by
  rcases hq with ⟨hy, hV⟩
  have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
  have hy_le_norm : q 1 ≤ ‖q‖ := by
    rw [← abs_of_pos hy]
    exact PiLp.norm_apply_le q 1
  have hV' : -E + 1 / (2 * q 1) ≤ 4 / ‖q‖ := by
    rw [potential_def, neg_div] at hV
    linarith
  have hy_bound : q 1 ≤ 7 / (2 * (-E)) := by
    have h4y : 4 / ‖q‖ ≤ 4 / q 1 := div_le_div_of_nonneg_left (by norm_num) hy hy_le_norm
    have hstep : -E + 1 / (2 * q 1) ≤ 4 / q 1 := hV'.trans h4y
    have hmul : -E * (2 * q 1) + 1 ≤ 8 := by
      have := mul_le_mul_of_nonneg_right hstep (by linarith : 0 ≤ 2 * q 1)
      field_simp at this ⊢
      linarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hx_bound : |q 0| ≤ 7 / (2 * (-E)) := by
    by_cases hx0 : q 0 = 0
    · simp only [hx0, abs_zero]
      exact div_nonneg (by norm_num) (by linarith)
    · have hx_pos : 0 < |q 0| := abs_pos.mpr hx0
      have hx_le_norm : |q 0| ≤ ‖q‖ := PiLp.norm_apply_le q 0
      have h4x : 4 / ‖q‖ ≤ 4 / |q 0| := div_le_div_of_nonneg_left (by norm_num) hx_pos hx_le_norm
      have hy_ge : -E / 7 ≤ 1 / (2 * q 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        have := (le_div_iff₀ (by linarith : 0 < 2 * (-E))).mp hy_bound
        linarith
      have h87 : 8 * (-E) / 7 ≤ 4 / |q 0| := by linarith [hV'.trans h4x]
      have := mul_le_mul_of_nonneg_right h87 hx_pos.le
      rw [div_mul_cancel₀ _ hx_pos.ne'] at this
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hnorm_lt : ‖q‖ < 8 * q 1 := by
    have h12 : 1 / (2 * q 1) < -E + 1 / (2 * q 1) := lt_add_of_pos_left _ (neg_pos.mpr hE)
    have hlt : 1 / (2 * q 1) < 4 / ‖q‖ := h12.trans_le hV'
    have := (div_lt_div_iff₀ (by linarith : 0 < 2 * q 1) hnorm_pos).mp hlt
    linarith
  exact ⟨hy, hy_bound, hx_bound, hnorm_lt⟩

/-- Squared Euclidean norm bound `x² + y² ≤ 49 / 2` in `\mathcal{H}_{-1}`. -/
theorem mem_hillRegion_neg_one_norm_sq {q : Plane} (hq : q ∈ hillRegion (-1)) :
    ‖q‖ ^ 2 ≤ 49 / 2 := by
  have ⟨hy, hyb, hxb, _⟩ := mem_hillRegion_bounds (by norm_num) hq
  rw [show (-(-1 : ℝ)) = 1 by norm_num, mul_one] at hyb hxb
  rw [plane_norm_sq, ← sq_abs (q 0)]
  nlinarith [sq_abs (q 0), abs_nonneg (q 0)]

/-- At zero energy `E = 0`, Hill's region is the cone `y ≥ |x| / √63`. -/
theorem mem_hillRegion_zero_iff {q : Plane} :
    q ∈ hillRegion 0 ↔ 0 < q 1 ∧ |q 0| ≤ √63 * q 1 := by
  constructor
  · rintro ⟨hy, hV⟩
    refine ⟨hy, ?_⟩
    rw [potential_def, neg_div] at hV
    have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
    have hle : 1 / (2 * q 1) ≤ 4 / ‖q‖ := by linarith
    have h1 : ‖q‖ ≤ 8 * q 1 := by
      have := (div_le_div_iff₀ (by linarith : 0 < 2 * q 1) hnorm_pos).mp hle
      linarith
    have h2 : ‖q‖ ^ 2 ≤ (8 * q 1) ^ 2 := by nlinarith [hnorm_pos.le]
    rw [plane_norm_sq] at h2
    have hsq : q 0 ^ 2 ≤ 63 * q 1 ^ 2 := by linarith
    have hrhs : (√63 * q 1) ^ 2 = 63 * q 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← sq_abs (q 0), ← hrhs] at hsq
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  · rintro ⟨hy, hx⟩
    refine ⟨hy, ?_⟩
    have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
    have hsq : ‖q‖ ^ 2 ≤ (8 * q 1) ^ 2 := by
      rw [plane_norm_sq]
      have hsqx : q 0 ^ 2 ≤ 63 * q 1 ^ 2 := by
        rw [← sq_abs (q 0)]
        have := mul_self_le_mul_self (abs_nonneg (q 0)) hx
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
      linarith
    have hnorm : ‖q‖ ≤ 8 * q 1 := (sq_le_sq₀ hnorm_pos.le (by positivity)).mp hsq
    rw [potential_def, neg_div]
    have hdiv : 1 / (2 * q 1) ≤ 4 / ‖q‖ := by
      rw [div_le_div_iff₀ (by linarith) hnorm_pos]
      linarith
    linarith

/-- On `{y > 0}`, the zero-equipotential boundary `V(q) = 0` is `√63 y = |x|`. -/
theorem potential_eq_zero_iff {q : Plane} (hy : 0 < q 1) :
    potential q = 0 ↔ √63 * q 1 = |q 0| := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
  rw [potential_def, neg_div]
  constructor
  · intro h0
    have heq : 1 / (2 * q 1) = 4 / ‖q‖ := by linarith
    have h1 : ‖q‖ = 8 * q 1 := by
      have := (div_eq_div_iff (by linarith : 2 * q 1 ≠ 0) hnorm_pos.ne').mp heq
      linarith
    have h2 : ‖q‖ ^ 2 = (8 * q 1) ^ 2 := by rw [h1]
    rw [plane_norm_sq] at h2
    have hsq : |q 0| ^ 2 = (√63 * q 1) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact ((sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp hsq.symm)
  · intro heq
    have h2 : ‖q‖ ^ 2 = (8 * q 1) ^ 2 := by
      rw [plane_norm_sq, ← sq_abs (q 0), ← heq, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have h1 : ‖q‖ = 8 * q 1 := (sq_eq_sq₀ hnorm_pos.le (by positivity)).mp h2
    rw [h1]
    field_simp
    ring

/-! ### 5. Scaling Invariance (Subsection 2.3) -/

/-- Conformally symplectic scaling `β_a(q, p) = (a q, a^{-1/2} p)` for `a > 0`. -/
noncomputable def scaleEquiv (a : ℝ) (ha : 0 < a) : Phase ≃ₗ[ℝ] Phase :=
  LinearEquiv.prodCongr
    (LinearEquiv.smulOfNeZero ℝ Plane a ha.ne')
    (LinearEquiv.smulOfNeZero ℝ Plane (√a)⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr ha).ne'))

theorem scaleEquiv_apply (a : ℝ) (ha : 0 < a) (z : Phase) :
    scaleEquiv a ha z = (a • z.1, (√a)⁻¹ • z.2) := by
  simp [scaleEquiv]

@[simp]
theorem posX_scaleEquiv (a : ℝ) (ha : 0 < a) (z : Phase) :
    posX (scaleEquiv a ha z) = a * posX z := by
  simp [scaleEquiv_apply, posX]

@[simp]
theorem posY_scaleEquiv (a : ℝ) (ha : 0 < a) (z : Phase) :
    posY (scaleEquiv a ha z) = a * posY z := by
  simp [scaleEquiv_apply, posY]

@[simp]
theorem momX_scaleEquiv (a : ℝ) (ha : 0 < a) (z : Phase) :
    momX (scaleEquiv a ha z) = (√a)⁻¹ * momX z := by
  simp [scaleEquiv_apply, momX]

@[simp]
theorem momY_scaleEquiv (a : ℝ) (ha : 0 < a) (z : Phase) :
    momY (scaleEquiv a ha z) = (√a)⁻¹ * momY z := by
  simp [scaleEquiv_apply, momY]

theorem scaleEquiv_mem_domain_iff {a : ℝ} (ha : 0 < a) {z : Phase} :
    scaleEquiv a ha z ∈ domain ↔ z ∈ domain := by
  simp only [mem_domain_iff, posY_scaleEquiv, mul_pos_iff_of_pos_left ha]

/-- Homogeneity of degree `-1` of the reduced Langmuir potential under positive rescaling. -/
theorem potential_smul_pos {a : ℝ} (ha : 0 < a) (q : Plane) :
    potential (a • q) = a⁻¹ * potential q := by
  simp only [potential_def, norm_smul, Real.norm_of_nonneg ha.le, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- Scaling transformation `H(β_a(z)) = a⁻¹ H(z)` of the reduced Langmuir Hamiltonian. -/
theorem hamiltonian_scaleEquiv {a : ℝ} (ha : 0 < a) (z : Phase) :
    hamiltonian (scaleEquiv a ha z) = a⁻¹ * hamiltonian z := by
  simp only [hamiltonian_def, scaleEquiv_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    (Real.sqrt_nonneg a)), mul_pow, inv_pow, Real.sq_sqrt ha.le, potential_smul_pos ha]
  ring

/-- Conformal symplecticity `β_a^* ω = √a ω` of the scaling map `scaleEquiv`. -/
theorem langmuirSymplectic_scaleEquiv {a : ℝ} (ha : 0 < a) (u v : Phase) :
    langmuirSymplectic (scaleEquiv a ha u) (scaleEquiv a ha v) = √a * langmuirSymplectic u v := by
  simp only [langmuirSymplectic_apply, scaleEquiv_apply, inner_smul_left, real_inner_smul_right,
    starRingEnd_apply, star_trivial]
  have hsq : a * (√a)⁻¹ = √a := by
    calc
      a * (√a)⁻¹ = (√a * √a) * (√a)⁻¹ := by rw [Real.mul_self_sqrt ha.le]
      _ = √a := by field_simp
  calc
    (√a)⁻¹ * (a * ⟪u.2, v.1⟫_ℝ) - a * ((√a)⁻¹ * ⟪u.1, v.2⟫_ℝ)
      = (a * (√a)⁻¹) * (⟪u.2, v.1⟫_ℝ - ⟪u.1, v.2⟫_ℝ) := by ring
    _ = √a * (⟪u.2, v.1⟫_ℝ - ⟪u.1, v.2⟫_ℝ) := by rw [hsq]

/-- Vector-field equivariance `X_H(β_a(z)) = a^{-3/2} Dβ_a(z)(X_H(z))`. -/
theorem vectorField_scaleEquiv {a : ℝ} (ha : 0 < a) (z : Phase) :
    vectorField (scaleEquiv a ha z) = (a * √a)⁻¹ • scaleEquiv a ha (vectorField z) := by
  have hnorm : ‖a • z.1‖ = a * ‖z.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hsne : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
  refine phase_ext ?_ ?_ ?_ ?_
  · change posX (vectorField (scaleEquiv a ha z)) =
      (a * √a)⁻¹ * posX (scaleEquiv a ha (vectorField z))
    simp only [posX_vectorField, momX_scaleEquiv, posX_scaleEquiv]
    field_simp
  · change posY (vectorField (scaleEquiv a ha z)) =
      (a * √a)⁻¹ * posY (scaleEquiv a ha (vectorField z))
    simp only [posY_vectorField, momY_scaleEquiv, posY_scaleEquiv]
    field_simp
  · change momX (vectorField (scaleEquiv a ha z)) =
      (a * √a)⁻¹ * momX (scaleEquiv a ha (vectorField z))
    rw [momX_vectorField, posX_scaleEquiv, momX_scaleEquiv, momX_vectorField,
      show (scaleEquiv a ha z).1 = a • z.1 by simp [scaleEquiv_apply], hnorm]
    by_cases hr0 : ‖z.1‖ = 0
    · simp [hr0]
    · field_simp
      rw [hsa]
      ring
  · change momY (vectorField (scaleEquiv a ha z)) =
      (a * √a)⁻¹ * momY (scaleEquiv a ha (vectorField z))
    rw [momY_vectorField, posY_scaleEquiv, momY_scaleEquiv, momY_vectorField,
      show (scaleEquiv a ha z).1 = a • z.1 by simp [scaleEquiv_apply], hnorm]
    by_cases hr0 : ‖z.1‖ = 0 <;> by_cases hy0 : posY z = 0
    · simp [hr0, hy0]
    · simp only [hr0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add]
      field_simp
      rw [hsa]
    · simp [hy0]
    · field_simp
      rw [hsa]
      ring

/-! ### 6. The Magical Line -/

/-- The magical line `\sqrt{3} y = |x|` where vertical acceleration `\ddot{y}` vanishes. -/
def magicalLine : Set Plane := { q | 0 < q 1 ∧ √3 * q 1 = |q 0| }

theorem mem_magicalLine_iff {q : Plane} :
    q ∈ magicalLine ↔ 0 < q 1 ∧ √3 * q 1 = |q 0| := Iff.rfl

private theorem accelY_sign_iff_aux {q : Plane} (hy : 0 < q 1) :
    ‖q‖ ^ 3 < 8 * q 1 ^ 3 ↔ |q 0| < √3 * q 1 := by
  have h1 : 8 * q 1 ^ 3 = (2 * q 1) ^ 3 := by ring
  rw [h1, pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith), plane_norm_sq,
    show (2 * q 1) ^ 2 = 4 * q 1 ^ 2 by ring]
  have hsq : |q 0| < √3 * q 1 ↔ q 0 ^ 2 < 3 * q 1 ^ 2 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  constructor <;> intro h <;> linarith

/-- Vertical acceleration `y''` is strictly negative inside the cone `|x| < √3 y`. -/
theorem accelY_neg_iff {q : Plane} (hy : 0 < q 1) :
    accelY q < 0 ↔ |q 0| < √3 * q 1 := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
  rw [accelY_eq, add_comm, div_add_div _ _ (pow_ne_zero 2 hy.ne') (pow_ne_zero 3 hnorm_pos.ne'),
    div_lt_iff₀ (mul_pos (pow_pos hy 2) (pow_pos hnorm_pos 3)), zero_mul]
  calc
    1 * ‖q‖ ^ 3 + q 1 ^ 2 * -(8 * q 1) < 0 ↔ ‖q‖ ^ 3 < 8 * q 1 ^ 3 := by
      rw [show 1 * ‖q‖ ^ 3 + q 1 ^ 2 * -(8 * q 1) = ‖q‖ ^ 3 - 8 * q 1 ^ 3 by ring, sub_lt_zero]
    _ ↔ |q 0| < √3 * q 1 := accelY_sign_iff_aux hy

/-- Vertical acceleration `y''` vanishes precisely along the magical line `√3 y = |x|`. -/
theorem accelY_eq_zero_iff {q : Plane} (hy : 0 < q 1) :
    accelY q = 0 ↔ √3 * q 1 = |q 0| := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hy
  rw [accelY_eq, add_comm, div_add_div _ _ (pow_ne_zero 2 hy.ne') (pow_ne_zero 3 hnorm_pos.ne'),
    div_eq_zero_iff]
  have hden : q 1 ^ 2 * ‖q‖ ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hy.ne') (pow_ne_zero 3 hnorm_pos.ne')
  simp only [hden, or_false]
  constructor
  · intro h
    have hsub : ‖q‖ ^ 3 - 8 * q 1 ^ 3 = 0 := by
      rw [show ‖q‖ ^ 3 - 8 * q 1 ^ 3 = 1 * ‖q‖ ^ 3 + q 1 ^ 2 * -(8 * q 1) by ring]
      exact h
    have h8 : (2 * q 1) ^ 3 = 8 * q 1 ^ 3 := by ring
    have hcube : ‖q‖ ^ 3 = (2 * q 1) ^ 3 := by linarith
    have hlin : ‖q‖ = 2 * q 1 :=
      (pow_left_inj₀ (norm_nonneg _) (by linarith) (by norm_num)).mp hcube
    have hsq : ‖q‖ ^ 2 = (2 * q 1) ^ 2 := by rw [hlin]
    rw [plane_norm_sq] at hsq
    have hxs : (√3 * q 1) ^ 2 = |q 0| ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp hxs
  · intro h
    have hsq : ‖q‖ ^ 2 = (2 * q 1) ^ 2 := by
      rw [plane_norm_sq, ← sq_abs (q 0), ← h, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hlin : ‖q‖ = 2 * q 1 := (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
    rw [hlin]
    ring

/-- Vertical acceleration `y''` is strictly positive outside the cone `|x| > √3 y`. -/
theorem accelY_pos_iff {q : Plane} (hy : 0 < q 1) :
    0 < accelY q ↔ √3 * q 1 < |q 0| := by
  rcases lt_trichotomy |q 0| (√3 * q 1) with h | h | h
  · exact ⟨fun hpos ↦ False.elim (hpos.not_gt ((accelY_neg_iff hy).mpr h)),
      fun hgt ↦ False.elim (lt_asymm h hgt)⟩
  · exact ⟨fun hpos ↦ False.elim (hpos.ne' ((accelY_eq_zero_iff hy).mpr h.symm)),
      fun hgt ↦ False.elim (hgt.ne' h)⟩
  · have hnot_neg : ¬ accelY q < 0 := fun hn ↦ lt_asymm h ((accelY_neg_iff hy).mp hn)
    have hnot_zero : accelY q ≠ 0 := fun hz ↦ h.ne' ((accelY_eq_zero_iff hy).mp hz).symm
    exact ⟨fun _ ↦ h, fun _ ↦ lt_of_le_of_ne (not_lt.mp hnot_neg) hnot_zero.symm⟩

end Langmuir

end Papers.arxiv_2108_13762
