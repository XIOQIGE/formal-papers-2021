module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Euclidean 1:1:2 Anisotropic Oscillator with Nonlinear Centrifugal Terms

Formalization under standard Lean axioms of the Hamiltonians, quadratic and higher-order first
integrals, coupled Poisson brackets, complex method, limits, matrix determinant identity, and
Eqs. (24)–(25) sign witness from Section 3.1 of J. F. Cariñena, M. F. Rañada, and M. Santander,
*Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean metrics.
Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`). Functional dependence of
$K_5$ and maximal superintegrability of $H_{k23}$ and $H_{k234}$ (Proposition 3) are proved in
`Oscillator112EuclideanSuperint`.

## Main declarations

- **Domain & Hamiltonians**: `octantPhaseDomain`, `octantPhaseOctant`, `hamK23`, `hamK23On`,
  `hamK234`, `hamK234On`, `hamK234_zero_eq_hamK23`.
- **Quadratic integrals & integrability**: `k1Euc`, `k2Euc`, `k3Euc`, `k4Aniso`, `k123Euc`,
  `k123EucOn`, `k1Euc_add_k2Euc_add_k3Euc`, `poissonBracket_k123Euc`, `isFirstIntegral_k123Euc`,
  `isFirstIntegral_k4Aniso_hamK234`, `isIntegrableSystem_k123Euc`.
- **Runge–Lenz & coupled brackets**: `kRL1`, `kRL2`, `xpxDivZ`, `ypyDivZ`, `lamZ`,
  `poissonBracket_kRL1_hamK234`, `poissonBracket_xpxDivZ_hamK234`, `poissonBracket_kRL2_hamK234`,
  `poissonBracket_ypyDivZ_hamK234`, `isFirstIntegral_kRL1_hamK23`, `isFirstIntegral_kRL2_hamK23`,
  `wedge_kRL1_kRL2_ne_zero`, `not_isFirstIntegral_kRL1_hamK234`,
  `not_isFirstIntegral_kRL2_hamK234`.
- **Complex method, cubic `K_5`, quartics `K_{6x}`, matrix & Eqs. (24)–(25) witness**: `m1Euc`,
  `m2Euc`, `k5RawEuc`, `k5Euc`, `k6aEuc`, `k6bEuc`, `k6cEuc`, `matK6Euc`, `matK6Euc_isSymm`,
  `matK6Euc_det`, `matK6Euc_det_eq_k5Euc_sq`, `im_m1Euc_mul_star_m2Euc_eq_neg_k5Euc`,
  `erratum_eq24_im_ne_k5Euc`, `tendsto_k6aEuc_zero`, `tendsto_k6bEuc_zero`, `tendsto_k6cEuc_zero`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Octant Phase-Space Domain -/

section Domain

private lemma contDiff_qCoord_euc (i : Fin 3) : ContDiff ℝ ω (fun u : Phase3 ↦ u.1 i) := by
  have h : (fun u : Phase3 ↦ u.1 i) = qProj i := funext fun u ↦ (qProj_apply i u).symm
  rw [h]; exact (qProj i).contDiff

private lemma contDiff_pCoord_euc (i : Fin 3) : ContDiff ℝ ω (fun u : Phase3 ↦ u.2 i) := by
  have h : (fun u : Phase3 ↦ u.2 i) = pProj i := funext fun u ↦ (pProj_apply i u).symm
  rw [h]; exact (pProj i).contDiff

/-- Open phase-space domain `{u : Phase3 | x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0}` for the Euclidean 1:1:2
anisotropic oscillator with inverse-square terms. -/
def octantPhaseDomain : TopologicalSpace.Opens Phase3 :=
  ⟨{u : Phase3 | u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0}, by
    have h0 : IsOpen {u : Phase3 | u.1 0 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_euc 0).continuous
    have h1 : IsOpen {u : Phase3 | u.1 1 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_euc 1).continuous
    have h2 : IsOpen {u : Phase3 | u.1 2 ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_euc 2).continuous
    simpa only [Set.ofPred_and] using h0.inter (h1.inter h2)⟩

/-- Membership characterization for `octantPhaseDomain`. -/
@[simp, grind =]
theorem mem_octantPhaseDomain_iff (u : Phase3) :
    u ∈ octantPhaseDomain ↔ u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0 := by rfl

/-- Every point of `octantPhaseDomain` has nonvanishing Cartesian position coordinates. -/
theorem octantPhaseDomain_coord_ne_zero {u : Phase3} (hu : u ∈ octantPhaseDomain) (i : Fin 3) :
    u.1 i ≠ 0 := by
  rw [mem_octantPhaseDomain_iff] at hu
  fin_cases i <;> tauto

/-- Sign-selected strict octant `octantPhaseSet ε Set.univ` inside `octantPhaseDomain`. -/
def octantPhaseOctant (ε : Fin 3 → Bool) : Set Phase3 :=
  octantPhaseSet ε (fun _ ↦ True)

/-- Definitional characterization of `octantPhaseOctant`. -/
theorem octantPhaseOctant_def (ε : Fin 3 → Bool) :
    octantPhaseOctant ε = octantPhaseSet ε (fun _ ↦ True) := by rfl

/-- Membership characterization for `octantPhaseOctant`. -/
@[simp, grind =]
theorem mem_octantPhaseOctant_iff (ε : Fin 3 → Bool) (u : Phase3) :
    u ∈ octantPhaseOctant ε ↔ (∀ i : Fin 3, if ε i then 0 < u.1 i else u.1 i < 0) := by
  simp [octantPhaseOctant]

/-- Each sign octant `octantPhaseOctant ε` is open in `Phase3`. -/
theorem isOpen_octantPhaseOctant (ε : Fin 3 → Bool) : IsOpen (octantPhaseOctant ε) :=
  isOpen_octantPhaseSet ε isOpen_univ

/-- Each sign octant `octantPhaseOctant ε` is preconnected. -/
theorem isPreconnected_octantPhaseOctant (ε : Fin 3 → Bool) :
    IsPreconnected (octantPhaseOctant ε) :=
  isPreconnected_octantPhaseSet_convex ε convex_univ

/-- Every sign octant is contained in `octantPhaseDomain`. -/
theorem octantPhaseOctant_subset (ε : Fin 3 → Bool) :
    octantPhaseOctant ε ⊆ octantPhaseDomain := by
  intro u hu
  rw [mem_octantPhaseOctant_iff] at hu
  have hne : ∀ i : Fin 3, u.1 i ≠ 0 := fun i ↦ by
    have h := hu i
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at h
    · exact ne_of_lt h
    · exact ne_of_gt h
  exact (mem_octantPhaseDomain_iff u).mpr ⟨hne 0, hne 1, hne 2⟩

/-- The eight sign octants cover `octantPhaseDomain`. -/
theorem octantPhaseDomain_subset_iUnion :
    (octantPhaseDomain : Set Phase3) ⊆ ⋃ ε : Fin 3 → Bool, octantPhaseOctant ε := by
  intro u hu
  obtain ⟨ε, hε⟩ := exists_octantPhaseSet_of_ne_zero (P := fun _ : E3 ↦ True)
    (octantPhaseDomain_coord_ne_zero hu) trivial
  exact Set.mem_iUnion.mpr ⟨ε, hε⟩

end Domain

/-! ### 2. Hamiltonians `H_{k23}`, `H_{k234}` and Quadratic Integrals (Eqs. (18)–(21)) -/

section HamiltoniansAndQuadratics

/-- Euclidean 1:1:2 oscillator Hamiltonian `H_{k23}` with two inverse-square terms (Eq. (18)). -/
def hamK23 (k₁ k₂ k₃ : ℝ) (u : Phase3) : ℝ :=
  (1 / 2 : ℝ) * (u.2 0 ^ 2 + u.2 1 ^ 2 + u.2 2 ^ 2) +
    (k₁ * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2) + k₂ / u.1 0 ^ 2 + k₃ / u.1 1 ^ 2)

/-- Definitional expansion of `hamK23`. -/
theorem hamK23_def (k₁ k₂ k₃ : ℝ) (u : Phase3) :
    hamK23 k₁ k₂ k₃ u =
      (1 / 2 : ℝ) * (u.2 0 ^ 2 + u.2 1 ^ 2 + u.2 2 ^ 2) +
        (k₁ * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2) + k₂ / u.1 0 ^ 2 + k₃ / u.1 1 ^ 2) := by rfl

/-- Restriction of `hamK23` to `octantPhaseDomain`. -/
def hamK23On (k₁ k₂ k₃ : ℝ) (u : octantPhaseDomain) : ℝ := hamK23 k₁ k₂ k₃ u.1

/-- Evaluation lemma for `hamK23On`. -/
@[simp, grind =]
theorem hamK23On_apply (k₁ k₂ k₃ : ℝ) (u : octantPhaseDomain) :
    hamK23On k₁ k₂ k₃ u = hamK23 k₁ k₂ k₃ u.1 := by rfl

/-- Euclidean 1:1:2 oscillator Hamiltonian `H_{k234}` with three inverse-square terms
(Eq. (22)). -/
def hamK234 (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  (1 / 2 : ℝ) * (u.2 0 ^ 2 + u.2 1 ^ 2 + u.2 2 ^ 2) +
    (k₁ * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2) +
      k₂ / u.1 0 ^ 2 + k₃ / u.1 1 ^ 2 + k₄ / u.1 2 ^ 2)

/-- Definitional expansion of `hamK234`. -/
theorem hamK234_def (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    hamK234 k₁ k₂ k₃ k₄ u =
      (1 / 2 : ℝ) * (u.2 0 ^ 2 + u.2 1 ^ 2 + u.2 2 ^ 2) +
        (k₁ * (u.1 0 ^ 2 + u.1 1 ^ 2 + 4 * u.1 2 ^ 2) +
          k₂ / u.1 0 ^ 2 + k₃ / u.1 1 ^ 2 + k₄ / u.1 2 ^ 2) := by rfl

/-- Restriction of `hamK234` to `octantPhaseDomain`. -/
def hamK234On (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) : ℝ := hamK234 k₁ k₂ k₃ k₄ u.1

/-- Evaluation lemma for `hamK234On`. -/
@[simp, grind =]
theorem hamK234On_apply (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    hamK234On k₁ k₂ k₃ k₄ u = hamK234 k₁ k₂ k₃ k₄ u.1 := by rfl

/-- Setting `k₄ = 0` in `hamK234` recovers `hamK23`. -/
theorem hamK234_zero_eq_hamK23 (k₁ k₂ k₃ : ℝ) : hamK234 k₁ k₂ k₃ 0 = hamK23 k₁ k₂ k₃ := by
  ext u; simp [hamK234, hamK23]

/-- Restricted version: `hamK234On k₁ k₂ k₃ 0 = hamK23On k₁ k₂ k₃`. -/
theorem hamK234On_zero_eq_hamK23On (k₁ k₂ k₃ : ℝ) :
    hamK234On k₁ k₂ k₃ 0 = hamK23On k₁ k₂ k₃ := by
  ext u; exact congrFun (hamK234_zero_eq_hamK23 k₁ k₂ k₃) u.1

/-- First Cartesian quadratic integral `K₁ = p_x² + 2 k₁ x² + 2 k₂ / x²` (Eq. (19)). -/
def k1Euc (k₁ k₂ : ℝ) (u : Phase3) : ℝ :=
  u.2 0 ^ 2 + 2 * k₁ * u.1 0 ^ 2 + 2 * k₂ / u.1 0 ^ 2

/-- Second Cartesian quadratic integral `K₂ = p_y² + 2 k₁ y² + 2 k₃ / y²` (Eq. (19)). -/
def k2Euc (k₁ k₃ : ℝ) (u : Phase3) : ℝ :=
  u.2 1 ^ 2 + 2 * k₁ * u.1 1 ^ 2 + 2 * k₃ / u.1 1 ^ 2

/-- Third Cartesian quadratic integral `K₃ = p_z² + 8 k₁ z² + 2 k₄ / z²` (Eq. (19) at `k₄ = 0`). -/
def k3Euc (k₁ k₄ : ℝ) (u : Phase3) : ℝ :=
  u.2 2 ^ 2 + 8 * k₁ * u.1 2 ^ 2 + 2 * k₄ / u.1 2 ^ 2

/-- Fourth quadratic integral `K₄ = K_{J3} = J₃² + 2 k₂ (y/x)² + 2 k₃ (x/y)²` (Eq. (20)). -/
def k4Aniso (k₂ k₃ : ℝ) (u : Phase3) : ℝ := kj3 k₂ k₃ u

/-- Definitional expansion of `k1Euc`. -/
theorem k1Euc_def (k₁ k₂ : ℝ) (u : Phase3) :
    k1Euc k₁ k₂ u = u.2 0 ^ 2 + 2 * k₁ * u.1 0 ^ 2 + 2 * k₂ / u.1 0 ^ 2 := by rfl

/-- Definitional expansion of `k2Euc`. -/
theorem k2Euc_def (k₁ k₃ : ℝ) (u : Phase3) :
    k2Euc k₁ k₃ u = u.2 1 ^ 2 + 2 * k₁ * u.1 1 ^ 2 + 2 * k₃ / u.1 1 ^ 2 := by rfl

/-- Definitional expansion of `k3Euc`. -/
theorem k3Euc_def (k₁ k₄ : ℝ) (u : Phase3) :
    k3Euc k₁ k₄ u = u.2 2 ^ 2 + 8 * k₁ * u.1 2 ^ 2 + 2 * k₄ / u.1 2 ^ 2 := by rfl

/-- Specialization of `k3Euc` at `k₄ = 0` gives Eq. (19): `K₃ = p_z² + 8 k₁ z²`. -/
theorem k3Euc_zero_apply (k₁ : ℝ) (u : Phase3) :
    k3Euc k₁ 0 u = u.2 2 ^ 2 + 8 * k₁ * u.1 2 ^ 2 := by simp [k3Euc]

/-- Definitional identification of `k4Aniso` with `kj3`. -/
theorem k4Aniso_def (k₂ k₃ : ℝ) (u : Phase3) : k4Aniso k₂ k₃ u = kj3 k₂ k₃ u := by rfl

/-- The involutive triple `(K₁, K₂, K₃)` on `Phase3`. -/
def k123Euc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : Fin 3 → ℝ :=
  ![k1Euc k₁ k₂ u, k2Euc k₁ k₃ u, k3Euc k₁ k₄ u]

/-- Definitional formula for `k123Euc`. -/
theorem k123Euc_def (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k123Euc k₁ k₂ k₃ k₄ u = ![k1Euc k₁ k₂ u, k2Euc k₁ k₃ u, k3Euc k₁ k₄ u] := by rfl

/-- Restriction of `(K₁, K₂, K₃)` to `octantPhaseDomain`. -/
def k123EucOn (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) : Fin 3 → ℝ :=
  k123Euc k₁ k₂ k₃ k₄ u.1

/-- Evaluation of `k123EucOn`. -/
@[simp, grind =]
theorem k123EucOn_apply (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) (i : Fin 3) :
    k123EucOn k₁ k₂ k₃ k₄ u i = k123Euc k₁ k₂ k₃ k₄ u.1 i := by rfl

/-- Energy decomposition `K₁ + K₂ + K₃ = 2 H_{k234}`. -/
theorem k1Euc_add_k2Euc_add_k3Euc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k1Euc k₁ k₂ u + k2Euc k₁ k₃ u + k3Euc k₁ k₄ u = 2 * hamK234 k₁ k₂ k₃ k₄ u := by
  simp only [k1Euc_def, k2Euc_def, k3Euc_def, hamK234_def]; ring

/-- Energy decomposition at `k₄ = 0`: `K₁ + K₂ + K₃ = 2 H_{k23}`. -/
theorem k1Euc_add_k2Euc_add_k3Euc_zero (k₁ k₂ k₃ : ℝ) (u : Phase3) :
    k1Euc k₁ k₂ u + k2Euc k₁ k₃ u + k3Euc k₁ 0 u = 2 * hamK23 k₁ k₂ k₃ u := by
  rw [← hamK234_zero_eq_hamK23, k1Euc_add_k2Euc_add_k3Euc]

private lemma hasFDerivAt_axisQuad (i : Fin 3) (a c : ℝ) {u : Phase3} (hi : u.1 i ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ y.2 i ^ 2 + a * y.1 i ^ 2 + c / y.1 i ^ 2)
      ((innerSL ℝ ((2 * a * u.1 i - 2 * c / u.1 i ^ 3) • e3 i)).coprod
        (innerSL ℝ ((2 * u.2 i) • e3 i))) u := by
  have h1 := hasFDerivAt_pSq i u
  have h2 := (hasFDerivAt_qSq i u).const_mul a
  have h3 := hasFDerivAt_const_div_qSq c i hi
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul, inner_smul_left, inner_e3_left,
    conj_trivial]
  ring

private lemma contDiffOn_axisQuad (i : Fin 3) (a c : ℝ) :
    ContDiffOn ℝ ω (fun y : Phase3 ↦ y.2 i ^ 2 + a * y.1 i ^ 2 + c / y.1 i ^ 2)
      octantPhaseDomain :=
  (((contDiff_pCoord_euc i).pow 2).add
    (contDiff_const.mul ((contDiff_qCoord_euc i).pow 2))).contDiffOn.add
    (contDiffOn_const.div ((contDiff_qCoord_euc i).pow 2).contDiffOn fun _ hu ↦
      pow_ne_zero 2 (octantPhaseDomain_coord_ne_zero hu i))

/-- Explicit Fréchet derivative of `k1Euc` when `x ≠ 0`. -/
theorem hasFDerivAt_k1Euc (k₁ k₂ : ℝ) {u : Phase3} (hx : u.1 0 ≠ 0) :
    HasFDerivAt (k1Euc k₁ k₂)
      ((innerSL ℝ ((4 * k₁ * u.1 0 - 4 * k₂ / u.1 0 ^ 3) • e3 0)).coprod
        (innerSL ℝ ((2 * u.2 0) • e3 0))) u := by
  refine (hasFDerivAt_axisQuad 0 (2 * k₁) (2 * k₂) hx).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_smul_left,
    inner_e3_left, conj_trivial]; ring

/-- Explicit Fréchet derivative of `k2Euc` when `y ≠ 0`. -/
theorem hasFDerivAt_k2Euc (k₁ k₃ : ℝ) {u : Phase3} (hy : u.1 1 ≠ 0) :
    HasFDerivAt (k2Euc k₁ k₃)
      ((innerSL ℝ ((4 * k₁ * u.1 1 - 4 * k₃ / u.1 1 ^ 3) • e3 1)).coprod
        (innerSL ℝ ((2 * u.2 1) • e3 1))) u := by
  refine (hasFDerivAt_axisQuad 1 (2 * k₁) (2 * k₃) hy).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_smul_left,
    inner_e3_left, conj_trivial]; ring

/-- Explicit Fréchet derivative of `k3Euc` when `z ≠ 0`. -/
theorem hasFDerivAt_k3Euc (k₁ k₄ : ℝ) {u : Phase3} (hz : u.1 2 ≠ 0) :
    HasFDerivAt (k3Euc k₁ k₄)
      ((innerSL ℝ ((16 * k₁ * u.1 2 - 4 * k₄ / u.1 2 ^ 3) • e3 2)).coprod
        (innerSL ℝ ((2 * u.2 2) • e3 2))) u := by
  refine (hasFDerivAt_axisQuad 2 (8 * k₁) (2 * k₄) hz).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_smul_left,
    inner_e3_left, conj_trivial]; ring

/-- Position gradient of `hamK234`. -/
def hamK234GradQ (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : E3 :=
  (2 * k₁ * u.1 0 - 2 * k₂ / u.1 0 ^ 3) • e3 0 +
    (2 * k₁ * u.1 1 - 2 * k₃ / u.1 1 ^ 3) • e3 1 +
    (8 * k₁ * u.1 2 - 2 * k₄ / u.1 2 ^ 3) • e3 2

/-- Definitional expansion of `hamK234GradQ`. -/
theorem hamK234GradQ_def (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    hamK234GradQ k₁ k₂ k₃ k₄ u =
      (2 * k₁ * u.1 0 - 2 * k₂ / u.1 0 ^ 3) • e3 0 +
        (2 * k₁ * u.1 1 - 2 * k₃ / u.1 1 ^ 3) • e3 1 +
        (8 * k₁ * u.1 2 - 2 * k₄ / u.1 2 ^ 3) • e3 2 := by rfl

/-- Explicit Fréchet derivative of `hamK234` on `octantPhaseDomain`. -/
theorem hasFDerivAt_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ octantPhaseDomain) :
    HasFDerivAt (hamK234 k₁ k₂ k₃ k₄)
      ((innerSL ℝ (hamK234GradQ k₁ k₂ k₃ k₄ u)).coprod (innerSL ℝ u.2)) u := by
  have hx := octantPhaseDomain_coord_ne_zero hu 0
  have hy := octantPhaseDomain_coord_ne_zero hu 1
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  have hsum : hamK234 k₁ k₂ k₃ k₄ =
      fun y ↦ (1 / 2 : ℝ) * (k1Euc k₁ k₂ y + k2Euc k₁ k₃ y + k3Euc k₁ k₄ y) := by
    ext y; rw [k1Euc_add_k2Euc_add_k3Euc]; ring
  rw [hsum]
  have h := (((hasFDerivAt_k1Euc k₁ k₂ hx).add (hasFDerivAt_k2Euc k₁ k₃ hy)).add
    (hasFDerivAt_k3Euc k₁ k₄ hz)).const_mul (1 / 2 : ℝ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [hamK234GradQ, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial]
  rw [e3_inner_eq u.2 dp]
  ring

/-- Real-analyticity of `k1Euc` on `octantPhaseDomain`. -/
theorem contDiffOn_k1Euc (k₁ k₂ : ℝ) : ContDiffOn ℝ ω (k1Euc k₁ k₂) octantPhaseDomain :=
  contDiffOn_axisQuad 0 (2 * k₁) (2 * k₂)

/-- Real-analyticity of `k2Euc` on `octantPhaseDomain`. -/
theorem contDiffOn_k2Euc (k₁ k₃ : ℝ) : ContDiffOn ℝ ω (k2Euc k₁ k₃) octantPhaseDomain :=
  contDiffOn_axisQuad 1 (2 * k₁) (2 * k₃)

/-- Real-analyticity of `k3Euc` on `octantPhaseDomain`. -/
theorem contDiffOn_k3Euc (k₁ k₄ : ℝ) : ContDiffOn ℝ ω (k3Euc k₁ k₄) octantPhaseDomain :=
  contDiffOn_axisQuad 2 (8 * k₁) (2 * k₄)

/-- Real-analyticity of `hamK234` on `octantPhaseDomain`. -/
theorem contDiffOn_hamK234 (k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (hamK234 k₁ k₂ k₃ k₄) octantPhaseDomain := by
  have hsum : hamK234 k₁ k₂ k₃ k₄ =
      fun y ↦ (1 / 2 : ℝ) * (k1Euc k₁ k₂ y + k2Euc k₁ k₃ y + k3Euc k₁ k₄ y) := by
    ext y; rw [k1Euc_add_k2Euc_add_k3Euc]; ring
  rw [hsum]
  exact contDiffOn_const.mul (((contDiffOn_k1Euc k₁ k₂).add (contDiffOn_k2Euc k₁ k₃)).add
    (contDiffOn_k3Euc k₁ k₄))

/-- Real-analyticity of `hamK23` on `octantPhaseDomain`. -/
theorem contDiffOn_hamK23 (k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ω (hamK23 k₁ k₂ k₃) octantPhaseDomain := by
  rw [← hamK234_zero_eq_hamK23]; exact contDiffOn_hamK234 k₁ k₂ k₃ 0

/-- Real-analyticity of `k4Aniso` on `octantPhaseDomain`. -/
theorem contDiffOn_k4Aniso (k₂ k₃ : ℝ) : ContDiffOn ℝ ω (k4Aniso k₂ k₃) octantPhaseDomain := by
  have h : k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ := funext (kj3_eq_centrifugalAng k₂ k₃)
  rw [h]
  exact contDiffOn_centrifugalAng 0 1 k₂ k₃
    (fun _ hu ↦ octantPhaseDomain_coord_ne_zero hu 0)
    (fun _ hu ↦ octantPhaseDomain_coord_ne_zero hu 1)

/-- Pairwise Poisson involution `{K_i, K_j} = 0` for `i, j ∈ {0, 1, 2}` on `octantPhaseDomain`. -/
theorem poissonBracket_k123Euc (k₁ k₂ k₃ k₄ : ℝ) (i j : Fin 3) (u : octantPhaseDomain) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (fun y : octantPhaseDomain ↦ k123EucOn k₁ k₂ k₃ k₄ y i)
      (fun y : octantPhaseDomain ↦ k123EucOn k₁ k₂ k₃ k₄ y j) u = 0 := by
  have h1 := hasFDerivAt_k1Euc k₁ k₂ (octantPhaseDomain_coord_ne_zero u.2 0)
  have h2 := hasFDerivAt_k2Euc k₁ k₃ (octantPhaseDomain_coord_ne_zero u.2 1)
  have h3 := hasFDerivAt_k3Euc k₁ k₄ (octantPhaseDomain_coord_ne_zero u.2 2)
  fin_cases i <;> fin_cases j <;> dsimp [k123EucOn, k123Euc]
  all_goals first
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h1 h1]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h1 h2]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h1 h3]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h2 h1]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h2 h2]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h2 h3]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h3 h1]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h3 h2]
    | rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h3 h3]
  all_goals
    simp only [inner_smul_left, inner_smul_right, inner_e3_left, e3_apply, conj_trivial,
      Fin.reduceEq, ↓reduceIte]
    ring

/-- Each Cartesian integral `K_i` (`i : Fin 3`) is a first integral of `hamK234On`. -/
theorem isFirstIntegral_k123Euc (k₁ k₂ k₃ k₄ : ℝ) (i : Fin 3) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (fun u : octantPhaseDomain ↦ k123EucOn k₁ k₂ k₃ k₄ u i) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro u
  have h1 := hasFDerivAt_k1Euc k₁ k₂ (octantPhaseDomain_coord_ne_zero u.2 0)
  have h2 := hasFDerivAt_k2Euc k₁ k₃ (octantPhaseDomain_coord_ne_zero u.2 1)
  have h3 := hasFDerivAt_k3Euc k₁ k₄ (octantPhaseDomain_coord_ne_zero u.2 2)
  have hH := hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2
  fin_cases i <;> dsimp [k123EucOn, k123Euc]
  · change (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (fun y : octantPhaseDomain ↦ k1Euc k₁ k₂ y.1) (fun y ↦ hamK234 k₁ k₂ k₃ k₄ y.1) u = 0
    rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h1 hH]
    simp only [hamK234GradQ, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e3_left, e3_apply, conj_trivial]; norm_num; ring
  · change (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (fun y : octantPhaseDomain ↦ k2Euc k₁ k₃ y.1) (fun y ↦ hamK234 k₁ k₂ k₃ k₄ y.1) u = 0
    rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h2 hH]
    simp only [hamK234GradQ, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e3_left, e3_apply, conj_trivial]; norm_num; ring
  · change (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (fun y : octantPhaseDomain ↦ k3Euc k₁ k₄ y.1) (fun y ↦ hamK234 k₁ k₂ k₃ k₄ y.1) u = 0
    rw [Dynamics.stdSymplecticFormOn_poissonBracket E3 (fun _ ↦ rfl) (fun _ ↦ rfl) h3 hH]
    simp only [hamK234GradQ, inner_add_right, inner_smul_left, inner_smul_right,
      inner_e3_left, e3_apply, conj_trivial]; norm_num; ring

/-- Ambient Poisson bracket `{K_4, H_{k234}} = 0` at every point of `octantPhaseDomain`. -/
theorem stdSymplecticForm_poissonBracket_k4Aniso_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ octantPhaseDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (k4Aniso k₂ k₃) (hamK234 k₁ k₂ k₃ k₄) u = 0 := by
  have hx := octantPhaseDomain_coord_ne_zero hu 0
  have hy := octantPhaseDomain_coord_ne_zero hu 1
  have h4 : k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ := funext (kj3_eq_centrifugalAng k₂ k₃)
  rw [h4, TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ hx hy)
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ hu)]
  simp only [hamK234GradQ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  norm_num; field_simp [hx, hy]; ring

/-- `K₄ = K_{J3}` is a first integral of `hamK234On` on `octantPhaseDomain`. -/
theorem isFirstIntegral_k4Aniso_hamK234 (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k4Aniso k₂ k₃)) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro u
  have h4 : DifferentiableAt ℝ (k4Aniso k₂ k₃) u.1 := by
    rw [show k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ from funext (kj3_eq_centrifugalAng k₂ k₃)]
    exact (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ (octantPhaseDomain_coord_ne_zero u.2 0)
      (octantPhaseDomain_coord_ne_zero u.2 1)).differentiableAt
  exact (stdSymplecticFormOn_poissonBracket_eq (Ω := octantPhaseDomain) h4
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_k4Aniso_hamK234 k₁ k₂ k₃ k₄ u.2)

/-- `K₄ = K_{J3}` is a first integral of `hamK23On` on `octantPhaseDomain`. -/
theorem isFirstIntegral_k4Aniso_hamK23 (k₁ k₂ k₃ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK23On k₁ k₂ k₃) (Set.domRestrict octantPhaseDomain (k4Aniso k₂ k₃)) := by
  rw [← hamK234On_zero_eq_hamK23On]; exact isFirstIntegral_k4Aniso_hamK234 k₁ k₂ k₃ 0

/-- Each Cartesian integral `K₁, K₂, K₃` is invariant under coordinate sign reflections. -/
theorem k123Euc_signReflect (k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (u : Phase3) (i : Fin 3) :
    k123Euc k₁ k₂ k₃ k₄ (signReflect b u) i = k123Euc k₁ k₂ k₃ k₄ u i := by
  fin_cases i <;>
    simp only [k123Euc, k1Euc, k2Euc, k3Euc, signReflect_fst, signReflect_snd,
      mul_pow, signCoord_sq, one_mul]

/-- The involutive triple `(K₁, K₂, K₃)` has dense regular locus on `octantPhaseDomain`. -/
theorem dense_setOf_isRegularPoint_k123Euc (k₁ k₂ k₃ k₄ : ℝ) :
    Dense {u : octantPhaseDomain | TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 → ℝ)
      (k123EucOn k₁ k₂ k₃ k₄) u} := by
  have hcd : ContDiffOn ℝ ω (k123Euc k₁ k₂ k₃ k₄) octantPhaseDomain := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_k1Euc k₁ k₂
    · exact contDiffOn_k2Euc k₁ k₃
    · exact contDiffOn_k3Euc k₁ k₄
  let w : Fin 3 → Phase3 := fun j ↦ (0, e3 j)
  refine Dynamics.dense_setOf_isRegularPoint_of_analytic octantPhaseDomain (k123Euc k₁ k₂ k₃ k₄)
    hcd (k123EucOn k₁ k₂ k₃ k₄) (fun _ ↦ rfl) w octantPhaseOctant isOpen_octantPhaseOctant
    isPreconnected_octantPhaseOctant octantPhaseOctant_subset octantPhaseDomain_subset_iUnion ?_
  let zt : Phase3 := (!₂[1, 1, 1], !₂[1, 1, 1])
  have hzt : zt ∈ octantPhaseOctant (fun _ ↦ true) := by
    rw [mem_octantPhaseOctant_iff]; intro i; fin_cases i <;> norm_num [zt]
  have hdet : Matrix.det (fun r col : Fin 3 ↦ fderiv ℝ (k123Euc k₁ k₂ k₃ k₄) zt (w col) r) ≠ 0 := by
    have hdiff : ∀ r : Fin 3, DifferentiableAt ℝ (fun y ↦ k123Euc k₁ k₂ k₃ k₄ y r) zt := fun r ↦ by
      fin_cases r
      · exact (hasFDerivAt_k1Euc k₁ k₂ (by norm_num [zt])).differentiableAt
      · exact (hasFDerivAt_k2Euc k₁ k₃ (by norm_num [zt])).differentiableAt
      · exact (hasFDerivAt_k3Euc k₁ k₄ (by norm_num [zt])).differentiableAt
    have hmat : (fun r col : Fin 3 ↦ fderiv ℝ (k123Euc k₁ k₂ k₃ k₄) zt (w col) r) =
        Matrix.diagonal (fun _ : Fin 3 ↦ (2 : ℝ)) := by
      ext r col
      rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
      fin_cases r
      · change fderiv ℝ (k1Euc k₁ k₂) zt (0, e3 col) = _
        rw [(hasFDerivAt_k1Euc k₁ k₂ (by norm_num [zt])).fderiv]
        fin_cases col <;>
          simp only [zt, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
            zero_add, inner_smul_left, inner_e3_left, e3_apply, conj_trivial,
            Matrix.diagonal_apply] <;> norm_num
      · change fderiv ℝ (k2Euc k₁ k₃) zt (0, e3 col) = _
        rw [(hasFDerivAt_k2Euc k₁ k₃ (by norm_num [zt])).fderiv]
        fin_cases col <;>
          simp only [zt, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
            zero_add, inner_smul_left, inner_e3_left, e3_apply, conj_trivial,
            Matrix.diagonal_apply] <;> norm_num
      · change fderiv ℝ (k3Euc k₁ k₄) zt (0, e3 col) = _
        rw [(hasFDerivAt_k3Euc k₁ k₄ (by norm_num [zt])).fderiv]
        fin_cases col <;>
          simp only [zt, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
            zero_add, inner_smul_left, inner_e3_left, e3_apply, conj_trivial,
            Matrix.diagonal_apply] <;> norm_num
    rw [hmat, Matrix.det_diagonal]; norm_num
  exact signReflect_fderiv_det_ne_zero (P := fun _ : E3 ↦ True) (k123Euc k₁ k₂ k₃ k₄) hcd
    octantPhaseOctant_subset (fun _ _ _ ↦ trivial) (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    (fun b u r ↦ by rw [one_mul, k123Euc_signReflect]) w (fun b col ↦ signCoord b col)
    (fun b col ↦ signReflect_snd_e3 b col) (fun b col ↦ signCoord_ne_zero b col) hzt hdet

/-- `(K₁, K₂, K₃)` forms a completely integrable system on `octantPhaseDomain`. -/
theorem isIntegrableSystem_k123Euc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsIntegrableSystem
      (k123EucOn k₁ k₂ k₃ k₄) where
  contMDiff := by
    refine contMDiff_pi_module_iff.2 fun i ↦ ?_
    fin_cases i
    · exact contMDiff_on_open (contDiffOn_k1Euc k₁ k₂)
    · exact contMDiff_on_open (contDiffOn_k2Euc k₁ k₃)
    · exact contMDiff_on_open (contDiffOn_k3Euc k₁ k₄)
  poissonBracket_eq_zero := poissonBracket_k123Euc k₁ k₂ k₃ k₄
  dense_setOf_isRegularPoint := dense_setOf_isRegularPoint_k123Euc k₁ k₂ k₃ k₄
  two_mul_card_eq_finrank := by simp

end HamiltoniansAndQuadratics

/-! ### 3. Runge–Lenz Integrals `K_{RL1}`, `K_{RL2}` and Coupled Poisson Brackets -/

section RungeLenzAndCoupledBrackets

/-- First Runge–Lenz type integral `K_{RL1} = -p_x J₂ + 2 k₁ x² z - 2 k₂ z / x²` (Eq. (21)). -/
def kRL1 (k₁ k₂ : ℝ) (u : Phase3) : ℝ :=
  -u.2 0 * angMom 1 u + 2 * k₁ * u.1 0 ^ 2 * u.1 2 - 2 * k₂ * (u.1 2 / u.1 0 ^ 2)

/-- Second Runge–Lenz type integral `K_{RL2} = p_y J₁ + 2 k₁ y² z - 2 k₃ z / y²` (Eq. (21)). -/
def kRL2 (k₁ k₃ : ℝ) (u : Phase3) : ℝ :=
  u.2 1 * angMom 0 u + 2 * k₁ * u.1 1 ^ 2 * u.1 2 - 2 * k₃ * (u.1 2 / u.1 1 ^ 2)

/-- Definitional expansion of `kRL1`. -/
theorem kRL1_def (k₁ k₂ : ℝ) (u : Phase3) :
    kRL1 k₁ k₂ u = -u.2 0 * (u.1 2 * u.2 0 - u.1 0 * u.2 2) +
      2 * k₁ * u.1 0 ^ 2 * u.1 2 - 2 * k₂ * (u.1 2 / u.1 0 ^ 2) := by
  simp only [kRL1, angMom_one]

/-- Definitional expansion of `kRL2`. -/
theorem kRL2_def (k₁ k₃ : ℝ) (u : Phase3) :
    kRL2 k₁ k₃ u = u.2 1 * (u.1 1 * u.2 2 - u.1 2 * u.2 1) +
      2 * k₁ * u.1 1 ^ 2 * u.1 2 - 2 * k₃ * (u.1 2 / u.1 1 ^ 2) := by
  simp only [kRL2, angMom_zero]

/-- Partner observable `x p_x / z` in the coupled bracket pair for `K_{RL1}` (Eq. (23)). -/
def xpxDivZ (u : Phase3) : ℝ := u.1 0 * u.2 0 / u.1 2

/-- Definitional expansion of `xpxDivZ`. -/
theorem xpxDivZ_def (u : Phase3) : xpxDivZ u = u.1 0 * u.2 0 / u.1 2 := by rfl

/-- Partner observable `y p_y / z` in the coupled bracket pair for `K_{RL2}` (Eq. (23)). -/
def ypyDivZ (u : Phase3) : ℝ := u.1 1 * u.2 1 / u.1 2

/-- Definitional expansion of `ypyDivZ`. -/
theorem ypyDivZ_def (u : Phase3) : ypyDivZ u = u.1 1 * u.2 1 / u.1 2 := by rfl

/-- Coupling frequency factor `λ_z = 1 / z²` in the Euclidean coupled brackets. -/
def lamZ (u : Phase3) : ℝ := 1 / u.1 2 ^ 2

/-- Definitional expansion of `lamZ`. -/
theorem lamZ_def (u : Phase3) : lamZ u = 1 / u.1 2 ^ 2 := by rfl

/-- Covariance of `kRL1` under coordinate sign reflection `signReflect b`. -/
theorem kRL1_signReflect (k₁ k₂ : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    kRL1 k₁ k₂ (signReflect b u) = signCoord b 2 * kRL1 k₁ k₂ u := by
  simp only [kRL1_def, signReflect_fst, signReflect_snd, mul_pow, signCoord_sq, one_mul]
  linear_combination (-(u.1 2 * u.2 0 ^ 2) + u.1 0 * u.2 0 * u.2 2) * signCoord b 2 *
    (signCoord_sq b 0)

/-- Covariance of `kRL2` under coordinate sign reflection `signReflect b`. -/
theorem kRL2_signReflect (k₁ k₃ : ℝ) (b : Fin 3 → Bool) (u : Phase3) :
    kRL2 k₁ k₃ (signReflect b u) = signCoord b 2 * kRL2 k₁ k₃ u := by
  simp only [kRL2_def, signReflect_fst, signReflect_snd, mul_pow, signCoord_sq, one_mul]
  linear_combination (u.1 1 * u.2 1 * u.2 2 - u.1 2 * u.2 1 ^ 2) * signCoord b 2 *
    (signCoord_sq b 1)

/-- Covariance of `xpxDivZ` under coordinate sign reflection `signReflect b`. -/
theorem xpxDivZ_signReflect (b : Fin 3 → Bool) (u : Phase3) :
    xpxDivZ (signReflect b u) = signCoord b 2 * xpxDivZ u := by
  simp only [xpxDivZ_def, signReflect_fst, signReflect_snd]
  field_simp [signCoord_ne_zero b 2]
  linear_combination (u.1 0 * u.2 0 / u.1 2) * signCoord_sq b 0 -
    (u.1 0 * u.2 0 / u.1 2) * signCoord_sq b 2

/-- Covariance of `ypyDivZ` under coordinate sign reflection `signReflect b`. -/
theorem ypyDivZ_signReflect (b : Fin 3 → Bool) (u : Phase3) :
    ypyDivZ (signReflect b u) = signCoord b 2 * ypyDivZ u := by
  simp only [ypyDivZ_def, signReflect_fst, signReflect_snd]
  field_simp [signCoord_ne_zero b 2]
  linear_combination (u.1 1 * u.2 1 / u.1 2) * signCoord_sq b 1 -
    (u.1 1 * u.2 1 / u.1 2) * signCoord_sq b 2

private lemma hasFDerivAt_rlAxis (i : Fin 3) (k₁ c : ℝ) {u : Phase3} (hi : u.1 i ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦
        y.1 i * y.2 i * y.2 2 - y.1 2 * y.2 i ^ 2 +
          2 * k₁ * y.1 i ^ 2 * y.1 2 - y.1 2 * (2 * c / y.1 i ^ 2))
      ((innerSL ℝ ((u.2 i * u.2 2 + 4 * k₁ * u.1 i * u.1 2 + 4 * c * u.1 2 / u.1 i ^ 3) • e3 i +
          (-u.2 i ^ 2 + 2 * k₁ * u.1 i ^ 2 - 2 * c / u.1 i ^ 2) • e3 2)).coprod
        (innerSL ℝ ((u.1 i * u.2 2 - 2 * u.1 2 * u.2 i) • e3 i +
          (u.1 i * u.2 i) • e3 2))) u := by
  have h1 := ((hasFDerivAt_qCoord i u).mul (hasFDerivAt_pCoord i u)).mul (hasFDerivAt_pCoord 2 u)
  have h2 := (hasFDerivAt_qCoord 2 u).mul (hasFDerivAt_pSq i u)
  have h3 := ((hasFDerivAt_qSq i u).const_mul (2 * k₁)).mul (hasFDerivAt_qCoord 2 u)
  have h4 := (hasFDerivAt_qCoord 2 u).mul (hasFDerivAt_const_div_qSq (2 * c) i hi)
  refine (((h1.sub h2).add h3).sub h4).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul,
    inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Explicit Fréchet derivative of `kRL1` when `x ≠ 0`. -/
theorem hasFDerivAt_kRL1 (k₁ k₂ : ℝ) {u : Phase3} (hx : u.1 0 ≠ 0) :
    HasFDerivAt (kRL1 k₁ k₂)
      ((innerSL ℝ ((u.2 0 * u.2 2 + 4 * k₁ * u.1 0 * u.1 2 + 4 * k₂ * u.1 2 / u.1 0 ^ 3) • e3 0 +
          (-u.2 0 ^ 2 + 2 * k₁ * u.1 0 ^ 2 - 2 * k₂ / u.1 0 ^ 2) • e3 2)).coprod
        (innerSL ℝ ((u.1 0 * u.2 2 - 2 * u.1 2 * u.2 0) • e3 0 +
          (u.1 0 * u.2 0) • e3 2))) u := by
  rw [show kRL1 k₁ k₂ = fun y : Phase3 ↦ y.1 0 * y.2 0 * y.2 2 - y.1 2 * y.2 0 ^ 2 +
      2 * k₁ * y.1 0 ^ 2 * y.1 2 - y.1 2 * (2 * k₂ / y.1 0 ^ 2) by
    ext y; simp only [kRL1_def]; ring]
  exact hasFDerivAt_rlAxis 0 k₁ k₂ hx

/-- Explicit Fréchet derivative of `kRL2` when `y ≠ 0`. -/
theorem hasFDerivAt_kRL2 (k₁ k₃ : ℝ) {u : Phase3} (hy : u.1 1 ≠ 0) :
    HasFDerivAt (kRL2 k₁ k₃)
      ((innerSL ℝ ((u.2 1 * u.2 2 + 4 * k₁ * u.1 1 * u.1 2 + 4 * k₃ * u.1 2 / u.1 1 ^ 3) • e3 1 +
          (-u.2 1 ^ 2 + 2 * k₁ * u.1 1 ^ 2 - 2 * k₃ / u.1 1 ^ 2) • e3 2)).coprod
        (innerSL ℝ ((u.1 1 * u.2 2 - 2 * u.1 2 * u.2 1) • e3 1 +
          (u.1 1 * u.2 1) • e3 2))) u := by
  rw [show kRL2 k₁ k₃ = fun y : Phase3 ↦ y.1 1 * y.2 1 * y.2 2 - y.1 2 * y.2 1 ^ 2 +
      2 * k₁ * y.1 1 ^ 2 * y.1 2 - y.1 2 * (2 * k₃ / y.1 1 ^ 2) by
    ext y; simp only [kRL2_def]; ring]
  exact hasFDerivAt_rlAxis 1 k₁ k₃ hy

private lemma hasFDerivAt_axisProdDivZ (i : Fin 3) {u : Phase3} (hz : u.1 2 ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ y.1 i * y.2 i / y.1 2)
      ((innerSL ℝ ((u.2 i / u.1 2) • e3 i +
          (-(u.1 i * u.2 i / u.1 2 ^ 2)) • e3 2)).coprod
        (innerSL ℝ ((u.1 i / u.1 2) • e3 i))) u := by
  have hinv := (hasDerivAt_inv hz).comp_hasFDerivAt u (hasFDerivAt_qCoord 2 u)
  rw [show (fun y : Phase3 ↦ y.1 i * y.2 i / y.1 2) = fun y ↦ (y.1 i * y.2 i) * (y.1 2)⁻¹ from
    funext fun y ↦ div_eq_mul_inv _ _]
  refine (((hasFDerivAt_qCoord i u).mul (hasFDerivAt_pCoord i u)).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, Pi.mul_apply, Function.comp_apply,
    ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply, inner_zero_left, add_zero,
    zero_add, smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  field_simp [hz]; ring

/-- Explicit Fréchet derivative of `xpxDivZ` when `z ≠ 0`. -/
theorem hasFDerivAt_xpxDivZ {u : Phase3} (hz : u.1 2 ≠ 0) :
    HasFDerivAt xpxDivZ
      ((innerSL ℝ ((u.2 0 / u.1 2) • e3 0 +
          (-(u.1 0 * u.2 0 / u.1 2 ^ 2)) • e3 2)).coprod
        (innerSL ℝ ((u.1 0 / u.1 2) • e3 0))) u :=
  hasFDerivAt_axisProdDivZ 0 hz

/-- Explicit Fréchet derivative of `ypyDivZ` when `z ≠ 0`. -/
theorem hasFDerivAt_ypyDivZ {u : Phase3} (hz : u.1 2 ≠ 0) :
    HasFDerivAt ypyDivZ
      ((innerSL ℝ ((u.2 1 / u.1 2) • e3 1 +
          (-(u.1 1 * u.2 1 / u.1 2 ^ 2)) • e3 2)).coprod
        (innerSL ℝ ((u.1 1 / u.1 2) • e3 1))) u :=
  hasFDerivAt_axisProdDivZ 1 hz

private lemma contDiffOn_rlAxis (i : Fin 3) (k₁ c : ℝ) :
    ContDiffOn ℝ ω (fun y : Phase3 ↦
      y.1 i * y.2 i * y.2 2 - y.1 2 * y.2 i ^ 2 +
        2 * k₁ * y.1 i ^ 2 * y.1 2 - y.1 2 * (2 * c / y.1 i ^ 2)) octantPhaseDomain := by
  have h1 := (((contDiff_qCoord_euc i).mul (contDiff_pCoord_euc i)).mul (contDiff_pCoord_euc 2)).sub
    ((contDiff_qCoord_euc 2).mul ((contDiff_pCoord_euc i).pow 2))
  have h2 := ((contDiff_const (c := 2 * k₁)).mul ((contDiff_qCoord_euc i).pow 2)).mul
    (contDiff_qCoord_euc 2)
  have h3 : ContDiffOn ℝ ω (fun y : Phase3 ↦ 2 * c / y.1 i ^ 2) octantPhaseDomain :=
    contDiffOn_const.div ((contDiff_qCoord_euc i).pow 2).contDiffOn fun _ hu ↦
      pow_ne_zero 2 (octantPhaseDomain_coord_ne_zero hu i)
  exact (h1.add h2).contDiffOn.sub ((contDiff_qCoord_euc 2).contDiffOn.mul h3)

/-- Real-analyticity of `kRL1` on `octantPhaseDomain`. -/
theorem contDiffOn_kRL1 (k₁ k₂ : ℝ) : ContDiffOn ℝ ω (kRL1 k₁ k₂) octantPhaseDomain := by
  rw [show kRL1 k₁ k₂ = fun y : Phase3 ↦ y.1 0 * y.2 0 * y.2 2 - y.1 2 * y.2 0 ^ 2 +
      2 * k₁ * y.1 0 ^ 2 * y.1 2 - y.1 2 * (2 * k₂ / y.1 0 ^ 2) by
    ext y; simp only [kRL1_def]; ring]
  exact contDiffOn_rlAxis 0 k₁ k₂

/-- Real-analyticity of `kRL2` on `octantPhaseDomain`. -/
theorem contDiffOn_kRL2 (k₁ k₃ : ℝ) : ContDiffOn ℝ ω (kRL2 k₁ k₃) octantPhaseDomain := by
  rw [show kRL2 k₁ k₃ = fun y : Phase3 ↦ y.1 1 * y.2 1 * y.2 2 - y.1 2 * y.2 1 ^ 2 +
      2 * k₁ * y.1 1 ^ 2 * y.1 2 - y.1 2 * (2 * k₃ / y.1 1 ^ 2) by
    ext y; simp only [kRL2_def]; ring]
  exact contDiffOn_rlAxis 1 k₁ k₃

/-- Real-analyticity of `xpxDivZ` on `octantPhaseDomain`. -/
theorem contDiffOn_xpxDivZ : ContDiffOn ℝ ω xpxDivZ octantPhaseDomain :=
  ((contDiff_qCoord_euc 0).mul (contDiff_pCoord_euc 0)).contDiffOn.div
    (contDiff_qCoord_euc 2).contDiffOn fun _ hu ↦ octantPhaseDomain_coord_ne_zero hu 2

/-- Real-analyticity of `ypyDivZ` on `octantPhaseDomain`. -/
theorem contDiffOn_ypyDivZ : ContDiffOn ℝ ω ypyDivZ octantPhaseDomain :=
  ((contDiff_qCoord_euc 1).mul (contDiff_pCoord_euc 1)).contDiffOn.div
    (contDiff_qCoord_euc 2).contDiffOn fun _ hu ↦ octantPhaseDomain_coord_ne_zero hu 2

/-- Ambient coupled bracket `{K_{RL1}, H_{k234}} = 2 k₄ λ_z (x p_x / z)`. -/
theorem stdSymplecticForm_poissonBracket_kRL1_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ octantPhaseDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket (kRL1 k₁ k₂) (hamK234 k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamZ u * xpxDivZ u := by
  have hx := octantPhaseDomain_coord_ne_zero hu 0
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_kRL1 k₁ k₂ hx)
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ hu)]
  simp only [hamK234GradQ, lamZ_def, xpxDivZ_def, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  norm_num; field_simp [hx, hz]; ring

/-- Ambient coupled bracket `{x p_x / z, H_{k234}} = -λ_z K_{RL1}`. -/
theorem stdSymplecticForm_poissonBracket_xpxDivZ_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ octantPhaseDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket xpxDivZ (hamK234 k₁ k₂ k₃ k₄) u =
      -(lamZ u * kRL1 k₁ k₂ u) := by
  have hx := octantPhaseDomain_coord_ne_zero hu 0
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_xpxDivZ hz)
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ hu)]
  simp only [hamK234GradQ, lamZ_def, kRL1_def, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  norm_num; field_simp [hx, hz]; ring

/-- Ambient coupled bracket `{K_{RL2}, H_{k234}} = 2 k₄ λ_z (y p_y / z)`. -/
theorem stdSymplecticForm_poissonBracket_kRL2_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ octantPhaseDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket (kRL2 k₁ k₃) (hamK234 k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamZ u * ypyDivZ u := by
  have hy := octantPhaseDomain_coord_ne_zero hu 1
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_kRL2 k₁ k₃ hy)
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ hu)]
  simp only [hamK234GradQ, lamZ_def, ypyDivZ_def, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  norm_num; field_simp [hy, hz]; ring

/-- Ambient coupled bracket `{y p_y / z, H_{k234}} = -λ_z K_{RL2}`. -/
theorem stdSymplecticForm_poissonBracket_ypyDivZ_hamK234 (k₁ k₂ k₃ k₄ : ℝ) {u : Phase3}
    (hu : u ∈ octantPhaseDomain) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket ypyDivZ (hamK234 k₁ k₂ k₃ k₄) u =
      -(lamZ u * kRL2 k₁ k₃ u) := by
  have hy := octantPhaseDomain_coord_ne_zero hu 1
  have hz := octantPhaseDomain_coord_ne_zero hu 2
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_ypyDivZ hz)
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ hu)]
  simp only [hamK234GradQ, lamZ_def, kRL2_def, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_e3_left, inner_e3_right, e3_apply, conj_trivial]
  norm_num; field_simp [hy, hz]; ring

/-- Coupled Poisson bracket `{K_{RL1}, H_{k234}} = 2 k₄ λ_z (x p_x / z)` on `octantPhaseDomain`. -/
theorem poissonBracket_kRL1_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (Set.domRestrict octantPhaseDomain (kRL1 k₁ k₂)) (hamK234On k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamZ u.1 * xpxDivZ u.1 :=
  (stdSymplecticFormOn_poissonBracket_eq (Ω := octantPhaseDomain)
    (hasFDerivAt_kRL1 k₁ k₂ (octantPhaseDomain_coord_ne_zero u.2 0)).differentiableAt
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_kRL1_hamK234 k₁ k₂ k₃ k₄ u.2)

/-- Coupled Poisson bracket `{x p_x / z, H_{k234}} = -λ_z K_{RL1}` on `octantPhaseDomain`. -/
theorem poissonBracket_xpxDivZ_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (Set.domRestrict octantPhaseDomain xpxDivZ) (hamK234On k₁ k₂ k₃ k₄) u =
      -(lamZ u.1 * kRL1 k₁ k₂ u.1) :=
  (stdSymplecticFormOn_poissonBracket_eq (Ω := octantPhaseDomain)
    (hasFDerivAt_xpxDivZ (octantPhaseDomain_coord_ne_zero u.2 2)).differentiableAt
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_xpxDivZ_hamK234 k₁ k₂ k₃ k₄ u.2)

/-- Coupled Poisson bracket `{K_{RL2}, H_{k234}} = 2 k₄ λ_z (y p_y / z)` on `octantPhaseDomain`. -/
theorem poissonBracket_kRL2_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (Set.domRestrict octantPhaseDomain (kRL2 k₁ k₃)) (hamK234On k₁ k₂ k₃ k₄) u =
      2 * k₄ * lamZ u.1 * ypyDivZ u.1 :=
  (stdSymplecticFormOn_poissonBracket_eq (Ω := octantPhaseDomain)
    (hasFDerivAt_kRL2 k₁ k₃ (octantPhaseDomain_coord_ne_zero u.2 1)).differentiableAt
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_kRL2_hamK234 k₁ k₂ k₃ k₄ u.2)

/-- Coupled Poisson bracket `{y p_y / z, H_{k234}} = -λ_z K_{RL2}` on `octantPhaseDomain`. -/
theorem poissonBracket_ypyDivZ_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket
      (Set.domRestrict octantPhaseDomain ypyDivZ) (hamK234On k₁ k₂ k₃ k₄) u =
      -(lamZ u.1 * kRL2 k₁ k₃ u.1) :=
  (stdSymplecticFormOn_poissonBracket_eq (Ω := octantPhaseDomain)
    (hasFDerivAt_ypyDivZ (octantPhaseDomain_coord_ne_zero u.2 2)).differentiableAt
    (hasFDerivAt_hamK234 k₁ k₂ k₃ k₄ u.2).differentiableAt).trans
    (stdSymplecticForm_poissonBracket_ypyDivZ_hamK234 k₁ k₂ k₃ k₄ u.2)

/-- `K_{RL1}` is a first integral of `H_{k23}` (`k₄ = 0`) on `octantPhaseDomain`. -/
theorem isFirstIntegral_kRL1_hamK23 (k₁ k₂ k₃ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK23On k₁ k₂ k₃) (Set.domRestrict octantPhaseDomain (kRL1 k₁ k₂)) := by
  rw [← hamK234On_zero_eq_hamK23On, TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro u; rw [poissonBracket_kRL1_hamK234]; simp

/-- `K_{RL2}` is a first integral of `H_{k23}` (`k₄ = 0`) on `octantPhaseDomain`. -/
theorem isFirstIntegral_kRL2_hamK23 (k₁ k₂ k₃ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK23On k₁ k₂ k₃) (Set.domRestrict octantPhaseDomain (kRL2 k₁ k₃)) := by
  rw [← hamK234On_zero_eq_hamK23On, TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro u; rw [poissonBracket_kRL2_hamK234]; simp

/-- Functional independence `dK_{RL1} ∧ dK_{RL2} ≠ 0` on `octantPhaseDomain` (Eq. (21)). -/
theorem wedge_kRL1_kRL2_ne_zero (k₁ k₂ k₃ : ℝ) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := octantPhaseDomain) 2
      (fun i : Fin 2 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun u : octantPhaseDomain ↦ ![kRL1 k₁ k₂ u.1, kRL2 k₁ k₃ u.1] i))) ≠ 0 := by
  let u₀ : octantPhaseDomain := ⟨(!₂[1, 1, 1], !₂[1, 1, 0]), by norm_num⟩
  let F₀ : Phase3 → Fin 2 → ℝ := fun u i ↦ ![kRL1 k₁ k₂ u, kRL2 k₁ k₃ u] i
  let w : Fin 2 → Phase3 := ![(0, e3 0), (0, e3 1)]
  have h1 := hasFDerivAt_kRL1 k₁ k₂ (u := u₀.1) (by norm_num [u₀])
  have h2 := hasFDerivAt_kRL2 k₁ k₃ (u := u₀.1) (by norm_num [u₀])
  have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ F₀ y i) u₀.1 := fun i ↦ by
    fin_cases i; exacts [h1.differentiableAt, h2.differentiableAt]
  have hdet : Matrix.det (fun i j : Fin 2 ↦ fderiv ℝ F₀ u₀.1 (w j) i) ≠ 0 := by
    have hmat : (fun i j : Fin 2 ↦ fderiv ℝ F₀ u₀.1 (w j) i) = !![-2, 0; 0, -2] := by
      ext i j; rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
      fin_cases i <;> fin_cases j
      · change fderiv ℝ (kRL1 k₁ k₂) u₀.1 (0, e3 0) = -2; rw [h1.fderiv]
        simp only [u₀, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
          zero_add, inner_add_left, inner_smul_left, inner_e3_left, e3_apply, conj_trivial]
        norm_num
      · change fderiv ℝ (kRL1 k₁ k₂) u₀.1 (0, e3 1) = 0; rw [h1.fderiv]
        simp only [u₀, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
          zero_add, inner_add_left, inner_smul_left, inner_e3_left, e3_apply, conj_trivial]
        norm_num
      · change fderiv ℝ (kRL2 k₁ k₃) u₀.1 (0, e3 0) = 0; rw [h2.fderiv]
        simp only [u₀, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
          zero_add, inner_add_left, inner_smul_left, inner_e3_left, e3_apply, conj_trivial]
        norm_num
      · change fderiv ℝ (kRL2 k₁ k₃) u₀.1 (0, e3 1) = -2; rw [h2.fderiv]
        simp only [u₀, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right,
          zero_add, inner_add_left, inner_smul_left, inner_e3_left, e3_apply, conj_trivial]
        norm_num
    rw [hmat, Matrix.det_fin_two]; norm_num
  have hne := wedgeOneForms_ne_zero_of_exists_det_ne_zero u₀ w (differentiableAt_pi.2 hdiff) hdet
  exact fun h0 ↦ hne (congrFun h0 u₀)

/-- When `k₄ ≠ 0`, `K_{RL1}` is not a first integral of `H_{k234}` (`{K_{RL1}, H_{k234}} ≠ 0`). -/
theorem not_isFirstIntegral_kRL1_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : k₄ ≠ 0) :
    ¬ (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (kRL1 k₁ k₂)) := by
  intro hint
  let u₀ : octantPhaseDomain := ⟨(!₂[1, 1, 1], !₂[1, 1, 1]), by norm_num⟩
  have h0 := (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1 hint) u₀
  rw [poissonBracket_kRL1_hamK234] at h0
  simp only [lamZ_def, xpxDivZ_def, u₀] at h0; norm_num at h0; exact hk₄ h0

/-- When `k₄ ≠ 0`, `K_{RL2}` is not a first integral of `H_{k234}` (`{K_{RL2}, H_{k234}} ≠ 0`). -/
theorem not_isFirstIntegral_kRL2_hamK234 (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : k₄ ≠ 0) :
    ¬ (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (kRL2 k₁ k₃)) := by
  intro hint
  let u₀ : octantPhaseDomain := ⟨(!₂[1, 1, 1], !₂[1, 1, 1]), by norm_num⟩
  have h0 := (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1 hint) u₀
  rw [poissonBracket_kRL2_hamK234] at h0
  simp only [lamZ_def, ypyDivZ_def, u₀] at h0; norm_num at h0; exact hk₄ h0

end RungeLenzAndCoupledBrackets

/-! ### 4. Complex Method, Cubic `K_5`, Quartics `K_{6x}`, and Eqs. (24)–(25) Sign -/

section ComplexAndHigherOrder

/-- First complex observable `M₁ = K_{RL1} + i √(2 k₄) (x p_x / z)`. -/
def m1Euc (k₁ k₂ k₄ : ℝ) (u : Phase3) : ℂ :=
  ⟨kRL1 k₁ k₂ u, Real.sqrt (2 * k₄) * xpxDivZ u⟩

/-- Second complex observable `M₂ = K_{RL2} + i √(2 k₄) (y p_y / z)`. -/
def m2Euc (k₁ k₃ k₄ : ℝ) (u : Phase3) : ℂ :=
  ⟨kRL2 k₁ k₃ u, Real.sqrt (2 * k₄) * ypyDivZ u⟩

/-- Complex Poisson bracket `{M₁, H_{k234}} = -i √(2 k₄) λ_z M₁` for `0 ≤ k₄`. -/
theorem complexPoissonBracket_m1Euc (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : octantPhaseDomain) :
    complexPoissonBracket octantPhaseDomain (fun y ↦ m1Euc k₁ k₂ k₄ y.1)
      (hamK234On k₁ k₂ k₃ k₄) u =
      -(Complex.I * ↑(Real.sqrt (2 * k₄) * lamZ u.1) * m1Euc k₁ k₂ k₄ u.1) := by
  simpa [m1Euc, Complex.ofReal_mul, mul_assoc] using complexPoissonBracket_of_pair
    (Ω := octantPhaseDomain) (A := Set.domRestrict octantPhaseDomain (kRL1 k₁ k₂))
    (B := Set.domRestrict octantPhaseDomain xpxDivZ) (H := hamK234On k₁ k₂ k₃ k₄)
    (Λ := Set.domRestrict octantPhaseDomain lamZ) (c := 2 * k₄) (by linarith) u
    (poissonBracket_kRL1_hamK234 k₁ k₂ k₃ k₄ u) (poissonBracket_xpxDivZ_hamK234 k₁ k₂ k₃ k₄ u)

/-- Complex Poisson bracket `{M₂, H_{k234}} = -i √(2 k₄) λ_z M₂` for `0 ≤ k₄`. -/
theorem complexPoissonBracket_m2Euc (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : octantPhaseDomain) :
    complexPoissonBracket octantPhaseDomain (fun y ↦ m2Euc k₁ k₃ k₄ y.1)
      (hamK234On k₁ k₂ k₃ k₄) u =
      -(Complex.I * ↑(Real.sqrt (2 * k₄) * lamZ u.1) * m2Euc k₁ k₃ k₄ u.1) := by
  simpa [m2Euc, Complex.ofReal_mul, mul_assoc] using complexPoissonBracket_of_pair
    (Ω := octantPhaseDomain) (A := Set.domRestrict octantPhaseDomain (kRL2 k₁ k₃))
    (B := Set.domRestrict octantPhaseDomain ypyDivZ) (H := hamK234On k₁ k₂ k₃ k₄)
    (Λ := Set.domRestrict octantPhaseDomain lamZ) (c := 2 * k₄) (by linarith) u
    (poissonBracket_kRL2_hamK234 k₁ k₂ k₃ k₄ u) (poissonBracket_ypyDivZ_hamK234 k₁ k₂ k₃ k₄ u)

private lemma mdifferentiableAt_m1Euc (k₁ k₂ k₄ : ℝ) (u : octantPhaseDomain) :
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y : octantPhaseDomain ↦ (m1Euc k₁ k₂ k₄ y.1).re) u ∧
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y : octantPhaseDomain ↦ (m1Euc k₁ k₂ k₄ y.1).im) u :=
  ⟨(contMDiff_on_open (contDiffOn_kRL1 k₁ k₂) u).mdifferentiableAt (by simp),
   (contMDiff_on_open (contDiffOn_const.mul contDiffOn_xpxDivZ) u).mdifferentiableAt (by simp)⟩

private lemma mdifferentiableAt_m2Euc (k₁ k₃ k₄ : ℝ) (u : octantPhaseDomain) :
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y : octantPhaseDomain ↦ (m2Euc k₁ k₃ k₄ y.1).re) u ∧
    MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y : octantPhaseDomain ↦ (m2Euc k₁ k₃ k₄ y.1).im) u :=
  ⟨(contMDiff_on_open (contDiffOn_kRL2 k₁ k₃) u).mdifferentiableAt (by simp),
   (contMDiff_on_open (contDiffOn_const.mul contDiffOn_ypyDivZ) u).mdifferentiableAt (by simp)⟩

/-- Hermitian product `{M₁ M₁*, H_{k234}} = 0` for `0 ≤ k₄`. -/
theorem complexPoissonBracket_m1Euc_mul_conj (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : octantPhaseDomain) :
    complexPoissonBracket octantPhaseDomain
      (fun y ↦ m1Euc k₁ k₂ k₄ y.1 * star (m1Euc k₁ k₂ k₄ y.1)) (hamK234On k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨hre, him⟩ := mdifferentiableAt_m1Euc k₁ k₂ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : octantPhaseDomain ↦ Real.sqrt (2 * k₄) * lamZ y.1) u hre him hre him
    (complexPoissonBracket_m1Euc k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m1Euc k₁ k₂ k₃ k₄ hk₄ u)

/-- Hermitian product `{M₂ M₂*, H_{k234}} = 0` for `0 ≤ k₄`. -/
theorem complexPoissonBracket_m2Euc_mul_conj (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : octantPhaseDomain) :
    complexPoissonBracket octantPhaseDomain
      (fun y ↦ m2Euc k₁ k₃ k₄ y.1 * star (m2Euc k₁ k₃ k₄ y.1)) (hamK234On k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨hre, him⟩ := mdifferentiableAt_m2Euc k₁ k₃ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : octantPhaseDomain ↦ Real.sqrt (2 * k₄) * lamZ y.1) u hre him hre him
    (complexPoissonBracket_m2Euc k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m2Euc k₁ k₂ k₃ k₄ hk₄ u)

/-- Mixed Hermitian product `{M₁ M₂*, H_{k234}} = 0` for `0 ≤ k₄`. -/
theorem complexPoissonBracket_m1Euc_mul_conj_m2Euc (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄)
    (u : octantPhaseDomain) :
    complexPoissonBracket octantPhaseDomain
      (fun y ↦ m1Euc k₁ k₂ k₄ y.1 * star (m2Euc k₁ k₃ k₄ y.1)) (hamK234On k₁ k₂ k₃ k₄) u = 0 :=
  have ⟨h1re, h1im⟩ := mdifferentiableAt_m1Euc k₁ k₂ k₄ u
  have ⟨h2re, h2im⟩ := mdifferentiableAt_m2Euc k₁ k₃ k₄ u
  complexPoissonBracket_mul_conj_zero
    (α := fun y : octantPhaseDomain ↦ Real.sqrt (2 * k₄) * lamZ y.1) u h1re h1im h2re h2im
    (complexPoissonBracket_m1Euc k₁ k₂ k₃ k₄ hk₄ u)
    (complexPoissonBracket_m2Euc k₁ k₂ k₃ k₄ hk₄ u)

/-- Unscaled cubic integral `(y p_y K_{RL1} - x p_x K_{RL2}) / z`, valid for all `k₄ : ℝ`. -/
def k5RawEuc (k₁ k₂ k₃ : ℝ) (u : Phase3) : ℝ :=
  (u.1 1 * u.2 1 * kRL1 k₁ k₂ u - u.1 0 * u.2 0 * kRL2 k₁ k₃ u) / u.1 2

/-- Definitional expansion of `k5RawEuc`. -/
theorem k5RawEuc_def (k₁ k₂ k₃ : ℝ) (u : Phase3) :
    k5RawEuc k₁ k₂ k₃ u =
      (u.1 1 * u.2 1 * kRL1 k₁ k₂ u - u.1 0 * u.2 0 * kRL2 k₁ k₃ u) / u.1 2 := by rfl

/-- Cubic first integral `K₅ = (√(2 k₄) / z) (y p_y K_{RL1} - x p_x K_{RL2})` (Eq. (25)). -/
def k5Euc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  Real.sqrt (2 * k₄) * k5RawEuc k₁ k₂ k₃ u

/-- Definitional expansion of `k5Euc`. -/
theorem k5Euc_def (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k5Euc k₁ k₂ k₃ k₄ u = Real.sqrt (2 * k₄) * k5RawEuc k₁ k₂ k₃ u := by rfl

/-- First quartic integral `K_{6a} = K_{RL1} K_{RL2} + (2 k₄ / z²) (x p_x)(y p_y)` (Eq. (26)). -/
def k6aEuc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL1 k₁ k₂ u * kRL2 k₁ k₃ u + 2 * k₄ * xpxDivZ u * ypyDivZ u

/-- Definitional expansion of `k6aEuc`. -/
theorem k6aEuc_def (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k6aEuc k₁ k₂ k₃ k₄ u =
      kRL1 k₁ k₂ u * kRL2 k₁ k₃ u + 2 * k₄ * xpxDivZ u * ypyDivZ u := by rfl

/-- Second quartic integral `K_{6b} = K_{RL1}² + (2 k₄ / z²) (x p_x)²` (Eq. (26)). -/
def k6bEuc (k₁ k₂ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL1 k₁ k₂ u ^ 2 + 2 * k₄ * xpxDivZ u ^ 2

/-- Definitional expansion of `k6bEuc`. -/
theorem k6bEuc_def (k₁ k₂ k₄ : ℝ) (u : Phase3) :
    k6bEuc k₁ k₂ k₄ u = kRL1 k₁ k₂ u ^ 2 + 2 * k₄ * xpxDivZ u ^ 2 := by rfl

/-- Third quartic integral `K_{6c} = K_{RL2}² + (2 k₄ / z²) (y p_y)²` (Eq. (26)). -/
def k6cEuc (k₁ k₃ k₄ : ℝ) (u : Phase3) : ℝ :=
  kRL2 k₁ k₃ u ^ 2 + 2 * k₄ * ypyDivZ u ^ 2

/-- Definitional expansion of `k6cEuc`. -/
theorem k6cEuc_def (k₁ k₃ k₄ : ℝ) (u : Phase3) :
    k6cEuc k₁ k₃ k₄ u = kRL2 k₁ k₃ u ^ 2 + 2 * k₄ * ypyDivZ u ^ 2 := by rfl

/-- Explicit formula matching Eq. (26) for `K_{6a}`. -/
theorem k6aEuc_eq (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    k6aEuc k₁ k₂ k₃ k₄ u =
      kRL1 k₁ k₂ u * kRL2 k₁ k₃ u +
        2 * k₄ / u.1 2 ^ 2 * (u.1 0 * u.2 0) * (u.1 1 * u.2 1) := by
  simp only [k6aEuc_def, xpxDivZ_def, ypyDivZ_def]; ring

/-- Explicit formula matching Eq. (26) for `K_{6b}`. -/
theorem k6bEuc_eq (k₁ k₂ k₄ : ℝ) (u : Phase3) :
    k6bEuc k₁ k₂ k₄ u =
      kRL1 k₁ k₂ u ^ 2 + 2 * k₄ / u.1 2 ^ 2 * (u.1 0 * u.2 0) ^ 2 := by
  simp only [k6bEuc_def, xpxDivZ_def]; ring

/-- Explicit formula matching Eq. (26) for `K_{6c}`. -/
theorem k6cEuc_eq (k₁ k₃ k₄ : ℝ) (u : Phase3) :
    k6cEuc k₁ k₃ k₄ u =
      kRL2 k₁ k₃ u ^ 2 + 2 * k₄ / u.1 2 ^ 2 * (u.1 1 * u.2 1) ^ 2 := by
  simp only [k6cEuc_def, ypyDivZ_def]; ring

/-- Real-analyticity of `k5RawEuc` on `octantPhaseDomain`. -/
theorem contDiffOn_k5RawEuc (k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ω (k5RawEuc k₁ k₂ k₃) octantPhaseDomain := by
  rw [show k5RawEuc k₁ k₂ k₃ = fun u ↦ ypyDivZ u * kRL1 k₁ k₂ u - xpxDivZ u * kRL2 k₁ k₃ u by
    ext u; simp only [k5RawEuc_def, xpxDivZ_def, ypyDivZ_def]; ring]
  exact (contDiffOn_ypyDivZ.mul (contDiffOn_kRL1 k₁ k₂)).sub
    (contDiffOn_xpxDivZ.mul (contDiffOn_kRL2 k₁ k₃))

/-- Real-analyticity of `k6aEuc` on `octantPhaseDomain`. -/
theorem contDiffOn_k6aEuc (k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6aEuc k₁ k₂ k₃ k₄) octantPhaseDomain :=
  ((contDiffOn_kRL1 k₁ k₂).mul (contDiffOn_kRL2 k₁ k₃)).add
    ((contDiffOn_const.mul contDiffOn_xpxDivZ).mul contDiffOn_ypyDivZ)

/-- Real-analyticity of `k6bEuc` on `octantPhaseDomain`. -/
theorem contDiffOn_k6bEuc (k₁ k₂ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6bEuc k₁ k₂ k₄) octantPhaseDomain :=
  ((contDiffOn_kRL1 k₁ k₂).pow 2).add (contDiffOn_const.mul (contDiffOn_xpxDivZ.pow 2))

/-- Real-analyticity of `k6cEuc` on `octantPhaseDomain`. -/
theorem contDiffOn_k6cEuc (k₁ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (k6cEuc k₁ k₃ k₄) octantPhaseDomain :=
  ((contDiffOn_kRL2 k₁ k₃).pow 2).add (contDiffOn_const.mul (contDiffOn_ypyDivZ.pow 2))

/-- `k5RawEuc` is a first integral of `H_{k234}` for all `k₁, k₂, k₃, k₄ : ℝ`. -/
theorem isFirstIntegral_k5RawEuc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k5RawEuc k₁ k₂ k₃)) := by
  have h := Dynamics.isFirstIntegral_mul_sub_mul
    (σ := Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
    (H := hamK234On k₁ k₂ k₃ k₄) (Λ := Set.domRestrict octantPhaseDomain lamZ) (2 * k₄)
    (contMDiff_on_open (contDiffOn_kRL2 k₁ k₃)) (contMDiff_on_open contDiffOn_ypyDivZ)
    (contMDiff_on_open (contDiffOn_kRL1 k₁ k₂)) (contMDiff_on_open contDiffOn_xpxDivZ)
    (poissonBracket_kRL2_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_ypyDivZ_hamK234 k₁ k₂ k₃ k₄)
    (poissonBracket_kRL1_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_xpxDivZ_hamK234 k₁ k₂ k₃ k₄)
  rwa [show (fun y : octantPhaseDomain ↦
      ypyDivZ y.1 * kRL1 k₁ k₂ y.1 - xpxDivZ y.1 * kRL2 k₁ k₃ y.1) =
      Set.domRestrict octantPhaseDomain (k5RawEuc k₁ k₂ k₃) by
    ext y; simp only [Set.domRestrict_apply, k5RawEuc_def, xpxDivZ_def, ypyDivZ_def]; ring] at h

/-- `K₅` is a first integral of `H_{k234}` for all `k₁, k₂, k₃, k₄ : ℝ` (Eq. (25)). -/
theorem isFirstIntegral_k5Euc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k5Euc k₁ k₂ k₃ k₄)) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro u
  have h0 := (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1 (isFirstIntegral_k5RawEuc k₁ k₂ k₃ k₄)) u
  have hsm := (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).poissonBracket_const_smul_left
    (f := Set.domRestrict octantPhaseDomain (k5RawEuc k₁ k₂ k₃))
    (g := hamK234On k₁ k₂ k₃ k₄) (Real.sqrt (2 * k₄)) u
  rw [show (Real.sqrt (2 * k₄) • Set.domRestrict octantPhaseDomain (k5RawEuc k₁ k₂ k₃)) =
      Set.domRestrict octantPhaseDomain (k5Euc k₁ k₂ k₃ k₄) from rfl, h0, smul_zero] at hsm
  exact hsm

/-- `K_{6a}` is a first integral of `H_{k234}` for all `k₁, k₂, k₃, k₄ : ℝ` (Eq. (26)). -/
theorem isFirstIntegral_k6aEuc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k6aEuc k₁ k₂ k₃ k₄)) :=
  Dynamics.isFirstIntegral_mul_add_mul
    (σ := Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
    (H := hamK234On k₁ k₂ k₃ k₄) (Λ := Set.domRestrict octantPhaseDomain lamZ) (2 * k₄)
    (contMDiff_on_open (contDiffOn_kRL1 k₁ k₂)) (contMDiff_on_open contDiffOn_xpxDivZ)
    (contMDiff_on_open (contDiffOn_kRL2 k₁ k₃)) (contMDiff_on_open contDiffOn_ypyDivZ)
    (poissonBracket_kRL1_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_xpxDivZ_hamK234 k₁ k₂ k₃ k₄)
    (poissonBracket_kRL2_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_ypyDivZ_hamK234 k₁ k₂ k₃ k₄)

/-- `K_{6b}` is a first integral of `H_{k234}` for all `k₁, k₂, k₃, k₄ : ℝ` (Eq. (26)). -/
theorem isFirstIntegral_k6bEuc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k6bEuc k₁ k₂ k₄)) :=
  Dynamics.isFirstIntegral_sq_add_mul_sq
    (σ := Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
    (H := hamK234On k₁ k₂ k₃ k₄) (Λ := Set.domRestrict octantPhaseDomain lamZ) (2 * k₄)
    (contMDiff_on_open (contDiffOn_kRL1 k₁ k₂)) (contMDiff_on_open contDiffOn_xpxDivZ)
    (poissonBracket_kRL1_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_xpxDivZ_hamK234 k₁ k₂ k₃ k₄)

/-- `K_{6c}` is a first integral of `H_{k234}` for all `k₁, k₂, k₃, k₄ : ℝ` (Eq. (26)). -/
theorem isFirstIntegral_k6cEuc (k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 octantPhaseDomain).IsFirstIntegral
      (hamK234On k₁ k₂ k₃ k₄) (Set.domRestrict octantPhaseDomain (k6cEuc k₁ k₃ k₄)) :=
  Dynamics.isFirstIntegral_sq_add_mul_sq
    (σ := Dynamics.stdSymplecticFormOn E3 octantPhaseDomain)
    (H := hamK234On k₁ k₂ k₃ k₄) (Λ := Set.domRestrict octantPhaseDomain lamZ) (2 * k₄)
    (contMDiff_on_open (contDiffOn_kRL2 k₁ k₃)) (contMDiff_on_open contDiffOn_ypyDivZ)
    (poissonBracket_kRL2_hamK234 k₁ k₂ k₃ k₄) (poissonBracket_ypyDivZ_hamK234 k₁ k₂ k₃ k₄)

/-- For `0 ≤ k₄`, `K_{6a} = Re(M₁ M₂*)` (Eq. (24)). -/
theorem k6aEuc_eq_re_m1Euc_mul_star_m2Euc (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6aEuc k₁ k₂ k₃ k₄ u = (m1Euc k₁ k₂ k₄ u * star (m2Euc k₁ k₃ k₄ u)).re := by
  simp only [k6aEuc, m1Euc, m2Euc, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  linear_combination -(xpxDivZ u * ypyDivZ u) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- For `0 ≤ k₄`, `K_{6b} = |M₁|²` (Eq. (24)). -/
theorem k6bEuc_eq_normSq_m1Euc (k₁ k₂ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6bEuc k₁ k₂ k₄ u = Complex.normSq (m1Euc k₁ k₂ k₄ u) := by
  simp only [k6bEuc, m1Euc, Complex.normSq_apply]
  linear_combination -(xpxDivZ u ^ 2) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- For `0 ≤ k₄`, `K_{6c} = |M₂|²` (Eq. (24)). -/
theorem k6cEuc_eq_normSq_m2Euc (k₁ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    k6cEuc k₁ k₃ k₄ u = Complex.normSq (m2Euc k₁ k₃ k₄ u) := by
  simp only [k6cEuc, m2Euc, Complex.normSq_apply]
  linear_combination -(ypyDivZ u ^ 2) * Real.mul_self_sqrt (show 0 ≤ 2 * k₄ by linarith)

/-- Exact sign identity relating Eq. (24) and Eq. (25): `Im(M₁ M₂*) = -K₅`. -/
theorem im_m1Euc_mul_star_m2Euc_eq_neg_k5Euc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (m1Euc k₁ k₂ k₄ u * star (m2Euc k₁ k₃ k₄ u)).im = -k5Euc k₁ k₂ k₃ k₄ u := by
  simp only [m1Euc, m2Euc, k5Euc, k5RawEuc, xpxDivZ, ypyDivZ, Complex.star_def, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]; ring

/-- **Source discrepancy witness (Eqs. (24)–(25) in `arXiv:2109.04937v1`).**
At nondegenerate parameters `(k₁, k₂, k₃, k₄) = (1, 1, 1, 1/2)` and
`u = ((1, 1, 1), (1, 2, 3)) ∈ octantPhaseDomain`, `Im(M₁ M₂*) = -2` whereas Eq. (25) evaluates to
`K₅ = +2`, so `Im(M₁ M₂*) ≠ K₅`. -/
theorem erratum_eq24_im_ne_k5Euc :
    ∃ u : Phase3, u ∈ octantPhaseDomain ∧
      (m1Euc 1 1 (1 / 2) u * star (m2Euc 1 1 (1 / 2) u)).im ≠ k5Euc 1 1 1 (1 / 2) u := by
  refine ⟨(!₂[1, 1, 1], !₂[1, 2, 3]), by norm_num, ?_⟩
  rw [im_m1Euc_mul_star_m2Euc_eq_neg_k5Euc]
  simp only [k5Euc_def, k5RawEuc_def, kRL1_def, kRL2_def]; norm_num

/-- Limit `lim_{k₄ → 0} K_{6a} = K_{RL1} K_{RL2}`. -/
theorem tendsto_k6aEuc_zero (k₁ k₂ k₃ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun k₄ ↦ k6aEuc k₁ k₂ k₃ k₄ u) (nhds 0)
      (nhds (kRL1 k₁ k₂ u * kRL2 k₁ k₃ u)) := by
  have hc : Continuous fun k₄ : ℝ ↦ k6aEuc k₁ k₂ k₃ k₄ u := by unfold k6aEuc; fun_prop
  simpa [k6aEuc] using hc.tendsto 0

/-- Limit `lim_{k₄ → 0} K_{6b} = K_{RL1}²`. -/
theorem tendsto_k6bEuc_zero (k₁ k₂ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun k₄ ↦ k6bEuc k₁ k₂ k₄ u) (nhds 0) (nhds (kRL1 k₁ k₂ u ^ 2)) := by
  have hc : Continuous fun k₄ : ℝ ↦ k6bEuc k₁ k₂ k₄ u := by unfold k6bEuc; fun_prop
  simpa [k6bEuc] using hc.tendsto 0

/-- Limit `lim_{k₄ → 0} K_{6c} = K_{RL2}²`. -/
theorem tendsto_k6cEuc_zero (k₁ k₃ : ℝ) (u : Phase3) :
    Filter.Tendsto (fun k₄ ↦ k6cEuc k₁ k₃ k₄ u) (nhds 0) (nhds (kRL2 k₁ k₃ u ^ 2)) := by
  have hc : Continuous fun k₄ : ℝ ↦ k6cEuc k₁ k₃ k₄ u := by unfold k6cEuc; fun_prop
  simpa [k6cEuc] using hc.tendsto 0

/-- Symmetric `2 × 2` matrix `[M_{K6}]` of quartic integrals `K_{6a}, K_{6b}, K_{6c}`. -/
def matK6Euc (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k6bEuc k₁ k₂ k₄ u, k6aEuc k₁ k₂ k₃ k₄ u;
     k6aEuc k₁ k₂ k₃ k₄ u, k6cEuc k₁ k₃ k₄ u]

/-- The matrix `[M_{K6}]` is symmetric. -/
theorem matK6Euc_isSymm (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (matK6Euc k₁ k₂ k₃ k₄ u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- General determinant identity `det [M_{K6}] = 2 k₄ (k5RawEuc)²` for all `k₄ : ℝ`. -/
theorem matK6Euc_det (k₁ k₂ k₃ k₄ : ℝ) (u : Phase3) :
    (matK6Euc k₁ k₂ k₃ k₄ u).det = 2 * k₄ * k5RawEuc k₁ k₂ k₃ u ^ 2 := by
  simp only [matK6Euc, Matrix.det_fin_two_of, k6aEuc, k6bEuc, k6cEuc, k5RawEuc, xpxDivZ, ypyDivZ]
  ring

/-- Determinant identity `det [M_{K6}] = K₅²` for `0 ≤ k₄`. -/
theorem matK6Euc_det_eq_k5Euc_sq (k₁ k₂ k₃ k₄ : ℝ) (hk₄ : 0 ≤ k₄) (u : Phase3) :
    (matK6Euc k₁ k₂ k₃ k₄ u).det = k5Euc k₁ k₂ k₃ k₄ u ^ 2 := by
  rw [matK6Euc_det, k5Euc, mul_pow, Real.sq_sqrt (by linarith)]

end ComplexAndHigherOrder

end Papers.arxiv_2109_04937

end
