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

public import Papers.arxiv_2109_04937.KeplerEuclidean

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conformally Euclidean Kepler-Related Hamiltonian `H_{Kμ}`

Formalization under standard Lean axioms of Section 4.2 (Equations (42)–(44) and Proposition 7) of
J. F. Carinena, M. F. Ranada, and M. Santander, *Superintegrability of 3-dimensional Hamiltonian
systems with conformally Euclidean metrics. Oscillator-related and Kepler-related systems*
(`arXiv:2109.04937v1`): the conformal multiplier `μ = 1 / (1 - κ / r) = r / (r - κ)` (Eq. (42)),
the deformed Kepler Hamiltonian `H_{Kμ} = μ H_{K234}` (Eq. (43)) and its Euclidean limit `κ → 0`,
preservation of the angular-momentum integrals `(K_{J1}, K_{J2}, K_{J3})` and Liouville
integrability, the deformed Runge–Lenz-related functions `(W_x, W_y, W_z)` (Eq. (44)) and their
coupled Poisson brackets with `H_{Kμ}`, and the complex observables `(M_{xμ}, M_{yμ}, M_{zμ})`
(Proposition 7). Quartic integrals `K_{4aμ}` and Proposition 8 are in `KeplerConformalSuperint`.

## Main declarations

- **Multiplier, domain & Hamiltonian (Eqs. (42)–(43))**: `keplerMu`, `keplerMu_eq_inv_one_sub`,
  `keplerPhaseDomain`, `keplerConfOctant`, `hamKMu`, `hamKMuOn`, `hamKMu_eq_explicit`,
  `tendsto_hamKMu_zero`, `contDiffOn_hamKMu`, `hamKMu_signReflect`.
- **Angular-momentum integrals & Liouville integrability**:
  `isFirstIntegral_kj1_keplerMu`, `isFirstIntegral_kj2_keplerMu`, `isFirstIntegral_kj3_keplerMu`,
  `isFirstIntegral_kjSum_keplerMu`, `poissonBracket_kj1_add_kj2_kj3_keplerMu`,
  `keplerMuInvolutiveIntegrals`, `isIntegrableSystem_keplerMu`.
- **Deformed Runge–Lenz functions & coupled brackets (Eq. (44))**: `keplerWx`, `keplerWy`,
  `keplerWz`, `keplerW`, `keplerW_eq_add_mul_hamKMu`, `keplerW_eq_expanded`, `tendsto_keplerW_zero`,
  `keplerLamMu`, `poissonBracket_keplerW_hamKMu`, `poissonBracket_keplerDotDiv_hamKMu`,
  `isFirstIntegral_keplerW_of_coeff_zero`.
- **Proposition 7**: `mKeplerMu`, `prop7_complexPoissonBracket`,
  `prop7_complexPoissonBracket_mul_conj_zero`.

## Source correspondence

- Section 4.2 of `main.tex` (Equations (42)–(44), Proposition 7;
  curvature formulas in lines 1072–1093 are formalized in `MetricCurvatures.lean`).
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Conformal Multiplier `μ`, Domain, and Hamiltonian `H_{Kμ}` (Eqs. (42)–(43)) -/

section MultiplierAndHamiltonian

private lemma contDiff_qCoord_conf (i : Fin 3) : ContDiff ℝ ω (fun z : Phase3 ↦ z.1 i) := by
  rw [show (fun z : Phase3 ↦ z.1 i) = qProj i from funext fun z ↦ (qProj_apply i z).symm]
  exact (qProj i).contDiff

private lemma diffAt_of_cd_conf {Ω : TopologicalSpace.Opens Phase3} {F : Phase3 → ℝ}
    (hcd : ContDiffOn ℝ ω F Ω) {z : Phase3} (hz : z ∈ Ω) : DifferentiableAt ℝ F z :=
  ((hcd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
    (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- Conformal multiplier `μ(q) = ‖q‖ / (‖q‖ - κ)` for the Kepler-related conformally Euclidean
metric (Eq. (42)). -/
def keplerMu (κ : ℝ) (q : E3) : ℝ := ‖q‖ / (‖q‖ - κ)
/-- Definitional formula for `keplerMu`. -/
theorem keplerMu_def (κ : ℝ) (q : E3) : keplerMu κ q = ‖q‖ / (‖q‖ - κ) := by rfl
/-- Equivalence `μ = 1 / (1 - κ / r)` with Eq. (42) when `q ≠ 0`. -/
theorem keplerMu_eq_inv_one_sub (κ : ℝ) {q : E3} (hq : q ≠ 0) :
    keplerMu κ q = 1 / (1 - κ / ‖q‖) := by
  rw [keplerMu_def, one_sub_div (norm_ne_zero_iff.mpr hq), one_div_div]
/-- At `κ = 0`, the conformal multiplier reduces to `1` away from the origin. -/
@[simp] theorem keplerMu_zero {q : E3} (hq : q ≠ 0) : keplerMu 0 q = 1 := by
  simp only [keplerMu_def, sub_zero, div_self (norm_ne_zero_iff.mpr hq)]
/-- `keplerMu κ` is invariant under coordinate sign reflections. -/
@[simp] theorem keplerMu_signReflect (κ : ℝ) (b : Fin 3 → Bool) (z : Phase3) :
    keplerMu κ (signReflect b z).1 = keplerMu κ z.1 := by
  simp only [keplerMu_def, signReflect_norm_fst]

/-- Open phase-space domain `{z : Phase3 | x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ κ < ‖q‖}` on which `H_{Kμ}`
is nonsingular (exterior of the sphere `r = κ` when `κ > 0`, and the full octant domain when
`κ ≤ 0`). -/
def keplerPhaseDomain (κ : ℝ) : TopologicalSpace.Opens Phase3 :=
  ⟨{z : Phase3 | z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0 ∧ κ < ‖z.1‖}, by
    have h (i : Fin 3) : IsOpen {z : Phase3 | z.1 i ≠ 0} :=
      isOpen_ne.preimage (contDiff_qCoord_conf i).continuous
    have hr : IsOpen {z : Phase3 | κ < ‖z.1‖} :=
      isOpen_Ioi.preimage (continuous_norm.comp continuous_fst)
    simpa only [Set.ofPred_and] using (h 0).inter ((h 1).inter ((h 2).inter hr))⟩

/-- Membership characterization for `keplerPhaseDomain κ`. -/
@[simp, grind =] theorem mem_keplerPhaseDomain_iff (κ : ℝ) (z : Phase3) :
    z ∈ keplerPhaseDomain κ ↔ z.1 0 ≠ 0 ∧ z.1 1 ≠ 0 ∧ z.1 2 ≠ 0 ∧ κ < ‖z.1‖ := by rfl
/-- Every point of `keplerPhaseDomain κ` belongs to `keplerOctantDomain`. -/
theorem keplerPhaseDomain_mem_octant {κ : ℝ} {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    z ∈ keplerOctantDomain := (mem_keplerOctantDomain_iff z).mpr ⟨hz.1, hz.2.1, hz.2.2.1⟩
/-- Every point of `keplerPhaseDomain κ` satisfies `κ < ‖q‖`. -/
theorem keplerPhaseDomain_lt_norm {κ : ℝ} {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    κ < ‖z.1‖ := hz.2.2.2
/-- Every point of `keplerPhaseDomain κ` satisfies `0 < ‖q‖ - κ`. -/
theorem keplerPhaseDomain_sub_pos {κ : ℝ} {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    0 < ‖z.1‖ - κ := sub_pos.mpr hz.2.2.2
/-- Every point of `keplerPhaseDomain κ` satisfies `‖q‖ - κ ≠ 0`. -/
theorem keplerPhaseDomain_sub_ne_zero {κ : ℝ} {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    ‖z.1‖ - κ ≠ 0 := (keplerPhaseDomain_sub_pos hz).ne'

/-- When `κ ≤ 0`, `keplerPhaseDomain κ` coincides with `keplerOctantDomain`. -/
theorem keplerPhaseDomain_eq_keplerOctantDomain_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) :
    (keplerPhaseDomain κ : Set Phase3) = (keplerOctantDomain : Set Phase3) := by
  ext z; simp only [SetLike.mem_coe, mem_keplerPhaseDomain_iff, mem_keplerOctantDomain_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩⟩
  exact lt_of_le_of_lt hκ (keplerOctantDomain_norm_pos ((mem_keplerOctantDomain_iff z).mpr h))

/-- Sign-selected exterior-ball octant inside `keplerPhaseDomain κ`. -/
def keplerConfOctant (κ : ℝ) (ε : Fin 3 → Bool) : Set Phase3 :=
  octantPhaseSet ε (fun q ↦ κ < ‖q‖)

/-- Definitional expansion of `keplerConfOctant`. -/
theorem keplerConfOctant_def (κ : ℝ) (ε : Fin 3 → Bool) :
    keplerConfOctant κ ε = octantPhaseSet ε (fun q ↦ κ < ‖q‖) := by rfl
/-- Every octant `keplerConfOctant κ ε` is open in `Phase3`. -/
theorem isOpen_keplerConfOctant (κ : ℝ) (ε : Fin 3 → Bool) : IsOpen (keplerConfOctant κ ε) :=
  isOpen_octantPhaseSet ε (isOpen_Ioi.preimage continuous_norm)
/-- Every octant `keplerConfOctant κ ε` is preconnected. -/
theorem isPreconnected_keplerConfOctant (κ : ℝ) (ε : Fin 3 → Bool) :
    IsPreconnected (keplerConfOctant κ ε) :=
  isPreconnected_octantPhaseSet_exteriorBall ε κ

/-- Each exterior-ball octant is contained in `keplerPhaseDomain κ`. -/
theorem keplerConfOctant_subset (κ : ℝ) (ε : Fin 3 → Bool) :
    keplerConfOctant κ ε ⊆ (keplerPhaseDomain κ : Set Phase3) := by
  intro z hz
  have h1 := (mem_octantPhaseSet_iff.mp hz).1
  have hall : ∀ i : Fin 3, z.1 i ≠ 0 := fun i ↦ by
    have hi := h1 i; cases h : ε i <;> simp [h] at hi <;> linarith
  exact ⟨hall 0, hall 1, hall 2, (mem_octantPhaseSet_iff.mp hz).2⟩

/-- The eight exterior-ball octants cover `keplerPhaseDomain κ`. -/
theorem keplerPhaseDomain_subset_iUnion (κ : ℝ) :
    (keplerPhaseDomain κ : Set Phase3) ⊆ ⋃ ε : Fin 3 → Bool, keplerConfOctant κ ε := by
  intro z hz
  obtain ⟨ε, hε⟩ := exists_octantPhaseSet_of_ne_zero (P := fun q ↦ κ < ‖q‖)
    (keplerOctantDomain_coord_ne_zero (keplerPhaseDomain_mem_octant hz)) hz.2.2.2
  exact Set.mem_iUnion.mpr ⟨ε, hε⟩

/-- Position gradient `∇_q μ(q) = (-κ / (‖q‖ (‖q‖ - κ)^2)) • q` of the conformal multiplier. -/
def keplerMuGradQ (κ : ℝ) (z : Phase3) : E3 :=
  (-κ / (‖z.1‖ * (‖z.1‖ - κ) ^ 2)) • z.1

/-- Definitional expansion of `keplerMuGradQ`. -/
theorem keplerMuGradQ_def (κ : ℝ) (z : Phase3) :
    keplerMuGradQ κ z = (-κ / (‖z.1‖ * (‖z.1‖ - κ) ^ 2)) • z.1 := by rfl

/-- Fréchet derivative of `(q, p) ↦ keplerMu κ q` on `keplerPhaseDomain κ`. -/
theorem hasFDerivAt_keplerMu (κ : ℝ) {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    HasFDerivAt (fun y : Phase3 ↦ keplerMu κ y.1)
      ((innerSL ℝ (keplerMuGradQ κ z)).coprod 0) z := by
  have hq : z.1 ≠ 0 := keplerOctantDomain_fst_ne_zero (keplerPhaseDomain_mem_octant hz)
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hd : ‖z.1‖ - κ ≠ 0 := keplerPhaseDomain_sub_ne_zero hz
  have hsub : HasFDerivAt (fun y : Phase3 ↦ ‖y.1‖ - κ)
      ((innerSL ℝ (‖z.1‖⁻¹ • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
    refine ((hasFDerivAt_qNorm hq).sub (hasFDerivAt_const κ z)).congr_fderiv ?_
    simp
  have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt z hsub
  have hfun : (fun y : Phase3 ↦ keplerMu κ y.1) = fun y ↦ ‖y.1‖ * (‖y.1‖ - κ)⁻¹ := by
    ext y; rw [keplerMu_def, div_eq_mul_inv]
  rw [hfun]
  refine ((hasFDerivAt_qNorm hq).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, inner_zero_left, add_zero, smul_eq_mul, keplerMuGradQ, inner_smul_left,
    conj_trivial, Function.comp_apply]
  field_simp [hr, hd]; ring

/-- `z ↦ keplerMu κ z.1` is real-analytic (`C^ω`) on `keplerPhaseDomain κ`. -/
theorem contDiffOn_keplerMu (κ : ℝ) :
    ContDiffOn ℝ ω (fun z : Phase3 ↦ keplerMu κ z.1) (keplerPhaseDomain κ) := by
  have hqnorm : ContDiffOn ℝ ω (fun z : Phase3 ↦ ‖z.1‖) (keplerPhaseDomain κ) :=
    (contDiffOn_norm_e3 (s := {q : E3 | q ≠ 0}) fun _ hq ↦ hq).comp
      (ContinuousLinearMap.fst ℝ E3 E3).contDiff.contDiffOn
      fun _ hz ↦ keplerOctantDomain_fst_ne_zero (keplerPhaseDomain_mem_octant hz)
  exact hqnorm.div (hqnorm.sub contDiffOn_const) fun _ hz ↦ keplerPhaseDomain_sub_ne_zero hz

/-- Conformally Euclidean Kepler-related Hamiltonian `H_{Kμ} = μ H_{K234}` (Eq. (43)). -/
def hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  keplerMu κ z.1 * hamK234Kepler k₁ k₂ k₃ k₄ z

/-- Restriction of `hamKMu` to `keplerPhaseDomain κ`. -/
def hamKMuOn (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) : ℝ :=
  hamKMu κ k₁ k₂ k₃ k₄ z.1

/-- Definitional expansion of `hamKMuOn`. -/
theorem hamKMuOn_def (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    hamKMuOn κ k₁ k₂ k₃ k₄ z = hamKMu κ k₁ k₂ k₃ k₄ z.1 := by rfl

/-- Explicit coordinate formula matching Eq. (43):
`H_{Kμ} = (1/2) (r/(r-κ)) ‖p‖² + k₁/(r-κ) + (r/(r-κ)) (k₂/x² + k₃/y² + k₄/z²)`. -/
theorem hamKMu_eq_explicit (κ k₁ k₂ k₃ k₄ : ℝ) {z : Phase3} (hz : z.1 ≠ 0) :
    hamKMu κ k₁ k₂ k₃ k₄ z =
      (1 / 2 : ℝ) * (‖z.1‖ / (‖z.1‖ - κ)) * ‖z.2‖ ^ 2 + k₁ / (‖z.1‖ - κ) +
        (‖z.1‖ / (‖z.1‖ - κ)) * (k₂ / z.1 0 ^ 2 + k₃ / z.1 1 ^ 2 + k₄ / z.1 2 ^ 2) := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [hamKMu, keplerMu_def, hamK234Kepler_def]
  by_cases hd : ‖z.1‖ - κ = 0
  · simp [hd]
  · field_simp [hr, hd]; ring

/-- Euclidean limit `lim_{κ → 0} H_{Kμ} = H_{K234}` (Section 4.2). -/
theorem tendsto_hamKMu_zero (k₁ k₂ k₃ k₄ : ℝ) {z : Phase3} (hz : z.1 ≠ 0) :
    Tendsto (fun κ ↦ hamKMu κ k₁ k₂ k₃ k₄ z) (𝓝 0) (𝓝 (hamK234Kepler k₁ k₂ k₃ k₄ z)) := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h1 : Tendsto (fun κ : ℝ ↦ ‖z.1‖ / (‖z.1‖ - κ)) (𝓝 0) (𝓝 (‖z.1‖ / (‖z.1‖ - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by simpa using hr)
  have h2 := h1.mul (tendsto_const_nhds (x := hamK234Kepler k₁ k₂ k₃ k₄ z))
  simpa only [hamKMu, keplerMu_def, sub_zero, div_self hr, one_mul] using h2

/-- Position gradient of `hamKMu`. -/
def hamKMuGradQ (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : E3 :=
  keplerMu κ z.1 • keplerHamK234GradQ k₁ k₂ k₃ k₄ z +
    hamK234Kepler k₁ k₂ k₃ k₄ z • keplerMuGradQ κ z

/-- Definitional expansion of `hamKMuGradQ`. -/
theorem hamKMuGradQ_def (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) :
    hamKMuGradQ κ k₁ k₂ k₃ k₄ z =
      keplerMu κ z.1 • keplerHamK234GradQ k₁ k₂ k₃ k₄ z +
        hamK234Kepler k₁ k₂ k₃ k₄ z • keplerMuGradQ κ z := by rfl

/-- Fréchet derivative of `hamKMu` at any point of `keplerPhaseDomain κ`. -/
theorem hasFDerivAt_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    HasFDerivAt (hamKMu κ k₁ k₂ k₃ k₄)
      ((innerSL ℝ (hamKMuGradQ κ k₁ k₂ k₃ k₄ z)).coprod
        (innerSL ℝ (keplerMu κ z.1 • z.2))) z := by
  refine ((hasFDerivAt_keplerMu κ hz).mul
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ (keplerPhaseDomain_mem_octant hz))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, zero_apply, add_zero,
    innerSL_apply_apply, smul_eq_mul, hamKMuGradQ, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- `hamKMu` is real-analytic (`C^ω`) on `keplerPhaseDomain κ`. -/
theorem contDiffOn_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (hamKMu κ k₁ k₂ k₃ k₄) (keplerPhaseDomain κ) :=
  (contDiffOn_keplerMu κ).mul
    ((contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz)

/-- `hamKMuOn` is smooth on `keplerPhaseDomain κ`. -/
theorem contMDiff_hamKMuOn (κ k₁ k₂ k₃ k₄ : ℝ) :
    ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ) ∞ (hamKMuOn κ k₁ k₂ k₃ k₄) :=
  contMDiff_on_open (contDiffOn_hamKMu κ k₁ k₂ k₃ k₄)

/-- `hamKMu` is invariant under every coordinate sign reflection `signReflect b`. -/
theorem hamKMu_signReflect (κ k₁ k₂ k₃ k₄ : ℝ) (b : Fin 3 → Bool) (z : Phase3) :
    hamKMu κ k₁ k₂ k₃ k₄ (signReflect b z) = hamKMu κ k₁ k₂ k₃ k₄ z := by
  simp only [hamKMu, keplerMu_signReflect, hamK234Kepler_signReflect]

private lemma keplerMuPB_ham_eq (κ k₁ k₂ k₃ k₄ : ℝ) {F : Phase3 → ℝ} (z : keplerPhaseDomain κ)
    (hF : DifferentiableAt ℝ F z.1) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
        (fun y : keplerPhaseDomain κ ↦ F y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket F (hamKMu κ k₁ k₂ k₃ k₄) z.1 :=
  stdSymplecticFormOn_poissonBracket_eq (Ω := keplerPhaseDomain κ) (F := F)
    (G := hamKMu κ k₁ k₂ k₃ k₄) hF (hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ z.2).differentiableAt

private lemma hasFDerivAt_zero_coprod (z : Phase3) :
    HasFDerivAt (fun _ : Phase3 ↦ (0 : ℝ)) ((innerSL ℝ (0 : E3)).coprod 0) z :=
  (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)

end MultiplierAndHamiltonian

/-! ### 2. Angular-Momentum Integrals and Liouville Integrability of `H_{Kμ}` -/

section AngularMomentumConformal

private lemma stdSymplecticForm_poissonBracket_centrifugalAng_hamKMu
    (κ k₁ k₂ k₃ k₄ : ℝ) (a b : Fin 3) {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b))
      (hamKMu κ k₁ k₂ k₃ k₄) z = 0 := by
  have ho := keplerPhaseDomain_mem_octant hz
  have ha := keplerOctantDomain_coord_ne_zero ho a
  have hb := keplerOctantDomain_coord_ne_zero ho b
  have hcb := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)
    (hasFDerivAt_centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b) ha hb)
    (hasFDerivAt_keplerMu κ hz) (hasFDerivAt_zero_coprod z)
  have hfun : (fun y ↦ centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b) y +
      (0 : ℝ) * (keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y)) =
      centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b) := by ext y; ring
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
    (centrifugalAng a b (keplerCoeff k₂ k₃ k₄ a) (keplerCoeff k₂ k₃ k₄ b))
    (fun y ↦ keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y) z = 0
  rw [← hfun, hcb]
  simp only [inner_zero_left, mul_zero, zero_sub, inner_add_left, inner_smul_left, inner_e3_left,
    conj_trivial, keplerMuGradQ, inner_smul_right]
  rw [keplerHamK234GradQ_apply k₁ k₂ k₃ k₄ z a, keplerHamK234GradQ_apply k₁ k₂ k₃ k₄ z b]
  field_simp [ha, hb, keplerOctantDomain_norm_ne_zero ho, keplerPhaseDomain_sub_ne_zero hz]; ring

/-- Ambient Poisson bracket `{K_{J1}, H_{Kμ}} = 0` on `keplerPhaseDomain κ`. -/
theorem stdSymplecticForm_poissonBracket_kj1_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj1 k₃ k₄) (hamKMu κ k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄)]
  simpa only [keplerCoeff_one, keplerCoeff_two] using
    stdSymplecticForm_poissonBracket_centrifugalAng_hamKMu κ k₁ k₂ k₃ k₄ 1 2 hz
/-- Ambient Poisson bracket `{K_{J2}, H_{Kμ}} = 0` on `keplerPhaseDomain κ`. -/
theorem stdSymplecticForm_poissonBracket_kj2_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj2 k₂ k₄) (hamKMu κ k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄)]
  simpa only [keplerCoeff_zero, keplerCoeff_two] using
    stdSymplecticForm_poissonBracket_centrifugalAng_hamKMu κ k₁ k₂ k₃ k₄ 0 2 hz
/-- Ambient Poisson bracket `{K_{J3}, H_{Kμ}} = 0` on `keplerPhaseDomain κ`. -/
theorem stdSymplecticForm_poissonBracket_kj3_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj3 k₂ k₃) (hamKMu κ k₁ k₂ k₃ k₄) z = 0 := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃)]
  simpa only [keplerCoeff_zero, keplerCoeff_one] using
    stdSymplecticForm_poissonBracket_centrifugalAng_hamKMu κ k₁ k₂ k₃ k₄ 0 1 hz

private lemma contDiffOn_kj1_conf (κ k₃ k₄ : ℝ) :
    ContDiffOn ℝ ω (kj1 k₃ k₄) (keplerPhaseDomain κ) :=
  (contDiffOn_kj1_kepler k₃ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz
private lemma contDiffOn_kj2_conf (κ k₂ k₄ : ℝ) :
    ContDiffOn ℝ ω (kj2 k₂ k₄) (keplerPhaseDomain κ) :=
  (contDiffOn_kj2_kepler k₂ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz
private lemma contDiffOn_kj3_conf (κ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ω (kj3 k₂ k₃) (keplerPhaseDomain κ) :=
  (contDiffOn_kj3_kepler k₂ k₃).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz

private lemma isFirstIntegral_conf_of_pb (κ k₁ k₂ k₃ k₄ : ℝ) {F : Phase3 → ℝ}
    (hcd : ContDiffOn ℝ ω F (keplerPhaseDomain κ))
    (hpb : ∀ z ∈ keplerPhaseDomain κ,
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket F (hamKMu κ k₁ k₂ k₃ k₄) z = 0) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z : keplerPhaseDomain κ ↦ F z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  rw [keplerMuPB_ham_eq κ k₁ k₂ k₃ k₄ z (diffAt_of_cd_conf hcd z.2)]; exact hpb z.1 z.2

/-- `K_{J1}` is a `κ`-independent first integral of `H_{Kμ}` on `keplerPhaseDomain κ`. -/
theorem isFirstIntegral_kj1_keplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ kj1 k₃ k₄ z.1) :=
  isFirstIntegral_conf_of_pb κ k₁ k₂ k₃ k₄ (contDiffOn_kj1_conf κ k₃ k₄)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj1_hamKMu κ k₁ k₂ k₃ k₄ hz
/-- `K_{J2}` is a `κ`-independent first integral of `H_{Kμ}` on `keplerPhaseDomain κ`. -/
theorem isFirstIntegral_kj2_keplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ kj2 k₂ k₄ z.1) :=
  isFirstIntegral_conf_of_pb κ k₁ k₂ k₃ k₄ (contDiffOn_kj2_conf κ k₂ k₄)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj2_hamKMu κ k₁ k₂ k₃ k₄ hz
/-- `K_{J3}` is a `κ`-independent first integral of `H_{Kμ}` on `keplerPhaseDomain κ`. -/
theorem isFirstIntegral_kj3_keplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ kj3 k₂ k₃ z.1) :=
  isFirstIntegral_conf_of_pb κ k₁ k₂ k₃ k₄ (contDiffOn_kj3_conf κ k₂ k₃)
    fun _ hz ↦ stdSymplecticForm_poissonBracket_kj3_hamKMu κ k₁ k₂ k₃ k₄ hz

/-- Total centrifugal angular momentum `K_{J1} + K_{J2} + K_{J3}` is a first integral of
`H_{Kμ}`. -/
theorem isFirstIntegral_kjSum_keplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄)
      (fun z ↦ kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  have hd1 := (contMDiff_on_open (contDiffOn_kj1_conf κ k₃ k₄) z).mdifferentiableAt (by simp)
  have hd2 := (contMDiff_on_open (contDiffOn_kj2_conf κ k₂ k₄) z).mdifferentiableAt (by simp)
  have hd3 := (contMDiff_on_open (contDiffOn_kj3_conf κ k₂ k₃) z).mdifferentiableAt (by simp)
  set σ := Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)
  change σ.poissonBracket (((fun y : keplerPhaseDomain κ ↦ kj1 k₃ k₄ y.1) +
    (fun y : keplerPhaseDomain κ ↦ kj2 k₂ k₄ y.1)) +
    (fun y : keplerPhaseDomain κ ↦ kj3 k₂ k₃ y.1)) (hamKMuOn κ k₁ k₂ k₃ k₄) z = 0
  rw [σ.poissonBracket_add_left (hd1.add hd2) hd3, σ.poissonBracket_add_left hd1 hd2,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj1_keplerMu κ k₁ k₂ k₃ k₄)) z,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj2_keplerMu κ k₁ k₂ k₃ k₄)) z,
    (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp (isFirstIntegral_kj3_keplerMu κ k₁ k₂ k₃ k₄)) z]
  ring

/-- Involution `{K_{J1}, K_{J2} + K_{J3}} = 0` on `keplerPhaseDomain κ`. -/
theorem poissonBracket_kj1_add_kj2_kj3_keplerMu (κ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ kj1 k₃ k₄ y.1) (fun y ↦ kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) z = 0 := by
  have heq := stdSymplecticFormOn_poissonBracket_eq (Ω := keplerPhaseDomain κ) (F := kj1 k₃ k₄)
    (G := fun y ↦ kj2 k₂ k₄ y + kj3 k₂ k₃ y) (z := z)
    (diffAt_of_cd_conf (contDiffOn_kj1_conf κ k₃ k₄) z.2)
    (diffAt_of_cd_conf ((contDiffOn_kj2_conf κ k₂ k₄).add (contDiffOn_kj3_conf κ k₂ k₃)) z.2)
  change (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
    (Set.domRestrict (keplerPhaseDomain κ) (kj1 k₃ k₄))
    (Set.domRestrict (keplerPhaseDomain κ) (fun y ↦ kj2 k₂ k₄ y + kj3 k₂ k₃ y)) z = 0
  rw [heq]
  have ho := keplerPhaseDomain_mem_octant z.2
  exact stdSymplecticForm_poissonBracket_kj1_add_kj2_kj3 k₂ k₃ k₄
    (keplerOctantDomain_coord_ne_zero ho 0) (keplerOctantDomain_coord_ne_zero ho 1)
    (keplerOctantDomain_coord_ne_zero ho 2)

/-- Involution `{K_{J1}, K_{J1} + K_{J2} + K_{J3}} = 0` on `keplerPhaseDomain κ`. -/
theorem poissonBracket_kj1_kjSum_keplerMu (κ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ kj1 k₃ k₄ y.1) (fun y ↦ kj1 k₃ k₄ y.1 + kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) z = 0 := by
  set σ := Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)
  have h1 : (fun y : keplerPhaseDomain κ ↦ kj1 k₃ k₄ y.1 + kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) =
      (fun y : keplerPhaseDomain κ ↦ kj1 k₃ k₄ y.1) +
        (fun y : keplerPhaseDomain κ ↦ kj2 k₂ k₄ y.1 + kj3 k₂ k₃ y.1) := by
    ext y; simp only [Pi.add_apply]; ring
  have hmd1 := (contMDiff_on_open (contDiffOn_kj1_conf κ k₃ k₄) z).mdifferentiableAt (by simp)
  have hmd23 := (contMDiff_on_open ((contDiffOn_kj2_conf κ k₂ k₄).add
    (contDiffOn_kj3_conf κ k₂ k₃)) z).mdifferentiableAt (by simp)
  rw [h1, σ.poissonBracket_add_right hmd1 hmd23, σ.poissonBracket_self,
    poissonBracket_kj1_add_kj2_kj3_keplerMu κ k₂ k₃ k₄ z, zero_add]

private lemma norm_smul_q0 {s : ℝ} (hs : 0 < s) : ‖s • (!₂[(1 : ℝ), 2, 2] : E3)‖ = 3 * s := by
  have hq0 : ‖(!₂[(1 : ℝ), 2, 2] : E3)‖ = 3 := by
    have hsq : ‖(!₂[(1 : ℝ), 2, 2] : E3)‖ ^ 2 = 3 ^ 2 := by
      rw [norm_sq_eq_coords]; simp; norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 2, 2] : E3)]
  rw [norm_smul, Real.norm_of_nonneg hs.le, hq0]; ring

private lemma fderiv_kj1_snd_sq0 {s : ℝ} (hs : s ≠ 0) (k₃ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj1 k₃ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(0 : ℝ), -16, 16] j) * Polynomial.X) := by
  rw [funext (kj1_eq_centrifugalAng k₃ k₄),
    fderiv_centrifugalAng_snd_ray 1 2 k₃ k₄ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj2_snd_sq0 {s : ℝ} (hs : s ≠ 0) (k₂ k₄ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj2 k₂ k₄) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(-12 : ℝ), 0, 6] j) * Polynomial.X) := by
  rw [funext (kj2_eq_centrifugalAng k₂ k₄),
    fderiv_centrifugalAng_snd_ray 0 2 k₂ k₄ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring
private lemma fderiv_kj3_snd_sq0 {s : ℝ} (hs : s ≠ 0) (k₂ k₃ t : ℝ) (j : Fin 3) :
    fderiv ℝ (kj3 k₂ k₃) (s • !₂[(1 : ℝ), 2, 2], t • !₂[(1 : ℝ), 3, 5]) (0, e3 j) =
      Polynomial.eval t (Polynomial.C (s ^ 2 * ![(-4 : ℝ), 2, 0] j) * Polynomial.X) := by
  rw [funext (kj3_eq_centrifugalAng k₂ k₃),
    fderiv_centrifugalAng_snd_ray 0 1 k₂ k₃ _ (by simp [hs]) (by simp [hs]) t j]
  match j with
  | 0 | 1 | 2 =>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, e3_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ↓reduceIte, Fin.reduceEq]; ring

/-- Base involutive triple `(H_{Kμ}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` for Liouville
integrability of `H_{Kμ}` on `keplerPhaseDomain κ`. -/
def keplerMuInvolutiveIntegrals (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) : Fin 3 → ℝ :=
  ![hamKMu κ k₁ k₂ k₃ k₄ z.1,
    kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1,
    kj1 k₃ k₄ z.1]

/-- Definitional expansion of `keplerMuInvolutiveIntegrals`. -/
theorem keplerMuInvolutiveIntegrals_def (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄ z =
      ![hamKMu κ k₁ k₂ k₃ k₄ z.1,
        kj1 k₃ k₄ z.1 + kj2 k₂ k₄ z.1 + kj3 k₂ k₃ z.1,
        kj1 k₃ k₄ z.1] := by rfl

/-- **Liouville complete integrability of `H_{Kμ}`.** For all real parameters
`κ, k₁, k₂, k₃, k₄ : ℝ`, `(H_{Kμ}, K_{J1} + K_{J2} + K_{J3}, K_{J1})` is a completely integrable
Hamiltonian system on `keplerPhaseDomain κ`. -/
theorem isIntegrableSystem_keplerMu (κ k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsIntegrableSystem
      (keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄) := by
  let F₀ : Phase3 → Fin 3 → ℝ := fun z ↦
    ![hamKMu κ k₁ k₂ k₃ k₄ z, kj1 k₃ k₄ z + kj2 k₂ k₄ z + kj3 k₂ k₃ z, kj1 k₃ k₄ z]
  have hF₀_cd : ContDiffOn ℝ ω F₀ (keplerPhaseDomain κ) := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    match i with
    | 0 => exact contDiffOn_hamKMu κ k₁ k₂ k₃ k₄
    | 1 =>
      exact ((contDiffOn_kj1_conf κ k₃ k₄).add (contDiffOn_kj2_conf κ k₂ k₄)).add
        (contDiffOn_kj3_conf κ k₂ k₃)
    | 2 => exact contDiffOn_kj1_conf κ k₃ k₄
  let s : ℝ := |κ| + 1
  have hs : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs.ne'
  let z₀ : Phase3 := (s • !₂[(1 : ℝ), 2, 2], (1 : ℝ) • !₂[(1 : ℝ), 3, 5])
  have hnorm : ‖z₀.1‖ = 3 * s := norm_smul_q0 hs
  have hκ_lt : κ < ‖z₀.1‖ := by rw [hnorm]; linarith [le_abs_self κ]
  have hz₀ : z₀ ∈ keplerPhaseDomain κ := by
    refine ⟨?_, ?_, ?_, hκ_lt⟩ <;> simp [z₀, hs_ne]
  have hq_oct : z₀ ∈ keplerConfOctant κ (fun _ ↦ true) :=
    mem_octantPhaseSet_iff.mpr ⟨fun i ↦ by
      fin_cases i
      · simp only [↓reduceIte, z₀, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, mul_one]; exact hs
      · simp only [↓reduceIte, z₀, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
      · simp only [↓reduceIte, z₀, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; positivity, hκ_lt⟩
  let w : Fin 3 → Phase3 := ![(0, e3 0), (0, e3 1), (0, e3 2)]
  have hdet_pos : Matrix.det (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) ≠ 0 := by
    have hdH := (hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz₀).differentiableAt
    have hd1 := diffAt_of_cd_conf (contDiffOn_kj1_conf κ k₃ k₄) hz₀
    have hd2 := diffAt_of_cd_conf (contDiffOn_kj2_conf κ k₂ k₄) hz₀
    have hd3 := diffAt_of_cd_conf (contDiffOn_kj3_conf κ k₂ k₃) hz₀
    have hdF : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F₀ y i) z₀ := by
      intro i; match i with
      | 0 => exact hdH | 1 => exact (hd1.fun_add hd2).fun_add hd3 | 2 => exact hd1
    have hμ_ne : keplerMu κ z₀.1 ≠ 0 :=
      div_ne_zero (keplerOctantDomain_norm_ne_zero (keplerPhaseDomain_mem_octant hz₀))
        (keplerPhaseDomain_sub_ne_zero hz₀)
    have hmat : (fun i j : Fin 3 ↦ fderiv ℝ F₀ z₀ (w j) i) =
        Matrix.of fun i j : Fin 3 ↦
          ![keplerMu κ z₀.1, s ^ 2, s ^ 2] i * (1 : Fin 3 → ℝ) j *
            (Matrix.of ![![(1 : ℝ), 3, 5], ![-16, -14, 22], ![0, -16, 16]]) i j := by
      ext i j; rw [fderiv_pi hdF, ContinuousLinearMap.pi_apply]
      have hwj : w j = (0, e3 j) := by match j with | 0 | 1 | 2 => rfl
      rw [hwj]; match i with
      | 0 =>
        change fderiv ℝ (hamKMu κ k₁ k₂ k₃ k₄) z₀ (0, e3 j) = _
        rw [(hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz₀).fderiv]
        match j with | 0 | 1 | 2 => simp [z₀]
      | 1 =>
        change fderiv ℝ (fun y ↦ kj1 k₃ k₄ y + kj2 k₂ k₄ y + kj3 k₂ k₃ y) z₀ (0, e3 j) = _
        rw [fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2, add_apply, add_apply,
          fderiv_kj1_snd_sq0 hs_ne, fderiv_kj2_snd_sq0 hs_ne, fderiv_kj3_snd_sq0 hs_ne]
        match j with | 0 | 1 | 2 => simp; ring
      | 2 =>
        change fderiv ℝ (kj1 k₃ k₄) z₀ (0, e3 j) = _
        rw [fderiv_kj1_snd_sq0 hs_ne]; match j with | 0 | 1 | 2 => simp
    rw [hmat, det_mul_row_col]
    have hdet3 : (Matrix.of ![![(1 : ℝ), 3, 5], ![-16, -14, 22], ![0, -16, 16]]).det ≠ 0 := by
      rw [Matrix.det_fin_three]; norm_num
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.one_apply, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hμ_ne (pow_ne_zero 2 hs_ne)) (pow_ne_zero 2 hs_ne))
      hdet3
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ keplerConfOctant κ b,
      Matrix.det (fun i j : Fin 3 ↦ fderiv ℝ F₀ z (w j) i) ≠ 0 := by
    refine signReflect_fderiv_det_ne_zero (Ω := keplerPhaseDomain κ) (P := fun q ↦ κ < ‖q‖)
      F₀ hF₀_cd (keplerConfOctant_subset κ)
      (fun b z hz ↦ by simpa only [signReflect_norm_fst] using (mem_octantPhaseSet_iff.mp hz).2)
      (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero) ?_ w
      (fun b col ↦ signCoord b col) ?_ (fun b col ↦ signCoord_ne_zero b col) hq_oct hdet_pos
    · intro b z r; match r with
      | 0 => simp [F₀, hamKMu_signReflect]
      | 1 => simp [F₀, kj1_eq_centrifugalAng, kj2_eq_centrifugalAng, kj3_eq_centrifugalAng,
          centrifugalAng_signReflect]
      | 2 => simp [F₀, kj1_eq_centrifugalAng, centrifugalAng_signReflect]
    · intro b col; match col with | 0 | 1 | 2 => exact signReflect_snd_e3 b _
  exact {
    contMDiff := contMDiff_on_open hF₀_cd
    poissonBracket_eq_zero := fun i j z ↦ by
      set σ := Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact σ.poissonBracket_self _ z
      | 0, 1 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr ((TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kjSum_keplerMu κ k₁ k₂ k₃ k₄)) z)
      | 0, 2 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr ((TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kj1_keplerMu κ k₁ k₂ k₃ k₄)) z)
      | 1, 0 => exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kjSum_keplerMu κ k₁ k₂ k₃ k₄)) z
      | 1, 2 =>
        rw [← σ.neg_poissonBracket]
        exact neg_eq_zero.mpr (poissonBracket_kj1_kjSum_keplerMu κ k₂ k₃ k₄ z)
      | 2, 0 => exact (TauCeti.SmoothTwoForm.isFirstIntegral_iff.mp
          (isFirstIntegral_kj1_keplerMu κ k₁ k₂ k₃ k₄)) z
      | 2, 1 => exact poissonBracket_kj1_kjSum_keplerMu κ k₂ k₃ k₄ z
    dense_setOf_isRegularPoint :=
      Dynamics.dense_setOf_isRegularPoint_of_analytic (keplerPhaseDomain κ) F₀ hF₀_cd
        (keplerMuInvolutiveIntegrals κ k₁ k₂ k₃ k₄) (fun _ ↦ rfl) w (keplerConfOctant κ)
        (isOpen_keplerConfOctant κ) (isPreconnected_keplerConfOctant κ)
        (keplerConfOctant_subset κ) (keplerPhaseDomain_subset_iUnion κ) hdet_all
    two_mul_card_eq_finrank := by simp
  }

end AngularMomentumConformal

/-! ### 3. Deformed Runge–Lenz Functions `W_a` and Coupled Brackets (Eq. (44)) -/

section DeformedRungeLenz

/-- Indexed deformed Runge–Lenz-related function
`W_a = R_a - κ (q_a / (‖q‖ - κ)) H_{K234}` (Eq. (44)). -/
def keplerW (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : ℝ :=
  keplerRL k₁ k₂ k₃ k₄ a z - κ * (z.1 a / (‖z.1‖ - κ)) * hamK234Kepler k₁ k₂ k₃ k₄ z

/-- First deformed Runge–Lenz function `W_x` (Eq. (44)). -/
def keplerWx (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := keplerW κ k₁ k₂ k₃ k₄ 0 z
/-- Second deformed Runge–Lenz function `W_y` (Eq. (44)). -/
def keplerWy (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := keplerW κ k₁ k₂ k₃ k₄ 1 z
/-- Third deformed Runge–Lenz function `W_z` (Eq. (44)). -/
def keplerWz (κ k₁ k₂ k₃ k₄ : ℝ) (z : Phase3) : ℝ := keplerW κ k₁ k₂ k₃ k₄ 2 z

/-- Gauge-shift representation `W_a = R_a + (-κ q_a / ‖q‖) H_{Kμ}` away from the origin. -/
theorem keplerW_eq_add_mul_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3} (hz : z.1 ≠ 0) :
    keplerW κ k₁ k₂ k₃ k₄ a z =
      keplerRL k₁ k₂ k₃ k₄ a z + (-κ * z.1 a / ‖z.1‖) * hamKMu κ k₁ k₂ k₃ k₄ z := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [keplerW, hamKMu, keplerMu_def]
  by_cases hd : ‖z.1‖ - κ = 0
  · simp [hd]
  · field_simp [hr, hd]; ring

/-- Expanded form `W_a = p_a (q · p) - (1 + μ(q)) q_a H_{K234} + k₁ q_a / ‖q‖` for `‖q‖ - κ ≠ 0`. -/
theorem keplerW_eq_expanded (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3} (hd : ‖z.1‖ - κ ≠ 0) :
    keplerW κ k₁ k₂ k₃ k₄ a z =
      z.2 a * keplerDot z - (1 + keplerMu κ z.1) * z.1 a * hamK234Kepler k₁ k₂ k₃ k₄ z +
        k₁ * z.1 a / ‖z.1‖ := by
  rw [keplerW, keplerRL_eq, keplerMu_def]
  field_simp [hd]; ring

/-- Euclidean limit `lim_{κ → 0} W_a = R_a` (Section 4.2). -/
theorem tendsto_keplerW_zero (k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3} (hz : z.1 ≠ 0) :
    Tendsto (fun κ ↦ keplerW κ k₁ k₂ k₃ k₄ a z) (𝓝 0) (𝓝 (keplerRL k₁ k₂ k₃ k₄ a z)) := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h1 : Tendsto (fun κ : ℝ ↦ κ * (z.1 a / (‖z.1‖ - κ)) * hamK234Kepler k₁ k₂ k₃ k₄ z)
      (𝓝 0) (𝓝 (0 * (z.1 a / (‖z.1‖ - 0)) * hamK234Kepler k₁ k₂ k₃ k₄ z)) :=
    (tendsto_id.mul (tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id)
      (by simpa using hr))).mul tendsto_const_nhds
  simpa only [keplerW, zero_mul, sub_zero] using tendsto_const_nhds.sub h1

/-- `κ`-dependent frequency factor `λ_{aμ} = (1 / q_a^2) (‖q‖ / (‖q‖ - κ))` (Section 4.2). -/
def keplerLamMu (κ : ℝ) (a : Fin 3) (z : Phase3) : ℝ :=
  keplerLam a z * keplerMu κ z.1

/-- Definitional formula for `keplerLamMu`. -/
theorem keplerLamMu_def (κ : ℝ) (a : Fin 3) (z : Phase3) :
    keplerLamMu κ a z = 1 / z.1 a ^ 2 * (‖z.1‖ / (‖z.1‖ - κ)) := by
  rw [keplerLamMu, keplerLam_def, keplerMu_def]

/-- Distinct axes have unequal frequencies `λ_{aμ} ≠ λ_{bμ}` whenever `q_a^2 ≠ q_b^2` on
`keplerPhaseDomain κ` (preventing cross-coupling of `M_{aμ}` and `M_{bμ}`, Section 4.2). -/
theorem keplerLamMu_ne_of_sq_ne (κ : ℝ) (a b : Fin 3) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) (hsq : z.1 a ^ 2 ≠ z.1 b ^ 2) :
    keplerLamMu κ a z ≠ keplerLamMu κ b z := by
  have ho := keplerPhaseDomain_mem_octant hz
  have hμ : keplerMu κ z.1 ≠ 0 :=
    div_ne_zero (keplerOctantDomain_norm_ne_zero ho) (keplerPhaseDomain_sub_ne_zero hz)
  intro heq; apply hsq
  have h1 := mul_right_cancel₀ hμ heq
  simpa only [keplerLam_def, one_div, inv_inj] using h1

/-- `keplerW κ k₁ k₂ k₃ k₄ a` is real-analytic (`C^ω`) on `keplerPhaseDomain κ`. -/
theorem contDiffOn_keplerW (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ω (keplerW κ k₁ k₂ k₃ k₄ a) (keplerPhaseDomain κ) := by
  have hqnorm : ContDiffOn ℝ ω (fun z : Phase3 ↦ ‖z.1‖) (keplerPhaseDomain κ) :=
    (contDiffOn_norm_e3 (s := {q : E3 | q ≠ 0}) fun _ hq ↦ hq).comp
      (ContinuousLinearMap.fst ℝ E3 E3).contDiff.contDiffOn
      fun _ hz ↦ keplerOctantDomain_fst_ne_zero (keplerPhaseDomain_mem_octant hz)
  exact ((contDiffOn_keplerRL k₁ k₂ k₃ k₄ a).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz).sub
    ((contDiffOn_const.mul ((contDiff_qCoord_conf a).contDiffOn.div
      (hqnorm.sub contDiffOn_const) fun _ hz ↦ keplerPhaseDomain_sub_ne_zero hz)).mul
      ((contDiffOn_hamK234Kepler k₁ k₂ k₃ k₄).mono fun _ hz ↦ keplerPhaseDomain_mem_octant hz))

/-- `keplerW κ k₁ k₂ k₃ k₄ a` transforms by `signCoord b a` under `signReflect b`. -/
theorem keplerW_signReflect (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (b : Fin 3 → Bool) (z : Phase3) :
    keplerW κ k₁ k₂ k₃ k₄ a (signReflect b z) = signCoord b a * keplerW κ k₁ k₂ k₃ k₄ a z := by
  simp only [keplerW, keplerRL_signReflect, signReflect_fst, signReflect_norm_fst,
    hamK234Kepler_signReflect]; ring

private lemma hasFDerivAt_keplerGaugeShift (κ : ℝ) (a : Fin 3) {z : Phase3} (hz : z.1 ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ -κ * y.1 a / ‖y.1‖)
      ((innerSL ℝ ((-κ / ‖z.1‖) • e3 a + (κ * z.1 a / ‖z.1‖ ^ 3) • z.1)).coprod 0) z := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hfun : (fun y : Phase3 ↦ -κ * y.1 a / ‖y.1‖) = fun y ↦ y.1 a * (-κ / ‖y.1‖) := by
    ext y; ring
  rw [hfun]
  refine ((hasFDerivAt_qCoord a z).mul (hasFDerivAt_const_div_qNorm (-κ) hz)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, inner_zero_left, add_zero, smul_eq_mul, inner_add_left, inner_smul_left,
    inner_e3_left, conj_trivial]
  field_simp [hr]; ring

/-- Position gradient of `keplerW κ k₁ k₂ k₃ k₄ a`. -/
def keplerWGradQ (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) : E3 :=
  z.2 a • z.2 + (-(1 + keplerMu κ z.1) * hamK234Kepler k₁ k₂ k₃ k₄ z + k₁ / ‖z.1‖) • e3 a +
    (-(1 + keplerMu κ z.1) * z.1 a) • keplerHamK234GradQ k₁ k₂ k₃ k₄ z +
    (-z.1 a * hamK234Kepler k₁ k₂ k₃ k₄ z) • keplerMuGradQ κ z +
    (-k₁ * z.1 a / ‖z.1‖ ^ 3) • z.1

/-- Definitional expansion of `keplerWGradQ`. -/
theorem keplerWGradQ_def (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : Phase3) :
    keplerWGradQ κ k₁ k₂ k₃ k₄ a z =
      z.2 a • z.2 + (-(1 + keplerMu κ z.1) * hamK234Kepler k₁ k₂ k₃ k₄ z + k₁ / ‖z.1‖) • e3 a +
        (-(1 + keplerMu κ z.1) * z.1 a) • keplerHamK234GradQ k₁ k₂ k₃ k₄ z +
        (-z.1 a * hamK234Kepler k₁ k₂ k₃ k₄ z) • keplerMuGradQ κ z +
        (-k₁ * z.1 a / ‖z.1‖ ^ 3) • z.1 := by rfl

/-- Momentum gradient of `keplerW κ k₁ k₂ k₃ k₄ a`. -/
def keplerWGradP (κ : ℝ) (a : Fin 3) (z : Phase3) : E3 :=
  keplerDot z • e3 a + z.2 a • z.1 + (-(1 + keplerMu κ z.1) * z.1 a) • z.2

/-- Definitional expansion of `keplerWGradP`. -/
theorem keplerWGradP_def (κ : ℝ) (a : Fin 3) (z : Phase3) :
    keplerWGradP κ a z =
      keplerDot z • e3 a + z.2 a • z.1 + (-(1 + keplerMu κ z.1) * z.1 a) • z.2 := by rfl

/-- Fréchet derivative of `keplerW κ k₁ k₂ k₃ k₄ a` at any point of `keplerPhaseDomain κ`. -/
theorem hasFDerivAt_keplerW (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) {z : Phase3}
    (hz : z ∈ keplerPhaseDomain κ) :
    HasFDerivAt (keplerW κ k₁ k₂ k₃ k₄ a)
      ((innerSL ℝ (keplerWGradQ κ k₁ k₂ k₃ k₄ a z)).coprod
        (innerSL ℝ (keplerWGradP κ a z))) z := by
  have ho := keplerPhaseDomain_mem_octant hz
  have hq := keplerOctantDomain_fst_ne_zero ho
  have hloc : keplerW κ k₁ k₂ k₃ k₄ a =ᶠ[𝓝 z] fun y ↦
      y.2 a * keplerDot y - (1 + keplerMu κ y.1) * y.1 a * hamK234Kepler k₁ k₂ k₃ k₄ y +
        y.1 a * (k₁ / ‖y.1‖) := by
    filter_upwards [(keplerPhaseDomain κ).isOpen.mem_nhds hz] with y hy
    rw [keplerW_eq_expanded κ k₁ k₂ k₃ k₄ a (keplerPhaseDomain_sub_ne_zero hy)]; ring
  have h1 := (hasFDerivAt_pCoord a z).mul (hasFDerivAt_keplerDot z)
  have hμ1 : HasFDerivAt (fun y : Phase3 ↦ 1 + keplerMu κ y.1)
      ((innerSL ℝ (keplerMuGradQ κ z)).coprod 0) z := by
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) z).fun_add (hasFDerivAt_keplerMu κ hz)
  have h2 := (hμ1.fun_mul (hasFDerivAt_qCoord a z)).fun_mul
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)
  have h3 := (hasFDerivAt_qCoord a z).fun_mul (hasFDerivAt_const_div_qNorm k₁ hq)
  refine (((h1.sub h2).add h3).congr_of_eventuallyEq hloc).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_apply, inner_zero_left, add_zero, zero_add, smul_eq_mul,
    keplerWGradQ, keplerWGradP, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Ambient coupled Poisson bracket `{W_a, H_{Kμ}} = 2 k_a λ_{aμ} ((q · p) / q_a)` via the Sundman
conformal multiplier identity (Section 4.2). -/
theorem stdSymplecticForm_poissonBracket_keplerW_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (keplerW κ k₁ k₂ k₃ k₄ a) (hamKMu κ k₁ k₂ k₃ k₄) z =
      2 * keplerCoeff k₂ k₃ k₄ a * keplerLamMu κ a z * keplerDotDiv a z := by
  have ho := keplerPhaseDomain_mem_octant hz
  have hq := keplerOctantDomain_fst_ne_zero ho
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hd : ‖z.1‖ - κ ≠ 0 := keplerPhaseDomain_sub_ne_zero hz
  have hW_eq : keplerW κ k₁ k₂ k₃ k₄ a =ᶠ[𝓝 z] fun y ↦
      keplerRL k₁ k₂ k₃ k₄ a y +
        (-κ * y.1 a / ‖y.1‖) * (keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y) := by
    filter_upwards [(keplerPhaseDomain κ).isOpen.mem_nhds hz] with y hy
    exact keplerW_eq_add_mul_hamKMu κ k₁ k₂ k₃ k₄ a
      (keplerOctantDomain_fst_ne_zero (keplerPhaseDomain_mem_octant hy))
  have hcb := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)
    (hasFDerivAt_keplerRL k₁ k₂ k₃ k₄ a ho)
    (hasFDerivAt_keplerMu κ hz)
    (hasFDerivAt_keplerGaugeShift κ a hq)
  have hpb_eq : (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (keplerW κ k₁ k₂ k₃ k₄ a) (hamKMu κ k₁ k₂ k₃ k₄) z =
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
        (fun y ↦ keplerRL k₁ k₂ k₃ k₄ a y +
          (-κ * y.1 a / ‖y.1‖) * (keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y))
        (fun y ↦ keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y) z := by
    have hHμ : HasFDerivAt (fun y ↦ keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y)
        ((innerSL ℝ (hamKMuGradQ κ k₁ k₂ k₃ k₄ z)).coprod
          (innerSL ℝ (keplerMu κ z.1 • z.2))) z := hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz
    have hW1 := hasFDerivAt_keplerW κ k₁ k₂ k₃ k₄ a hz
    have hW2 := hW1.congr_of_eventuallyEq hW_eq.symm
    rw [TauCeti.stdSymplecticForm_poissonBracket hW1 (hasFDerivAt_hamKMu κ k₁ k₂ k₃ k₄ hz),
      TauCeti.stdSymplecticForm_poissonBracket hW2 hHμ]
  rw [hpb_eq, hcb]
  have heuc := stdSymplecticForm_poissonBracket_keplerRL_ham k₁ k₂ k₃ k₄ a ho
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_keplerRL k₁ k₂ k₃ k₄ a ho)
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)] at heuc
  rw [heuc]
  have hcancel : keplerMu κ z.1 ^ 2 *
      ⟪(-κ / ‖z.1‖) • e3 a + (κ * z.1 a / ‖z.1‖ ^ 3) • z.1, z.2⟫ -
      ⟪keplerRLGradP a z, keplerMuGradQ κ z⟫ = 0 := by
    rw [keplerRLGradP_def]
    simp only [keplerMu_def, keplerMuGradQ, inner_add_left, inner_smul_left, inner_smul_right,
      inner_e3_left, conj_trivial, real_inner_self_eq_norm_sq, keplerDot_def,
      real_inner_comm z.2 z.1]
    field_simp [hr, hd]; ring
  rw [hcancel, mul_zero, add_zero, keplerLamMu]; ring

/-- Ambient coupled Poisson bracket `{(q · p) / q_a, H_{Kμ}} = -λ_{aμ} W_a` (Section 4.2). -/
theorem stdSymplecticForm_poissonBracket_keplerDotDiv_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    {z : Phase3} (hz : z ∈ keplerPhaseDomain κ) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (keplerDotDiv a) (hamKMu κ k₁ k₂ k₃ k₄) z =
      -(keplerLamMu κ a z * keplerW κ k₁ k₂ k₃ k₄ a z) := by
  have ho := keplerPhaseDomain_mem_octant hz
  have ha := keplerOctantDomain_coord_ne_zero ho a
  have hr : ‖z.1‖ ≠ 0 := keplerOctantDomain_norm_ne_zero ho
  have hd : ‖z.1‖ - κ ≠ 0 := keplerPhaseDomain_sub_ne_zero hz
  have hcb := Dynamics.stdSymplecticForm_poissonBracket_conformal_ham
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)
    (hasFDerivAt_keplerDotDiv a ha)
    (hasFDerivAt_keplerMu κ hz) (hasFDerivAt_zero_coprod z)
  have hfun : (fun y ↦ keplerDotDiv a y +
      (0 : ℝ) * (keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y)) = keplerDotDiv a := by
    ext y; ring
  change (TauCeti.stdSymplecticForm (V := E3)).poissonBracket (keplerDotDiv a)
    (fun y ↦ keplerMu κ y.1 * hamK234Kepler k₁ k₂ k₃ k₄ y) z = _
  rw [← hfun, hcb]
  have heuc := stdSymplecticForm_poissonBracket_keplerDotDiv_ham k₁ k₂ k₃ k₄ a ho
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_keplerDotDiv a ha)
    (hasFDerivAt_hamK234Kepler k₁ k₂ k₃ k₄ ho)] at heuc
  rw [heuc]
  simp only [inner_zero_left, mul_zero, zero_sub, keplerMuGradQ, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, keplerLamMu_def, keplerLam_def, keplerMu_def, keplerW]
  field_simp [ha, hr, hd]; ring

/-- Manifold coupled Poisson bracket `{W_a, H_{Kμ}} = 2 k_a λ_{aμ} ((q · p) / q_a)` on
`keplerPhaseDomain κ`. -/
theorem poissonBracket_keplerW_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerW κ k₁ k₂ k₃ k₄ a y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      2 * keplerCoeff k₂ k₃ k₄ a * keplerLamMu κ a z.1 * keplerDotDiv a z.1 := by
  rw [keplerMuPB_ham_eq κ k₁ k₂ k₃ k₄ z (hasFDerivAt_keplerW κ k₁ k₂ k₃ k₄ a z.2).differentiableAt]
  exact stdSymplecticForm_poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ a z.2

/-- Manifold coupled Poisson bracket `{(q · p) / q_a, H_{Kμ}} = -λ_{aμ} W_a` on
`keplerPhaseDomain κ`. -/
theorem poissonBracket_keplerDotDiv_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerDotDiv a y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -(keplerLamMu κ a z.1 * keplerW κ k₁ k₂ k₃ k₄ a z.1) := by
  rw [keplerMuPB_ham_eq κ k₁ k₂ k₃ k₄ z
    (hasFDerivAt_keplerDotDiv a
      (keplerOctantDomain_coord_ne_zero (keplerPhaseDomain_mem_octant z.2) a)).differentiableAt]
  exact stdSymplecticForm_poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ a z.2

/-- Explicit `x`-component bracket `{W_x, H_{Kμ}} = 2 k_2 λ_{xμ} ((q · p) / x)`. -/
theorem poissonBracket_keplerWx_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerWx κ k₁ k₂ k₃ k₄ y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      2 * k₂ * keplerLamMu κ 0 z.1 * keplerDotDiv 0 z.1 := by
  simpa only [keplerWx, keplerCoeff_zero] using poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ 0 z
/-- Explicit `y`-component bracket `{W_y, H_{Kμ}} = 2 k_3 λ_{yμ} ((q · p) / y)`. -/
theorem poissonBracket_keplerWy_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerWy κ k₁ k₂ k₃ k₄ y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      2 * k₃ * keplerLamMu κ 1 z.1 * keplerDotDiv 1 z.1 := by
  simpa only [keplerWy, keplerCoeff_one] using poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ 1 z
/-- Explicit `z`-component bracket `{W_z, H_{Kμ}} = 2 k_4 λ_{zμ} ((q · p) / z)`. -/
theorem poissonBracket_keplerWz_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerWz κ k₁ k₂ k₃ k₄ y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      2 * k₄ * keplerLamMu κ 2 z.1 * keplerDotDiv 2 z.1 := by
  simpa only [keplerWz, keplerCoeff_two] using poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ 2 z
/-- Explicit `x`-component bracket `{(q · p) / x, H_{Kμ}} = -λ_{xμ} W_x`. -/
theorem poissonBracket_keplerDotDiv_x_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerDotDiv 0 y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -(keplerLamMu κ 0 z.1 * keplerWx κ k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ 0 z
/-- Explicit `y`-component bracket `{(q · p) / y, H_{Kμ}} = -λ_{yμ} W_y`. -/
theorem poissonBracket_keplerDotDiv_y_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerDotDiv 1 y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -(keplerLamMu κ 1 z.1 * keplerWy κ k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ 1 z
/-- Explicit `z`-component bracket `{(q · p) / z, H_{Kμ}} = -λ_{zμ} W_z`. -/
theorem poissonBracket_keplerDotDiv_z_hamKMu (κ k₁ k₂ k₃ k₄ : ℝ) (z : keplerPhaseDomain κ) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).poissonBracket
      (fun y ↦ keplerDotDiv 2 y.1) (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -(keplerLamMu κ 2 z.1 * keplerWz κ k₁ k₂ k₃ k₄ z.1) :=
  poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ 2 z

/-- When `keplerCoeff k₂ k₃ k₄ a = 0` (e.g. `k₂ = 0` for `W_x`), `W_a` becomes a quadratic first
integral of `H_{Kμ}` (Section 4.2 remark). -/
theorem isFirstIntegral_keplerW_of_coeff_zero (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (h0 : keplerCoeff k₂ k₃ k₄ a = 0) :
    (Dynamics.stdSymplecticFormOn E3 (keplerPhaseDomain κ)).IsFirstIntegral
      (hamKMuOn κ k₁ k₂ k₃ k₄) (fun z ↦ keplerW κ k₁ k₂ k₃ k₄ a z.1) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]; intro z
  rw [poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ a z, h0]; ring

end DeformedRungeLenz

/-! ### 4. Proposition 7: Complex Observables `M_{aμ}` -/

section Proposition7

/-- Complex observable `M_{aμ} = W_a + i √(2 k_j) ((q · p) / q_a)` on `keplerPhaseDomain κ`
(Proposition 7). -/
def mKeplerMu (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerPhaseDomain κ) : ℂ :=
  ⟨keplerW κ k₁ k₂ k₃ k₄ a z.1, Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1⟩
/-- Real part of `mKeplerMu`. -/
@[simp] theorem mKeplerMu_re (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerPhaseDomain κ) :
    (mKeplerMu κ k₁ k₂ k₃ k₄ a z).re = keplerW κ k₁ k₂ k₃ k₄ a z.1 := by rfl
/-- Imaginary part of `mKeplerMu`. -/
@[simp] theorem mKeplerMu_im (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3) (z : keplerPhaseDomain κ) :
    (mKeplerMu κ k₁ k₂ k₃ k₄ a z).im =
      Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a z.1 := by rfl

/-- **Proposition 7 (uniform form).** For `0 ≤ keplerCoeff k₂ k₃ k₄ a`,
`{M_{aμ}, H_{Kμ}} = -i √(2 k_j) λ_{aμ} M_{aμ}`. -/
theorem prop7_complexPoissonBracket (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerPhaseDomain κ) :
    complexPoissonBracket (keplerPhaseDomain κ) (mKeplerMu κ k₁ k₂ k₃ k₄ a)
      (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLamMu κ a z.1) *
        mKeplerMu κ k₁ k₂ k₃ k₄ a z := by
  have h := complexPoissonBracket_of_pair (Ω := keplerPhaseDomain κ)
    (A := fun y : keplerPhaseDomain κ ↦ keplerW κ k₁ k₂ k₃ k₄ a y.1)
    (B := fun y : keplerPhaseDomain κ ↦ keplerDotDiv a y.1)
    (H := hamKMuOn κ k₁ k₂ k₃ k₄) (Λ := fun y : keplerPhaseDomain κ ↦ keplerLamMu κ a y.1)
    (c := 2 * keplerCoeff k₂ k₃ k₄ a) (by linarith) z
    (poissonBracket_keplerW_hamKMu κ k₁ k₂ k₃ k₄ a z)
    (poissonBracket_keplerDotDiv_hamKMu κ k₁ k₂ k₃ k₄ a z)
  rw [show mKeplerMu κ k₁ k₂ k₃ k₄ a = fun y ↦
      ⟨keplerW κ k₁ k₂ k₃ k₄ a y.1,
        Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerDotDiv a y.1⟩ from rfl, h]
  push_cast; ring

/-- **Proposition 7 (`x`-component).** For `0 ≤ k₂`,
`{M_{xμ}, H_{Kμ}} = -i √(2 k_2) λ_{xμ} M_{xμ}`. -/
theorem prop7_complexPoissonBracket_x (κ k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₂)
    (z : keplerPhaseDomain κ) :
    complexPoissonBracket (keplerPhaseDomain κ) (mKeplerMu κ k₁ k₂ k₃ k₄ 0)
      (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₂) * keplerLamMu κ 0 z.1) * mKeplerMu κ k₁ k₂ k₃ k₄ 0 z := by
  simpa only [keplerCoeff_zero] using
    prop7_complexPoissonBracket κ k₁ k₂ k₃ k₄ 0 (by simpa only [keplerCoeff_zero] using hk) z
/-- **Proposition 7 (`y`-component).** For `0 ≤ k₃`,
`{M_{yμ}, H_{Kμ}} = -i √(2 k_3) λ_{yμ} M_{yμ}`. -/
theorem prop7_complexPoissonBracket_y (κ k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₃)
    (z : keplerPhaseDomain κ) :
    complexPoissonBracket (keplerPhaseDomain κ) (mKeplerMu κ k₁ k₂ k₃ k₄ 1)
      (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₃) * keplerLamMu κ 1 z.1) * mKeplerMu κ k₁ k₂ k₃ k₄ 1 z := by
  simpa only [keplerCoeff_one] using
    prop7_complexPoissonBracket κ k₁ k₂ k₃ k₄ 1 (by simpa only [keplerCoeff_one] using hk) z
/-- **Proposition 7 (`z`-component).** For `0 ≤ k₄`,
`{M_{zμ}, H_{Kμ}} = -i √(2 k_4) λ_{zμ} M_{zμ}`. -/
theorem prop7_complexPoissonBracket_z (κ k₁ k₂ k₃ k₄ : ℝ) (hk : 0 ≤ k₄)
    (z : keplerPhaseDomain κ) :
    complexPoissonBracket (keplerPhaseDomain κ) (mKeplerMu κ k₁ k₂ k₃ k₄ 2)
      (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -Complex.I * ↑(Real.sqrt (2 * k₄) * keplerLamMu κ 2 z.1) * mKeplerMu κ k₁ k₂ k₃ k₄ 2 z := by
  simpa only [keplerCoeff_two] using
    prop7_complexPoissonBracket κ k₁ k₂ k₃ k₄ 2 (by simpa only [keplerCoeff_two] using hk) z

/-- Corollary of Proposition 7: `{M_{aμ} M_{aμ}^*, H_{Kμ}} = 0` for `0 ≤ keplerCoeff k₂ k₃ k₄ a`. -/
theorem prop7_complexPoissonBracket_mul_conj_zero (κ k₁ k₂ k₃ k₄ : ℝ) (a : Fin 3)
    (hk : 0 ≤ keplerCoeff k₂ k₃ k₄ a) (z : keplerPhaseDomain κ) :
    complexPoissonBracket (keplerPhaseDomain κ)
      (fun y ↦ mKeplerMu κ k₁ k₂ k₃ k₄ a y * star (mKeplerMu κ k₁ k₂ k₃ k₄ a y))
      (hamKMuOn κ k₁ k₂ k₃ k₄) z = 0 := by
  have hre : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : keplerPhaseDomain κ ↦ (mKeplerMu κ k₁ k₂ k₃ k₄ a y).re) z :=
    (contMDiff_on_open (contDiffOn_keplerW κ k₁ k₂ k₃ k₄ a) z).mdifferentiableAt (by simp)
  have him : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ)
      (fun y : keplerPhaseDomain κ ↦ (mKeplerMu κ k₁ k₂ k₃ k₄ a y).im) z :=
    (contMDiff_on_open (contDiffOn_const.mul ((contDiffOn_keplerDotDiv a).mono
      fun _ hz ↦ keplerPhaseDomain_mem_octant hz)) z).mdifferentiableAt (by simp)
  have hM : complexPoissonBracket (keplerPhaseDomain κ) (mKeplerMu κ k₁ k₂ k₃ k₄ a)
      (hamKMuOn κ k₁ k₂ k₃ k₄) z =
      -(Complex.I * ↑(Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLamMu κ a z.1) *
        mKeplerMu κ k₁ k₂ k₃ k₄ a z) := by
    rw [prop7_complexPoissonBracket κ k₁ k₂ k₃ k₄ a hk z]; ring
  exact complexPoissonBracket_mul_conj_zero
    (α := fun y : keplerPhaseDomain κ ↦
      Real.sqrt (2 * keplerCoeff k₂ k₃ k₄ a) * keplerLamMu κ a y.1)
    z hre him hre him hM hM

end Proposition7

end Papers.arxiv_2109_04937

end
