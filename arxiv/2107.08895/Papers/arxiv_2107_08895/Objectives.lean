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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_08895.Existence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field

/-!
# Actuator Objective Functions and Appendix A Spring Equivalence (Section 4 & Appendix A)

Formalizes Section 4 and Appendix A of Akerson--Bourdin--Bhattacharya (`responsive.tex:506-597`,
`829-858`) under standard Lean axioms:

1. **General workpiece objective (`eq:workpiece_gen`, Section 4.1)**: `workpieceObjective` and
   `workpieceObar`, its derivative `(C₁ - C₀)` at `κ = 0` (`hasDerivAt_workpieceObjective_zero`),
   its large-stiffness limit `C₁ / C₀` (`tendsto_workpieceObjective_atTop`), and existence of an
   optimal regularized design (`exists_isMinOn_regWorkpieceObjective`).
2. **Work of actuation (`eq:workobj`, `eq:workobjv`, `eq:v`, Section 4.2)**: `workOfActuation`,
   spontaneous-strain displacement `weightedSpontDisp` / `regSpontDisp` / `unregSpontDisp`,
   superposition `u₁ = u_s + v` when `C_r(0) = C_r(1)`, equivalence `𝒞(0) - 𝒞(1) = -ℓ_f(v)`, and
   existence (`exists_isMinOn_regWorkOfActuation`, `exists_isMinOn_regNegWorkOfActuation`).
3. **Blocking load (`eq:c10f`, Section 4.3)**: traction linearity, zero-compliance blocking load
   equivalence `𝒞_α(Φ, 1) = 0 ↔ α = 1 - 𝒞₁(1) / 𝒞₁(0)`, ratio-to-work identity, equivalence
   of work and blocking load objectives when `ℂ_s = ℂ_r`, uniform positivity lower bound on
   unstimulated compliance when `f|_{U₀} ≠ 0`, and existence (`exists_isMinOn_regBlockingRatio`).
4. **Appendix A (`ap:workpiece`, lines 829--858)**: spring-load equilibrium equivalence
   `f₀ = 1 - (κ 𝒞₁(1) + 1) / (κ 𝒞₁(0) + 1)` with the repaired `+ 1` term (the `- 1` sign typo
   in printed eqs. (91) and (92), `responsive.tex:847-853`, is refuted in `Errata.lean`), and
   maximization equivalence `isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective`.

## Main declarations

* `Papers.«arxiv-2107.08895».workpieceObjective`, `Papers.«arxiv-2107.08895».workpieceObar`,
  `Papers.«arxiv-2107.08895».hasDerivAt_workpieceObjective_zero`,
  `Papers.«arxiv-2107.08895».tendsto_workpieceObjective_atTop`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_regWorkpieceObjective`.
* `Papers.«arxiv-2107.08895».workOfActuation`,
  `Papers.«arxiv-2107.08895».weightedSpontDisp`, `Papers.«arxiv-2107.08895».regSpontDisp`,
  `Papers.«arxiv-2107.08895».unregSpontDisp`,
  `Papers.«arxiv-2107.08895».weightedWorkOfActuation_eq_neg_traction`,
  `Papers.«arxiv-2107.08895».regWorkOfActuation_eq_neg_traction`,
  `Papers.«arxiv-2107.08895».unregWorkOfActuation_eq_neg_traction`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_regWorkOfActuation`.
* `Papers.«arxiv-2107.08895».weightedScaledCompliance`,
  `Papers.«arxiv-2107.08895».regScaledCompliance`,
  `Papers.«arxiv-2107.08895».unregScaledCompliance`,
  `Papers.«arxiv-2107.08895».regScaledCompliance_eq_zero_iff`,
  `Papers.«arxiv-2107.08895».unregScaledCompliance_eq_zero_iff`,
  `Papers.«arxiv-2107.08895».regCompliance_unstimulated_indep_of_eq`,
  `Papers.«arxiv-2107.08895».exists_pos_le_regCompliance_of_traction_ne_zero`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_regBlockingRatio`.
* `Papers.«arxiv-2107.08895».IsSpringEquilibrium`,
  `Papers.«arxiv-2107.08895».isSpringEquilibrium_iff`,
  `Papers.«arxiv-2107.08895».springForce_eq_repaired_workpiece`,
  `Papers.«arxiv-2107.08895».isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective`,
  `Papers.«arxiv-2107.08895».exists_isMaxOn_regSpringForce`.

## Source correspondence

* `responsive.tex`, Section 4 (`eq:workpiece_gen`, `eq:workobj`,
  `eq:workobjv`, `eq:v`, `eq:c10f`, lines 506--597) and Appendix A (`ap:workpiece`, lines
  829--858).
* Appendix A eqs. (91) and (92) (`responsive.tex:847-853`): the trailing `- 1` in the printed
  algebraic rearrangement should be `+ 1` (`springForce_eq_repaired_workpiece`, counterexample in
  `Errata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. General Workpiece Objective (`eq:workpiece_gen`, Section 4.1) -/

section WorkpieceObjective

/-- General workpiece objective `(κ C₁ + 1) / (κ C₀ + 1)` in terms of unstimulated compliance `C₀`
and stimulated compliance `C₁` (`eq:workpiece_gen`, `responsive.tex:512`). -/
def workpieceObjective (κ C₀ C₁ : ℝ) : ℝ := (κ * C₁ + 1) / (κ * C₀ + 1)

theorem workpieceObjective_def (κ C₀ C₁ : ℝ) :
    workpieceObjective κ C₀ C₁ = (κ * C₁ + 1) / (κ * C₀ + 1) := by rfl

/-- Two-argument form `(c₀, c₁) ↦ (κ c₁ + 1) / (κ c₀ + 1)` compatible with `regObjective`. -/
def workpieceObar (κ : ℝ) (c : ℝ × ℝ) : ℝ := workpieceObjective κ c.1 c.2

theorem workpieceObar_def (κ : ℝ) (c : ℝ × ℝ) :
    workpieceObar κ c = workpieceObjective κ c.1 c.2 := by rfl

@[simp]
theorem workpieceObar_apply (κ c₀ c₁ : ℝ) :
    workpieceObar κ (c₀, c₁) = (κ * c₁ + 1) / (κ * c₀ + 1) := by rfl

@[simp]
theorem workpieceObjective_zero (C₀ C₁ : ℝ) : workpieceObjective 0 C₀ C₁ = 1 := by
  simp [workpieceObjective]

/-- Small-`κ` first-order expansion of `workpieceObjective` at `κ = 0`: derivative equals
`C₁ - C₀` (`responsive.tex:519`). -/
theorem hasDerivAt_workpieceObjective_zero (C₀ C₁ : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ workpieceObjective κ C₀ C₁) (C₁ - C₀) 0 := by
  have hnum : HasDerivAt (fun κ : ℝ ↦ κ * C₁ + 1) C₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const C₁).add_const (1 : ℝ)
  have hden : HasDerivAt (fun κ : ℝ ↦ κ * C₀ + 1) C₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const C₀).add_const (1 : ℝ)
  have hq := hnum.fun_div hden (by norm_num)
  simpa [workpieceObjective] using hq

/-- Large-`κ` limit `lim_{κ → +∞} (κ C₁ + 1) / (κ C₀ + 1) = C₁ / C₀` when `C₀ ≠ 0`
(`responsive.tex:525`). -/
theorem tendsto_workpieceObjective_atTop {C₀ : ℝ} (hC₀ : C₀ ≠ 0) (C₁ : ℝ) :
    Tendsto (fun κ : ℝ ↦ workpieceObjective κ C₀ C₁) atTop (𝓝 (C₁ / C₀)) := by
  have hrew : ∀ᶠ κ : ℝ in atTop,
      workpieceObjective κ C₀ C₁ = (C₁ + κ⁻¹) / (C₀ + κ⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    rw [workpieceObjective_def]
    field_simp [hκ.ne']
  have hinv : Tendsto (fun κ : ℝ ↦ κ⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun κ : ℝ ↦ C₁ + κ⁻¹) atTop (𝓝 C₁) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hden : Tendsto (fun κ : ℝ ↦ C₀ + κ⁻¹) atTop (𝓝 C₀) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  exact (hnum.div hden hC₀).congr' (hrew.mono fun _ h ↦ h.symm)

/-- For `κ ≥ 0`, `workpieceObar κ` is continuous on `[0, ∞) × ℝ` since `κ c₀ + 1 ≥ 1 > 0`. -/
theorem continuousOn_workpieceObar {κ : ℝ} (hκ : 0 ≤ κ) :
    ContinuousOn (workpieceObar κ) (Ici (0 : ℝ) ×ˢ univ) := by
  have hnum : Continuous fun c : ℝ × ℝ ↦ κ * c.2 + 1 :=
    (continuous_const.mul continuous_snd).add continuous_const
  have hden : Continuous fun c : ℝ × ℝ ↦ κ * c.1 + 1 :=
    (continuous_const.mul continuous_fst).add continuous_const
  refine hnum.continuousOn.div₀ hden.continuousOn fun c hc ↦ ?_
  have hc0 : 0 ≤ c.1 := hc.1
  have hpos : 0 < κ * c.1 + 1 := by nlinarith
  exact hpos.ne'

/-- Existence of an optimal regularized design for the general workpiece objective (`thm:ext`
applied to `eq:workpiece_gen`, `responsive.tex:514-515`) when `u₀ = 0`, `ε*(0) = 0`, `κ ≥ 0`. -/
theorem exists_isMinOn_regWorkpieceObjective {d : ℕ} (D : ElasticDomain d) (F : FilterKernel d)
    {p κ Vr : ℝ} (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hVr : 0 ≤ Vr)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn (regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 (workpieceObar κ))
        (admissibleDesignSet D Vr) φBar ∧
      workpieceObjective κ
          (regCompliance D F hp C_s C_r₁ 0 f 0 ((mem_admissibleDesignSet_iff D).mp hφBar).1)
          (regCompliance D F hp C_s C_r₂ epsStar₂ f 0
            ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 (workpieceObar κ)) ''
          admissibleDesignSet D Vr) := by
  refine exists_isMinOn_regObjective_of_continuousOn D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 hVr
    (K := Ici (0 : ℝ) ×ˢ univ) (fun φ hφ ↦ ⟨?_, mem_univ _⟩) (continuousOn_workpieceObar hκ)
  have hmem := ((mem_admissibleDesignSet_iff D).mp hφ).1
  have hb := simpWeight_bounds D F hp hmem
  rw [regCompliance_def, regEquilibrium_def, ← weightedCompliance_def]
  exact (weightedCompliance_bounds_of_zero D C_s C_r₁
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable
    (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) f).2.1

end WorkpieceObjective

/-! ### 2. Work of Actuation and Spontaneous-Strain Superposition (`eq:workobj`, `eq:v`) -/

section WorkOfActuation

/-- Work of actuation objective `𝒞(0) - 𝒞(1)` (`eq:workobj`, `responsive.tex:537`). -/
def workOfActuation (C₀ C₁ : ℝ) : ℝ := C₀ - C₁

theorem workOfActuation_def (C₀ C₁ : ℝ) : workOfActuation C₀ C₁ = C₀ - C₁ := by rfl

/-- Signed actuation-displacement pairing `𝒞(1) - 𝒞(0) = ∫ f · v ds` appearing in the small-`κ`
workpiece expansion (`responsive.tex:519,555`). -/
def negWorkOfActuation (C₀ C₁ : ℝ) : ℝ := C₁ - C₀

theorem negWorkOfActuation_def (C₀ C₁ : ℝ) : negWorkOfActuation C₀ C₁ = C₁ - C₀ := by rfl

theorem negWorkOfActuation_eq_neg (C₀ C₁ : ℝ) :
    negWorkOfActuation C₀ C₁ = -workOfActuation C₀ C₁ := by
  rw [negWorkOfActuation_def, workOfActuation_def]; ring

variable {d : ℕ} (D : ElasticDomain d)

/-- Spontaneous-strain induced displacement `v ∈ U₀` solving `eq:v` (`responsive.tex:546-552`)
for general phase weights `(ws, wr)`: `u_bc = 0`, zero traction, spontaneous strain `epsStar`. -/
def weightedSpontDisp (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) : TauCeti.PDE.SobolevH1Vec D.dom :=
  weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
    epsStar 0 0

theorem weightedSpontDisp_def (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) :
    weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar =
      weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar 0 0 := by rfl

theorem weightedSpontDisp_spec (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) :
    let v := weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge epsStar
    v ∈ D.testSubmodule ∧
      ∀ w : D.TestSpace,
        weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd v
            (w : TauCeti.PDE.SobolevH1Vec D.dom) =
          weightedHookePairing C_r.tensor wr epsStar
            (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)) := by
  have hs := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar 0 0
  refine ⟨by simpa only [weightedSpontDisp_def, ElasticDomain.inAdmissibleDisp_iff, sub_zero]
      using hs.1, fun w ↦ ?_⟩
  have hw := hs.2 w
  rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
    weightedPrestressRhs_apply] at hw
  have htr0 : D.tractionFunctional (0 : D.TractionSpace) (w : TauCeti.PDE.SobolevH1Vec D.dom) =
      0 := by
    simp [ElasticDomain.tractionFunctional_apply, inner_zero_left]
  rw [htr0, sub_zero, sub_eq_zero] at hw
  rw [weightedSpontDisp_def]
  exact hw

/-- SIMP-regularized spontaneous-strain displacement `v ∈ U₀` (`eq:v`). -/
def regSpontDisp (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    TauCeti.PDE.SobolevH1Vec D.dom :=
  regEquilibrium D F hp C_s C_r epsStar 0 0 hφ

theorem regSpontDisp_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    regSpontDisp D F hp C_s C_r epsStar hφ = regEquilibrium D F hp C_s C_r epsStar 0 0 hφ := by
  rfl

/-- Unregularized binary spontaneous-strain displacement `v ∈ U₀` (`eq:v`, `responsive.tex:546`).
-/
def unregSpontDisp (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    TauCeti.PDE.SobolevH1Vec D.dom :=
  unregEquilibrium D C_s C_r epsStar 0 0 hΦ

theorem unregSpontDisp_def (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    unregSpontDisp D C_s C_r epsStar hΦ = unregEquilibrium D C_s C_r epsStar 0 0 hΦ := by rfl

private lemma weightedHookePairing_zero_left_mem (C : Elasticity.FourthOrderTensor (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (B : L2TensorField D.dom) :
    weightedHookePairing C w 0 B = 0 := by
  rw [weightedHookePairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ i j : Fin d, ((0 : L2TensorField D.dom) i j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] 0 := fun i j ↦
    Lp.coeFn_zero ℝ 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))
  filter_upwards [ae_all_iff.mpr fun q : Fin d × Fin d ↦ h0 q.1 q.2] with x hx
  have hat : (0 : L2TensorField D.dom).atPoint x = 0 := by
    ext i j
    simpa only [L2TensorField.atPoint_apply, Matrix.zero_apply, Pi.zero_apply] using hx (i, j)
  rw [hat, Elasticity.applyMatrix_zero_right, inner_zero_left, mul_zero, Pi.zero_apply]

/-- Linear superposition for fixed modulus `C_r`: the stimulated equilibrium displacement splits as
`u_{f, S=1} = u_{f, S=0} + v`, where `v` solves `eq:v`. -/
theorem weightedEquilibrium_eq_add_spontDisp (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar f u₀ =
      weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
          0 f u₀ +
        weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
          epsStar := by
  symm
  have hu0_spec := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge 0 f u₀
  have hv_spec := weightedSpontDisp_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar
  let u_s := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge 0 f u₀
  let v := weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar
  refine weightedEquilibrium_unique D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀ ?_ ?_
  · rw [ElasticDomain.inAdmissibleDisp_iff]
    have hadm : u_s - u₀ ∈ D.testSubmodule :=
      (ElasticDomain.inAdmissibleDisp_iff D u₀ u_s).mp hu0_spec.1
    have heq : u_s + v - u₀ = (u_s - u₀) + v := by abel
    rw [heq]
    exact D.testSubmodule.add_mem hadm hv_spec.1
  · intro w
    rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
      weightedPrestressRhs_apply]
    have hlin := DFunLike.congr_fun
      (map_add (weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd) u_s v)
      (w : TauCeti.PDE.SobolevH1Vec D.dom)
    rw [add_apply] at hlin
    have hw0 := hu0_spec.2 w
    rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
      weightedPrestressRhs_apply, weightedHookePairing_zero_left_mem] at hw0
    have hwv := hv_spec.2 w
    linarith only [hlin, hw0, hwv]

/-- Work of actuation identity `𝒞(0) - 𝒞(1) = -ℓ_f(v)` for general weighted elasticity
(`eq:workobj`, `eq:workobjv`). -/
theorem weightedWorkOfActuation_eq_neg_traction (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    workOfActuation
        (weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge 0 f u₀)
        (weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge epsStar f u₀) =
      -D.tractionFunctional f (weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        hws_nn hwr_nn hc₀ hsum_ge epsStar) := by
  rw [workOfActuation_def, weightedCompliance_def, weightedCompliance_def,
    weightedEquilibrium_eq_add_spontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀,
    map_add]
  ring

/-- Regularized SIMP work of actuation identity `𝒞(φ, 0) - 𝒞(φ, 1) = -ℓ_f(v)`
(`eq:workobj`, `eq:workobjv`). -/
theorem regWorkOfActuation_eq_neg_traction (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    workOfActuation (regCompliance D F hp C_s C_r 0 f u₀ hφ)
        (regCompliance D F hp C_s C_r epsStar f u₀ hφ) =
      -D.tractionFunctional f (regSpontDisp D F hp C_s C_r epsStar hφ) := by
  have hb := simpWeight_bounds D F hp hφ
  simp_rw [regCompliance_def, regSpontDisp_def, regEquilibrium_def, ← weightedCompliance_def,
    ← weightedSpontDisp_def]
  exact weightedWorkOfActuation_eq_neg_traction D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1) zero_lt_one
    (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀

/-- Unregularized binary work of actuation identity `𝒞(Φ, 0) - 𝒞(Φ, 1) = -ℓ_f(v)`
(`eq:workobj`, `eq:workobjv`, `responsive.tex:537-543`). -/
theorem unregWorkOfActuation_eq_neg_traction (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    workOfActuation (unregCompliance D C_s C_r 0 f u₀ hΦ)
        (unregCompliance D C_s C_r epsStar f u₀ hΦ) =
      -D.tractionFunctional f (unregSpontDisp D C_s C_r epsStar hΦ) := by
  have hb := binary_weight_hypotheses D hΦ
  simp_rw [unregCompliance_def, unregSpontDisp_def, unregEquilibrium_def,
    ← weightedCompliance_def, ← weightedSpontDisp_def]
  exact weightedWorkOfActuation_eq_neg_traction D C_s C_r
    (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
    (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
    epsStar f u₀

/-- Existence of an optimal regularized design minimizing `𝒞(φ, 0) - 𝒞(φ, 1)` (`thm:ext`
applied to `workOfActuation`). -/
theorem exists_isMinOn_regWorkOfActuation (F : FilterKernel d) {p Vr : ℝ} (hp : 0 ≤ p)
    (hVr : 0 ≤ Vr) (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn
        (regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀ fun c ↦ workOfActuation c.1 c.2)
        (admissibleDesignSet D Vr) φBar ∧
      workOfActuation
          (regCompliance D F hp C_s C_r₁ 0 f u₀ ((mem_admissibleDesignSet_iff D).mp hφBar).1)
          (regCompliance D F hp C_s C_r₂ epsStar₂ f u₀
            ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀
            fun c ↦ workOfActuation c.1 c.2) '' admissibleDesignSet D Vr) :=
  exists_isMinOn_regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀ hVr
    (continuous_fst.sub continuous_snd)

/-- Existence of an optimal regularized design minimizing `𝒞(φ, 1) - 𝒞(φ, 0) = ∫ f · v ds`
(maximizing actuation work `-∫ f · v ds`, `responsive.tex:555`). -/
theorem exists_isMinOn_regNegWorkOfActuation (F : FilterKernel d) {p Vr : ℝ} (hp : 0 ≤ p)
    (hVr : 0 ≤ Vr) (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn
        (regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀
          fun c ↦ negWorkOfActuation c.1 c.2)
        (admissibleDesignSet D Vr) φBar ∧
      negWorkOfActuation
          (regCompliance D F hp C_s C_r₁ 0 f u₀ ((mem_admissibleDesignSet_iff D).mp hφBar).1)
          (regCompliance D F hp C_s C_r₂ epsStar₂ f u₀
            ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀
            fun c ↦ negWorkOfActuation c.1 c.2) '' admissibleDesignSet D Vr) :=
  exists_isMinOn_regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f u₀ u₀ hVr
    (continuous_snd.sub continuous_fst)

end WorkOfActuation

/-! ### 3. Blocking Load, Compliance Ratio, and `ℂ_s = ℂ_r` Equivalence (`eq:c10f`) -/

section BlockingLoad

variable {d : ℕ} (D : ElasticDomain d)

private lemma traction_smul_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] E) (α : ℝ) (f : E) (w : F) :
    ((innerSL ℝ (α • f)).comp T) w = α * ((innerSL ℝ f).comp T) w := by
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left]

private lemma bilin_smul_sub_eq_zero_obj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (T₁ T₂ : StrongDual ℝ E) (α : ℝ) (u v : E)
    (h1 : B u v - T₁ v = 0) (hT : T₂ v = α * T₁ v) :
    B (α • u) v - T₂ v = 0 := by
  rw [map_smul, smul_apply, smul_eq_mul, hT, ← mul_sub, show B u v - T₁ v = 0 from h1, mul_zero]

private lemma weightedEquilibrium_smul_traction_aux (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (α : ℝ) (fBar : D.TractionSpace) (u : TauCeti.PDE.SobolevH1Vec D.dom)
    (hu_adm : D.InAdmissibleDisp 0 u)
    (hu_weak : ∀ w : D.TestSpace,
      weightedWeakForm D C_s C_r ws wr 0 fBar u (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        0 (α • fBar) 0 =
      α • u := by
  symm
  refine weightedEquilibrium_unique D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge 0 (α • fBar) 0 ?_ ?_
  · rw [ElasticDomain.inAdmissibleDisp_iff, sub_zero]
    exact D.testSubmodule.smul_mem α
      (by simpa only [ElasticDomain.inAdmissibleDisp_iff, sub_zero] using hu_adm)
  · intro w
    have hpr : weightedPrestressRhs D C_r hwr_meas hK hwr_bdd 0
        (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
      rw [weightedPrestressRhs_apply]
      exact weightedHookePairing_zero_left_mem D C_r.tensor wr _
    have hw : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          u (w : TauCeti.PDE.SobolevH1Vec D.dom) -
        D.tractionFunctional fBar (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
      have h1 := weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        0 fBar u (w : TauCeti.PDE.SobolevH1Vec D.dom)
      linarith only [hu_weak w, h1, hpr]
    have htr : D.tractionFunctional (α • fBar) (w : TauCeti.PDE.SobolevH1Vec D.dom) =
        α * D.tractionFunctional fBar (w : TauCeti.PDE.SobolevH1Vec D.dom) := by
      rw [ElasticDomain.tractionFunctional_def, ElasticDomain.tractionFunctional_def]
      exact traction_smul_aux
        (TauCeti.PDE.vecPartialBoundaryTraceL D.hd D.hLip D.tractionBdry) α fBar
        (w : TauCeti.PDE.SobolevH1Vec D.dom)
    have h2 := weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      0 (α • fBar) (α • u) (w : TauCeti.PDE.SobolevH1Vec D.dom)
    have hB := bilin_smul_sub_eq_zero_obj
      (weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd)
      (D.tractionFunctional fBar) (D.tractionFunctional (α • fBar)) α u
      (w : TauCeti.PDE.SobolevH1Vec D.dom) hw htr
    linarith only [h2, hpr, hB]

/-- Linearity in traction when `u₀ = 0` and `ε* = 0`: `u_{α fBar, 0} = α • u_{fBar, 0}`
(`responsive.tex:571`). -/
theorem weightedEquilibrium_smul_traction (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (α : ℝ) (fBar : D.TractionSpace) :
    weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        0 (α • fBar) 0 =
      α • weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        hc₀ hsum_ge 0 fBar 0 :=
  have hspec := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge 0 fBar 0
  weightedEquilibrium_smul_traction_aux D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge α fBar _ hspec.1 hspec.2

/-- Actuated displacement under scaled traction `α • fBar` and homogeneous Dirichlet data `u₀ = 0`:
`u_{α fBar, 1} = α • u_{fBar, 0} + v`. -/
theorem weightedEquilibrium_scaled_actuated (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace) :
    weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar (α • fBar) 0 =
      α • weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge 0 fBar 0 +
        weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
          epsStar := by
  rw [weightedEquilibrium_eq_add_spontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar (α • fBar) 0,
    weightedEquilibrium_smul_traction D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge α fBar]

/-- Scaled-profile compliance `𝒞_α(1) = ∫ fBar · u_{α fBar, 1} ds` (`responsive.tex:566`). -/
def weightedScaledCompliance (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace) : ℝ :=
  D.tractionFunctional fBar
    (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
      epsStar (α • fBar) 0)

theorem weightedScaledCompliance_def (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace) :
    weightedScaledCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        hc₀ hsum_ge epsStar α fBar =
      D.tractionFunctional fBar
        (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge epsStar (α • fBar) 0) := by rfl

/-- Regularized SIMP scaled-profile compliance `𝒞_α(φ, 1)`. -/
def regScaledCompliance (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) : ℝ :=
  D.tractionFunctional fBar (regEquilibrium D F hp C_s C_r epsStar (α • fBar) 0 hφ)

/-- Unregularized binary scaled-profile compliance `𝒞_α(Φ, 1)` (`responsive.tex:566`). -/
def unregScaledCompliance (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (α : ℝ) (fBar : D.TractionSpace) {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) : ℝ :=
  D.tractionFunctional fBar (unregEquilibrium D C_s C_r epsStar (α • fBar) 0 hΦ)

/-- Decomposition `𝒞_α(1) = α * 𝒞₁(0) + ℓ_{fBar}(v)` (`eq:c10f`, `responsive.tex:570-578`). -/
theorem weightedScaledCompliance_eq (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace) :
    weightedScaledCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        hc₀ hsum_ge epsStar α fBar =
      α * weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge 0 fBar 0 +
        D.tractionFunctional fBar (weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          hws_nn hwr_nn hc₀ hsum_ge epsStar) := by
  rw [weightedScaledCompliance_def,
    weightedEquilibrium_scaled_actuated D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar α fBar,
    map_add, map_smul, smul_eq_mul, weightedCompliance_def]

/-- Exact blocking load characterization (`responsive.tex:578-584`): when `𝒞₁(0) ≠ 0`,
`𝒞_α(1) = 0 ↔ α = 1 - 𝒞₁(1) / 𝒞₁(0)`. -/
theorem weightedScaledCompliance_eq_zero_iff (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace)
    (hc0_ne : weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge 0 fBar 0 ≠ 0) :
    weightedScaledCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        hc₀ hsum_ge epsStar α fBar = 0 ↔
      α = 1 - weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
            hc₀ hsum_ge epsStar fBar 0 /
          weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
            hc₀ hsum_ge 0 fBar 0 := by
  have hw := weightedWorkOfActuation_eq_neg_traction D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar fBar 0
  rw [workOfActuation_def] at hw
  rw [weightedScaledCompliance_eq]
  have htr : D.tractionFunctional fBar (weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas
      hwr_bdd hws_nn hwr_nn hc₀ hsum_ge epsStar) =
      weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀
        hsum_ge epsStar fBar 0 -
      weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀
        hsum_ge 0 fBar 0 := by linarith only [hw]
  rw [htr]
  constructor
  · intro h0
    field_simp [hc0_ne]
    linarith only [h0]
  · intro ha
    rw [ha]
    field_simp [hc0_ne]
    ring

/-- Blocking load equivalence for regularized SIMP designs:
`𝒞_α(φ, 1) = 0 ↔ α = 1 - 𝒞(φ, 1) / 𝒞(φ, 0)`. -/
theorem regScaledCompliance_eq_zero_iff (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (α : ℝ)
    (fBar : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hc0_ne : regCompliance D F hp C_s C_r 0 fBar 0 hφ ≠ 0) :
    regScaledCompliance D F hp C_s C_r epsStar α fBar hφ = 0 ↔
      α = 1 - regCompliance D F hp C_s C_r epsStar fBar 0 hφ /
        regCompliance D F hp C_s C_r 0 fBar 0 hφ := by
  have hb := simpWeight_bounds D F hp hφ
  simp_rw [regCompliance_def, regEquilibrium_def, ← weightedCompliance_def] at hc0_ne
  simp_rw [regScaledCompliance, regCompliance_def, regEquilibrium_def,
    ← weightedScaledCompliance_def, ← weightedCompliance_def]
  exact weightedScaledCompliance_eq_zero_iff D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1) zero_lt_one
    (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar α fBar hc0_ne

/-- Blocking load equivalence for unregularized binary designs (`responsive.tex:578-584`). -/
theorem unregScaledCompliance_eq_zero_iff (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (α : ℝ) (fBar : D.TractionSpace)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1)
    (hc0_ne : unregCompliance D C_s C_r 0 fBar 0 hΦ ≠ 0) :
    unregScaledCompliance D C_s C_r epsStar α fBar hΦ = 0 ↔
      α = 1 - unregCompliance D C_s C_r epsStar fBar 0 hΦ /
        unregCompliance D C_s C_r 0 fBar 0 hΦ := by
  have hb := binary_weight_hypotheses D hΦ
  simp_rw [unregCompliance_def, unregEquilibrium_def, ← weightedCompliance_def] at hc0_ne
  simp_rw [unregScaledCompliance, unregCompliance_def, unregEquilibrium_def,
    ← weightedScaledCompliance_def, ← weightedCompliance_def]
  exact weightedScaledCompliance_eq_zero_iff D C_s C_r
    (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
    (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
    epsStar α fBar hc0_ne

/-- Ratio-to-work identity `𝒞₁(1) / 𝒞₁(0) = 1 + ℓ_{fBar}(v) / 𝒞₁(0)` (`responsive.tex:594`). -/
theorem weightedComplianceRatio_eq_one_add (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace)
    (hc0_ne : weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge 0 fBar 0 ≠ 0) :
    weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
          epsStar fBar 0 /
        weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
          0 fBar 0 =
      1 + D.tractionFunctional fBar (weightedSpontDisp D C_s C_r hws_meas hK hws_bdd hwr_meas
            hwr_bdd hws_nn hwr_nn hc₀ hsum_ge epsStar) /
          weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀
            hsum_ge 0 fBar 0 := by
  have hw := weightedWorkOfActuation_eq_neg_traction D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar fBar 0
  rw [workOfActuation_def] at hw
  field_simp [hc0_ne]
  linarith only [hw]

private lemma weightedWeakForm_eq_of_sum_one (C : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ}
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hsum_one : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), ws x + wr x = 1)
    (f : D.TractionSpace) (u : TauCeti.PDE.SobolevH1Vec D.dom) (w : D.TestSpace)
    (hw : weightedWeakForm D C C (fun _ ↦ 1) (fun _ ↦ 0) 0 f u
      (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    weightedWeakForm D C C ws wr 0 f u (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
  rw [weightedWeakForm_def, sub_zero] at hw ⊢
  have hpair : weightedHookePairing C.tensor ws (TauCeti.PDE.sobolevSymmStrainL u)
        (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)) +
      weightedHookePairing C.tensor wr (TauCeti.PDE.sobolevSymmStrainL u)
        (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)) =
      weightedHookePairing C.tensor (fun _ ↦ 1) (TauCeti.PDE.sobolevSymmStrainL u)
        (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)) := by
    have hi1 := integrable_weightedHookeIntegrand C.tensor hws_meas hws_bdd
      (TauCeti.PDE.sobolevSymmStrainL u)
      (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom))
    have hi2 := integrable_weightedHookeIntegrand C.tensor hwr_meas hwr_bdd
      (TauCeti.PDE.sobolevSymmStrainL u)
      (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom))
    simp only [weightedHookePairing_def]
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (hsum_one.mono fun x hx ↦ ?_)
    dsimp only
    rw [← add_mul, hx, one_mul]
  have hpair0 : weightedHookePairing C.tensor (fun _ ↦ (0 : ℝ))
      (TauCeti.PDE.sobolevSymmStrainL u)
      (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)) = 0 := by
    rw [weightedHookePairing_def]
    simp only [zero_mul, integral_zero]
  linarith only [hw, hpair, hpair0]

private lemma weightedEquilibrium_unstimulated_indep_aux (C : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (hsum_one : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), ws x + wr x = 1)
    (f : D.TractionSpace) (u₀ u : TauCeti.PDE.SobolevH1Vec D.dom)
    (hu_adm : D.InAdmissibleDisp u₀ u)
    (hu_weak : ∀ w : D.TestSpace,
      weightedWeakForm D C C (fun _ ↦ 1) (fun _ ↦ 0) 0 f u
        (w : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    weightedEquilibrium D C C hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        zero_lt_one (hsum_one.mono fun _ h ↦ h.ge) 0 f u₀ = u := by
  symm
  exact weightedEquilibrium_unique D C C hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
    zero_lt_one (hsum_one.mono fun _ h ↦ h.ge) 0 f u₀ hu_adm fun w ↦
    weightedWeakForm_eq_of_sum_one D C hws_meas hws_bdd hwr_meas hwr_bdd hsum_one f u w
      (hu_weak w)

/-- When `ℂ_s = ℂ_r` and `ws + wr = 1` a.e., unstimulated compliance (`ε* = 0, u₀ = 0`) equals
that of uniform constant weights `(1, 0)` and is thus independent of the design
(`responsive.tex:596-597`). -/
theorem weightedCompliance_unstimulated_indep_of_eq (C : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (hsum_one : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), ws x + wr x = 1)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedCompliance D C C hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn zero_lt_one
        (hsum_one.mono fun _ h ↦ h.ge) 0 f u₀ =
      weightedCompliance D C C aestronglyMeasurable_const zero_le_one
        (Eventually.of_forall fun _ ↦ by norm_num) aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by norm_num) (Eventually.of_forall fun _ ↦ zero_le_one)
        (Eventually.of_forall fun _ ↦ le_rfl) zero_lt_one (Eventually.of_forall fun _ ↦ by norm_num)
        0 f u₀ := by
  have huspec := weightedEquilibrium_spec D C C aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ ↦ by norm_num) aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ by norm_num) (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ le_rfl) zero_lt_one (Eventually.of_forall fun _ ↦ by norm_num)
    0 f u₀
  have hu_eq := weightedEquilibrium_unstimulated_indep_aux D C hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hsum_one f u₀ _ huspec.1 huspec.2
  rw [weightedCompliance_def, weightedCompliance_def, hu_eq]

/-- When `ℂ_s = ℂ_r`, regularized unstimulated compliance `𝒞(φ, 0)` is independent of `φ`. -/
theorem regCompliance_unstimulated_indep_of_eq (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C : HookeModulus d) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ₁ φ₂ : DensityField D}
    (hφ₁ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ₁ y ∈ Icc 0 1)
    (hφ₂ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ₂ y ∈ Icc 0 1) :
    regCompliance D F hp C C 0 f u₀ hφ₁ = regCompliance D F hp C C 0 f u₀ hφ₂ := by
  have h1 := simpWeight_bounds D F hp hφ₁
  have h2 := simpWeight_bounds D F hp hφ₂
  have heq1 := weightedCompliance_unstimulated_indep_of_eq D C
    (continuous_simpStructWeight D F hp φ₁).aestronglyMeasurable zero_le_one
    (Eventually.of_forall h1.1) (continuous_simpRespWeight D F hp φ₁).aestronglyMeasurable
    (Eventually.of_forall h1.2.1) (Eventually.of_forall h1.2.2.1) (Eventually.of_forall h1.2.2.2.1)
    (Eventually.of_forall h1.2.2.2.2) f u₀
  have heq2 := weightedCompliance_unstimulated_indep_of_eq D C
    (continuous_simpStructWeight D F hp φ₂).aestronglyMeasurable zero_le_one
    (Eventually.of_forall h2.1) (continuous_simpRespWeight D F hp φ₂).aestronglyMeasurable
    (Eventually.of_forall h2.2.1) (Eventually.of_forall h2.2.2.1) (Eventually.of_forall h2.2.2.2.1)
    (Eventually.of_forall h2.2.2.2.2) f u₀
  simp_rw [regCompliance_def, regEquilibrium_def, ← weightedCompliance_def]
  exact heq1.trans heq2.symm

/-- Uniform strictly positive compliance lower bound whenever `f|_{U₀} ≠ 0`: there exists
`c_min > 0` depending only on `D, C_s, C_r, K, f` such that `c_min ≤ weightedCompliance` for all
`K`-bounded coercive weight pairs. -/
theorem exists_pos_le_weightedCompliance_of_traction_ne_zero (C_s C_r : HookeModulus d)
    {K : ℝ} (hK : 0 ≤ K) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ cMin > 0, ∀ {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
      (hws_meas : AEStronglyMeasurable ws
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
      (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
      (hwr_meas : AEStronglyMeasurable wr
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
      (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
      (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
      (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
      {c₀ : ℝ} (hc₀ : 0 < c₀)
      (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x),
      cMin ≤ weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
        hc₀ hsum_ge 0 f 0 := by
  obtain ⟨w, hw⟩ := hf
  let M : ℝ := K * (C_s.upperBound + C_r.upperBound) *
    ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2
  have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
  have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
  have hM_nn : 0 ≤ M := by positivity
  let T : ℝ := ‖D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2
  have hT_pos : 0 < T := sq_pos_of_pos (norm_pos_iff.mpr hw)
  let D₀ : ℝ := M * ‖w‖ ^ 2 + 1
  have hD₀_pos : 0 < D₀ := by positivity
  refine ⟨T / D₀, div_pos hT_pos hD₀_pos, fun {ws wr} hws_meas hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn {c₀} hc₀ hsum_ge ↦ ?_⟩
  have hb := weightedCompliance_bounds_of_zero D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge f
  obtain ⟨_, _, hw_bd⟩ := hb.2.2 w
  have hc_nn : 0 ≤ weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0 := hb.2.1
  have hT_le : T ≤ D₀ * weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0 := by
    calc T ≤ M * ‖w‖ ^ 2 * weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          hws_nn hwr_nn hc₀ hsum_ge 0 f 0 := hw_bd.1
      _ ≤ D₀ * weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          hws_nn hwr_nn hc₀ hsum_ge 0 f 0 :=
        mul_le_mul_of_nonneg_right (by dsimp only [D₀]; linarith) hc_nn
  exact (div_le_iff₀ hD₀_pos).mpr (hT_le.trans_eq (mul_comm _ _))

/-- Uniform strictly positive SIMP regularized compliance lower bound when `f|_{U₀} ≠ 0`:
there exists `cMin > 0` depending only on `D, C_s, C_r, f` such that
`cMin ≤ regCompliance D F hp C_s C_r 0 f 0 hφ` for all filters, exponents `p ≥ 0`, and densities.
-/
theorem exists_pos_le_regCompliance_of_traction_ne_zero (C_s C_r : HookeModulus d)
    (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ cMin > 0, ∀ (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) {φ : DensityField D}
      (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1),
      cMin ≤ regCompliance D F hp C_s C_r 0 f 0 hφ := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_weightedCompliance_of_traction_ne_zero D C_s C_r zero_le_one f hf
  refine ⟨cMin, hcMin_pos, fun F p hp φ hφ ↦ ?_⟩
  have hb := simpWeight_bounds D F hp hφ
  rw [regCompliance_def, regEquilibrium_def, ← weightedCompliance_def]
  exact hcMin (continuous_simpStructWeight D F hp φ).aestronglyMeasurable
    (Eventually.of_forall hb.1) (continuous_simpRespWeight D F hp φ).aestronglyMeasurable
    (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)

/-- Blocking load compliance ratio `(c₀, c₁) ↦ c₁ / c₀` (`responsive.tex:587`). -/
def blockingObar (c : ℝ × ℝ) : ℝ := c.2 / c.1

theorem blockingObar_def (c : ℝ × ℝ) : blockingObar c = c.2 / c.1 := by rfl

@[simp]
theorem blockingObar_apply (c₀ c₁ : ℝ) : blockingObar (c₀, c₁) = c₁ / c₀ := by rfl

theorem continuousOn_blockingObar {cMin : ℝ} (hcMin : 0 < cMin) :
    ContinuousOn blockingObar (Ici cMin ×ˢ univ) :=
  continuous_snd.continuousOn.div₀ continuous_fst.continuousOn fun _ hc ↦
    (hcMin.trans_le hc.1).ne'

/-- Existence of an optimal regularized design minimizing the blocking load compliance ratio
`𝒞(φ, 1) / 𝒞(φ, 0)` when `f|_{U₀} ≠ 0` (`thm:ext` applied to Section 4.3). -/
theorem exists_isMinOn_regBlockingRatio (F : FilterKernel d) {p Vr : ℝ} (hp : 0 ≤ p)
    (hVr : 0 ≤ Vr) (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn (regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 blockingObar)
        (admissibleDesignSet D Vr) φBar ∧
      blockingObar
          (regCompliance D F hp C_s C_r₁ 0 f 0 ((mem_admissibleDesignSet_iff D).mp hφBar).1,
           regCompliance D F hp C_s C_r₂ epsStar₂ f 0
             ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 blockingObar) ''
          admissibleDesignSet D Vr) := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_regCompliance_of_traction_ne_zero D C_s C_r₁ f hf
  exact exists_isMinOn_regObjective_of_continuousOn D F hp C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 hVr
    (K := Ici cMin ×ˢ univ)
    (fun φ hφ ↦ ⟨hcMin F hp ((mem_admissibleDesignSet_iff D).mp hφ).1, mem_univ _⟩)
    (continuousOn_blockingObar hcMin_pos)

/-- When `ℂ_s = ℂ_r` for the unstimulated state and `f|_{U₀} ≠ 0`, minimizing the blocking load
ratio `𝒞(φ, 1) / 𝒞(φ, 0)` on any subset `S` of `[0, 1]`-valued densities is equivalent to
minimizing `𝒞(φ, 1) - 𝒞(φ, 0) = ∫ f · v ds` (and to maximizing actuation work
`𝒞(φ, 0) - 𝒞(φ, 1)`, `responsive.tex:593-596`). -/
theorem isMinOn_regBlockingRatio_iff_isMinOn_regNegWork
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C C_r₂ : HookeModulus d)
    (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0)
    {S : Set (DensityField D)}
    (hS : S ⊆ {φ : DensityField D |
      ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1})
    {φBar : DensityField D} (hφBar : φBar ∈ S) :
    IsMinOn (regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 blockingObar) S φBar ↔
      IsMinOn
        (regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 fun c ↦ negWorkOfActuation c.1 c.2)
        S φBar := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_regCompliance_of_traction_ne_zero D C C f hf
  have h0_mem : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (0 : DensityField D) y ∈ Icc 0 1 := by
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with y hy
    rw [hy, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩
  let C₀ : ℝ := regCompliance D F hp C C 0 f 0 h0_mem
  have hC₀_pos : 0 < C₀ := hcMin_pos.trans_le (hcMin F hp h0_mem)
  have hid : ∀ φ ∈ S,
      regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 blockingObar φ =
        1 + C₀⁻¹ * regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0
          (fun c ↦ negWorkOfActuation c.1 c.2) φ := by
    intro φ hφ
    have hφ_ae := hS hφ
    rw [regObjective_eq D F hp C C C_r₂ 0 epsStar₂ f f 0 0 blockingObar hφ_ae,
      regObjective_eq D F hp C C C_r₂ 0 epsStar₂ f f 0 0
        (fun c ↦ negWorkOfActuation c.1 c.2) hφ_ae,
      blockingObar_apply, negWorkOfActuation_def]
    have hCeq : regCompliance D F hp C C 0 f 0 hφ_ae = C₀ :=
      regCompliance_unstimulated_indep_of_eq D F hp C f 0 hφ_ae h0_mem
    rw [hCeq]
    field_simp [hC₀_pos.ne']
    ring
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hle := h φ hφ
    rw [hid φBar hφBar, hid φ hφ] at hle
    exact le_of_mul_le_mul_left (by linarith only [hle]) (inv_pos.mpr hC₀_pos)
  · rw [hid φBar hφBar, hid φ hφ]
    have hle := h φ hφ
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hC₀_pos.le)
    linarith only [hm]

/-- Dual maximization form when `ℂ_s = ℂ_r`: minimizing the blocking load ratio on `S` is
equivalent to maximizing `workOfActuation = 𝒞(0) - 𝒞(1)`. -/
theorem isMinOn_regBlockingRatio_iff_isMaxOn_regWork
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C C_r₂ : HookeModulus d)
    (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0)
    {S : Set (DensityField D)}
    (hS : S ⊆ {φ : DensityField D |
      ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1})
    {φBar : DensityField D} (hφBar : φBar ∈ S) :
    IsMinOn (regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 blockingObar) S φBar ↔
      IsMaxOn
        (regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 fun c ↦ workOfActuation c.1 c.2)
        S φBar := by
  rw [isMinOn_regBlockingRatio_iff_isMinOn_regNegWork D F hp C C_r₂ epsStar₂ f hf hS hφBar,
    isMinOn_iff, isMaxOn_iff]
  have hid : ∀ φ ∈ S,
      regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 (fun c ↦ negWorkOfActuation c.1 c.2) φ =
        -regObjective D F hp C C C_r₂ 0 epsStar₂ f f 0 0 (fun c ↦ workOfActuation c.1 c.2) φ := by
    intro φ hφ
    rw [regObjective_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (hS hφ),
      regObjective_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (hS hφ)]
    exact negWorkOfActuation_eq_neg _ _
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hle := h φ hφ; rw [hid φBar hφBar, hid φ hφ] at hle; linarith only [hle]
  · rw [hid φBar hφBar, hid φ hφ]; linarith only [h φ hφ]

end BlockingLoad

/-! ### 4. Appendix A: Spring-Load Equilibrium and Workpiece Objective Duality -/

section SpringWorkpiece

variable {d : ℕ} (D : ElasticDomain d)

/-- Coupled boundary-spring equilibrium condition (`responsive.tex:832-833`): the spring force `f₀`
satisfies `f₀ = -κ * ∫ fBar · u_{f₀ fBar, 1} ds`. -/
def IsSpringEquilibrium (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) (κ f₀ : ℝ) : Prop :=
  f₀ = -κ * D.tractionFunctional fBar
    (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
      epsStar (f₀ • fBar) 0)

theorem isSpringEquilibrium_def (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) (κ f₀ : ℝ) :
    IsSpringEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar fBar κ f₀ =
      (f₀ = -κ * D.tractionFunctional fBar
        (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
          hc₀ hsum_ge epsStar (f₀ • fBar) 0)) := by rfl

/-- Repaired closed-form spring force `-κ (C₁ - C₀) / (κ C₀ + 1) = 1 - workpieceObjective`
(Appendix A eqs. (91) and (92), `responsive.tex:847-853`, replacing `- 1` with `+ 1`). -/
def springForce (κ C₀ C₁ : ℝ) : ℝ := -κ * (C₁ - C₀) / (κ * C₀ + 1)

theorem springForce_def (κ C₀ C₁ : ℝ) :
    springForce κ C₀ C₁ = -κ * (C₁ - C₀) / (κ * C₀ + 1) := by rfl

/-- Exact duality identity relating `springForce` to the repaired workpiece objective
(Appendix A eqs. (91) and (92), `responsive.tex:847-853` with `+ 1` instead of `- 1`). -/
theorem springForce_eq_repaired_workpiece {κ C₀ : ℝ} (hden : κ * C₀ + 1 ≠ 0) (C₁ : ℝ) :
    springForce κ C₀ C₁ = 1 - workpieceObjective κ C₀ C₁ ∧
      springForce κ C₀ C₁ = (-κ * C₁ - 1) / (κ * C₀ + 1) + 1 := by
  rw [springForce_def, workpieceObjective_def]
  constructor <;> · field_simp [hden]; ring

/-- Closed-form equivalence and uniqueness for `IsSpringEquilibrium` when `κ ≥ 0`
(`responsive.tex:843-856`). -/
theorem isSpringEquilibrium_iff (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) {κ : ℝ} (hκ : 0 ≤ κ) (f₀ : ℝ) :
    let C0 := weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge 0 fBar 0
    let C1 := weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge epsStar fBar 0
    IsSpringEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar fBar κ f₀ ↔
      f₀ = springForce κ C0 C1 := by
  intro C0 C1
  have hC0_nn : 0 ≤ C0 :=
    (weightedCompliance_bounds_of_zero D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn
      hwr_nn hc₀ hsum_ge fBar).2.1
  have hden_pos : 0 < κ * C0 + 1 := by nlinarith
  have htr : D.tractionFunctional fBar
      (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge
        epsStar (f₀ • fBar) 0) = f₀ * C0 + (C1 - C0) := by
    have hs := weightedScaledCompliance_eq D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f₀ fBar
    have hw := weightedWorkOfActuation_eq_neg_traction D C_s C_r hws_meas hK hws_bdd hwr_meas
      hwr_bdd hws_nn hwr_nn hc₀ hsum_ge epsStar fBar 0
    rw [weightedScaledCompliance_def] at hs
    rw [workOfActuation_def] at hw
    change D.tractionFunctional fBar _ = f₀ * C0 + _ at hs
    linarith only [hs, hw]
  rw [isSpringEquilibrium_def, htr, springForce_def]
  constructor <;> intro h
  · field_simp [hden_pos.ne']; linarith only [h]
  · rw [h]; field_simp [hden_pos.ne']; ring

/-- Existence and uniqueness of the boundary spring equilibrium force `f₀` for any `κ ≥ 0`. -/
theorem existsUnique_isSpringEquilibrium (C_s C_r : HookeModulus d)
    {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃! f₀ : ℝ, IsSpringEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn
      hc₀ hsum_ge epsStar fBar κ f₀ := by
  simp only [isSpringEquilibrium_iff D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar fBar hκ]
  exact existsUnique_eq

/-- Regularized SIMP spring force objective `(κ, φ) ↦ 1 - (κ 𝒞(φ,1) + 1)/(κ 𝒞(φ,0) + 1)`. -/
def regSpringForce (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) (κ : ℝ)
    (φ : DensityField D) : ℝ :=
  regObjective D F hp C_s C_r C_r 0 epsStar fBar fBar 0 0 (fun c ↦ springForce κ c.1 c.2) φ

/-- Maximizing the boundary spring force `regSpringForce` over any subset `S` of `[0, 1]`-valued
densities is equivalent to minimizing the general workpiece objective `workpieceObar κ`
(`responsive.tex:856`). -/
theorem isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (fBar : D.TractionSpace) {κ : ℝ} (hκ : 0 ≤ κ)
    {S : Set (DensityField D)}
    (hS : S ⊆ {φ : DensityField D |
      ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1})
    {φBar : DensityField D} (hφBar : φBar ∈ S) :
    IsMaxOn (regSpringForce D F hp C_s C_r epsStar fBar κ) S φBar ↔
      IsMinOn (regObjective D F hp C_s C_r C_r 0 epsStar fBar fBar 0 0 (workpieceObar κ)) S
        φBar := by
  have hid : ∀ φ ∈ S,
      regSpringForce D F hp C_s C_r epsStar fBar κ φ =
        1 - regObjective D F hp C_s C_r C_r 0 epsStar fBar fBar 0 0 (workpieceObar κ) φ := by
    intro φ hφ
    have hφ_ae := hS hφ
    rw [regSpringForce, regObjective_eq D F hp C_s C_r C_r 0 epsStar fBar fBar 0 0
        (fun c ↦ springForce κ c.1 c.2) hφ_ae,
      regObjective_eq D F hp C_s C_r C_r 0 epsStar fBar fBar 0 0 (workpieceObar κ) hφ_ae]
    have hb := simpWeight_bounds D F hp hφ_ae
    have hc0_nn : 0 ≤ regCompliance D F hp C_s C_r 0 fBar 0 hφ_ae := by
      rw [regCompliance_def, regEquilibrium_def, ← weightedCompliance_def]
      exact (weightedCompliance_bounds_of_zero D C_s C_r
        (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
        (Eventually.of_forall hb.1) (continuous_simpRespWeight D F hp φ).aestronglyMeasurable
        (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
        (Eventually.of_forall hb.2.2.2.1) zero_lt_one
        (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) fBar).2.1
    have hden : κ * regCompliance D F hp C_s C_r 0 fBar 0 hφ_ae + 1 ≠ 0 := by nlinarith
    exact (springForce_eq_repaired_workpiece hden _).1
  rw [isMaxOn_iff, isMinOn_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hle := h φ hφ; rw [hid φBar hφBar, hid φ hφ] at hle; linarith only [hle]
  · rw [hid φBar hφBar, hid φ hφ]; linarith only [h φ hφ]

/-- Existence of a regularized design maximizing the spring force `regSpringForce` over
`admissibleDesignSet D Vr` when `κ ≥ 0`. -/
theorem exists_isMaxOn_regSpringForce (F : FilterKernel d) {p κ Vr : ℝ} (hp : 0 ≤ p)
    (hκ : 0 ≤ κ) (hVr : 0 ≤ Vr) (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (fBar : D.TractionSpace) :
    ∃ φBar : DensityField D, φBar ∈ admissibleDesignSet D Vr ∧
      IsMaxOn (regSpringForce D F hp C_s C_r epsStar fBar κ) (admissibleDesignSet D Vr) φBar := by
  obtain ⟨φBar, hφBar, hmin, _⟩ :=
    exists_isMinOn_regWorkpieceObjective D F hp hκ hVr C_s C_r C_r epsStar fBar
  refine ⟨φBar, hφBar, ?_⟩
  exact (isMaxOn_regSpringForce_iff_isMinOn_regWorkpieceObjective D F hp C_s C_r epsStar fBar hκ
    (fun _ hφ ↦ ((mem_admissibleDesignSet_iff D).mp hφ).1) hφBar).mpr hmin

end SpringWorkpiece

end Papers.arxiv_2107_08895
