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

public import Papers.arxiv_2107_08895.Witnesses

import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexamples and Repairs for Source Statement Discrepancies

Formal counterexamples on genuine canonical carriers satisfying every standing assumption of
Akerson--Bourdin--Bhattacharya (`arXiv:2107.08895v1`), documenting four mathematical discrepancies
in the compiled source (`responsive.tex`) and referencing the
repaired results proved in `Equilibrium.lean`, `Objectives.lean`, and `Voids.lean`:

1. **Remark `ellipticity_remark` (`responsive.tex:254-259`)**: states coercivity over the
   inhomogeneous affine trial space `U = u₀ + U₀` rather than `U₀`. A nonzero rigid-body
   translation `u = u₀` gives zero elastic energy while `‖u‖_{W^{1,2}} > 0` (repaired on `U₀` by
   `regEllipticity_testSpace`).
2. **Appendix A eqs. (91) and (92) (`responsive.tex:847-853`)**: the trailing `- 1` sign typo
   in the closed-form spring force differs from the true solution `f₀ = 1 - 𝒪_workpiece` by `2`
   (repaired with `+ 1` in `springForce_eq_repaired_workpiece`).
3. **Section 6 coercivity & equilibrium uniqueness (`responsive.tex:697-713`)**: assuming only
   `ρ_min > 0` and eq. (12) (`responsive.tex:212-219`) fails to ensure coercivity of `ℰ_v` or
   existence/uniqueness of minimizers because `F * ρ` is integrated over `Ω`: a valid smooth
   `W^{1,2}` filter supported outside `Ω - Ω` makes `F * ρ = 0` on `Ω` (repaired in `Voids.lean`
   under a uniform filter lower bound `cF ≤ (F * 1)(x)` on `Ω` or filter renormalization).
4. **Section 6 weak sequential closedness of `eq:RfDf` (`responsive.tex:718-738`)**: the bilinear
   joint admissible set `admissibleVoidPairSet` (`∫_Ω ρ φ ≤ V̄_r`) is not weakly sequentially
   closed in `L²(Ω)²`, witnessed by an explicit Rademacher oscillation sequence
   `(φ_k, ρ_k) ⇀ (φBar, ρBar)` violating `∫_Ω ρBar φBar ≤ V̄_r` (repaired via McCormick convex
   relaxation, filtered constraints, and linear decoupled constraints in `Voids.lean`).

## Main declarations

* `Papers.«arxiv-2107.08895».erratum1RigidTranslation`,
  `Papers.«arxiv-2107.08895».ellipticity_remark_counterexample`,
  `Papers.«arxiv-2107.08895».not_ellipticity_remark_on_affine_U`.
* `Papers.«arxiv-2107.08895».appendixA_printed_formula_false`,
  `Papers.«arxiv-2107.08895».appendixA_printed_formula_false_active`.
* `Papers.«arxiv-2107.08895».shiftedFilterKernel`,
  `Papers.«arxiv-2107.08895».filterConv_shiftedFilterKernel_eq_zero`,
  `Papers.«arxiv-2107.08895».voidEnergy_not_coercive_without_filter_lowerBound`,
  `Papers.«arxiv-2107.08895».voidEnergy_minimizer_not_unique`,
  `Papers.«arxiv-2107.08895».not_exists_isMinOn_voidEnergy_shiftedFilter`.
* `Papers.«arxiv-2107.08895».not_isWeakSeqClosed_admissibleVoidPairSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Erratum 1: Remark `ellipticity_remark` (`responsive.tex:254-259`) -/

section Erratum1Ellipticity

/-- Nonzero constant rigid-body translation `(1, 0)` in `H¹(B(0, 1); ℝ²)`. -/
def erratum1RigidTranslation : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom :=
  TauCeti.PDE.constW1pVec sampleElasticDomain.volume_lt_top (EuclideanSpace.single (0 : Fin 2) 1)

/-- `erratum1RigidTranslation` is strictly nonzero in `H¹(B(0, 1); ℝ²)`. -/
theorem erratum1RigidTranslation_ne_zero : erratum1RigidTranslation ≠ 0 := by
  have he : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp at this
  exact TauCeti.PDE.constW1pVec_ne_zero sampleElasticDomain.volume_lt_top
    sampleElasticDomain.hconn.nonempty he

private lemma weightedHookePairing_zero_right (C : Elasticity.FourthOrderTensor (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    weightedHookePairing C w (0 : L2TensorField sampleElasticDomain.dom) 0 = 0 := by
  rw [weightedHookePairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ i j : Fin 2, ((0 : L2TensorField sampleElasticDomain.dom) i j :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))] 0 := fun i j ↦
    Lp.coeFn_zero ℝ 2
      (volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))))
  filter_upwards [ae_all_iff.mpr fun p : Fin 2 × Fin 2 ↦ h0 p.1 p.2] with x hx
  have hat : (0 : L2TensorField sampleElasticDomain.dom).atPoint x = 0 := by
    ext i j
    simpa only [L2TensorField.atPoint_apply, Matrix.zero_apply, Pi.zero_apply] using hx (i, j)
  rw [hat, Elasticity.applyMatrix_zero_right, inner_zero_left, mul_zero, Pi.zero_apply]

/-- Counterexample to Remark `ellipticity_remark` (`responsive.tex:254-259`) on `U = u₀ + U₀`:
taking `u = u₀ = erratum1RigidTranslation ∈ U`, the elastic quadratic form vanishes while
`m ‖u‖² > 0` for every `m > 0`. -/
theorem ellipticity_remark_counterexample :
    let u₀ := erratum1RigidTranslation
    let φ := DensityField.const sampleElasticDomain 0
    sampleElasticDomain.InAdmissibleDisp u₀ u₀ ∧
      (1 / 2 : ℝ) *
          (weightedHookePairing sampleHookeS.tensor (simpStructWeight sampleElasticDomain
              sampleFilterKernel 2 φ)
            (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀) +
          weightedHookePairing sampleHookeR.tensor (simpRespWeight sampleElasticDomain
              sampleFilterKernel 2 φ)
            (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀)) = 0 ∧
      ∀ m : ℝ, 0 < m →
        ¬ (m * ‖u₀‖ ^ 2 ≤
          (1 / 2 : ℝ) *
            (weightedHookePairing sampleHookeS.tensor (simpStructWeight sampleElasticDomain
                sampleFilterKernel 2 φ)
              (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀) +
            weightedHookePairing sampleHookeR.tensor (simpRespWeight sampleElasticDomain
                sampleFilterKernel 2 φ)
              (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀))) := by
  intro u₀ φ
  have hstr : TauCeti.PDE.sobolevSymmStrainL u₀ = 0 :=
    TauCeti.PDE.sobolevSymmStrainL_constW1pVec sampleElasticDomain.volume_lt_top _
  have hzero : (1 / 2 : ℝ) *
      (weightedHookePairing sampleHookeS.tensor (simpStructWeight sampleElasticDomain
          sampleFilterKernel 2 φ)
        (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀) +
      weightedHookePairing sampleHookeR.tensor (simpRespWeight sampleElasticDomain
          sampleFilterKernel 2 φ)
        (TauCeti.PDE.sobolevSymmStrainL u₀) (TauCeti.PDE.sobolevSymmStrainL u₀)) = 0 := by
    rw [hstr, weightedHookePairing_zero_right, weightedHookePairing_zero_right, add_zero, mul_zero]
  refine ⟨sampleElasticDomain.inAdmissibleDisp_self u₀, hzero, fun m hm hle ↦ ?_⟩
  rw [hzero] at hle
  have hpos : 0 < m * ‖u₀‖ ^ 2 :=
    mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr erratum1RigidTranslation_ne_zero))
  exact not_lt_of_ge hle hpos

/-- Direct negation of Remark `ellipticity_remark` (`responsive.tex:254-259`) quantified over all
prescribed Dirichlet boundary values `u₀`. -/
theorem not_ellipticity_remark_on_affine_U :
    ¬ (∀ u₀ : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom, ∃ m > 0,
      ∀ (φ : DensityField sampleElasticDomain)
        (_ : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
          φ y ∈ Icc 0 1)
        (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom),
        sampleElasticDomain.InAdmissibleDisp u₀ u →
        m * ‖u‖ ^ 2 ≤
          (1 / 2 : ℝ) *
            (weightedHookePairing sampleHookeS.tensor (simpStructWeight sampleElasticDomain
                sampleFilterKernel 2 φ)
              (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
            weightedHookePairing sampleHookeR.tensor (simpRespWeight sampleElasticDomain
                sampleFilterKernel 2 φ)
              (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u))) := by
  intro hall
  obtain ⟨m, hm, hbound⟩ := hall erratum1RigidTranslation
  have hφ : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
      (DensityField.const sampleElasticDomain 0) y ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [DensityField.coeFn_const sampleElasticDomain 0] with y hy
    rw [hy, Function.const_apply]
    exact ⟨le_rfl, zero_le_one⟩
  have hce := ellipticity_remark_counterexample
  exact hce.2.2 m hm (hbound _ hφ erratum1RigidTranslation hce.1)

end Erratum1Ellipticity

/-! ### 2. Erratum 2: Appendix A Sign Error (`responsive.tex:847-853`) -/

section Erratum2AppendixA

/-- Concrete refutation of the trailing `- 1` in printed Appendix A eqs. (91) and (92)
(`responsive.tex:847-853`): for `epsStar = 0`, `φ = 0`, `fBar = sampleTraction`, and `κ = 1`, the
true equilibrium spring force is `f₀ = 0`, whereas the printed formula evaluates to `-2`. -/
theorem appendixA_printed_formula_false :
    let φ : DensityField sampleElasticDomain := 0
    have hφ : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
        φ y ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))))] with y hy
      rw [hy, Pi.zero_apply]
      exact ⟨le_rfl, zero_le_one⟩
    let hb := simpWeight_bounds sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) hφ
    let C0 := weightedCompliance sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
      0 sampleTraction 0
    IsSpringEquilibrium sampleElasticDomain sampleHookeS sampleHookeR
        (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
          (p := 2) (by norm_num) φ).aestronglyMeasurable
        zero_le_one (Eventually.of_forall hb.1)
        (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
          (p := 2) (by norm_num) φ).aestronglyMeasurable
        (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
        (Eventually.of_forall hb.2.2.2.1) zero_lt_one
        (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
        0 sampleTraction 1 0 ∧
      (0 : ℝ) ≠ (-1 * C0 - 1) / (1 * C0 + 1) - 1 ∧
      (-1 * C0 - 1) / (1 * C0 + 1) - 1 = -2 ∧
      (0 : ℝ) = 1 - workpieceObjective 1 C0 C0 := by
  intro φ hφ hb C0
  have hC0_nn : 0 ≤ C0 :=
    (weightedCompliance_bounds_of_zero sampleElasticDomain sampleHookeS sampleHookeR
      _ zero_le_one _ _ _ _ _ zero_lt_one _ sampleTraction).2.1
  have hden : 1 * C0 + 1 ≠ 0 := by linarith
  have heq : IsSpringEquilibrium sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
      0 sampleTraction 1 0 := by
    refine (isSpringEquilibrium_iff sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
      0 sampleTraction zero_le_one 0).mpr ?_
    rw [springForce_def]
    ring
  have hcalc : (-1 * C0 - 1) / (1 * C0 + 1) - 1 = -2 := by
    field_simp [hden]
    ring
  refine ⟨heq, by rw [hcalc]; norm_num, hcalc, ?_⟩
  rw [workpieceObjective_def]
  field_simp [hden]
  ring

/-- Active-strain refutation of printed eqs. (91) and (92) (`responsive.tex:847-853`): for
`epsStar = sampleEpsStar`, `φ = 1`, `κ = 1`, and `fBar = sampleTraction`, the unique equilibrium
spring force `f₀` satisfies `f₀ = 1 - workpieceObjective 1 C0 C1` (`+ 1` formula) and differs
from the printed `- 1` formula by `2`. -/
theorem appendixA_printed_formula_false_active :
    let φ := DensityField.const sampleElasticDomain 1
    have hφ : ∀ᵐ y ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
        φ y ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [DensityField.coeFn_const sampleElasticDomain 1] with y hy
      rw [hy, Function.const_apply]
      exact ⟨zero_le_one, le_rfl⟩
    let hb := simpWeight_bounds sampleElasticDomain sampleFilterKernel (p := 2) (by norm_num) hφ
    let C0 := weightedCompliance sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
      0 sampleTraction 0
    let C1 := weightedCompliance sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
      sampleEpsStar sampleTraction 0
    ∀ f₀ : ℝ,
      IsSpringEquilibrium sampleElasticDomain sampleHookeS sampleHookeR
          (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
            (p := 2) (by norm_num) φ).aestronglyMeasurable
          zero_le_one (Eventually.of_forall hb.1)
          (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
            (p := 2) (by norm_num) φ).aestronglyMeasurable
          (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
          (Eventually.of_forall hb.2.2.2.1) zero_lt_one
          (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) sampleEpsStar sampleTraction 1 f₀ →
        f₀ = 1 - workpieceObjective 1 C0 C1 ∧
          f₀ = (-1 * C1 - 1) / (1 * C0 + 1) + 1 ∧
          f₀ ≠ (-1 * C1 - 1) / (1 * C0 + 1) - 1 := by
  intro φ hφ hb C0 C1 f₀ hf₀
  have hC0_nn : 0 ≤ C0 :=
    (weightedCompliance_bounds_of_zero sampleElasticDomain sampleHookeS sampleHookeR
      _ zero_le_one _ _ _ _ _ zero_lt_one _ sampleTraction).2.1
  have hden : 1 * C0 + 1 ≠ 0 := by linarith
  have hf_eq : f₀ = springForce 1 C0 C1 :=
    (isSpringEquilibrium_iff sampleElasticDomain sampleHookeS sampleHookeR
      (continuous_simpStructWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.1)
      (continuous_simpRespWeight sampleElasticDomain sampleFilterKernel
        (p := 2) (by norm_num) φ).aestronglyMeasurable
      (Eventually.of_forall hb.2.1) (Eventually.of_forall hb.2.2.1)
      (Eventually.of_forall hb.2.2.2.1) zero_lt_one
      (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) sampleEpsStar sampleTraction
      zero_le_one f₀).mp hf₀
  obtain ⟨hrep1, hrep2⟩ := springForce_eq_repaired_workpiece hden C1
  rw [hf_eq]
  refine ⟨hrep1, by simpa [neg_mul] using hrep2, fun hbad ↦ ?_⟩
  have heq : ((-1 * C1 - 1) / (1 * C0 + 1)) + 1 = ((-1 * C1 - 1) / (1 * C0 + 1)) - 1 := by
    have h2 : springForce 1 C0 C1 = (-1 * C1 - 1) / (1 * C0 + 1) + 1 := by
      simpa [neg_mul] using hrep2
    exact h2.symm.trans hbad
  linarith

end Erratum2AppendixA

/-! ### 3. Erratum 3: Section 6 Void Coercivity & Minimizer Failure (`responsive.tex:697-713`) -/

section Erratum3VoidCoercivity

private lemma shiftedFilterBall_subset :
    ball (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 5 := by
  intro z hz
  rw [mem_ball_zero_iff]
  rw [mem_ball, dist_eq_norm] at hz
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (3 : ℝ)‖ = 3 := by
    rw [PiLp.norm_single]
    norm_num
  calc ‖z‖ = ‖(z - EuclideanSpace.single (0 : Fin 2) 3) + EuclideanSpace.single (0 : Fin 2) 3‖ := by
          abel_nf
    _ ≤ ‖z - EuclideanSpace.single (0 : Fin 2) 3‖ + ‖EuclideanSpace.single (0 : Fin 2) 3‖ :=
        norm_add_le _ _
    _ < 1 + 3 := add_lt_add_of_lt_of_le hz hsingle.le
    _ < 5 := by norm_num

/-- Valid `FilterKernel 2` satisfying every paper assumption (`F ∈ W^{1,2}(ℝ²)`, `Supp(F) ⊂ B_5`,
`F ≥ 0`, `∫ F = 1`), yet supported inside `B(3 e₁, 1)`, which is disjoint from `Ω - Ω = B(0, 2)`
for `Ω = B(0, 1)`. -/
def shiftedFilterKernel : FilterKernel 2 :=
  (mkBallCutoffFilterKernel (d := 2) (by omega) (EuclideanSpace.single (0 : Fin 2) 3)
    (r := 1 / 2) (R := 1) (R_big := 5) (by norm_num) (by norm_num) shiftedFilterBall_subset).1

private lemma shiftedFilterKernel_spec :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (I : ℝ), 0 < I ∧
      (range ψ ⊆ Icc 0 1) ∧ EqOn ψ 1 (closedBall (EuclideanSpace.single (0 : Fin 2) 3) (1 / 2)) ∧
      (support ψ ⊆ ball (EuclideanSpace.single (0 : Fin 2) 3) 1) ∧
      TauCeti.W1p.value shiftedFilterKernel.kernel =ᵐ[volume] fun y ↦ I⁻¹ * ψ y :=
  (mkBallCutoffFilterKernel (d := 2) (by omega) (EuclideanSpace.single (0 : Fin 2) 3)
    (r := 1 / 2) (R := 1) (R_big := 5) (by norm_num) (by norm_num) shiftedFilterBall_subset).2.2

/-- Because `(F * ρ)(x) = ∫_Ω F(x - y) ρ(y) dy` is integrated only over `Ω = B(0, 1)`,
`filterConv sampleElasticDomain shiftedFilterKernel ρ x = 0` everywhere on `Ω`. -/
theorem filterConv_shiftedFilterKernel_eq_zero (ρ : DensityField sampleElasticDomain)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))) :
    filterConv sampleElasticDomain shiftedFilterKernel ρ x = 0 := by
  obtain ⟨ψ, I, _, _, _, hψ_supp, hk_val⟩ := shiftedFilterKernel_spec
  rw [filterConv_eq_integral]
  refine integral_eq_zero_of_ae ?_
  have hae_k : (fun y ↦ TauCeti.W1p.value shiftedFilterKernel.kernel (x - y)) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ I⁻¹ * ψ (x - y) :=
    ae_restrict_of_ae ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hk_val)
  filter_upwards [hae_k, ae_restrict_mem sampleElasticDomain.dom.isOpen.measurableSet] with y hy hyΩ
  have hx1 : ‖x‖ < 1 := by
    rw [sampleElasticDomain_dom, mem_ball_zero_iff] at hx
    exact hx
  have hy1 : ‖y‖ < 1 := by
    rw [sampleElasticDomain_dom, mem_ball_zero_iff] at hyΩ
    exact hyΩ
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (3 : ℝ)‖ = 3 := by
    rw [PiLp.norm_single]
    norm_num
  have hdist : 1 ≤ dist (x - y) (EuclideanSpace.single (0 : Fin 2) 3) := by
    rw [dist_eq_norm]
    have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    have htri : ‖EuclideanSpace.single (0 : Fin 2) (3 : ℝ)‖ ≤
        ‖(x - y) - EuclideanSpace.single (0 : Fin 2) 3‖ + ‖x - y‖ := by
      have hid : EuclideanSpace.single (0 : Fin 2) (3 : ℝ) =
          -( (x - y) - EuclideanSpace.single (0 : Fin 2) 3 ) + (x - y) := by abel
      calc ‖EuclideanSpace.single (0 : Fin 2) (3 : ℝ)‖
          = ‖-((x - y) - EuclideanSpace.single (0 : Fin 2) 3) + (x - y)‖ := by rw [← hid]
        _ ≤ ‖-((x - y) - EuclideanSpace.single (0 : Fin 2) 3)‖ + ‖x - y‖ := norm_add_le _ _
        _ = ‖(x - y) - EuclideanSpace.single (0 : Fin 2) 3‖ + ‖x - y‖ := by rw [norm_neg]
    linarith
  have hnot : x - y ∉ ball (EuclideanSpace.single (0 : Fin 2) 3) 1 :=
    fun hm ↦ not_lt.mpr hdist (mem_ball.mp hm)
  have hψ0 : ψ (x - y) = 0 := by
    by_contra hne
    exact hnot (hψ_supp (Function.mem_support.mpr hne))
  rw [hy, hψ0, mul_zero, zero_mul, Pi.zero_apply]

/-- For `p > 0`, both SIMP void weights vanish everywhere on `Ω = B(0, 1)` under
`shiftedFilterKernel`. -/
theorem voidWeight_shiftedFilterKernel_eq_zero {p : ℝ} (hp : 0 < p)
    (φ ρ : DensityField sampleElasticDomain) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))) :
    voidStructWeight sampleElasticDomain shiftedFilterKernel p φ ρ x = 0 ∧
      voidRespWeight sampleElasticDomain shiftedFilterKernel p φ ρ x = 0 := by
  have hfc := filterConv_shiftedFilterKernel_eq_zero ρ hx
  rw [voidStructWeight_def, voidRespWeight_def, hfc, Real.zero_rpow hp.ne']
  exact ⟨zero_mul _, zero_mul _⟩

/-- Refutation of Section 6 coercivity (`responsive.tex:697-713`): even with `ρ_min = 1/4 > 0`,
`ρ = 1/4 ∈ R_f`, and a valid `FilterKernel 2` (`shiftedFilterKernel`), no positive constant `m > 0`
makes the void elastic quadratic form coercive on `U₀` (`sampleTestDisp ≠ 0` has zero energy). -/
theorem voidEnergy_not_coercive_without_filter_lowerBound :
    let φ : DensityField sampleElasticDomain := 0
    let ρ := DensityField.const sampleElasticDomain (1 / 4)
    ρ ∈ admissibleDensitySet sampleElasticDomain (1 / 4) sampleElasticDomain.vol ∧
      weightedHookePairing sampleHookeS.tensor
          (voidStructWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
          (TauCeti.PDE.sobolevSymmStrainL
            (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom))
          (TauCeti.PDE.sobolevSymmStrainL
            (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)) +
        weightedHookePairing sampleHookeR.tensor
          (voidRespWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
          (TauCeti.PDE.sobolevSymmStrainL
            (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom))
          (TauCeti.PDE.sobolevSymmStrainL
            (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)) = 0 ∧
      ¬ (∃ m > 0, ∀ u : sampleElasticDomain.TestSpace,
        m * ‖u‖ ^ 2 ≤
          (1 / 2 : ℝ) *
            (weightedHookePairing sampleHookeS.tensor
                (voidStructWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
                (TauCeti.PDE.sobolevSymmStrainL
                  (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom))
                (TauCeti.PDE.sobolevSymmStrainL
                  (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)) +
              weightedHookePairing sampleHookeR.tensor
                (voidRespWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
                (TauCeti.PDE.sobolevSymmStrainL
                  (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom))
                (TauCeti.PDE.sobolevSymmStrainL
                  (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)))) := by
  intro φ ρ
  have hρ_mem : ρ ∈ admissibleDensitySet sampleElasticDomain (1 / 4) sampleElasticDomain.vol := by
    rw [mem_admissibleDensitySet_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [DensityField.coeFn_const sampleElasticDomain (1 / 4)] with x hx
      rw [hx, Function.const_apply]
      norm_num
    · rw [integral_congr_ae (DensityField.coeFn_const sampleElasticDomain (1 / 4))]
      simp only [Function.const_apply, setIntegral_const, smul_eq_mul, Measure.real_def,
        ← sampleElasticDomain.vol_def]
      linarith [sampleElasticDomain.vol_nonneg]
  have hp_zero : ∀ (C : HookeModulus 2) (w : EuclideanSpace ℝ (Fin 2) → ℝ)
      (_ : ∀ x ∈ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
      (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom),
      weightedHookePairing C.tensor w
        (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) = 0 := by
    intro C w hw u
    rw [weightedHookePairing_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem sampleElasticDomain.dom.isOpen.measurableSet] with x hx
    rw [hw x hx, zero_mul, Pi.zero_apply]
  have hq0 : ∀ u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom,
      weightedHookePairing sampleHookeS.tensor
          (voidStructWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
        weightedHookePairing sampleHookeR.tensor
          (voidRespWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) = 0 := fun u ↦ by
    rw [hp_zero sampleHookeS _
        (fun x hx ↦ (voidWeight_shiftedFilterKernel_eq_zero (by norm_num) φ ρ hx).1) u,
      hp_zero sampleHookeR _
        (fun x hx ↦ (voidWeight_shiftedFilterKernel_eq_zero (by norm_num) φ ρ hx).2) u,
      add_zero]
  refine ⟨hρ_mem, hq0 _, ?_⟩
  rintro ⟨m, hm, hcoerc⟩
  have hle := hcoerc sampleTestDisp
  rw [hq0 _, mul_zero] at hle
  have hne0 : sampleTestDisp ≠ 0 := fun h0 ↦
    sampleTestDisp_ne_zero (congrArg Subtype.val h0)
  have hpos : 0 < m * ‖sampleTestDisp‖ ^ 2 :=
    mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hne0))
  exact not_lt_of_ge hle hpos

private lemma voidEnergy_shiftedFilter_eval (epsStar : L2TensorField sampleElasticDomain.dom)
    (f : sampleElasticDomain.TractionSpace) (φ ρ : DensityField sampleElasticDomain)
    (u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) :
    voidEnergy sampleElasticDomain shiftedFilterKernel 2 sampleHookeS sampleHookeR epsStar f φ ρ
        u =
      -sampleElasticDomain.tractionFunctional f u := by
  rw [voidEnergy_def, weightedElasticEnergy_def]
  have h1 : weightedHookePairing sampleHookeS.tensor
      (voidStructWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
      (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) = 0 := by
    rw [weightedHookePairing_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem sampleElasticDomain.dom.isOpen.measurableSet] with x hx
    rw [(voidWeight_shiftedFilterKernel_eq_zero (by norm_num) φ ρ hx).1, zero_mul, Pi.zero_apply]
  have h2 : weightedHookePairing sampleHookeR.tensor
      (voidRespWeight sampleElasticDomain shiftedFilterKernel 2 φ ρ)
      (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
      (TauCeti.PDE.sobolevSymmStrainL u - epsStar) = 0 := by
    rw [weightedHookePairing_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem sampleElasticDomain.dom.isOpen.measurableSet] with x hx
    rw [(voidWeight_shiftedFilterKernel_eq_zero (by norm_num) φ ρ hx).2, zero_mul, Pi.zero_apply]
  rw [h1, h2]
  ring

/-- With `shiftedFilterKernel` and `ρ = 1/4 ∈ R_f`, minimizers of `voidEnergy` are non-unique
even at `f = 0, epsStar = 0, u₀ = 0`: both `0` and `sampleTestDisp ≠ 0` achieve energy `0`. -/
theorem voidEnergy_minimizer_not_unique :
    let φ : DensityField sampleElasticDomain := 0
    let ρ := DensityField.const sampleElasticDomain (1 / 4)
    IsMinOn (voidEnergy sampleElasticDomain shiftedFilterKernel 2 sampleHookeS sampleHookeR 0 0 φ ρ)
        {w | sampleElasticDomain.InAdmissibleDisp 0 w} 0 ∧
      IsMinOn (voidEnergy sampleElasticDomain shiftedFilterKernel 2 sampleHookeS sampleHookeR
          0 0 φ ρ)
        {w | sampleElasticDomain.InAdmissibleDisp 0 w}
        (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) ∧
      (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom) ≠ 0 := by
  intro φ ρ
  have hconst : ∀ u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom,
      voidEnergy sampleElasticDomain shiftedFilterKernel 2 sampleHookeS sampleHookeR 0 0 φ ρ u =
        0 := fun u ↦ by
    rw [voidEnergy_shiftedFilter_eval]
    simp [ElasticDomain.tractionFunctional_apply, inner_zero_left]
  refine ⟨isMinOn_iff.mpr fun w _ ↦ by rw [hconst 0, hconst w],
    isMinOn_iff.mpr fun w _ ↦ by rw [hconst _, hconst w], sampleTestDisp_ne_zero⟩

/-- With `shiftedFilterKernel` and `f = sampleTraction`, `voidEnergy` is unbounded below on
`U₀`, so no equilibrium minimizer exists in eq. (80) (`responsive.tex:710-712`). -/
theorem not_exists_isMinOn_voidEnergy_shiftedFilter :
    let φ : DensityField sampleElasticDomain := 0
    let ρ := DensityField.const sampleElasticDomain (1 / 4)
    ¬ ∃ u : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom,
      u ∈ {w | sampleElasticDomain.InAdmissibleDisp 0 w} ∧
      IsMinOn (voidEnergy sampleElasticDomain shiftedFilterKernel 2 sampleHookeS sampleHookeR 0
          sampleTraction φ ρ)
        {w | sampleElasticDomain.InAdmissibleDisp 0 w} u := by
  intro φ ρ ⟨u, _, hu_min⟩
  have hval := fun w ↦ voidEnergy_shiftedFilter_eval 0 sampleTraction φ ρ w
  let T : ℝ := sampleElasticDomain.tractionFunctional sampleTraction
    (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)
  have hT_pos : 0 < T := sampleTraction_pairing_pos
  let t : ℝ := (sampleElasticDomain.tractionFunctional sampleTraction u + 1) / T
  have ht_adm : sampleElasticDomain.InAdmissibleDisp 0
      (t • (sampleTestDisp : TauCeti.PDE.SobolevH1Vec sampleElasticDomain.dom)) := by
    rw [ElasticDomain.inAdmissibleDisp_iff, sub_zero]
    exact sampleElasticDomain.testSubmodule.smul_mem t sampleTestDisp.property
  have hle := isMinOn_iff.mp hu_min _ ht_adm
  rw [hval, hval, map_smul, smul_eq_mul] at hle
  have hprod : t * T = sampleElasticDomain.tractionFunctional sampleTraction u + 1 :=
    div_mul_cancel₀ _ hT_pos.ne'
  change -sampleElasticDomain.tractionFunctional sampleTraction u ≤ -(t * T) at hle
  linarith

end Erratum3VoidCoercivity

/-! ### 4. Erratum 4: Weak Sequential Closedness Failure of `eq:RfDf` (`responsive.tex:718-738`) -/

section Erratum4WeakClosedness

private def euclideanTwoProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_euclideanTwoProdEquiv :
    MeasurePreserving euclideanTwoProdEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private def erratum4Square : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ico (0 : ℝ) (1 / 2) ∧ x 1 ∈ Ico (0 : ℝ) (1 / 2)}

private lemma erratum4Square_measurableSet : MeasurableSet erratum4Square :=
  (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma erratum4Square_subset_ball :
    erratum4Square ⊆ (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x ⟨hx0, hx1⟩
  rw [sampleElasticDomain_dom, mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0' : ‖x.ofLp 0‖ ^ 2 < 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs]
      change x 0 ^ 2 < 1 / 4
      nlinarith [hx0.1, hx0.2]
    have h1' : ‖x.ofLp 1‖ ^ 2 < 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs]
      change x 1 ^ 2 < 1 / 4
      nlinarith [hx1.1, hx1.2]
    linarith
  nlinarith [norm_nonneg x]

private lemma erratum4Square_preimage :
    erratum4Square = euclideanTwoProdEquiv ⁻¹' (Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2)) :=
  rfl

private lemma erratum4Square_volume_real : volume.real erratum4Square = 1 / 4 := by
  have hm : volume erratum4Square =
      (volume (Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2))) := by
    rw [erratum4Square_preimage]
    exact measurePreserving_euclideanTwoProdEquiv.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
  rw [Measure.real_def, hm, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private noncomputable def radZero (t : ℝ) : ℝ :=
  if t ∈ Ico (0 : ℝ) (1 / 2) then 1 else if t ∈ Ico (1 / 2 : ℝ) 1 then -1 else 0

private def rad : ℕ → ℝ → ℝ
  | 0, t => radZero t
  | k + 1, t => rad k (2 * t) + rad k (2 * t - 1)

private lemma measurable_radZero : Measurable radZero :=
  (measurable_const.ite measurableSet_Ico (measurable_const.ite measurableSet_Ico measurable_const))

private lemma measurable_rad : ∀ k : ℕ, Measurable (rad k)
  | 0 => measurable_radZero
  | k + 1 => ((measurable_rad k).comp (measurable_const.mul measurable_id)).add
      ((measurable_rad k).comp ((measurable_const.mul measurable_id).sub measurable_const))

private lemma rad_eq_zero_of_not_mem : ∀ (k : ℕ) {t : ℝ}, t ∉ Ico (0 : ℝ) 1 → rad k t = 0
  | 0, t, ht => by
      dsimp only [rad, radZero]
      split_ifs with h1 h2
      · exact absurd ⟨h1.1, h1.2.trans (by norm_num)⟩ ht
      · exact absurd ⟨le_trans (by norm_num) h2.1, h2.2⟩ ht
      · rfl
  | k + 1, t, ht => by
      have h1 : 2 * t ∉ Ico (0 : ℝ) 1 := fun h ↦
        ht ⟨by linarith [h.1], by linarith [h.2]⟩
      have h2 : 2 * t - 1 ∉ Ico (0 : ℝ) 1 := fun h ↦
        ht ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [rad, rad_eq_zero_of_not_mem k h1, rad_eq_zero_of_not_mem k h2, add_zero]

private lemma rad_succ_of_lt_half (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    rad (k + 1) t = rad k (2 * t) := by
  have hnot : 2 * t - 1 ∉ Ico (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
  rw [rad, rad_eq_zero_of_not_mem k hnot, add_zero]

private lemma rad_succ_of_half_le (k : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    rad (k + 1) t = rad k (2 * t - 1) := by
  have hnot : 2 * t ∉ Ico (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
  rw [rad, rad_eq_zero_of_not_mem k hnot, zero_add]

private lemma rad_sq_eq_one_of_mem : ∀ (k : ℕ) {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → rad k t ^ 2 = 1
  | 0, t, ht => by
      dsimp only [rad, radZero]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · exfalso
        rcases lt_or_ge t (1 / 2) with hlt | hge
        · exact h1 ⟨ht.1, hlt⟩
        · exact h2 ⟨hge, ht.2⟩
  | k + 1, t, ht => by
      rcases lt_or_ge t (1 / 2) with hlt | hge
      · rw [rad_succ_of_lt_half k hlt]
        exact rad_sq_eq_one_of_mem k ⟨by linarith [ht.1], by linarith⟩
      · rw [rad_succ_of_half_le k hge]
        exact rad_sq_eq_one_of_mem k ⟨by linarith, by linarith [ht.2]⟩

private lemma rad_abs_le_one (k : ℕ) (t : ℝ) : |rad k t| ≤ 1 := by
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · have hsq := rad_sq_eq_one_of_mem k ht
    nlinarith [sq_abs (rad k t), abs_nonneg (rad k t)]
  · rw [rad_eq_zero_of_not_mem k ht, abs_zero]
    exact zero_le_one

private lemma rad_intervalIntegrable (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (rad k) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' (measurable_rad k).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using rad_abs_le_one k t

private lemma rad_affine_intervalIntegrable (k : ℕ) (c d a b : ℝ) :
    IntervalIntegrable (fun t ↦ rad k (c * t + d)) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_rad k).comp
      ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using rad_abs_le_one k _

private lemma rad_mul_intervalIntegrable (j k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ rad j t * rad k t) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_rad j).mul (measurable_rad k)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (rad_abs_le_one j t) (rad_abs_le_one k t) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

private lemma intervalIntegral_rad_eq_zero :
    ∀ k : ℕ, ∫ t in (0 : ℝ)..1, rad k t = 0
  | 0 => by
      have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad 0 t = 1 / 2 := by
        have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad 0 t =
            ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          dsimp only [rad, radZero]
          rw [ite_eq_left ⟨ht.1.le, ht.2⟩]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have h2 : ∫ t in (1 / 2 : ℝ)..1, rad 0 t = -(1 / 2) := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, rad 0 t =
            ∫ _ in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hnot : t ∉ Ico (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, ht.1]
          have hin : t ∈ Ico (1 / 2 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          dsimp only [rad, radZero]
          rw [ite_eq_right hnot, ite_eq_left hin]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (rad_intervalIntegrable 0 0 (1 / 2)) (rad_intervalIntegrable 0 (1 / 2) 1), h1, h2]
      norm_num
  | k + 1 => by
      have hid : ∫ t in (0 : ℝ)..1, rad (k + 1) t =
          (∫ t in (0 : ℝ)..1, rad k (2 * t)) + ∫ t in (0 : ℝ)..1, rad k (2 * t - 1) := by
        have hia : IntervalIntegrable (fun t ↦ rad k (2 * t)) volume 0 1 := by
          simpa only [add_zero] using rad_affine_intervalIntegrable k 2 0 0 1
        have hib : IntervalIntegrable (fun t ↦ rad k (2 * t - 1)) volume 0 1 := by
          simpa only [← sub_eq_add_neg] using rad_affine_intervalIntegrable k 2 (-1) 0 1
        exact intervalIntegral.integral_add hia hib
      have hleft : ∫ t in (0 : ℝ)..1, rad k (2 * t) = 0 := by
        rw [intervalIntegral.integral_comp_mul_left (rad k) (two_ne_zero : (2 : ℝ) ≠ 0)]
        have hzero : ∫ s in (1 : ℝ)..2, rad k s = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          exact rad_eq_zero_of_not_mem k fun h ↦ by linarith [hs.1, h.2]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (rad_intervalIntegrable k 0 1) (rad_intervalIntegrable k 1 2)
        rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num, ← hsplit,
          intervalIntegral_rad_eq_zero k, hzero, add_zero, smul_zero]
      have hright : ∫ t in (0 : ℝ)..1, rad k (2 * t - 1) = 0 := by
        have hc : ∫ t in (0 : ℝ)..1, rad k (2 * t - 1) =
            (2 : ℝ)⁻¹ • ∫ s in (-1 : ℝ)..1, rad k s := by
          rw [intervalIntegral.integral_comp_mul_sub (rad k) (two_ne_zero : (2 : ℝ) ≠ 0) 1]
          norm_num
        have hzero : ∫ s in (-1 : ℝ)..0, rad k s = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          exact rad_eq_zero_of_not_mem k fun h ↦ by linarith [hs.2, h.1]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (rad_intervalIntegrable k (-1) 0) (rad_intervalIntegrable k 0 1)
        rw [hc, ← hsplit, hzero, intervalIntegral_rad_eq_zero k, add_zero, smul_zero]
      rw [hid, hleft, hright, add_zero]

private lemma intervalIntegral_rad_mul_eq_zero :
    ∀ j k : ℕ, j < k → ∫ t in (0 : ℝ)..1, rad j t * rad k t = 0
  | 0, k + 1, _ => by
      have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad 0 t * rad (k + 1) t = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad 0 t * rad (k + 1) t =
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad k (2 * t) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have h0 : rad 0 t = 1 := by
            dsimp only [rad, radZero]
            rw [ite_eq_left ⟨ht.1.le, ht.2⟩]
          rw [h0, one_mul, rad_succ_of_lt_half k ht.2]
        rw [hcongr, intervalIntegral.integral_comp_mul_left (rad k) (two_ne_zero : (2 : ℝ) ≠ 0)]
        rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          intervalIntegral_rad_eq_zero k, smul_zero]
      have h2 : ∫ t in (1 / 2 : ℝ)..1, rad 0 t * rad (k + 1) t = 0 := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, rad 0 t * rad (k + 1) t =
            ∫ t in (1 / 2 : ℝ)..1, -rad k (2 * t - 1) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have h0 : rad 0 t = -1 := by
            have hnot : t ∉ Ico (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, ht.1]
            dsimp only [rad, radZero]
            rw [ite_eq_right hnot, ite_eq_left ⟨ht.1.le, ht.2⟩]
          rw [h0, neg_one_mul, rad_succ_of_half_le k ht.1.le]
        rw [hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_mul_sub (rad k) (two_ne_zero : (2 : ℝ) ≠ 0) 1]
        rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
          intervalIntegral_rad_eq_zero k, smul_zero, neg_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (rad_mul_intervalIntegrable 0 (k + 1) 0 (1 / 2))
        (rad_mul_intervalIntegrable 0 (k + 1) (1 / 2) 1), h1, h2, add_zero]
  | j + 1, k + 1, hjk => by
      have hlt : j < k := Nat.lt_of_succ_lt_succ hjk
      have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad (j + 1) t * rad (k + 1) t = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad (j + 1) t * rad (k + 1) t =
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ), rad j (2 * t) * rad k (2 * t) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [rad_succ_of_lt_half j ht.2, rad_succ_of_lt_half k ht.2]
        rw [hcongr, intervalIntegral.integral_comp_mul_left (fun s ↦ rad j s * rad k s)
          (two_ne_zero : (2 : ℝ) ≠ 0)]
        rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          intervalIntegral_rad_mul_eq_zero j k hlt, smul_zero]
      have h2 : ∫ t in (1 / 2 : ℝ)..1, rad (j + 1) t * rad (k + 1) t = 0 := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, rad (j + 1) t * rad (k + 1) t =
            ∫ t in (1 / 2 : ℝ)..1, rad j (2 * t - 1) * rad k (2 * t - 1) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [rad_succ_of_half_le j ht.1.le, rad_succ_of_half_le k ht.1.le]
        rw [hcongr, intervalIntegral.integral_comp_mul_sub (fun s ↦ rad j s * rad k s)
          (two_ne_zero : (2 : ℝ) ≠ 0) 1]
        rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
          intervalIntegral_rad_mul_eq_zero j k hlt, smul_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (rad_mul_intervalIntegrable (j + 1) (k + 1) 0 (1 / 2))
        (rad_mul_intervalIntegrable (j + 1) (k + 1) (1 / 2) 1), h1, h2, add_zero]

private lemma intervalIntegral_rad_mul_self (k : ℕ) :
    ∫ t in (0 : ℝ)..1, rad k t * rad k t = 1 := by
  have hcongr : ∫ t in (0 : ℝ)..1, rad k t * rad k t = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← sq]
    exact rad_sq_eq_one_of_mem k ⟨ht.1.le, ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private noncomputable def erratum4BasisFun (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  erratum4Square.indicator (fun y ↦ rad k (2 * y 0)) x

private lemma erratum4BasisFun_memLp (k : ℕ) :
    MemLp (erratum4BasisFun k) 2
      (volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have _ := sampleElasticDomain.isFiniteMeasure
  refine MemLp.of_le_mul (c := (1 : ℝ)) (memLp_const (1 : ℝ))
    (((measurable_rad k).comp (measurable_const.mul
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)).indicator
        erratum4Square_measurableSet).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  change |erratum4Square.indicator (fun y ↦ rad k (2 * y 0)) x| ≤ 1
  by_cases hx : x ∈ erratum4Square
  · rw [indicator_of_mem hx]; exact rad_abs_le_one k _
  · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one

private noncomputable def erratum4BasisLp (k : ℕ) : DensityField sampleElasticDomain :=
  (erratum4BasisFun_memLp k).toLp (erratum4BasisFun k)

private lemma erratum4BasisLp_coeFn (k : ℕ) :
    (erratum4BasisLp k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      erratum4BasisFun k :=
  MemLp.coeFn_toLp (erratum4BasisFun_memLp k)

private lemma erratum4BasisLp_inner (j k : ℕ) :
    ⟪erratum4BasisLp j, erratum4BasisLp k⟫_ℝ = if j = k then (1 / 4 : ℝ) else 0 := by
  have h1 : ⟪erratum4BasisLp j, erratum4BasisLp k⟫_ℝ =
      ∫ x in erratum4Square, rad j (2 * x 0) * rad k (2 * x 0) := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪erratum4BasisLp j x, erratum4BasisLp k x⟫_ℝ) =ᵐ[
        volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
        erratum4Square.indicator (fun y ↦ rad j (2 * y 0) * rad k (2 * y 0)) := by
      filter_upwards [erratum4BasisLp_coeFn j, erratum4BasisLp_coeFn k] with x hj hk
      rw [RCLike.inner_apply', conj_trivial, hj, hk]
      dsimp only [erratum4BasisFun]
      by_cases hx : x ∈ erratum4Square
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, mul_comm]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [integral_congr_ae hae,
      setIntegral_indicator erratum4Square_measurableSet,
      inter_eq_right.mpr erratum4Square_subset_ball]
  have h2 : ∫ x in erratum4Square, rad j (2 * x 0) * rad k (2 * x 0) =
      ∫ p in Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
        (fun t ↦ rad j (2 * t) * rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 := by
    rw [erratum4Square_preimage]
    have hmp := measurePreserving_euclideanTwoProdEquiv.setIntegral_preimage_emb
      euclideanTwoProdEquiv.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (fun t ↦ rad j (2 * t) * rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2)
      (Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2))
    simpa [euclideanTwoProdEquiv, MeasurableEquiv.finTwoArrow] using hmp
  have hprod : ∫ p in Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
      (fun t ↦ rad j (2 * t) * rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 =
      (∫ t in Ico (0 : ℝ) (1 / 2), rad j (2 * t) * rad k (2 * t)) *
        ∫ _ in Ico (0 : ℝ) (1 / 2), (1 : ℝ) := by
    have h := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun t ↦ rad j (2 * t) * rad k (2 * t))
      (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) (1 / 2)) (Ico (0 : ℝ) (1 / 2))
    rw [← Measure.volume_eq_prod ℝ ℝ] at h
    exact h
  have hint1 : ∫ t in Ico (0 : ℝ) (1 / 2), rad j (2 * t) * rad k (2 * t) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, rad j s * rad k s := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_left (fun s ↦ rad j s * rad k s)
        (two_ne_zero : (2 : ℝ) ≠ 0),
      smul_eq_mul, show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    norm_num
  have hint2 : ∫ _ in Ico (0 : ℝ) (1 / 2), (1 : ℝ) = 1 / 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [h1, h2, hprod, hint1, hint2]
  split_ifs with hjk
  · subst hjk
    rw [intervalIntegral_rad_mul_self]
    norm_num
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [intervalIntegral_rad_mul_eq_zero j k hlt]
      ring
    · have hcomm : (fun s ↦ rad j s * rad k s) = fun s ↦ rad k s * rad j s := by
        ext s; ring
      rw [hcomm, intervalIntegral_rad_mul_eq_zero k j hgt]
      ring

private lemma erratum4BasisLp_integral_eq_zero (k : ℕ) :
    ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
      erratum4BasisLp k x = 0 := by
  have h1 : ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
      erratum4BasisLp k x = ∫ x in erratum4Square, rad k (2 * x 0) := by
    rw [integral_congr_ae (erratum4BasisLp_coeFn k)]
    dsimp only [erratum4BasisFun]
    rw [setIntegral_indicator erratum4Square_measurableSet,
      inter_eq_right.mpr erratum4Square_subset_ball]
  have h2 : ∫ x in erratum4Square, rad k (2 * x 0) =
      ∫ p in Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
        (fun t ↦ rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 := by
    rw [erratum4Square_preimage]
    have hmp := measurePreserving_euclideanTwoProdEquiv.setIntegral_preimage_emb
      euclideanTwoProdEquiv.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (fun t ↦ rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2)
      (Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2))
    simpa [euclideanTwoProdEquiv, MeasurableEquiv.finTwoArrow] using hmp
  have hprod : ∫ p in Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
      (fun t ↦ rad k (2 * t)) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 =
      (∫ t in Ico (0 : ℝ) (1 / 2), rad k (2 * t)) *
        ∫ _ in Ico (0 : ℝ) (1 / 2), (1 : ℝ) := by
    have h := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun t ↦ rad k (2 * t)) (fun _ : ℝ ↦ (1 : ℝ))
      (Ico (0 : ℝ) (1 / 2)) (Ico (0 : ℝ) (1 / 2))
    rw [← Measure.volume_eq_prod ℝ ℝ] at h
    exact h
  have hint1 : ∫ t in Ico (0 : ℝ) (1 / 2), rad k (2 * t) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, rad k s := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_left (rad k) (two_ne_zero : (2 : ℝ) ≠ 0),
      smul_eq_mul, show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    norm_num
  rw [h1, h2, hprod, hint1, intervalIntegral_rad_eq_zero k, mul_zero, zero_mul]

private lemma tendsto_erratum4BasisLp_weak_zero :
    Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain) (erratum4BasisLp k))
      atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace ℝ (DensityField sampleElasticDomain)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro L
  rw [map_zero]
  let w : DensityField sampleElasticDomain :=
    (InnerProductSpace.toDual ℝ (DensityField sampleElasticDomain)).symm L
  have hL : ∀ v, L v = ⟪w, v⟫_ℝ := fun v ↦ by
    simp only [w, InnerProductSpace.toDual_symm_apply]
  have hbessel : ∀ N : ℕ, ∑ k ∈ Finset.range N, ⟪w, erratum4BasisLp k⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 / 4 := by
    intro N
    let z : DensityField sampleElasticDomain :=
      ∑ k ∈ Finset.range N, (4 * ⟪w, erratum4BasisLp k⟫_ℝ) • erratum4BasisLp k
    have hnn : 0 ≤ ‖w - z‖ ^ 2 := sq_nonneg _
    have hnorm_sq : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, z⟫_ℝ + ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z w]
      ring
    have hwz : ⟪w, z⟫_ℝ = 4 * ∑ k ∈ Finset.range N, ⟪w, erratum4BasisLp k⟫_ℝ ^ 2 := by
      dsimp only [z]
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    have hzz : ‖z‖ ^ 2 = 4 * ∑ k ∈ Finset.range N, ⟪w, erratum4BasisLp k⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [z]
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hjmem ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      have hsingle : ∑ k ∈ Finset.range N, ⟪erratum4BasisLp j,
          (4 * ⟪w, erratum4BasisLp k⟫_ℝ) • erratum4BasisLp k⟫_ℝ =
          (4 * ⟪w, erratum4BasisLp j⟫_ℝ) * (1 / 4 : ℝ) := by
        rw [Finset.sum_eq_single j]
        · rw [real_inner_smul_right, erratum4BasisLp_inner j j, ite_eq_left rfl]
        · intro k _ hkj
          rw [real_inner_smul_right, erratum4BasisLp_inner j k, ite_eq_right (Ne.symm hkj),
            mul_zero]
        · intro hj
          exact absurd hjmem hj
      rw [hsingle]
      ring
    linarith [hnn, hnorm_sq, hwz, hzz]
  have hsum : Summable fun k ↦ ⟪w, erratum4BasisLp k⟫_ℝ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbessel
  have htend_sq := hsum.tendsto_atTop_zero
  have htend : Tendsto (fun k ↦ ⟪w, erratum4BasisLp k⟫_ℝ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at htend_sq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_sq] at hlt
    rw [Real.dist_eq, sub_zero]
    have habs := sq_lt_sq.mp hlt
    rwa [abs_of_pos hε] at habs
  simpa only [hL] using htend

private lemma erratum4SquareFun_memLp :
    MemLp (erratum4Square.indicator fun _ ↦ (1 : ℝ)) 2
      (volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have _ := sampleElasticDomain.isFiniteMeasure
  refine MemLp.of_le_mul (c := (1 : ℝ)) (memLp_const (1 : ℝ))
    (measurable_const.indicator erratum4Square_measurableSet).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  by_cases hx : x ∈ erratum4Square
  · rw [indicator_of_mem hx, abs_one]
  · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one

private noncomputable def erratum4SquareLp : DensityField sampleElasticDomain :=
  erratum4SquareFun_memLp.toLp (erratum4Square.indicator (fun _ ↦ (1 : ℝ)))

private lemma erratum4SquareLp_coeFn :
    (erratum4SquareLp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      erratum4Square.indicator (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp erratum4SquareFun_memLp

private lemma tendsto_const_add_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {f : ℕ → E} {b : E}
    (hf : Tendsto (fun k ↦ toWeakSpace ℝ E (f k)) atTop (𝓝 (toWeakSpace ℝ E b))) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (a + f k)) atTop (𝓝 (toWeakSpace ℝ E (a + b))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf ⊢
  intro L
  have h1 := hf L
  simpa only [map_add] using tendsto_const_nhds.add h1

private lemma tendsto_smul_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℕ → E} {b : E}
    (hf : Tendsto (fun k ↦ toWeakSpace ℝ E (f k)) atTop (𝓝 (toWeakSpace ℝ E b))) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (c • f k)) atTop (𝓝 (toWeakSpace ℝ E (c • b))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf ⊢
  intro L
  have h1 := hf L
  simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul h1

/-- Counterexample refuting weak sequential closedness of `admissibleVoidPairSet`
(`eq:RfDf`, `responsive.tex:718-723, 737`) in `L²(Ω)²`: using `ρMin = 1/2`, `Vr = 1/16`,
`V₀ = |Ω|`, the oscillating Rademacher pair sequence `(φ_k, ρ_k)` lies in `D_f × R_f`, converges
weakly in `L²(Ω)²` to `(φBar, ρBar)`, yet `∫_Ω ρBar φBar dx = 3/32 > 1/16 = V̄_r`. -/
theorem not_isWeakSeqClosed_admissibleVoidPairSet :
    ¬ TauCeti.IsWeakSeqClosed
      (admissibleVoidPairSet sampleElasticDomain (1 / 2) (1 / 16) sampleElasticDomain.vol) := by
  intro hclosed
  let qChar := erratum4SquareLp
  let φ : ℕ → DensityField sampleElasticDomain := fun k ↦ (1 / 2 : ℝ) • (qChar + erratum4BasisLp k)
  let ρ : ℕ → DensityField sampleElasticDomain := fun k ↦
    DensityField.const sampleElasticDomain (1 / 2) + (1 / 4 : ℝ) • (qChar - erratum4BasisLp k)
  let φBar : DensityField sampleElasticDomain := (1 / 2 : ℝ) • qChar
  let ρBar : DensityField sampleElasticDomain :=
    DensityField.const sampleElasticDomain (1 / 2) + (1 / 4 : ℝ) • qChar
  have hmem : ∀ k, (φ k, ρ k) ∈
      admissibleVoidPairSet sampleElasticDomain (1 / 2) (1 / 16) sampleElasticDomain.vol := by
    intro k
    have hφ_ae : ∀ᵐ x ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
        (φ k) x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (qChar + erratum4BasisLp k),
        Lp.coeFn_add qChar (erratum4BasisLp k), erratum4SquareLp_coeFn,
        erratum4BasisLp_coeFn k] with x hsm hadd hq hk
      rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul, hq, hk]
      dsimp only [erratum4BasisFun]
      by_cases hx : x ∈ erratum4Square
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hbd := rad_abs_le_one k (2 * x 0)
        rw [abs_le] at hbd
        constructor <;> linarith
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        norm_num
    have hρ_ae : ∀ᵐ x ∂(volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))),
        (ρ k) x ∈ Icc (1 / 2 : ℝ) 1 := by
      filter_upwards [Lp.coeFn_add (DensityField.const sampleElasticDomain (1 / 2))
          ((1 / 4 : ℝ) • (qChar - erratum4BasisLp k)),
        DensityField.coeFn_const sampleElasticDomain (1 / 2),
        Lp.coeFn_smul (1 / 4 : ℝ) (qChar - erratum4BasisLp k),
        Lp.coeFn_sub qChar (erratum4BasisLp k), erratum4SquareLp_coeFn,
        erratum4BasisLp_coeFn k] with x hadd hc hsm hsub hq hk
      rw [hadd, Pi.add_apply, hc, Function.const_apply, hsm, Pi.smul_apply, smul_eq_mul,
        hsub, Pi.sub_apply, hq, hk]
      dsimp only [erratum4BasisFun]
      by_cases hx : x ∈ erratum4Square
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hbd := rad_abs_le_one k (2 * x 0)
        rw [abs_le] at hbd
        constructor <;> linarith
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        norm_num
    have hρ_vol : ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))), (ρ k) x ≤
        sampleElasticDomain.vol := by
      have _ := sampleElasticDomain.isFiniteMeasure
      calc ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))), (ρ k) x
          ≤ ∫ _ in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) :=
            integral_mono_ae ((Lp.memLp (ρ k)).integrable one_le_two) (integrable_const 1)
              (hρ_ae.mono fun _ h ↦ h.2)
        _ = sampleElasticDomain.vol := by
            have hvol : ∫ _ in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
                (1 : ℝ) = sampleElasticDomain.vol := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
                ← sampleElasticDomain.vol_def]
            exact hvol
    have hprod_ae : (fun x ↦ (ρ k) x * (φ k) x) =ᵐ[
        volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ (1 / 4 : ℝ) * (qChar x + erratum4BasisLp k x) := by
      filter_upwards [Lp.coeFn_add (DensityField.const sampleElasticDomain (1 / 2))
          ((1 / 4 : ℝ) • (qChar - erratum4BasisLp k)),
        DensityField.coeFn_const sampleElasticDomain (1 / 2),
        Lp.coeFn_smul (1 / 4 : ℝ) (qChar - erratum4BasisLp k),
        Lp.coeFn_sub qChar (erratum4BasisLp k),
        Lp.coeFn_smul (1 / 2 : ℝ) (qChar + erratum4BasisLp k),
        Lp.coeFn_add qChar (erratum4BasisLp k), erratum4SquareLp_coeFn,
        erratum4BasisLp_coeFn k] with x hadd hc hsm1 hsub hsm2 hadd2 hq hk
      rw [hadd, Pi.add_apply, hc, Function.const_apply, hsm1, Pi.smul_apply, smul_eq_mul,
        hsub, Pi.sub_apply, hsm2, Pi.smul_apply, smul_eq_mul, hadd2, Pi.add_apply, hq, hk]
      dsimp only [erratum4BasisFun]
      by_cases hx : x ∈ erratum4Square
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hx0 : 2 * x 0 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
        have hsq := rad_sq_eq_one_of_mem k hx0
        calc (1 / 2 + 1 / 4 * (1 - rad k (2 * x 0))) * (1 / 2 * (1 + rad k (2 * x 0)))
            = 1 / 4 * (1 + rad k (2 * x 0)) + 1 / 8 * (1 - rad k (2 * x 0) ^ 2) := by ring
          _ = 1 / 4 * (1 + rad k (2 * x 0)) := by rw [hsq, sub_self, mul_zero, add_zero]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        ring
    have hq_int : ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))), qChar x =
        1 / 4 := by
      rw [integral_congr_ae erratum4SquareLp_coeFn,
        setIntegral_indicator erratum4Square_measurableSet,
        inter_eq_right.mpr erratum4Square_subset_ball, setIntegral_const, smul_eq_mul, mul_one,
        erratum4Square_volume_real]
    have hprod_int : ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
        (ρ k) x * (φ k) x ≤ 1 / 16 := by
      have _ := sampleElasticDomain.isFiniteMeasure
      rw [integral_congr_ae hprod_ae, integral_const_mul,
        integral_add ((Lp.memLp qChar).integrable one_le_two)
          ((Lp.memLp (erratum4BasisLp k)).integrable one_le_two),
        hq_int, erratum4BasisLp_integral_eq_zero k]
      norm_num
    rw [mem_admissibleVoidPairSet_iff, mem_admissibleDensitySet_iff]
    exact ⟨⟨hρ_ae, hρ_vol⟩, hφ_ae, hprod_int⟩
  have hweak_φ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain) (φ k))
      atTop (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain) φBar)) := by
    have hadd : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain)
        (qChar + erratum4BasisLp k)) atTop
        (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain) (qChar + 0))) :=
      tendsto_const_add_weak qChar (by simpa using tendsto_erratum4BasisLp_weak_zero)
    simpa [φ, φBar, add_zero] using tendsto_smul_weak (1 / 2 : ℝ) hadd
  have hweak_ρ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain) (ρ k))
      atTop (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain) ρBar)) := by
    have hneg : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain)
        (-(erratum4BasisLp k))) atTop
        (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain)
          (-(0 : DensityField sampleElasticDomain)))) :=
      by simpa only [neg_one_smul] using
        tendsto_smul_weak (-1 : ℝ) (by simpa using tendsto_erratum4BasisLp_weak_zero)
    have hsub : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain)
        (qChar - erratum4BasisLp k)) atTop
        (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain) (qChar + -0))) := by
      simpa only [sub_eq_add_neg] using tendsto_const_add_weak qChar hneg
    have hsm : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField sampleElasticDomain)
        ((1 / 4 : ℝ) • (qChar - erratum4BasisLp k))) atTop
        (𝓝 (toWeakSpace ℝ (DensityField sampleElasticDomain) ((1 / 4 : ℝ) • qChar))) := by
      simpa only [neg_zero, add_zero] using tendsto_smul_weak (1 / 4 : ℝ) hsub
    exact tendsto_const_add_weak (DensityField.const sampleElasticDomain (1 / 2)) hsm
  have hweak_pair : Tendsto (fun k ↦ toWeakSpace ℝ _ (φ k, ρ k)) atTop
      (𝓝 (toWeakSpace ℝ _ (φBar, ρBar))) :=
    tendsto_toWeakSpace_prod_of_components sampleElasticDomain hweak_φ hweak_ρ
  have hlim_mem := (TauCeti.isWeakSeqClosed_iff.mp hclosed) hmem hweak_pair
  rw [mem_admissibleVoidPairSet_iff] at hlim_mem
  have hlim_ae : (fun x ↦ ρBar x * φBar x) =ᵐ[
      volume.restrict (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2)))]
      erratum4Square.indicator (fun _ ↦ (3 / 8 : ℝ)) := by
    filter_upwards [Lp.coeFn_add (DensityField.const sampleElasticDomain (1 / 2))
        ((1 / 4 : ℝ) • qChar), DensityField.coeFn_const sampleElasticDomain (1 / 2),
      Lp.coeFn_smul (1 / 4 : ℝ) qChar, Lp.coeFn_smul (1 / 2 : ℝ) qChar,
      erratum4SquareLp_coeFn] with x hadd hc hsm1 hsm2 hq
    rw [hadd, Pi.add_apply, hc, Function.const_apply, hsm1, Pi.smul_apply, smul_eq_mul,
      hsm2, Pi.smul_apply, smul_eq_mul, hq]
    by_cases hx : x ∈ erratum4Square
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      norm_num
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      norm_num
  have hlim_int : ∫ x in (sampleElasticDomain.dom : Set (EuclideanSpace ℝ (Fin 2))),
      ρBar x * φBar x = 3 / 32 := by
    rw [integral_congr_ae hlim_ae, setIntegral_indicator erratum4Square_measurableSet,
      inter_eq_right.mpr erratum4Square_subset_ball, setIntegral_const, smul_eq_mul,
      erratum4Square_volume_real]
    norm_num
  linarith [hlim_mem.2.2, hlim_int]

end Erratum4WeakClosedness

end Papers.arxiv_2107_08895
