module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import PaperLib.Probability.StochasticGeometry.StoppingSet.Basic
public import PaperLib.Probability.StochasticGeometry.StoppingSet.StrongMarkov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_08825.Defs
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Locally Adaptive Stopping-Set Access Policies and Conditional Success Probability (Section V)

Formalizes Section V.A and Lemma 4 of `arXiv:2109.08825v1` (Yang, Arafa, Quek, Poor) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Local stopping-set policies (eqs. (33)–(35b))**: `IsLocalAccessPolicy`,
   `shiftedAccessProb`, `interferenceDistanceRatio`, and nontrivial stopping-set witnesses.
2. **Conditional transmission success probability given `W` (repaired Lemma 4, eq. (36))**:
   `condExp_condTxSucProb_stoppedCompact`, `condExp_condTxSucProb_countableRange`,
   `condExp_condTxSucProb_compact`, `repairedCondTxSucProbGivenW`,
   `repairedCondTxSucProbGivenW_eq_split`, `exists_condExp_condTxSucProb_nonvacuous_witness`, and
   counterexamples for the omitted intensity `lam` and wrong index `j ≠ 0` vs `j ≠ i`.

See `Papers.arxiv_2109_08825.LocallyAdaptiveOpt` for Theorem 4 decoupled fixed-point
optimization, Algorithm 1, and Remarks 4–5.

## Source correspondence

* `AoI_RAN_TWC_v3.tex`:
  - Section V.A (lines 575–614, eqs. (33)–(35b)).
  - Section V.B, Lemma 4 (lines 619–639, eq. (36) `equ:CndTXSucProb_Domint`).

## Formalization Notes

1. **Lemma 4 (line 622, eq. (36))**: omits spatial intensity `lam` in the exterior integral over
   `ℝ² \ W` and writes `j ≠ 0` instead of `j ≠ i` for a generic link `i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section V.A: Local stopping-set access policies and distance ratios -/

/-- A local stopping-set channel access policy `(W, eta)` consists of a compact stopping set `W`
on `Measure (EuclideanSpace ℝ (Fin 2))`, a `stoppedCompactMeasureAlgebra W`-measurable function
`eta`, and feasibility `eta ν ∈ [0, 1]` for every spatial point configuration `ν`. -/
def IsLocalAccessPolicy
    (W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) : Prop :=
  IsCompactStoppingSet W ∧ Measurable[stoppedCompactMeasureAlgebra W] eta ∧
    ∀ ν, eta ν ∈ Set.Icc (0 : ℝ) 1

/-- Defining equivalence for `IsLocalAccessPolicy`. -/
theorem isLocalAccessPolicy_iff
    (W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    IsLocalAccessPolicy W eta ↔
      IsCompactStoppingSet W ∧ Measurable[stoppedCompactMeasureAlgebra W] eta ∧
        ∀ ν, eta ν ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

section
variable {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
  {eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ}

/-- Extracting `IsCompactStoppingSet W` from `IsLocalAccessPolicy`. -/
theorem IsLocalAccessPolicy.isCompactStoppingSet (h : IsLocalAccessPolicy W eta) :
    IsCompactStoppingSet W := h.1

/-- Extracting `stoppedCompactMeasureAlgebra W`-measurability from `IsLocalAccessPolicy`. -/
theorem IsLocalAccessPolicy.measurable_stopped (h : IsLocalAccessPolicy W eta) :
    Measurable[stoppedCompactMeasureAlgebra W] eta := h.2.1

/-- Every local stopping-set access policy is Giry-measurable. -/
theorem IsLocalAccessPolicy.measurable (h : IsLocalAccessPolicy W eta) : Measurable eta :=
  h.2.1.mono h.1.stoppedCompactMeasureAlgebra_le le_rfl

/-- Every local stopping-set access policy takes values in `[0, 1]`. -/
theorem IsLocalAccessPolicy.mem_Icc (h : IsLocalAccessPolicy W eta)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) : eta ν ∈ Set.Icc (0 : ℝ) 1 := h.2.2 ν

end

/-- Every constant policy `c ∈ [0, 1]` on a compact stopping set is a local access policy. -/
theorem isLocalAccessPolicy_const
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsLocalAccessPolicy W (fun _ ↦ c) := ⟨hW, measurable_const, fun _ ↦ hc⟩

/-- Non-constant intended-domain witness of `IsLocalAccessPolicy` using `shellHitBall`. -/
theorem exists_nontrivial_isLocalAccessPolicy :
    ∃ (W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
      (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ),
      IsLocalAccessPolicy W eta ∧ eta (Measure.dirac 0) ≠ eta 0 := by
  classical
  let r : Fin 2 → ℝ := ![1, 2]
  have hrm : Monotone r := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
  let W := shellHitBall (d := 2) r 1
  have hW : IsCompactStoppingSet W := isCompactStoppingSet_shellHitBall hrm 1
  let A : Set (Measure (EuclideanSpace ℝ (Fin 2))) := {ν | W ν ⊆ Metric.closedBall 0 1}
  let eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ν ↦ if ν ∈ A then 1 / 4 else 3 / 4
  refine ⟨W, eta, ⟨hW, Measurable.ite (hW.measurableSet_subset_stoppedCompactMeasureAlgebra
    (isCompact_closedBall 0 1)) measurable_const measurable_const, fun ν ↦ by
      dsimp only [eta]; split_ifs <;> constructor <;> norm_num⟩, ?_⟩
  have hdirac : Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) ∈ A := by
    have hle := (shellHitIndex_le_iff (d := 2) hrm (c := 1) (j := 0) (by decide)
      (Measure.dirac 0)).mpr (by simp [r])
    simpa [A, W, shellHitBall_def, r] using Metric.closedBall_subset_closedBall (hrm hle)
  have hzero1 : shellHitIndex (d := 2) r 1 0 = 1 :=
    (Fin.lt_or_eq_of_le (Fin.le_last _)).resolve_left fun hlt ↦ by
      have h0 := (shellHitIndex_le_iff (d := 2) hrm
        (by decide : (0 : Fin 2) < Fin.last 1) 0).mp (Nat.le_of_lt_succ hlt)
      simp at h0
  have hzero : (0 : Measure (EuclideanSpace ℝ (Fin 2))) ∉ A := fun hsub ↦ by
    simp only [A, Set.mem_ofPred_eq, W, shellHitBall_def, hzero1, r,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hsub
    have := hsub (show EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈ Metric.closedBall 0 2 by simp)
    simp [Metric.mem_closedBall, dist_zero_right] at this
  simp [eta, hdirac, hzero]; norm_num

/-- Spatially shifted channel access probability `γ_i^Φ = η_W(S_{X_i} Φ)` evaluated at node
location `x` via `Measure.shift`. -/
def shiftedAccessProb (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  eta (nu.shift x)

/-- Defining equation for `shiftedAccessProb`. -/
theorem shiftedAccessProb_def (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedAccessProb eta nu x = eta (nu.shift x) := (rfl)

/-- Evaluation lemma for `shiftedAccessProb`. -/
@[simp]
theorem shiftedAccessProb_apply (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedAccessProb eta nu x = eta (nu.shift x) := (rfl)

/-- At the origin `x = 0`, `shiftedAccessProb eta nu 0 = eta nu`. -/
theorem shiftedAccessProb_zero (eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) :
    shiftedAccessProb eta nu 0 = eta nu := by rw [shiftedAccessProb_def, Measure.shift_zero]

/-- Shifted access probabilities inherit the `[0, 1]` bounds of `IsLocalAccessPolicy`. -/
theorem shiftedAccessProb_mem_Icc
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    {eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (h : IsLocalAccessPolicy W eta)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedAccessProb eta nu x ∈ Set.Icc (0 : ℝ) 1 := h.mem_Icc (nu.shift x)

/-- For fixed `x`, `nu ↦ shiftedAccessProb eta nu x` is Giry-measurable. -/
theorem measurable_shiftedAccessProb_measure
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    {eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (h : IsLocalAccessPolicy W eta)
    (x : EuclideanSpace ℝ (Fin 2)) : Measurable (fun nu ↦ shiftedAccessProb eta nu x) :=
  h.measurable.comp (Measure.measurable_shift x)

/-- For any locally finite measure `nu`, `x ↦ shiftedAccessProb eta nu x` is measurable. -/
theorem measurable_shiftedAccessProb_spatial
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    {eta : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ} (h : IsLocalAccessPolicy W eta)
    (nu : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasureOnCompacts nu] :
    Measurable (shiftedAccessProb eta nu) := by
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Metric.ball 0 ((n : ℝ) + 1)
  have hcov : ⋃ n, E n = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact mem_iUnion.mpr ⟨n, by simp [E]; linarith⟩
  have hm := Measure.measurable_indicator_forall_lt_top_shift
    (fun _ ↦ Metric.isOpen_ball.measurableSet) hcov
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ nu.shift x) = fun x ↦
      {q : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) |
        ∀ n, q.2 (E n) < ∞}.indicator (fun q ↦ q.2.shift q.1) (x, nu) := funext fun x ↦ by
    rw [Set.indicator_of_mem]; exact fun n ↦ (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1)).measure_lt_top
  exact h.measurable.comp (heq ▸ hm.comp (measurable_id.prodMk measurable_const))

/-- Normalized interference distance ratio `D_{ji} = ‖x - y‖ ^ α / (θ * r ^ α)`. -/
def interferenceDistanceRatio (theta r alpha : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y‖ ^ alpha / (theta * r ^ alpha)

/-- Defining equation for `interferenceDistanceRatio`. -/
theorem interferenceDistanceRatio_def (theta r alpha : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    interferenceDistanceRatio theta r alpha x y = ‖x - y‖ ^ alpha / (theta * r ^ alpha) := (rfl)

/-- Evaluation lemma for `interferenceDistanceRatio`. -/
@[simp]
theorem interferenceDistanceRatio_apply (theta r alpha : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    interferenceDistanceRatio theta r alpha x y = ‖x - y‖ ^ alpha / (theta * r ^ alpha) := (rfl)

/-- Symmetry of `interferenceDistanceRatio` in the two spatial locations. -/
theorem interferenceDistanceRatio_symm (theta r alpha : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    interferenceDistanceRatio theta r alpha x y =
      interferenceDistanceRatio theta r alpha y x := by
  simp only [interferenceDistanceRatio_def, norm_sub_rev]

/-- Evaluation at `y = 0`: `D(x, 0) = ‖x‖ ^ α / (θ * r ^ α)`. -/
theorem interferenceDistanceRatio_zero_right (theta r alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    interferenceDistanceRatio theta r alpha x 0 = ‖x‖ ^ alpha / (theta * r ^ alpha) := by simp

/-- Nonnegativity of `interferenceDistanceRatio` for `0 < θ` and `0 < r`. -/
theorem interferenceDistanceRatio_nonneg {theta r alpha : ℝ} (htheta : 0 < theta) (hr : 0 < r)
    (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ interferenceDistanceRatio theta r alpha x y := by
  rw [interferenceDistanceRatio_def]; positivity

/-- Strict positivity of `interferenceDistanceRatio` for `x ≠ y`, `0 < θ`, `0 < r`. -/
theorem interferenceDistanceRatio_pos {theta r alpha : ℝ} (htheta : 0 < theta) (hr : 0 < r)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    0 < interferenceDistanceRatio theta r alpha x y :=
  div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) alpha)
    (mul_pos htheta (Real.rpow_pos_of_pos hr alpha))

/-! ### Section V.B (Lemma 4): Conditional transmission success probability given `W` -/

/-- Extended nonnegative log-factor integrand
`if 1 - c z ≤ 0 then ⊤ else ofReal (-log (1 - c z))`. -/
def condProbLogIntegrand {β : Type*} (c : β → ℝ) (z : β) : ℝ≥0∞ :=
  if 1 - c z ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (1 - c z))

/-- Defining equation for `condProbLogIntegrand`. -/
theorem condProbLogIntegrand_def {β : Type*} (c : β → ℝ) (z : β) :
    condProbLogIntegrand c z =
      if 1 - c z ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (1 - c z)) := (rfl)

/-- Measurability of `condProbLogIntegrand c` for measurable `c`. -/
@[fun_prop]
theorem measurable_condProbLogIntegrand {β : Type*} [MeasurableSpace β] {c : β → ℝ}
    (hc : Measurable c) : Measurable (condProbLogIntegrand c) :=
  Measurable.ite (measurableSet_le (measurable_const.sub hc) measurable_const)
    measurable_const (measurable_const.sub hc).log.neg.ennreal_ofReal

/-- For `0 ≤ c z ≤ 1`, `(ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞) = ofReal (1 - c z)`. -/
theorem expNeg_condProbLogIntegrand {β : Type*} {c : β → ℝ} {z : β}
    (hc0 : 0 ≤ c z) (hc1 : c z ≤ 1) :
    (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞) = ENNReal.ofReal (1 - c z) := by
  rw [condProbLogIntegrand_def]; split_ifs with hle
  · rw [ENNReal.expNeg_top, ENNReal.coe_zero, le_antisymm hc1 (sub_nonpos.mp hle), sub_self,
      ENNReal.ofReal_zero]
  · have hpos : 0 < 1 - c z := lt_of_not_ge hle
    rw [ENNReal.ofReal_eq_coe_nnreal (neg_nonneg.mpr (Real.log_nonpos hpos.le
      (sub_le_self 1 hc0))), ENNReal.expNeg_coe]
    change (Real.toNNReal (Real.exp (-(-Real.log (1 - c z)))) : ℝ≥0∞) = ENNReal.ofReal (1 - c z)
    rw [neg_neg, Real.exp_log hpos, ENNReal.ofReal]

/-- For `0 ≤ c z ≤ 1`, `1 - (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞) = ofReal (c z)`. -/
theorem one_sub_expNeg_condProbLogIntegrand {β : Type*} {c : β → ℝ} {z : β}
    (hc0 : 0 ≤ c z) (hc1 : c z ≤ 1) :
    1 - (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞) = ENNReal.ofReal (c z) := by
  rw [expNeg_condProbLogIntegrand hc0 hc1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hc1)]; ring_nf

private lemma coe_expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ) = Real.exp (-y) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- Product evaluation of `condProbLogIntegrand` against `∑ j ∈ S, Measure.dirac (X j)`. -/
theorem coe_expNeg_lintegral_condProbLogIntegrand_finset {ι β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (S : Finset ι) {X : ι → β} {c : β → ℝ}
    (hc0 : ∀ j ∈ S, 0 ≤ c (X j)) (hc1 : ∀ j ∈ S, c (X j) ≤ 1) :
    ((ENNReal.expNeg (∫⁻ z, condProbLogIntegrand c z ∂(∑ j ∈ S, Measure.dirac (X j))) :
        ℝ≥0) : ℝ) = ∏ j ∈ S, (1 - c (X j)) := by
  classical
  by_cases hhit : ∃ j ∈ S, c (X j) = 1
  · obtain ⟨j₀, hj₀, hcj⟩ := hhit
    have htop : condProbLogIntegrand c (X j₀) = ⊤ := by
      simp [condProbLogIntegrand_def, hcj]
    have hlint_top :
        ∫⁻ z, condProbLogIntegrand c z ∂(∑ j ∈ S, Measure.dirac (X j)) = ⊤ := by
      rw [lintegral_finsetSum_measure, ← Finset.add_sum_erase S _ hj₀,
        lintegral_dirac, htop, top_add]
    rw [hlint_top, ENNReal.expNeg_top, NNReal.coe_zero,
      (Finset.prod_eq_zero (f := fun j ↦ 1 - c (X j)) hj₀ (by rw [hcj, sub_self])).symm]
  · push Not at hhit
    have hpos : ∀ j ∈ S, 0 < 1 - c (X j) := fun j hj ↦
      sub_pos.mpr (lt_of_le_of_ne (hc1 j hj) (hhit j hj))
    have hnn : ∀ j ∈ S, 0 ≤ -Real.log (1 - c (X j)) := fun j hj ↦
      neg_nonneg.mpr (Real.log_nonpos (hpos j hj).le (sub_le_self 1 (hc0 j hj)))
    have hterm (j : ι) (hj : j ∈ S) : ∫⁻ z, condProbLogIntegrand c z ∂Measure.dirac (X j) =
        ENNReal.ofReal (-Real.log (1 - c (X j))) := by
      rw [lintegral_dirac, condProbLogIntegrand_def]; split_ifs with hle
      exacts [absurd (hpos j hj) hle.not_gt, rfl]
    rw [lintegral_finsetSum_measure, Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg hnn, coe_expNeg_ofReal_eq (Finset.sum_nonneg hnn),
      ← Finset.sum_neg_distrib]
    simp_rw [neg_neg, Real.exp_sum]
    exact Finset.prod_congr rfl fun j hj ↦ Real.exp_log (hpos j hj)

/-- Exterior Poisson interference constant
`B(W) = lam * aMean * ∫ x in Wᶜ, (1 + ‖x‖ ^ α / (θ * r ^ α))⁻¹`. -/
def outsideWindowInterfConst (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  lam * aMean * ∫ x in Wᶜ, (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹

/-- Defining equation for `outsideWindowInterfConst`. -/
theorem outsideWindowInterfConst_def (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) :
    outsideWindowInterfConst theta r alpha lam aMean W =
      lam * aMean * ∫ x in Wᶜ, (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹ := (rfl)

/-- Evaluation lemma for `outsideWindowInterfConst`. -/
@[simp]
theorem outsideWindowInterfConst_apply (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) :
    outsideWindowInterfConst theta r alpha lam aMean W =
      lam * aMean * ∫ x in Wᶜ, (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹ := (rfl)

/-- Exterior Poisson interference constant centered at receiver location `y_i`:
`B(W, y_i) = lam * aMean * ∫ x in Wᶜ, (1 + ‖x - y_i‖ ^ α / (θ * r ^ α))⁻¹`. -/
def outsideWindowInterfConstAt (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) (y_i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * aMean * ∫ x in Wᶜ, (1 + ‖x - y_i‖ ^ alpha / (theta * r ^ alpha))⁻¹

/-- Defining equation for `outsideWindowInterfConstAt`. -/
theorem outsideWindowInterfConstAt_def (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) (y_i : EuclideanSpace ℝ (Fin 2)) :
    outsideWindowInterfConstAt theta r alpha lam aMean W y_i =
      lam * aMean * ∫ x in Wᶜ, (1 + ‖x - y_i‖ ^ alpha / (theta * r ^ alpha))⁻¹ := (rfl)

/-- Evaluation lemma for `outsideWindowInterfConstAt`. -/
@[simp]
theorem outsideWindowInterfConstAt_apply (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) (y_i : EuclideanSpace ℝ (Fin 2)) :
    outsideWindowInterfConstAt theta r alpha lam aMean W y_i =
      lam * aMean * ∫ x in Wᶜ, (1 + ‖x - y_i‖ ^ alpha / (theta * r ^ alpha))⁻¹ := (rfl)

/-- At `y_i = 0`, `outsideWindowInterfConstAt` reduces to `outsideWindowInterfConst`. -/
theorem outsideWindowInterfConstAt_zero_right (theta r alpha lam aMean : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin 2))) :
    outsideWindowInterfConstAt theta r alpha lam aMean W 0 =
      outsideWindowInterfConst theta r alpha lam aMean W := by
  simp only [outsideWindowInterfConstAt, outsideWindowInterfConst, sub_zero]

/-- Integrability of `x ↦ (1 + ‖x‖ ^ α / (θ * r ^ α))⁻¹` on `EuclideanSpace ℝ (Fin 2)` for
`2 < α`, `0 < θ`, and `0 < r`. -/
theorem integrable_one_add_norm_rpow_inv {theta r alpha : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹) volume := by
  refine (integrable_comp_norm_euclideanTwo
    (f := fun u : ℝ ↦ (1 + u ^ alpha / (theta * r ^ alpha))⁻¹)).mpr ?_
  let C : ℝ := theta * r ^ alpha
  have hC : 0 < C := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ u • (1 + u ^ alpha / C)⁻¹) volume :=
    (measurable_id.smul ((measurable_const.add
      ((measurable_id.pow_const alpha).div_const C)).inv)).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ ↦ u • (1 + u ^ alpha / C)⁻¹) (Set.Ioc 0 1) volume :=
    ((integrableOn_const (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne).mono_set
      Set.Ioc_subset_Icc_self).mono' hm.restrict (by
        rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun u ⟨hu0, hu1⟩ ↦ ?_
        rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right hu0.le (inv_le_one_of_one_le₀
          (by linarith [div_nonneg (Real.rpow_nonneg hu0.le alpha) hC.le]))).trans hu1)
  have h2 : IntegrableOn (fun u : ℝ ↦ u • (1 + u ^ alpha / C)⁻¹) (Set.Ioi 1) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - alpha < -1) one_pos).const_mul C).mono'
      hm.restrict (by
        rw [ae_restrict_iff' measurableSet_Ioi]; refine ae_of_all _ fun u (hu : 1 < u) ↦ ?_
        have hu0 : 0 < u := zero_lt_one.trans hu
        have hinv : (1 + u ^ alpha / C)⁻¹ ≤ C * u ^ (-alpha) := (inv_anti₀ (div_pos
          (Real.rpow_pos_of_pos hu0 alpha) hC) (le_add_of_nonneg_left zero_le_one)).trans_eq
          (by rw [inv_div, div_eq_mul_inv, Real.rpow_neg hu0.le, mul_comm])
        rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left hinv hu0.le).trans_eq ?_
        rw [mul_left_comm]; nth_rw 1 [← Real.rpow_one u]
        rw [← Real.rpow_add hu0, sub_eq_add_neg])
  exact (h1.union h2).mono_set fun t (ht : 0 < t) ↦
    if h : t ≤ 1 then Or.inl ⟨ht, h⟩ else Or.inr (lt_of_not_ge h)

private lemma clampPair_mem_Icc (e : ℝ × ℝ) :
    (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ) ∈
      Set.Icc (0 : ℝ) 1 :=
  let h1 := (Set.projIcc (0 : ℝ) 1 zero_le_one e.1).2
  let h2 := (Set.projIcc (0 : ℝ) 1 zero_le_one e.2).2
  ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans (by norm_num)⟩

private lemma measurable_clampPair :
    Measurable fun e : ℝ × ℝ ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ) :=
  (measurable_subtype_coe.comp (continuous_projIcc.comp continuous_fst).measurable).mul
    (measurable_subtype_coe.comp (continuous_projIcc.comp continuous_snd).measurable)

private lemma measurable_condProbLogIntegrand_out (theta r alpha : ℝ)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    Measurable (condProbLogIntegrand fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      (Set.projIcc 0 1 zero_le_one z.2.1 : ℝ) * (Set.projIcc 0 1 zero_le_one z.2.2 : ℝ) /
        (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))) :=
  measurable_condProbLogIntegrand ((measurable_clampPair.comp measurable_snd).div
    (measurable_const.add
      ((((measurable_fst.sub measurable_const).norm).pow_const alpha).div_const _)))

private lemma lintegral_compl_prod_markLaw_eq
    {theta r alpha lam : ℝ} (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hlam : 0 ≤ lam) (markLaw : Measure (ℝ × ℝ)) [IsProbabilityMeasure markLaw]
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))
    ∫⁻ z in Sᶜ ×ˢ Set.univ,
        (1 - (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞))
        ∂((ENNReal.ofReal lam • volume).prod markLaw) =
      ENNReal.ofReal (outsideWindowInterfConstAt theta r alpha lam
        (∫ e, clamp e ∂markLaw) S y_i) := by
  intro clamp c
  have hclamp_int : Integrable clamp markLaw := Integrable.of_bound
    measurable_clampPair.aestronglyMeasurable 1 (ae_of_all _ fun e ↦ by
      rw [Real.norm_of_nonneg (clampPair_mem_Icc e).1]; exact (clampPair_mem_Icc e).2)
  have hI_nn : 0 ≤ ∫ e, clamp e ∂markLaw := integral_nonneg fun e ↦ (clampPair_mem_Icc e).1
  have hc_meas : Measurable c := (measurable_clampPair.comp measurable_snd).div
    (measurable_const.add
      ((((measurable_fst.sub measurable_const).norm).pow_const alpha).div_const _))
  rw [show (fun z ↦ 1 - (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞)) = fun z ↦
    ENNReal.ofReal (c z) from funext fun z ↦ one_sub_expNeg_condProbLogIntegrand
      (div_nonneg (clampPair_mem_Icc z.2).1 (by positivity))
      (div_le_one_of_le₀ ((clampPair_mem_Icc z.2).2.trans (le_add_of_nonneg_right
        (by positivity))) (by positivity))]
  let rlam : ℝ≥0 := ⟨lam, hlam⟩
  have hlam_coe : ENNReal.ofReal lam = (rlam : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hlam
  rw [show (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw =
      (rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw by rw [hlam_coe]; rfl,
    ← lintegral_indicator (hS.compl.prod MeasurableSet.univ), lintegral_prod _
      (hc_meas.ennreal_ofReal.indicator (hS.compl.prod MeasurableSet.univ)).aemeasurable]
  have hslice (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ e : ℝ × ℝ, (Sᶜ ×ˢ Set.univ).indicator (fun z ↦ ENNReal.ofReal (c z)) (x, e) ∂markLaw) =
        Sᶜ.indicator (fun x ↦ ENNReal.ofReal ((∫ e, clamp e ∂markLaw) *
          (1 + ‖x - y_i‖ ^ alpha / (theta * r ^ alpha))⁻¹)) x := by
    by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx, lintegral_congr fun e ↦
        Set.indicator_of_mem (⟨hx, trivial⟩ : (x, e) ∈ Sᶜ ×ˢ Set.univ) _,
        show (fun e : ℝ × ℝ ↦ ENNReal.ofReal (c (x, e))) = fun e ↦ ENNReal.ofReal (clamp e) *
          ENNReal.ofReal ((1 + ‖x - y_i‖ ^ alpha / (theta * r ^ alpha))⁻¹) from funext fun e ↦ by
            rw [← ENNReal.ofReal_mul (clampPair_mem_Icc e).1, ← div_eq_mul_inv],
        lintegral_mul_const _ measurable_clampPair.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hclamp_int (ae_of_all _ fun e ↦
          (clampPair_mem_Icc e).1), ← ENNReal.ofReal_mul hI_nn]
    · rw [Set.indicator_of_notMem hx, lintegral_congr fun e ↦
        Set.indicator_of_notMem (fun h : (x, e) ∈ Sᶜ ×ˢ Set.univ ↦ hx h.1) _]; simp
  simp_rw [hslice]
  rw [lintegral_indicator hS.compl, setLIntegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← hlam_coe, ← ofReal_integral_eq_lintegral_ofReal
      (((integrable_one_add_norm_rpow_inv htheta hr halpha).comp_sub_right
        y_i).const_mul _).integrableOn
      (ae_of_all _ fun _ ↦ mul_nonneg hI_nn (inv_nonneg.mpr (by positivity))),
    ← ENNReal.ofReal_mul hlam, integral_const_mul, outsideWindowInterfConstAt_def]
  congr 1; ring

private lemma measurable_expNeg_compl_fst {E : Type*} [MeasurableSpace E]
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {f : EuclideanSpace ℝ (Fin 2) × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin 2) × E) ↦
      ((ENNReal.expNeg (∫⁻ z in (W (μ.map Prod.fst))ᶜ ×ˢ Set.univ, f z ∂μ) : ℝ≥0) : ℝ) := by
  have hI (n : ℕ) : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin 2) × E) ↦
      ((ENNReal.expNeg (∫⁻ z in (dyadicApprox 2 n W (μ.map Prod.fst))ᶜ ×ˢ Set.univ,
        f z ∂μ) : ℝ≥0) : ℝ) := by
    have hWn := isCountableStoppingSet_dyadicApprox 2 n hW
    have : Countable (dyadicFamilyStar 2 n) := (countable_dyadicFamilyStar 2 n).to_subtype
    refine ENNReal.measurable_toReal.comp (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp ?_))
    rw [show (fun μ : Measure (EuclideanSpace ℝ (Fin 2) × E) ↦
          ∫⁻ z in (dyadicApprox 2 n W (μ.map Prod.fst))ᶜ ×ˢ Set.univ, f z ∂μ) = fun μ ↦
          ∑' K : dyadicFamilyStar 2 n, {μ : Measure (EuclideanSpace ℝ (Fin 2) × E) |
            dyadicApprox 2 n W (μ.map Prod.fst) = K.1}.indicator
              (fun μ ↦ ∫⁻ z in K.1ᶜ ×ˢ Set.univ, f z ∂μ) μ from funext fun μ ↦ by
      let K₀ : dyadicFamilyStar 2 n :=
        ⟨dyadicApprox 2 n W (μ.map Prod.fst), dyadicApprox_mem_dyadicFamilyStar hW.isCompact _⟩
      rw [tsum_eq_single K₀ fun K hne ↦ by simp [show dyadicApprox 2 n W (μ.map Prod.fst) ≠ K.1
        from fun h ↦ hne (Subtype.ext h.symm)]]; simp [K₀]]
    simp_rw [tsum_eq_iSup_sum]
    refine Measurable.iSup fun s ↦ Finset.measurable_fun_sum s fun K _ ↦ ?_
    have hKc : MeasurableSet (K.1ᶜ ×ˢ (Set.univ : Set E)) :=
      (hWn.measurableSet K.2).compl.prod MeasurableSet.univ
    have hlin : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin 2) × E) ↦
        ∫⁻ z in K.1ᶜ ×ˢ Set.univ, f z ∂μ := by
      simpa only [lintegral_indicator hKc] using Measure.measurable_lintegral (hf.indicator hKc)
    exact hlin.indicator ((Measure.measurable_map Prod.fst measurable_fst)
      (restrictMeasureAlgebra_le (hWn.measurableSet K.2) _ (hWn.measurableSet_eq K.2)))
  refine measurable_of_tendsto_metrizable hI (tendsto_pi_nhds.mpr fun μ ↦ ?_)
  let s : ℕ → Set (EuclideanSpace ℝ (Fin 2) × E) := fun n ↦
    (dyadicApprox 2 n W (μ.map Prod.fst))ᶜ ×ˢ Set.univ
  have hs_mono : Monotone s := fun _ _ hmn ↦
    Set.prod_mono_left (Set.compl_subset_compl.mpr (dyadicApprox_antitone 2 W hmn _))
  have hsup := setLIntegral_iUnion_of_directed (μ := μ) f hs_mono.directed_le
  rw [show ⋃ n, s n = (W (μ.map Prod.fst))ᶜ ×ˢ Set.univ by
    ext ⟨x, e⟩; simp [s, ← iInter_dyadicApprox_eq 2 hW.isCompact (μ.map Prod.fst)]] at hsup
  exact (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
    (hsup ▸ tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_set (hs_mono hmn))

private lemma outsideWindow_expNeg_eq {theta r alpha lam : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hlam : 0 ≤ lam)
    (markLaw : Measure (ℝ × ℝ)) [IsProbabilityMeasure markLaw]
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))
    ((ENNReal.expNeg (∫⁻ z in Sᶜ ×ˢ Set.univ,
        (1 - (ENNReal.expNeg (condProbLogIntegrand c z) : ℝ≥0∞))
        ∂((ENNReal.ofReal lam • volume).prod markLaw)) : ℝ≥0) : ℝ) =
      Real.exp (-(outsideWindowInterfConstAt theta r alpha lam
        (∫ e, clamp e ∂markLaw) S y_i)) := by
  intro clamp c; rw [lintegral_compl_prod_markLaw_eq htheta hr halpha hlam markLaw hS y_i]
  exact coe_expNeg_ofReal_eq (mul_nonneg (mul_nonneg hlam
    (integral_nonneg fun e ↦ (clampPair_mem_Icc e).1)) (setIntegral_nonneg hS.compl fun x _ ↦
      inv_nonneg.mpr (by have := mul_pos htheta (Real.rpow_pos_of_pos hr alpha); positivity)))

/-- **Repaired Lemma 4 (`stoppedCompactMeasureAlgebra W` conditional expectation form)**:
splits a `stoppedCompactMeasureAlgebra W`-measurable inside-`W` factor from the outside-`W` marked
Poisson factor via `condExp_stronglyMeasurable_mul_of_bound` and Zuyev's strong Markov property
`IsPoissonRandomMeasure.condExp_expNeg_restrict_compl_fst_of_compactStoppingSet`, restoring `lam`.
-/
theorem condExp_condTxSucProb_stoppedCompact
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ))}
    {lam theta r alpha rho : ℝ} {markLaw : Measure (ℝ × ℝ)} [IsProbabilityMeasure markLaw]
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {insideFactor : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hinside_meas : Measurable[stoppedCompactMeasureAlgebra W] insideFactor)
    (hinside_bd : ∃ C : ℝ, ∀ ν, |insideFactor ν| ≤ C)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    let proj : Ω → Measure (EuclideanSpace ℝ (Fin 2)) := fun ω ↦ (M ω).map Prod.fst
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))
    P[fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) * insideFactor (proj ω) *
        ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
          condProbLogIntegrand c z ∂(M ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)]
      =ᵐ[P]
      fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) * insideFactor (proj ω) *
        Real.exp (-(outsideWindowInterfConstAt theta r alpha lam
          (∫ e, clamp e ∂markLaw) (W (proj ω)) y_i)) := by
  intro proj clamp c
  have hP := hM.isProbabilityMeasure; obtain ⟨C, hC⟩ := hinside_bd
  have hf_meas : Measurable (condProbLogIntegrand c) :=
    measurable_condProbLogIntegrand_out theta r alpha y_i
  let F_out : Ω → ℝ := fun ω ↦ ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
    condProbLogIntegrand c z ∂(M ω)) : ℝ≥0) : ℝ)
  let F_in : Ω → ℝ := fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) * insideFactor (proj ω)
  have hF_in_meas : Measurable[MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)]
      F_in := measurable_const.mul (hinside_meas.comp (comap_measurable proj))
  have hmW : MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W) ≤
      (inferInstance : MeasurableSpace Ω) := (MeasurableSpace.comap_mono
    hW.stoppedCompactMeasureAlgebra_le).trans (((Measure.measurable_map Prod.fst
      measurable_fst).comp hM.measurable).comap_le)
  have hF_out_int : Integrable F_out P := Integrable.of_bound (Measurable.aestronglyMeasurable
    (μ := P) ((measurable_expNeg_compl_fst hW hf_meas).comp hM.measurable)) 1 (ae_of_all _ fun ω ↦
      by rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast
        ENNReal.expNeg_le_one _)
  have hmul := condExp_stronglyMeasurable_mul_of_bound hmW hF_in_meas.stronglyMeasurable
    hF_out_int (Real.exp (-(theta * r ^ alpha / rho)) * max C 0) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0)) (Real.exp_pos _).le)
  filter_upwards [hmul, hM.condExp_expNeg_restrict_compl_fst_of_compactStoppingSet hW
    hf_meas] with ω hω1 hω2
  have hω1' : P[fun ω ↦ F_in ω * F_out ω |
      MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)] ω =
      F_in ω * P[F_out | MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)] ω := hω1
  simp only [F_in, F_out, mul_assoc] at hω1' ⊢
  rw [hω1', hω2, outsideWindow_expNeg_eq htheta hr halpha hlam markLaw
    (hW.isCompact (proj ω)).isClosed.measurableSet y_i]

/-- For a compact stopping set `W` taking values in a countable family `C` of compact sets,
`ν ↦ ((ENNReal.expNeg (∫⁻ x in W ν, g x ∂ν) : ℝ≥0) : ℝ)` is `stoppedCompactMeasureAlgebra W`-
measurable. -/
theorem measurable_expNeg_lintegral_in_of_countableRange
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {C : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hC_cnt : C.Countable) (hC_comp : ∀ K ∈ C, IsCompact K) (hW_mem : ∀ ν, W ν ∈ C)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    Measurable[stoppedCompactMeasureAlgebra W]
      (fun ν ↦ ((ENNReal.expNeg (∫⁻ x in W ν, g x ∂ν) : ℝ≥0) : ℝ)) := by
  have : Countable C := hC_cnt.to_subtype
  refine ENNReal.measurable_toReal.comp (measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (measurable_of_Iio fun r ↦
      hW.measurableSet_stoppedCompactMeasureAlgebra_iff.mpr fun K₀ hK₀ ↦ ?_)))
  change MeasurableSet[restrictMeasureAlgebra K₀]
    ({ν : Measure (EuclideanSpace ℝ (Fin 2)) | ∫⁻ x in W ν, g x ∂ν < r} ∩ {ν | W ν ⊆ K₀})
  rw [show ({ν : Measure (EuclideanSpace ℝ (Fin 2)) | ∫⁻ x in W ν, g x ∂ν < r} ∩
        {ν | W ν ⊆ K₀}) =
      ⋃ K : C, ({ν | W ν = K.1} ∩ {ν | W ν ⊆ K₀}) ∩ {ν | ∫⁻ x in K.1, g x ∂ν < r} by
    ext ν; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hlt, hsub⟩ ↦ ⟨⟨W ν, hW_mem ν⟩, ⟨⟨rfl, hsub⟩, hlt⟩⟩,
      fun ⟨_, ⟨hWK, hsub⟩, hlt⟩ ↦ ⟨by simpa only [hWK] using hlt, hsub⟩⟩]
  refine MeasurableSet.iUnion fun K ↦ ?_
  by_cases hKK₀ : K.1 ⊆ K₀
  · have hK_meas := (hC_comp K.1 K.2).isClosed.measurableSet
    exact (hW.measurableSet_stoppedCompactMeasureAlgebra_iff.mp
      (hW.measurableSet_eq_stoppedCompact (hC_comp K.1 K.2)) K₀ hK₀).inter
      (measurableSet_restrictMeasureAlgebra_iff.mpr ⟨{μ | ∫⁻ x in K.1, g x ∂μ < r},
        measurableSet_lt (by simpa only [lintegral_indicator hK_meas] using
          Measure.measurable_lintegral (hg.indicator hK_meas)) measurable_const,
        by ext ν; simp [Measure.restrict_restrict hK_meas, Set.inter_eq_left.mpr hKK₀]⟩)
  · rw [show (({ν | W ν = K.1} ∩ {ν | W ν ⊆ K₀}) ∩ {ν | ∫⁻ x in K.1, g x ∂ν < r}) = ∅ from
      Set.eq_empty_of_forall_notMem fun ν hν ↦ hKK₀ (hν.1.1 ▸ hν.1.2)]
    exact @MeasurableSet.empty _ (restrictMeasureAlgebra K₀)

private lemma lintegral_split_marked_spatial {E : Type*} [MeasurableSpace E]
    (μ : Measure (EuclideanSpace ℝ (Fin 2) × E))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    {f_in : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf_in : Measurable f_in)
    (f_out : EuclideanSpace ℝ (Fin 2) × E → ℝ≥0∞) :
    ∫⁻ z, (S.indicator (fun _ ↦ f_in z.1) z.1 + Sᶜ.indicator (fun _ ↦ f_out z) z.1) ∂μ =
      ∫⁻ x in S, f_in x ∂(μ.map Prod.fst) + ∫⁻ z in Sᶜ ×ˢ Set.univ, f_out z ∂μ := by
  have hSU := hS.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set E))
  have h1 : ∫⁻ z, (S.indicator (fun _ ↦ f_in z.1) z.1 + Sᶜ.indicator (fun _ ↦ f_out z) z.1) ∂μ =
      ∫⁻ z in S ×ˢ Set.univ, f_in z.1 ∂μ + ∫⁻ z in (S ×ˢ Set.univ)ᶜ, f_out z ∂μ := by
    rw [← lintegral_add_compl _ hSU]; congr 1
    · exact setLIntegral_congr_fun hSU fun z hz ↦ by
        simp [Set.indicator_of_mem hz.1, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz.1)]
    · exact setLIntegral_congr_fun hSU.compl fun z hz ↦ by
        have h1 : z.1 ∉ S := fun h ↦ hz ⟨h, trivial⟩
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem (Set.mem_compl h1)]
  rw [h1, show (S ×ˢ (Set.univ : Set E))ᶜ = Sᶜ ×ˢ Set.univ by ext ⟨x, e⟩; simp,
    ← Measure.map_fst_restrict_prod_univ μ hS, lintegral_map hf_in measurable_fst]

/-- **Repaired Lemma 4 (countable-range stopping sets, single split integral on `M`)**:
splits a marked-Poisson integral inside/outside `W` under `stoppedCompactMeasureAlgebra W`. -/
theorem condExp_condTxSucProb_countableRange
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ))}
    {lam theta r alpha rho : ℝ} {markLaw : Measure (ℝ × ℝ)} [IsProbabilityMeasure markLaw]
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {C : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hC_cnt : C.Countable) (hC_comp : ∀ K ∈ C, IsCompact K) (hW_mem : ∀ ν, W ν ∈ C)
    {c_in : EuclideanSpace ℝ (Fin 2) → ℝ} (hc_in : Measurable c_in)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    let proj : Ω → Measure (EuclideanSpace ℝ (Fin 2)) := fun ω ↦ (M ω).map Prod.fst
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c_out : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))
    let f_split : Measure (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ≥0∞ := fun ν z ↦
      (W ν).indicator (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 +
        (W ν)ᶜ.indicator (fun _ ↦ condProbLogIntegrand c_out z) z.1
    P[fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
        ((ENNReal.expNeg (∫⁻ z, f_split (proj ω) z ∂(M ω)) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)]
      =ᵐ[P]
      fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
        ((ENNReal.expNeg (∫⁻ x in W (proj ω), condProbLogIntegrand c_in x ∂(proj ω)) :
          ℝ≥0) : ℝ) *
        Real.exp (-(outsideWindowInterfConstAt theta r alpha lam
          (∫ e, clamp e ∂markLaw) (W (proj ω)) y_i)) := by
  intro proj clamp c_out f_split
  let insideFactor : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ν ↦
    ((ENNReal.expNeg (∫⁻ x in W ν, condProbLogIntegrand c_in x ∂ν) : ℝ≥0) : ℝ)
  rw [show (fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
        ((ENNReal.expNeg (∫⁻ z, f_split (proj ω) z ∂(M ω)) : ℝ≥0) : ℝ)) =
      fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) * insideFactor (proj ω) *
        ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
          condProbLogIntegrand c_out z ∂(M ω)) : ℝ≥0) : ℝ) from funext fun ω ↦ by
    have hs := lintegral_split_marked_spatial (M ω) (hW.isCompact (proj ω)).isClosed.measurableSet
      (measurable_condProbLogIntegrand hc_in) (condProbLogIntegrand c_out)
    dsimp only [f_split, insideFactor]; rw [hs, ENNReal.expNeg_add, NNReal.coe_mul, mul_assoc]]
  exact condExp_condTxSucProb_stoppedCompact hM hlam htheta hr halpha hW
    (measurable_expNeg_lintegral_in_of_countableRange hW hC_cnt hC_comp hW_mem
      (measurable_condProbLogIntegrand hc_in)) ⟨1, fun ν ↦ by
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast ENNReal.expNeg_le_one _⟩ y_i

/-! ### General compact-window Lemma 4, deterministic formula, and source discrepancies -/

private lemma exists_stoppedCompactLF_occurrence_enumeration
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) :
    ∃ (countW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} → ℕ)
      (atomsW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} →
        ℕ → EuclideanSpace ℝ (Fin 2)),
      Measurable[stoppedCompactLFMeasureAlgebra W] countW ∧
      (∀ k, Measurable[stoppedCompactLFMeasureAlgebra W] (fun ν ↦ atomsW ν k)) ∧
      ∀ (ν : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν}),
        (ν.1.restrict (W ν.1)).IsIntegerValued →
          ν.1.restrict (W ν.1) = ∑ k ∈ Finset.range (countW ν), Measure.dirac (atomsW ν k) := by
  classical
  let ΩLF := {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν}
  let res : ΩLF → Measure (EuclideanSpace ℝ (Fin 2)) := fun ν ↦ ν.1.restrict (W ν.1)
  have hres : Measurable[stoppedCompactLFMeasureAlgebra W] res :=
    hW.measurable_restrict_stoppedCompactLF (d := 2)
  have hfin (ν : ΩLF) : IsFiniteMeasure (res ν) :=
    ⟨by have := ν.2; rw [Measure.restrict_apply_univ]; exact (hW.isCompact ν.1).measure_lt_top⟩
  obtain ⟨C, hC_cnt, hC_pi, hC_univ, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := EuclideanSpace ℝ (Fin 2))
  have hC_meas : ∀ s ∈ C, MeasurableSet s := fun s hs ↦ by
    rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom hs
  have : Countable C := hC_cnt.to_subtype
  have hInt_meas : MeasurableSet[stoppedCompactLFMeasureAlgebra W]
      {ν : ΩLF | (res ν).IsIntegerValued} := by
    rw [show {ν : ΩLF | (res ν).IsIntegerValued} =
        (⋂ (s : C), ⋃ n : ℕ, {ν : ΩLF | res ν s.1 = (n : ℝ≥0∞)}) ∩
          ⋃ n : ℕ, {ν : ΩLF | res ν Set.univ = (n : ℝ≥0∞)} by
      ext ν; have := hfin ν
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨fun s ↦ h.exists_eq_natCast (hC_meas s.1 s.2) (measure_lt_top _ _),
        h.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)⟩,
        fun ⟨hS, huniv⟩ ↦ Measure.isIntegerValued_of_isPiSystem hC_gen hC_pi
          (fun s hs ↦ hS ⟨s, hs⟩) huniv⟩]
    refine (MeasurableSet.iInter fun (s : C) ↦ MeasurableSet.iUnion fun n ↦
      ((Measure.measurable_coe (hC_meas s.1 s.2)).comp hres)
        (measurableSet_singleton ((n : ℕ) : ℝ≥0∞))).inter (MeasurableSet.iUnion fun n ↦
      ((Measure.measurable_coe MeasurableSet.univ).comp hres)
        (measurableSet_singleton ((n : ℕ) : ℝ≥0∞)))
  let resInt : ΩLF → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ν ↦ if (res ν).IsIntegerValued then res ν else 0
  have hresInt_meas : Measurable[stoppedCompactLFMeasureAlgebra W] resInt :=
    Measurable.ite (m := stoppedCompactLFMeasureAlgebra W) hInt_meas hres measurable_const
  have hresInt_fin (ν : ΩLF) : IsFiniteMeasure (resInt ν) := by
    dsimp only [resInt]; split_ifs
    · exact hfin ν
    · infer_instance
  have hresInt_int (ν : ΩLF) : (resInt ν).IsIntegerValued := by
    dsimp only [resInt]; split_ifs with h
    exacts [h, Measure.isIntegerValued_zero]
  obtain ⟨e, he_meas, he_none, he_sum⟩ := @Measurable.exists_finite_occurrence_enumeration
    ΩLF (EuclideanSpace ℝ (Fin 2)) (stoppedCompactLFMeasureAlgebra W) inferInstance inferInstance
    resInt hresInt_meas hresInt_fin hresInt_int
  let countW : ΩLF → ℕ := fun ν ↦ ⌊(resInt ν Set.univ).toNNReal⌋₊
  let atomsW : ΩLF → ℕ → EuclideanSpace ℝ (Fin 2) := fun ν k ↦ (e ν k).elim 0 id
  refine ⟨countW, atomsW, Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
    ((Measure.measurable_coe MeasurableSet.univ).comp hresInt_meas)),
    fun k ↦ (Option.measurable_elim (0 : EuclideanSpace ℝ (Fin 2)) measurable_id).comp
      ((measurable_pi_apply k).comp he_meas), fun ν hν ↦ ?_⟩
  have := hfin ν
  obtain ⟨m, hm⟩ := hν.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)
  have hres_eq : resInt ν = ν.1.restrict (W ν.1) := ite_eq_left_iff.mpr fun h ↦ absurd hν h
  have hcount : countW ν = m := by
    simp only [countW, hres_eq, hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have huniv : resInt ν Set.univ = (countW ν : ℝ≥0∞) := by rw [hres_eq, hm, hcount]
  rw [← hres_eq, he_sum ν]; ext A hA
  have hsum_apply (s : Finset ℕ) :
      (∑ k ∈ s, Measure.dirac (atomsW ν k)) A = ∑ k ∈ s, Measure.dirac (atomsW ν k) A := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, add_apply, ih, Finset.sum_cons]
  rw [Measure.sum_apply _ hA, hsum_apply, tsum_eq_sum (s := Finset.range (countW ν))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < countW ν := Finset.mem_range.mp hk
    cases h_ek : e ν k with
    | none =>
      have hle := (he_none ν k).mp h_ek
      rw [huniv, Nat.cast_le] at hle; omega
    | some x => simp [atomsW, h_ek]
  · intro k hk
    have hk_ge : countW ν ≤ k := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hk)
    rw [(he_none ν k).mpr (by rw [huniv]; exact_mod_cast hk_ge)]; simp

/-- **Repaired Lemma 4 (general compact stopping set `W` via occurrence enumeration)**: for any
compact stopping set `W` and `[0, 1]`-bounded inside attenuation `c_in`, Zuyev's strong Markov
property (`condExp_expNeg_lf_fst_of_compactStoppingSet`) splits the conditional success probability
into the inside-`W` finite atomic product over the measurable occurrence enumeration
`(countW, atomsW)` of `ν.1.restrict (W ν.1)` and the outside-`W` PPP exponential with intensity
`lam` centered at `y_i`. -/
theorem condExp_condTxSucProb_compact
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ))}
    {lam theta r alpha rho : ℝ} {markLaw : Measure (ℝ × ℝ)} [IsProbabilityMeasure markLaw]
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    {W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsCompactStoppingSet W) {c_in : EuclideanSpace ℝ (Fin 2) → ℝ} (hc_in : Measurable c_in)
    (hc0 : ∀ x, 0 ≤ c_in x) (hc1 : ∀ x, c_in x ≤ 1)
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    let proj : Ω → Measure (EuclideanSpace ℝ (Fin 2)) := fun ω ↦ (M ω).map Prod.fst
    let projLF : Ω → {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} :=
      fun ω ↦ toLocallyFiniteMeasure (proj ω)
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c_out : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1 - y_i‖ ^ alpha / (theta * r ^ alpha))
    let f_split : Measure (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ≥0∞ := fun ν z ↦
      (W ν).indicator (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 +
        (W ν)ᶜ.indicator (fun _ ↦ condProbLogIntegrand c_out z) z.1
    ∃ (countW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} → ℕ)
      (atomsW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} →
        ℕ → EuclideanSpace ℝ (Fin 2)),
      Measurable[stoppedCompactLFMeasureAlgebra W] countW ∧
      (∀ k, Measurable[stoppedCompactLFMeasureAlgebra W] (fun ν ↦ atomsW ν k)) ∧
      (∀ ν : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν},
        (ν.1.restrict (W ν.1)).IsIntegerValued →
          ν.1.restrict (W ν.1) =
            ∑ k ∈ Finset.range (countW ν), Measure.dirac (atomsW ν k)) ∧
      (∀ᵐ ω ∂P, (proj ω).restrict (W (proj ω)) =
        ∑ k ∈ Finset.range (countW (projLF ω)), Measure.dirac (atomsW (projLF ω) k)) ∧
      P[fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
          ((ENNReal.expNeg (∫⁻ z, f_split (proj ω) z ∂(M ω)) : ℝ≥0) : ℝ) |
          MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)]
        =ᵐ[P]
        fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
          (∏ k ∈ Finset.range (countW (projLF ω)), (1 - c_in (atomsW (projLF ω) k))) *
          Real.exp (-(outsideWindowInterfConstAt theta r alpha lam
            (∫ e, clamp e ∂markLaw) (W (proj ω)) y_i)) := by
  intro proj projLF clamp c_out f_split
  obtain ⟨countW, atomsW, hcount_meas, hatoms_meas, h_enum⟩ :=
    exists_stoppedCompactLF_occurrence_enumeration hW
  have hP := hM.isProbabilityMeasure
  have hVol_fin : IsFiniteMeasureOnCompacts
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    constructor; intro K hK
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have _ : IsFiniteMeasureOnCompacts
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := hVol_fin
  have hΛfst_eq :
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        markLaw).map Prod.fst =
        ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hΛfst_fin : IsFiniteMeasureOnCompacts (((ENNReal.ofReal lam •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw).map Prod.fst) := by
    rw [hΛfst_eq]; infer_instance
  have hΛfst_sf : SigmaFinite (((ENNReal.ofReal lam •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw).map Prod.fst) := by
    rw [hΛfst_eq]; infer_instance
  have hLF : ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts (proj ω) :=
    (hM.map measurable_fst).ae_isFiniteMeasureOnCompacts
  have hInt : ∀ᵐ ω ∂P, (proj ω).IsIntegerValued :=
    (hM.map measurable_fst).ae_isIntegerValued
  have h_ae_enum : ∀ᵐ ω ∂P, (proj ω).restrict (W (proj ω)) =
      ∑ k ∈ Finset.range (countW (projLF ω)), Measure.dirac (atomsW (projLF ω) k) := by
    filter_upwards [hLF, hInt] with ω hω_lf hω_int
    have hcoe : (projLF ω).1 = proj ω :=
      toLocallyFiniteMeasure_coe_of_isFiniteMeasureOnCompacts hω_lf
    have h_in_int : ((projLF ω).1.restrict (W (projLF ω).1)).IsIntegerValued := by
      rw [hcoe]; exact hω_int.restrict
    simpa only [hcoe] using h_enum (projLF ω) h_in_int
  refine ⟨countW, atomsW, hcount_meas, hatoms_meas, h_enum, h_ae_enum, ?_⟩
  let ΩLF := {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν}
  let insideLF : ΩLF → ℝ := fun ν ↦
    ((ENNReal.expNeg (∫⁻ x, condProbLogIntegrand c_in x ∂(ν.1.restrict (W ν.1))) : ℝ≥0) : ℝ)
  have h_insideLF_meas : Measurable[stoppedCompactLFMeasureAlgebra W] insideLF :=
    ENNReal.measurable_toReal.comp (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp ((Measure.measurable_lintegral
        (measurable_condProbLogIntegrand hc_in)).comp
        (hW.measurable_restrict_stoppedCompactLF (d := 2)))))
  let F_in : Ω → ℝ := fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) * insideLF (projLF ω)
  let F_out : Ω → ℝ := fun ω ↦ ((ENNReal.expNeg (∫⁻ z in (W (proj ω))ᶜ ×ˢ Set.univ,
    condProbLogIntegrand c_out z ∂(M ω)) : ℝ≥0) : ℝ)
  have hproj_meas : Measurable proj :=
    (Measure.measurable_map Prod.fst measurable_fst).comp hM.measurable
  have hprojLF_meas : Measurable projLF := measurable_toLocallyFiniteMeasure.comp hproj_meas
  have hmLF : MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W) ≤
      (inferInstance : MeasurableSpace Ω) :=
    fun s ⟨A, hA, hs⟩ ↦ hs ▸ hprojLF_meas (hW.stoppedCompactLFMeasureAlgebra_le _ hA)
  have hF_in_meas : Measurable[MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)]
      F_in := measurable_const.mul (h_insideLF_meas.comp (comap_measurable projLF))
  have hf_out_meas : Measurable (condProbLogIntegrand c_out) :=
    measurable_condProbLogIntegrand_out theta r alpha y_i
  have hF_out_int : Integrable F_out P := Integrable.of_bound (Measurable.aestronglyMeasurable
    (μ := P) ((measurable_expNeg_compl_fst hW hf_out_meas).comp hM.measurable)) 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast
        ENNReal.expNeg_le_one _)
  have hsplit_ae :
      (fun ω ↦ Real.exp (-(theta * r ^ alpha / rho)) *
        ((ENNReal.expNeg (∫⁻ z, f_split (proj ω) z ∂(M ω)) : ℝ≥0) : ℝ)) =ᵐ[P]
        fun ω ↦ F_in ω * F_out ω := by
    filter_upwards [hLF] with ω hω_lf
    have hcoe : (projLF ω).1 = proj ω :=
      toLocallyFiniteMeasure_coe_of_isFiniteMeasureOnCompacts hω_lf
    have hs := lintegral_split_marked_spatial (M ω)
      (hW.isCompact (proj ω)).isClosed.measurableSet
      (measurable_condProbLogIntegrand hc_in) (condProbLogIntegrand c_out)
    dsimp only [f_split, F_in, F_out, insideLF]
    rw [hs, ENNReal.expNeg_add, NNReal.coe_mul, mul_assoc, hcoe]
  have hmul := condExp_stronglyMeasurable_mul_of_bound hmLF hF_in_meas.stronglyMeasurable
    hF_out_int (Real.exp (-(theta * r ^ alpha / rho))) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast ENNReal.expNeg_le_one _)
  refine (condExp_congr_ae hsplit_ae).trans ?_
  filter_upwards [hmul, hM.condExp_expNeg_lf_fst_of_compactStoppingSet hW hf_out_meas,
    hLF, hInt] with ω hω1 hω2 hω_lf hω_int
  have hω1' : P[fun ω ↦ F_in ω * F_out ω |
      MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)] ω =
      F_in ω * P[F_out | MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)] ω :=
    hω1
  have hcoe : (projLF ω).1 = proj ω :=
    toLocallyFiniteMeasure_coe_of_isFiniteMeasureOnCompacts hω_lf
  have h_in_int : ((projLF ω).1.restrict (W (projLF ω).1)).IsIntegerValued := by
    rw [hcoe]; exact hω_int.restrict
  have h_prod : insideLF (projLF ω) =
      ∏ k ∈ Finset.range (countW (projLF ω)), (1 - c_in (atomsW (projLF ω) k)) := by
    dsimp only [insideLF]
    rw [h_enum (projLF ω) h_in_int, coe_expNeg_lintegral_condProbLogIntegrand_finset
      (Finset.range (countW (projLF ω))) (fun _ _ ↦ hc0 _) (fun _ _ ↦ hc1 _)]
  simp only [F_in, F_out, mul_assoc] at hω1' ⊢
  rw [hω1', hω2, h_prod, outsideWindow_expNeg_eq htheta hr halpha hlam markLaw
    (hW.isCompact (proj ω)).isClosed.measurableSet y_i]

/-- Repaired Lemma 4 formula (`repairedCondTxSucProbGivenW`, eq. (36)) with intensity `lam`
restored in the exterior integral and index `j ≠ i` (`S.erase i`) for a generic link `i`. -/
def repairedCondTxSucProbGivenW {ι : Type*} [DecidableEq ι]
    (theta r alpha rho lam gamMean aMean : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset ι) (i : ι) (gam a : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin 2))
    (y_i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(theta * r ^ alpha / rho)) *
    (∏ j ∈ S.erase i,
      (1 - gam j * a j / (1 + interferenceDistanceRatio theta r alpha (X j) y_i))) *
    Real.exp (-(outsideWindowInterfConstAt theta r alpha lam (gamMean * aMean) W y_i))

/-- Defining equation for `repairedCondTxSucProbGivenW`. -/
theorem repairedCondTxSucProbGivenW_def {ι : Type*} [DecidableEq ι]
    (theta r alpha rho lam gamMean aMean : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset ι) (i : ι) (gam a : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin 2))
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    repairedCondTxSucProbGivenW theta r alpha rho lam gamMean aMean W S i gam a X y_i =
      Real.exp (-(theta * r ^ alpha / rho)) *
        (∏ j ∈ S.erase i,
          (1 - gam j * a j / (1 + interferenceDistanceRatio theta r alpha (X j) y_i))) *
        Real.exp (-(outsideWindowInterfConstAt theta r alpha lam (gamMean * aMean) W y_i)) :=
  (rfl)

/-- Deterministic inside-window product evaluation relating the split stopping-set expression
to `repairedCondTxSucProbGivenW` on any realization `ν` whose inside-`W` restriction equals
`∑ j ∈ S.erase i, Measure.dirac (X j)`. -/
theorem repairedCondTxSucProbGivenW_eq_split {ι : Type*} [DecidableEq ι]
    (theta r alpha rho lam aMean : ℝ)
    (W : Measure (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset ι) (i : ι) (gam a : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin 2))
    (y_i : EuclideanSpace ℝ (Fin 2)) (c_in : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hc_eq : ∀ j ∈ S.erase i,
      c_in (X j) = gam j * a j / (1 + interferenceDistanceRatio theta r alpha (X j) y_i))
    (hc0 : ∀ j ∈ S.erase i, 0 ≤ c_in (X j)) (hc1 : ∀ j ∈ S.erase i, c_in (X j) ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    (h_in : ν.restrict (W ν) = ∑ j ∈ S.erase i, Measure.dirac (X j)) :
    Real.exp (-(theta * r ^ alpha / rho)) *
        ((ENNReal.expNeg (∫⁻ x in W ν, condProbLogIntegrand c_in x ∂ν) : ℝ≥0) : ℝ) *
        Real.exp (-(outsideWindowInterfConstAt theta r alpha lam aMean (W ν) y_i)) =
      repairedCondTxSucProbGivenW theta r alpha rho lam 1 aMean (W ν) S i gam a X y_i := by
  have hprod := coe_expNeg_lintegral_condProbLogIntegrand_finset (S.erase i) hc0 hc1
  rw [← h_in] at hprod
  rw [hprod, repairedCondTxSucProbGivenW_def, one_mul]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by rw [hc_eq j hj]

/-- Non-vacuous witness of `condExp_condTxSucProb_compact` on a planar Poisson random measure of
intensity `lam = 2` with `W = constBallStoppingSet 2 1` and `c_in x = (1 + ‖x‖ ^ 4)⁻¹`:
the empty inside-window event has probability `Real.exp (-2 * Real.pi) > 0`, and the nonempty
inside-window event `{0 < countW (toLocallyFiniteMeasure (proj μ))}` has probability
`1 - Real.exp (-2 * Real.pi) > 0`. -/
theorem exists_condExp_condTxSucProb_nonvacuous_witness :
    let W := constBallStoppingSet 2 1
    let markLaw : Measure (ℝ × ℝ) := Measure.dirac (1, 1)
    let Λ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
      (((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw
    let P := Λ.poissonLaw
    let proj : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) →
        Measure (EuclideanSpace ℝ (Fin 2)) := fun μ ↦ μ.map Prod.fst
    let projLF : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) →
        {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} :=
      fun μ ↦ toLocallyFiniteMeasure (proj μ)
    let c_in : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + ‖x‖ ^ (4 : ℝ))⁻¹
    P.real {μ | proj μ (W (proj μ)) = 0} = Real.exp (-2 * Real.pi) ∧
      0 < P.real {μ | proj μ (W (proj μ)) = 0} ∧
      ∃ (countW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} → ℕ)
        (atomsW : {ν : Measure (EuclideanSpace ℝ (Fin 2)) // IsFiniteMeasureOnCompacts ν} →
          ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ᵐ μ ∂P, (proj μ).restrict (W (proj μ)) =
          ∑ k ∈ Finset.range (countW (projLF μ)), Measure.dirac (atomsW (projLF μ) k)) ∧
        P.real {μ | 0 < countW (projLF μ)} = 1 - Real.exp (-2 * Real.pi) ∧
        0 < P.real {μ | 0 < countW (projLF μ)} ∧
        P[fun μ ↦ Real.exp (-1) *
            ((ENNReal.expNeg (∫⁻ z, ((W (proj μ)).indicator
              (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 + (W (proj μ))ᶜ.indicator
              (fun _ ↦ condProbLogIntegrand (fun w ↦ 1 / (1 + ‖w.1‖ ^ (4 : ℝ))) z) z.1)
              ∂μ) : ℝ≥0) : ℝ) |
            MeasurableSpace.comap projLF (stoppedCompactLFMeasureAlgebra W)]
          =ᵐ[P]
          fun μ ↦ Real.exp (-1) *
            (∏ k ∈ Finset.range (countW (projLF μ)), (1 - c_in (atomsW (projLF μ) k))) *
            Real.exp (-(outsideWindowInterfConstAt 1 1 4 2 1 (W (proj μ)) 0)) := by
  intro W markLaw Λ P proj projLF c_in
  have hM := isPoissonRandomMeasure_poissonLaw Λ
  have hP := hM.isProbabilityMeasure
  let A : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) := Metric.closedBall 0 1 ×ˢ Set.univ
  have hA_meas : MeasurableSet A := measurableSet_closedBall.prod MeasurableSet.univ
  have hΛA : Λ A = ENNReal.ofReal (2 * Real.pi) := by
    rw [show Λ A = (((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (Metric.closedBall 0 1) * markLaw Set.univ from Measure.prod_prod _ _,
      measure_univ, mul_one, smul_apply, smul_eq_mul, EuclideanSpace.volume_closedBall_fin_two,
      ENNReal.ofReal_one, one_pow, one_mul, show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  have hΛA_lt : Λ A < ∞ := hΛA ▸ ENNReal.ofReal_lt_top
  have hpre : {μ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) | proj μ (W (proj μ)) = 0} =ᵐ[P]
      {μ | ⌊(μ A).toNNReal⌋₊ = 0} := by
    filter_upwards [hM.ae_natCast_natFloor_eq hA_meas hΛA_lt] with μ hμ
    dsimp only [W]
    rw [constBallStoppingSet_apply, show proj μ (Metric.closedBall 0 1) = μ A from by
      rw [Measure.map_apply measurable_fst measurableSet_closedBall]
      congr 1; ext ⟨_, _⟩; simp [A]]
    dsimp only [id] at hμ; nth_rw 1 [← hμ]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by simp [h]⟩
  have h_eq : P.real {μ | proj μ (W (proj μ)) = 0} = Real.exp (-2 * Real.pi) := by
    rw [measureReal_congr hpre]
    dsimp only [P]
    refine ((hM.hasLaw_natFloor hA_meas hΛA_lt).measureReal_eq
      (measurableSet_singleton 0)).trans ?_
    rw [hΛA, ENNReal.ofReal_eq_coe_nnreal (by positivity), ENNReal.toNNReal_coe,
      show ({x : ℕ | x = 0} : Set ℕ) = {0} from rfl, poissonMeasure_real_singleton_zero,
      NNReal.coe_mk]; ring_nf
  have hM' : IsPoissonRandomMeasure P id
      ((ENNReal.ofReal 2 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw) := by
    dsimp only [Λ] at hM; rwa [← show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  have hc_in_meas : Measurable c_in :=
    (measurable_const.add (measurable_norm.pow_const 4)).inv
  obtain ⟨countW, atomsW, hcount_meas, hatoms_meas, _, h_ae_enum, hce⟩ :=
    condExp_condTxSucProb_compact hM' (lam := 2) (theta := 1) (r := 1) (alpha := 4) (rho := 1)
      (by norm_num) one_pos one_pos (by norm_num) (isCompactStoppingSet_constBall 2 1) hc_in_meas
      (fun x ↦ inv_nonneg.mpr (by positivity))
      (fun x ↦ inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg (norm_nonneg x) (4 : ℝ)])) 0
  have hdirac_univ (m : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin 2)) :
      (∑ k ∈ Finset.range m, Measure.dirac (f k)) Set.univ = (m : ℝ≥0∞) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_apply, ih]; simp
  have hcount_zero : {μ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) |
      countW (projLF μ) = 0} =ᵐ[P] {μ | proj μ (W (proj μ)) = 0} := by
    filter_upwards [h_ae_enum] with μ hμ
    have huniv := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν Set.univ) hμ
    rw [Measure.restrict_apply_univ, hdirac_univ] at huniv
    change (proj μ) (W (proj μ)) = (countW (projLF μ) : ℝ≥0∞) at huniv
    exact ⟨fun h ↦ by rw [huniv, h, Nat.cast_zero], fun h ↦ by
      rw [h] at huniv; exact_mod_cast huniv.symm⟩
  have hcount_meas' : Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) ↦
      countW (projLF μ)) :=
    (hcount_meas.mono (isCompactStoppingSet_constBall 2 1).stoppedCompactLFMeasureAlgebra_le
      le_rfl).comp (measurable_toLocallyFiniteMeasure.comp
        (Measure.measurable_map Prod.fst measurable_fst))
  have : IsProbabilityMeasure P := hP
  have hzero_meas : MeasurableSet {μ | countW (projLF μ) = 0} :=
    hcount_meas' (measurableSet_singleton 0)
  have hpos_eq : P.real {μ | 0 < countW (projLF μ)} = 1 - Real.exp (-2 * Real.pi) := by
    rw [show {μ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) | 0 < countW (projLF μ)} =
        {μ | countW (projLF μ) = 0}ᶜ by ext μ; simp [Nat.pos_iff_ne_zero],
      probReal_compl_eq_one_sub hzero_meas, measureReal_congr hcount_zero, h_eq]
  have hpos_gt : 0 < P.real {μ | 0 < countW (projLF μ)} := by
    rw [hpos_eq, sub_pos, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  let B : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
    Set.univ ×ˢ ({((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))ᶜ
  have hB_meas : MeasurableSet B := MeasurableSet.univ.prod (measurableSet_singleton (1, 1)).compl
  have hB_ae : ∀ᵐ μ ∂P, μ B = 0 := by
    have h0 : ∫⁻ μ, μ B ∂P = 0 := by
      rw [← Measure.join_apply hB_meas]
      dsimp only [P]; rw [Measure.join_poissonLaw Λ]
      rw [show Λ B = (((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) Set.univ *
          markLaw ({((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))ᶜ from Measure.prod_prod _ _]
      simp [markLaw]
    exact (lintegral_eq_zero_iff (Measure.measurable_coe hB_meas)).mp h0
  have h_integrand_ae :
      (fun μ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) ↦ Real.exp (-1) *
        ((ENNReal.expNeg (∫⁻ z, ((W (proj μ)).indicator
          (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 + (W (proj μ))ᶜ.indicator
          (fun _ ↦ condProbLogIntegrand (fun w ↦ 1 / (1 + ‖w.1‖ ^ (4 : ℝ))) z) z.1)
          ∂μ) : ℝ≥0) : ℝ)) =ᵐ[P]
      fun μ ↦ Real.exp (-(1 * 1 ^ (4 : ℝ) / 1)) *
        ((ENNReal.expNeg (∫⁻ z, ((W (proj μ)).indicator
          (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 + (W (proj μ))ᶜ.indicator
          (fun _ ↦ condProbLogIntegrand (fun w ↦
            ((Set.projIcc 0 1 zero_le_one w.2.1 : ℝ) *
              (Set.projIcc 0 1 zero_le_one w.2.2 : ℝ)) /
              (1 + ‖w.1 - 0‖ ^ (4 : ℝ) / (1 * 1 ^ (4 : ℝ)))) z) z.1) ∂μ) : ℝ≥0) : ℝ) := by
    filter_upwards [hB_ae] with μ hμB
    have hz_ae : ∀ᵐ z ∂μ, z.2 = (1, 1) := by
      rw [ae_iff]
      exact measure_mono_null (fun z (hz : z.2 ≠ (1, 1)) ↦ (⟨trivial, hz⟩ : z ∈ B)) hμB
    have hint_eq : ∫⁻ z, ((W (proj μ)).indicator
        (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 + (W (proj μ))ᶜ.indicator
        (fun _ ↦ condProbLogIntegrand (fun w ↦ 1 / (1 + ‖w.1‖ ^ (4 : ℝ))) z) z.1) ∂μ =
      ∫⁻ z, ((W (proj μ)).indicator
        (fun _ ↦ condProbLogIntegrand c_in z.1) z.1 + (W (proj μ))ᶜ.indicator
        (fun _ ↦ condProbLogIntegrand (fun w ↦
          ((Set.projIcc 0 1 zero_le_one w.2.1 : ℝ) *
            (Set.projIcc 0 1 zero_le_one w.2.2 : ℝ)) /
            (1 + ‖w.1 - 0‖ ^ (4 : ℝ) / (1 * 1 ^ (4 : ℝ)))) z) z.1) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hz_ae] with z hz
      simp [condProbLogIntegrand_def, hz]
    rw [hint_eq, show (1 : ℝ) * 1 ^ (4 : ℝ) / 1 = 1 by norm_num]
  refine ⟨h_eq, h_eq.symm ▸ Real.exp_pos _, countW, atomsW, h_ae_enum, hpos_eq, hpos_gt, ?_⟩
  refine (condExp_congr_ae h_integrand_ae).trans (hce.trans (ae_of_all _ fun μ ↦ ?_))
  have hmark : ∫ e : ℝ × ℝ,
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) *
        (Set.projIcc 0 1 zero_le_one e.2 : ℝ) ∂markLaw = 1 := by
    simp [markLaw]
  dsimp only
  rw [hmark, show (1 : ℝ) * 1 ^ (4 : ℝ) / 1 = 1 by norm_num]
  rfl

/-- Unrepaired source eq. (36) (`AoI_RAN_TWC_v3.tex:622`, `equ:CndTXSucProb_Domint`), omitting
spatial intensity `lam` (`lam = 1`) and hardcoding index `j ≠ 0` regardless of target link `i`. -/
def sourceEq36CondTxSucProb {ι : Type*} [DecidableEq ι] [Zero ι]
    (theta r alpha rho gamMean aMean : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset ι) (gam a : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin 2))
    (y_i : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  repairedCondTxSucProbGivenW theta r alpha rho 1 gamMean aMean W S 0 gam a X y_i

/-- Defining equation for `sourceEq36CondTxSucProb`. -/
theorem sourceEq36CondTxSucProb_def {ι : Type*} [DecidableEq ι] [Zero ι]
    (theta r alpha rho gamMean aMean : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset ι) (gam a : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin 2))
    (y_i : EuclideanSpace ℝ (Fin 2)) :
    sourceEq36CondTxSucProb theta r alpha rho gamMean aMean W S gam a X y_i =
      repairedCondTxSucProbGivenW theta r alpha rho 1 gamMean aMean W S 0 gam a X y_i := (rfl)

/-- **Lemma 4 Erratum 1 counterexample**: omitting `lam` in source eq. (36) fails for `lam = 2`,
`W = closedBall 0 1`, `theta = r = rho = 1`, `alpha = 4`, `markLaw = dirac (1, 1)` against both
`repairedCondTxSucProbGivenW` and the true Poisson conditional expectation. -/
theorem lemma4_erratum_missing_lambda_counterexample :
    let W := constBallStoppingSet 2 1
    let markLaw : Measure (ℝ × ℝ) := Measure.dirac (1, 1)
    let Λ : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
      (((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw
    let P := Λ.poissonLaw
    let proj : Measure (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) →
        Measure (EuclideanSpace ℝ (Fin 2)) := fun μ ↦ μ.map Prod.fst
    let clamp : ℝ × ℝ → ℝ := fun e ↦
      (Set.projIcc 0 1 zero_le_one e.1 : ℝ) * (Set.projIcc 0 1 zero_le_one e.2 : ℝ)
    let c : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℝ := fun z ↦
      clamp z.2 / (1 + ‖z.1‖ ^ (4 : ℝ) / (1 * 1 ^ (4 : ℝ)))
    let S : Finset (Fin 1) := ∅
    repairedCondTxSucProbGivenW 1 1 4 1 2 1 1 (Metric.closedBall 0 1) S 0
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 ≠
      sourceEq36CondTxSucProb 1 1 4 1 1 1 (Metric.closedBall 0 1) S
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 ∧
    ¬ (P[fun μ ↦ Real.exp (-1) *
        ((ENNReal.expNeg (∫⁻ z in (W (proj μ))ᶜ ×ˢ Set.univ,
          condProbLogIntegrand c z ∂μ) : ℝ≥0) : ℝ) |
        MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)]
        =ᵐ[P] fun _ ↦ sourceEq36CondTxSucProb 1 1 4 1 1 1 (Metric.closedBall 0 1) S
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0) := by
  intro W markLaw Λ P proj clamp c S
  have hI_pos : 0 < ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
      (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ)))⁻¹ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (integrable_one_add_norm_rpow_inv one_pos one_pos (by norm_num : (2 : ℝ) < 4)).integrableOn]
    refine (Metric.measure_ball_pos volume (EuclideanSpace.single 0 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (measure_mono fun x hx ↦
        ⟨(inv_pos.mpr (by positivity)).ne', fun h1 ↦ by
          have htri := norm_add_le x (EuclideanSpace.single (0 : Fin 2) (2 : ℝ) - x)
          rw [add_sub_cancel, norm_sub_rev] at htri; rw [Metric.mem_ball, dist_eq_norm] at hx
          simp only [Metric.mem_closedBall, dist_zero_right] at h1; simp at htri; linarith⟩)
  have hrep : repairedCondTxSucProbGivenW 1 1 4 1 2 1 1 (Metric.closedBall 0 1) S 0
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 <
      sourceEq36CondTxSucProb 1 1 4 1 1 1 (Metric.closedBall 0 1) S
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 := by
    simp only [repairedCondTxSucProbGivenW_def, sourceEq36CondTxSucProb, S, Finset.erase_empty,
      Finset.prod_empty, mul_one, outsideWindowInterfConstAt_zero_right,
      outsideWindowInterfConst_def]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _)
  refine ⟨hrep.ne, fun hae ↦ ?_⟩
  have hM' : IsPoissonRandomMeasure P id
      ((ENNReal.ofReal 2 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod markLaw) := by
    have hM := isPoissonRandomMeasure_poissonLaw Λ; dsimp only [Λ] at hM
    rwa [← show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  have hP := hM'.isProbabilityMeasure
  have hce := condExp_condTxSucProb_stoppedCompact hM' (lam := 2) (theta := 1)
    (r := 1) (alpha := 4) (rho := 1) (by norm_num) one_pos one_pos (by norm_num)
    (isCompactStoppingSet_constBall 2 1) (insideFactor := fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ by norm_num⟩ 0
  have hce' : P[fun μ ↦ Real.exp (-1) * ((ENNReal.expNeg (∫⁻ z in (W (proj μ))ᶜ ×ˢ Set.univ,
        condProbLogIntegrand c z ∂μ) : ℝ≥0) : ℝ) |
      MeasurableSpace.comap proj (stoppedCompactMeasureAlgebra W)] =ᵐ[P] fun μ ↦
      Real.exp (-1) * Real.exp (-(outsideWindowInterfConst 1 1 4 2 1 (W (proj μ)))) := by
    simpa [W, proj, clamp, c, show ∫ e, clamp e ∂markLaw = 1 by simp [markLaw, clamp]] using hce
  obtain ⟨μ, hμ_eq⟩ := (hce'.symm.trans hae).exists
  dsimp only [W] at hμ_eq; rw [constBallStoppingSet_apply 2 1 _] at hμ_eq
  exact hrep.ne (by simpa [repairedCondTxSucProbGivenW_def, sourceEq36CondTxSucProb, S] using hμ_eq)

/-- **Lemma 4 Erratum 2 counterexample**: hardcoding `j ≠ 0` instead of `j ≠ i` disagrees with
the true `j ≠ i` product at link `i = 1` under all standing assumptions (`α = 4 > 2`,
`‖y₁ - X₁‖ = r = 1`). -/
theorem lemma4_erratum_wrong_index_counterexample :
    let S : Finset (Fin 2) := Finset.univ
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let y₁ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
    let gam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := ![1, 1]
    ‖y₁ - X 1‖ = 1 ∧
      repairedCondTxSucProbGivenW 1 1 4 1 1 1 1 (Metric.closedBall 0 1) S 1 gam a X y₁ ≠
        sourceEq36CondTxSucProb 1 1 4 1 1 1 (Metric.closedBall 0 1) S gam a X y₁ := by
  intro S X y₁ gam a
  have hdist : ‖y₁ - X 1‖ = 1 := by
    rw [show y₁ - X 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      simp only [y₁, X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [two_smul, add_sub_cancel_right]]
    simp
  refine ⟨hdist, fun heq ↦ ?_⟩
  have hX0 : X 0 - y₁ = -((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    simp [X, y₁]
  have hd0 : interferenceDistanceRatio 1 1 4 (X 0) y₁ = 16 := by
    rw [interferenceDistanceRatio_def, hX0, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
    norm_num
  have hd1 : interferenceDistanceRatio 1 1 4 (X 1) y₁ = 1 := by
    rw [interferenceDistanceRatio_def, norm_sub_rev, hdist]; norm_num
  simp only [repairedCondTxSucProbGivenW_def, sourceEq36CondTxSucProb,
    show (S.erase (1 : Fin 2)) = {0} by decide, show (S.erase (0 : Fin 2)) = {1} by decide,
    Finset.prod_singleton, hd0, hd1] at heq
  exact (by simp [gam, a]; norm_num :
    (1 - gam 0 * a 0 / (1 + 16)) ≠ (1 - gam 1 * a 1 / (1 + 1)))
    (mul_left_cancel₀ (Real.exp_ne_zero _) (mul_right_cancel₀ (Real.exp_ne_zero _) heq))

end Papers.arxiv_2109_08825
