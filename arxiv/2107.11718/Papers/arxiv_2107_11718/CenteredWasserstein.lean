module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Papers.arxiv_2107_11718.PotentialRegularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Centered Finite-Moment Wasserstein Space `(\mathcal{P}_{\alpha,0}(\mathbb{R}^n), d_\alpha)`

Formalizes the metric space `(\mathcal{P}_{\alpha,0}(\mathbb{R}^n), d_\alpha)` (Eq. (4.3)) of
centered probability measures with finite `\alpha`-th moment, its closed isometric embedding into
`TauCeti.WassersteinSpace`, the restricted power-law interaction energy `energyOnCentered`,
`$d_\alpha$`-continuity of `energyOnCentered`, and `$d_\alpha$`-boundedness of closed energy
sublevels.

## Main declarations

* Centered Wasserstein space `\mathcal{P}_{\alpha,0}(\mathbb{R}^n)`:
  `Papers.arxiv_2107_11718.CenteredWassersteinSpace`,
  `Papers.arxiv_2107_11718.CenteredWassersteinSpace.instMetricSpace`,
  `Papers.arxiv_2107_11718.CenteredWassersteinSpace.diracZero`,
  `Papers.arxiv_2107_11718.CenteredWassersteinSpace.dist_diracZero_rpow`,
  `Papers.arxiv_2107_11718.CenteredWassersteinSpace.isClosedEmbedding_toWassersteinSpace`.
* Energy, continuity, and sublevel boundedness:
  `Papers.arxiv_2107_11718.energyOnCentered`,
  `Papers.arxiv_2107_11718.wassersteinEDist_prod_self_le_two_mul`,
  `Papers.arxiv_2107_11718.continuous_energyOnCentered`,
  `Papers.arxiv_2107_11718.integral_norm_rpow_le_prod_sub_of_isCentered`,
  `Papers.arxiv_2107_11718.isBounded_sublevel_energyOnCentered`.

## Source correspondence

* `main.tex` (lines 1034–1061):
  Eq. (4.3), `$d_\alpha$`-continuity via Villani's moment characterization, and sublevel
  `$d_\alpha$`-boundedness via Jensen's inequality.

## Formalization notes

None (Note 5 non-compactness and non-coercivity counterexamples live in
`Papers.arxiv_2107_11718.WassersteinStability`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_11718

private lemma one_le_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] : 1 ≤ α :=
  ENNReal.one_le_ofReal.mp Fact.out

private lemma zero_lt_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] : 0 < α :=
  zero_lt_one.trans_le one_le_of_fact

private lemma ofReal_ne_zero_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] :
    ENNReal.ofReal α ≠ 0 :=
  (ENNReal.ofReal_pos.mpr zero_lt_of_fact).ne'

private lemma toReal_ofReal_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] :
    (ENNReal.ofReal α).toReal = α :=
  ENNReal.toReal_ofReal zero_lt_of_fact.le

/-! ### Section 1: Centered Finite-Moment Wasserstein Space and Energy -/

section CenteredSpace

/-- Centered probability measures on `ℝ^n` with finite `α`-th moment. -/
def CenteredWassersteinSpace (n : ℕ) (α : ℝ) : Type :=
  {μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)) //
    IsCentered ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))}

namespace CenteredWassersteinSpace

/-- Construct an element of `CenteredWassersteinSpace n α` from a finite-moment probability
measure whose underlying Borel measure is centered. -/
def mk {n : ℕ} {α : ℝ}
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)))
    (hμ : IsCentered ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))) : CenteredWassersteinSpace n α :=
  ⟨μ, hμ⟩

/-- Forget the centering condition to view an element inside `TauCeti.WassersteinSpace`. -/
@[coe]
def toWassersteinSpace {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)) :=
  μ.1

instance instCoeOutWassersteinSpace (n : ℕ) (α : ℝ) :
    CoeOut (CenteredWassersteinSpace n α)
      (TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n))) :=
  ⟨toWassersteinSpace⟩

/-- The underlying bundled `ProbabilityMeasure` on `ℝ^n`. -/
def toProbabilityMeasure {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  (μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))

/-- The underlying Borel `Measure` on `ℝ^n`. -/
def toMeasure {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))

theorem toWassersteinSpace_injective {n : ℕ} {α : ℝ} :
    Function.Injective (toWassersteinSpace (n := n) (α := α)) := by
  intro μ ν h
  rw [toWassersteinSpace, toWassersteinSpace] at h
  exact Subtype.ext h

theorem toProbabilityMeasure_injective {n : ℕ} {α : ℝ} :
    Function.Injective (toProbabilityMeasure (n := n) (α := α)) := by
  intro μ ν h
  rw [toProbabilityMeasure, toProbabilityMeasure] at h
  exact toWassersteinSpace_injective (TauCeti.WassersteinSpace.ext h)

theorem toMeasure_injective {n : ℕ} {α : ℝ} :
    Function.Injective (toMeasure (n := n) (α := α)) := by
  intro μ ν h
  rw [toMeasure, toMeasure] at h
  exact toProbabilityMeasure_injective (ProbabilityMeasure.toMeasure_injective h)

@[ext]
theorem ext {n : ℕ} {α : ℝ} {μ ν : CenteredWassersteinSpace n α}
    (h : μ.toMeasure = ν.toMeasure) : μ = ν :=
  toMeasure_injective h

@[simp, grind =]
theorem toWassersteinSpace_mk {n : ℕ} {α : ℝ}
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)))
    (hμ : IsCentered ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))) :
    (mk μ hμ).toWassersteinSpace = μ := by
  rw [toWassersteinSpace, mk]

@[simp, grind =]
theorem toProbabilityMeasure_mk {n : ℕ} {α : ℝ}
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)))
    (hμ : IsCentered ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))) :
    (mk μ hμ).toProbabilityMeasure = (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) := by
  rw [toProbabilityMeasure, toWassersteinSpace_mk]

@[simp, grind =]
theorem toMeasure_mk {n : ℕ} {α : ℝ}
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)))
    (hμ : IsCentered ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))) :
    (mk μ hμ).toMeasure = ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [toMeasure, toProbabilityMeasure_mk]

theorem toMeasure_eq {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    μ.toMeasure = ((μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [toMeasure, toProbabilityMeasure]

theorem isCentered {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    IsCentered μ.toMeasure := by
  rcases μ with ⟨μ, hμ⟩
  simpa only [toMeasure, toProbabilityMeasure, toWassersteinSpace] using hμ

@[simp]
theorem mk_toWassersteinSpace {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α)
    (hμ : IsCentered ((μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n)))) :
    mk μ.toWassersteinSpace hμ = μ :=
  toWassersteinSpace_injective (toWassersteinSpace_mk _ _)

instance instIsProbabilityMeasure {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    IsProbabilityMeasure μ.toMeasure :=
  μ.isCentered.isProbabilityMeasure

theorem hasFiniteMoment {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) μ.toMeasure := by
  rw [toMeasure_eq]
  exact μ.toWassersteinSpace.hasFiniteMoment

theorem toHasFiniteAlphaMomentCentered {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α) :
    HasFiniteAlphaMomentCentered α μ.toMeasure :=
  hasFiniteAlphaMomentCentered_iff.mpr ⟨μ.isCentered, μ.hasFiniteMoment⟩

private def toProbabilityMeasureOfIsCentered {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨μ, h.isProbabilityMeasure⟩

private lemma coe_toProbabilityMeasureOfIsCentered {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsCentered μ) :
    (toProbabilityMeasureOfIsCentered h : Measure (EuclideanSpace ℝ (Fin n))) = μ := by
  rw [toProbabilityMeasureOfIsCentered, ProbabilityMeasure.coe_mk]

/-- Package a raw measure satisfying `HasFiniteAlphaMomentCentered α μ` into
`CenteredWassersteinSpace n α`. -/
def ofHasFiniteAlphaMomentCentered {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasFiniteAlphaMomentCentered α μ) :
    CenteredWassersteinSpace n α :=
  mk (TauCeti.WassersteinSpace.mk (toProbabilityMeasureOfIsCentered h.isCentered)
    (by rw [coe_toProbabilityMeasureOfIsCentered]; exact h.hasFiniteMoment))
    (by
      rw [TauCeti.WassersteinSpace.coe_mk (toProbabilityMeasureOfIsCentered h.isCentered) _,
        coe_toProbabilityMeasureOfIsCentered]
      exact h.isCentered)

@[simp, grind =]
theorem toMeasure_ofHasFiniteAlphaMomentCentered {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasFiniteAlphaMomentCentered α μ) :
    (ofHasFiniteAlphaMomentCentered h).toMeasure = μ := by
  rw [ofHasFiniteAlphaMomentCentered, toMeasure_mk,
    TauCeti.WassersteinSpace.coe_mk (toProbabilityMeasureOfIsCentered h.isCentered) _,
    coe_toProbabilityMeasureOfIsCentered]

@[simp]
theorem ofHasFiniteAlphaMomentCentered_toHasFiniteAlphaMomentCentered {n : ℕ} {α : ℝ}
    (μ : CenteredWassersteinSpace n α) :
    ofHasFiniteAlphaMomentCentered μ.toHasFiniteAlphaMomentCentered = μ := by
  ext1
  exact toMeasure_ofHasFiniteAlphaMomentCentered _

/-- Canonical equivalence between `CenteredWassersteinSpace n α` and the subtype of Borel
measures satisfying `HasFiniteAlphaMomentCentered α`. -/
def equivSubtypeHasFiniteAlphaMomentCentered (n : ℕ) (α : ℝ) :
    CenteredWassersteinSpace n α ≃
      {μ : Measure (EuclideanSpace ℝ (Fin n)) // HasFiniteAlphaMomentCentered α μ} where
  toFun μ := ⟨μ.toMeasure, μ.toHasFiniteAlphaMomentCentered⟩
  invFun μ := ofHasFiniteAlphaMomentCentered μ.2
  left_inv μ := ofHasFiniteAlphaMomentCentered_toHasFiniteAlphaMomentCentered μ
  right_inv μ := Subtype.ext (toMeasure_ofHasFiniteAlphaMomentCentered μ.2)

/-- The Dirac mass at the origin in `CenteredWassersteinSpace n α`. -/
def diracZero (n : ℕ) (α : ℝ) : CenteredWassersteinSpace n α :=
  ofHasFiniteAlphaMomentCentered (hasFiniteAlphaMomentCentered_iff.mpr
    ⟨isCentered_dirac_zero n, TauCeti.hasFiniteMoment_dirac (ENNReal.ofReal α) 0⟩)

@[simp, grind =]
theorem toMeasure_diracZero (n : ℕ) (α : ℝ) :
    (diracZero n α).toMeasure = Measure.dirac (0 : EuclideanSpace ℝ (Fin n)) := by
  rw [diracZero, toMeasure_ofHasFiniteAlphaMomentCentered]

instance instNonempty (n : ℕ) (α : ℝ) : Nonempty (CenteredWassersteinSpace n α) :=
  ⟨diracZero n α⟩

instance instInhabited (n : ℕ) (α : ℝ) : Inhabited (CenteredWassersteinSpace n α) :=
  ⟨diracZero n α⟩

noncomputable instance instMetricSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    MetricSpace (CenteredWassersteinSpace n α) :=
  MetricSpace.induced toWassersteinSpace toWassersteinSpace_injective inferInstance

@[simp]
theorem edist_def {n : ℕ} {α : ℝ} (μ ν : CenteredWassersteinSpace n α)
    [Fact (1 ≤ ENNReal.ofReal α)] :
    edist μ ν = TauCeti.wassersteinEDist (ENNReal.ofReal α) μ.toMeasure ν.toMeasure := by
  change edist μ.toWassersteinSpace ν.toWassersteinSpace = _
  rw [TauCeti.WassersteinSpace.edist_def, toMeasure_eq, toMeasure_eq]

@[simp]
theorem dist_def {n : ℕ} {α : ℝ} (μ ν : CenteredWassersteinSpace n α)
    [Fact (1 ≤ ENNReal.ofReal α)] :
    dist μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal α) μ.toMeasure ν.toMeasure).toReal := by
  change dist μ.toWassersteinSpace ν.toWassersteinSpace = _
  rw [TauCeti.WassersteinSpace.dist_def, toMeasure_eq, toMeasure_eq]

theorem edist_ne_top {n : ℕ} {α : ℝ} (μ ν : CenteredWassersteinSpace n α)
    [Fact (1 ≤ ENNReal.ofReal α)] : edist μ ν ≠ ⊤ := by
  change edist μ.toWassersteinSpace ν.toWassersteinSpace ≠ ⊤
  rw [TauCeti.WassersteinSpace.edist_def]
  exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
    μ.toWassersteinSpace ν.toWassersteinSpace

theorem isometry_toWassersteinSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    Isometry (toWassersteinSpace (n := n) (α := α)) :=
  fun _ _ ↦ rfl

theorem continuous_toWassersteinSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    Continuous (toWassersteinSpace (n := n) (α := α)) := by
  rw [Metric.continuous_iff]
  intro μ ε hε
  exact ⟨ε, hε, fun ν hν ↦ hν⟩

/-- Exact `α`-th moment identity `dist μ (diracZero n α) ^ α = ∫ ‖x‖ ^ α dμ`. -/
theorem dist_diracZero_rpow {n : ℕ} {α : ℝ} (μ : CenteredWassersteinSpace n α)
    [Fact (1 ≤ ENNReal.ofReal α)] :
    dist μ (diracZero n α) ^ α =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α ∂μ.toMeasure := by
  have hα : 0 < α := zero_lt_of_fact
  have hp0 : ENNReal.ofReal α ≠ 0 := ofReal_ne_zero_of_fact
  have hp : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal α).toReal = α := toReal_ofReal_of_fact
  have heq : dist μ (diracZero n α) =
      (eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0)
        (ENNReal.ofReal α) μ.toMeasure).toReal := by
    rw [dist_def, toMeasure_diracZero, TauCeti.wassersteinEDist_dirac_right measurable_edist]
  have hel_ne_top : eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0)
      (ENNReal.ofReal α) μ.toMeasure ≠ ∞ := by
    rw [← TauCeti.wassersteinEDist_dirac_right measurable_edist, ← toMeasure_diracZero n α,
      ← edist_def]
    exact edist_ne_top μ (diracZero n α)
  have hrpow := eLpNorm_rpow_eq_lintegral (μ := μ.toMeasure)
    (f := fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0) hp0 hp
    (measurable_id.edist measurable_const).aemeasurable
  rw [htoReal] at hrpow
  have htoReal_pow :
      (eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0)
        (ENNReal.ofReal α) μ.toMeasure).toReal ^ α =
        (eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0)
          (ENNReal.ofReal α) μ.toMeasure ^ α).toReal := by
    let e := eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ edist x 0)
      (ENNReal.ofReal α) μ.toMeasure
    have he : ENNReal.ofReal e.toReal = e := ENNReal.ofReal_toReal hel_ne_top
    calc e.toReal ^ α = (ENNReal.ofReal (e.toReal ^ α)).toReal :=
          (ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg α)).symm
      _ = ((ENNReal.ofReal e.toReal) ^ α).toReal := by
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le]
      _ = (e ^ α).toReal := by rw [he]
  have hint_eq := MeasureTheory.integral_dist_rpow_eq_toReal_lintegral
    (X := EuclideanSpace ℝ (Fin n)) (p := ENNReal.ofReal α) (q := α) μ.hasFiniteMoment
    hα.le htoReal.symm.le 0
  have hcomm : (∫⁻ x : EuclideanSpace ℝ (Fin n), edist x 0 ^ α ∂μ.toMeasure) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), edist 0 x ^ α ∂μ.toMeasure :=
    lintegral_congr fun x ↦ by rw [edist_comm]
  rw [heq, htoReal_pow, hrpow, hcomm, ← hint_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [dist_zero_right]

/-- The centered subspace `CenteredWassersteinSpace n α` embeds as a closed subset of
`TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n))`. -/
theorem isClosed_range_toWassersteinSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    IsClosed (Set.range (toWassersteinSpace (n := n) (α := α))) := by
  refine IsSeqClosed.isClosed fun u ν hu_mem hu_lim ↦ ?_
  choose μs hμs using hu_mem
  have hα : 1 ≤ α := one_le_of_fact
  have htoReal : (ENNReal.ofReal α).toReal = α := toReal_ofReal_of_fact
  have hid_lim : Tendsto
      (fun k ↦ ∫ x : EuclideanSpace ℝ (Fin n), x ∂
        ((u k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))))
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), x ∂
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))))) :=
    MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace (p := ENNReal.ofReal α)
      ENNReal.ofReal_ne_top hu_lim 0 zero_le_one (by rw [htoReal]; exact hα)
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) (C := 1) continuous_id fun y ↦ by
        rw [dist_zero_right, Real.rpow_one, one_mul]
        exact le_add_of_nonneg_left zero_le_one
  have hid_zero : ∀ k,
      ∫ x : EuclideanSpace ℝ (Fin n), x ∂
        ((u k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))) = 0 := fun k ↦ by
    rw [← hμs k, ← toMeasure_eq]
    exact (μs k).isCentered.integral_eq_zero
  simp_rw [hid_zero] at hid_lim
  have hmean :
      ∫ x : EuclideanSpace ℝ (Fin n), x ∂
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
    tendsto_nhds_unique hid_lim tendsto_const_nhds
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [dist_zero_right] using
      MeasureTheory.integrable_dist_of_hasFiniteMoment ν.hasFiniteMoment Fact.out 0
  have hcent : IsCentered ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) :=
    isCentered_iff.mpr ⟨inferInstance, hnorm_int, hmean⟩
  exact ⟨mk ν hcent, toWassersteinSpace_mk ν hcent⟩

theorem isInducing_toWassersteinSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    Topology.IsInducing (toWassersteinSpace (n := n) (α := α)) := by
  rw [Topology.isInducing_iff_nhds]
  intro μ
  ext s
  rw [Filter.mem_comap, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    exact ⟨Metric.ball μ.toWassersteinSpace ε, Metric.ball_mem_nhds _ hε, fun ν hν ↦
      hsub (show dist ν μ < ε from hν)⟩
  · rintro ⟨t, ht, hts⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨ε, hε, fun ν hν ↦
      hts (hball (show dist ν.toWassersteinSpace μ.toWassersteinSpace < ε from hν))⟩

theorem isClosedEmbedding_toWassersteinSpace (n : ℕ) (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    Topology.IsClosedEmbedding (toWassersteinSpace (n := n) (α := α)) :=
  ⟨⟨isInducing_toWassersteinSpace n α, toWassersteinSpace_injective⟩,
    isClosed_range_toWassersteinSpace n α⟩

end CenteredWassersteinSpace

/-- Interaction energy `\mathcal{E}_{W_{\alpha,\beta}}` restricted to
`CenteredWassersteinSpace n α`. -/
def energyOnCentered (n : ℕ) (α β : ℝ) (μ : CenteredWassersteinSpace n α) : ℝ :=
  (interactionEnergy (interactionKernel α β) μ.toMeasure).toReal

theorem energyOnCentered_def (n : ℕ) (α β : ℝ) (μ : CenteredWassersteinSpace n α) :
    energyOnCentered n α β μ =
      (interactionEnergy (interactionKernel α β) μ.toMeasure).toReal := by
  rw [energyOnCentered]

theorem integrable_interactionKernel_prod_of_wassersteinSpace {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α)
    (μ : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2))
      (((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))).prod
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n)))) := by
  have hα : 0 < α := hβ.trans_le hβα
  have hmom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α)
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [dist_zero_right] using
      MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment
        (X := EuclideanSpace ℝ (Fin n)) (p := ENNReal.ofReal α) (q := α)
        μ.hasFiniteMoment hα.le (ENNReal.toReal_ofReal hα.le).symm.le 0
  exact integrable_interactionKernel_prod_of_moments hβ hβα hmom hmom

theorem interactionEnergy_ne_top_of_centered {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    (μ : CenteredWassersteinSpace n α) :
    interactionEnergy (interactionKernel α β) μ.toMeasure ≠ ⊤ := by
  rw [interactionEnergy_of_integrable
    (μ.toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα)]
  exact EReal.coe_ne_top _

theorem interactionEnergy_ne_bot_of_centered {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (μ : CenteredWassersteinSpace n α) :
    interactionEnergy (interactionKernel α β) μ.toMeasure ≠ ⊥ :=
  interactionEnergy_interactionKernel_ne_bot hβ hβα μ.toMeasure

theorem interactionEnergy_eq_coe_energyOnCentered {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    (μ : CenteredWassersteinSpace n α) :
    interactionEnergy (interactionKernel α β) μ.toMeasure = (energyOnCentered n α β μ : EReal) := by
  rw [energyOnCentered_def, interactionEnergy_of_integrable
    (μ.toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα), EReal.toReal_coe]

theorem energyOnCentered_eq_integral {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    (μ : CenteredWassersteinSpace n α) :
    energyOnCentered n α β μ =
      (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        interactionKernel α β (z.1 - z.2) ∂(μ.toMeasure.prod μ.toMeasure)) / 2 := by
  rw [energyOnCentered_def, interactionEnergy_of_integrable
    (μ.toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα), EReal.toReal_coe]

@[simp]
theorem energyOnCentered_diracZero {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    energyOnCentered n α β (CenteredWassersteinSpace.diracZero n α) = 0 := by
  rw [energyOnCentered_def, CenteredWassersteinSpace.toMeasure_diracZero, interactionEnergy_dirac,
    interactionKernel_zero_arg hα hβ, zero_div, EReal.coe_zero, EReal.toReal_zero]

theorem energyOnCentered_ge {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (μ : CenteredWassersteinSpace n α) :
    1 / (2 * α) - 1 / (2 * β) ≤ energyOnCentered n α β μ := by
  rw [energyOnCentered_eq_integral hβ hβα.le μ]
  have hint := μ.toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα.le
  have hle : (1 / α - 1 / β : ℝ) ≤ ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      interactionKernel α β (z.1 - z.2) ∂(μ.toMeasure.prod μ.toMeasure) := by
    calc (1 / α - 1 / β : ℝ)
        = ∫ _z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (1 / α - 1 / β : ℝ) ∂(μ.toMeasure.prod μ.toMeasure) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            interactionKernel α β (z.1 - z.2) ∂(μ.toMeasure.prod μ.toMeasure) :=
          integral_mono (integrable_const _) hint fun z ↦ interactionKernel_ge hβ hβα _
  have hhalf : (1 : ℝ) / (2 * α) - 1 / (2 * β) = (1 / α - 1 / β) / 2 := by ring
  linarith

end CenteredSpace

/-! ### Section 2: `$d_\alpha$`-Continuity and Sublevel Boundedness -/

section ContinuityAndBoundedness

/-- Product-coupling bound: `W_p(μ ⊗ μ, ν ⊗ ν) ≤ 2 * W_p(μ, ν)` for `1 ≤ p`. -/
theorem wassersteinEDist_prod_self_le_two_mul {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist p (μ.prod μ) (ν.prod ν) ≤ 2 * TauCeti.wassersteinEDist p μ ν := by
  let φ : (X × X) × (X × X) → (X × X) × (X × X) := fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hφ : Measurable φ := by fun_prop
  have hdiv : TauCeti.wassersteinEDist p (μ.prod μ) (ν.prod ν) / 2 ≤
      TauCeti.wassersteinEDist p μ ν := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hσ := hπ.prodProdProdComm hπ
    have hle := TauCeti.wassersteinEDist_le hσ p
    rw [eLpNorm_map_measure (measurable_edist (α := X × X)).aestronglyMeasurable
      hφ.aemeasurable] at hle
    have hed : ∀ w : (X × X) × (X × X),
        edist (φ w).1 (φ w).2 ≤ edist w.1.1 w.1.2 + edist w.2.1 w.2.2 := fun w ↦ by
      dsimp only [φ]
      rw [Prod.edist_eq]
      exact max_le le_self_add le_add_self
    have hmp1 : MeasurePreserving (Prod.fst : (X × X) × (X × X) → X × X) (π.prod π) π :=
      ⟨measurable_fst, Measure.fst_prod⟩
    have hmp2 : MeasurePreserving (Prod.snd : (X × X) × (X × X) → X × X) (π.prod π) π :=
      ⟨measurable_snd, Measure.snd_prod⟩
    have h1 : eLpNorm (fun w : (X × X) × (X × X) ↦ edist w.1.1 w.1.2) p (π.prod π) =
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
      eLpNorm_comp_measurePreserving (measurable_edist (α := X)).aestronglyMeasurable hmp1
    have h2 : eLpNorm (fun w : (X × X) × (X × X) ↦ edist w.2.1 w.2.2) p (π.prod π) =
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
      eLpNorm_comp_measurePreserving (measurable_edist (α := X)).aestronglyMeasurable hmp2
    have hm1 : AEStronglyMeasurable
        (fun w : (X × X) × (X × X) ↦ edist (φ w).1 (φ w).2) (π.prod π) :=
      ((measurable_edist (α := X × X)).comp hφ).aestronglyMeasurable
    have hadd := (eLpNorm_mono_eNorm
      (f := fun w : (X × X) × (X × X) ↦ edist (φ w).1 (φ w).2)
      (g := (fun w : (X × X) × (X × X) ↦ edist w.1.1 w.1.2) +
        fun w : (X × X) × (X × X) ↦ edist w.2.1 w.2.2)
      hm1 fun w ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hed w).trans
      (eLpNorm_add_le hp)
    rw [h1, h2, ← two_mul] at hadd
    exact hle.trans hadd
  calc TauCeti.wassersteinEDist p (μ.prod μ) (ν.prod ν)
      = (TauCeti.wassersteinEDist p (μ.prod μ) (ν.prod ν) / 2) * 2 :=
        (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ TauCeti.wassersteinEDist p μ ν * 2 := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 2 * TauCeti.wassersteinEDist p μ ν := mul_comm _ _

private lemma hasFiniteMoment_prod_self {n : ℕ} {α : ℝ}
    (μ : CenteredWassersteinSpace n α) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) (μ.toMeasure.prod μ.toMeasure) := by
  let E := EuclideanSpace ℝ (Fin n)
  let p := ENNReal.ofReal α
  have hmem : MemLp (fun x : E ↦ edist (0 : E) x) p μ.toMeasure :=
    μ.hasFiniteMoment.memLp measurable_edist_right.aestronglyMeasurable
  have hmp1 : MeasurePreserving (Prod.fst : E × E → E) (μ.toMeasure.prod μ.toMeasure) μ.toMeasure :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have hmp2 : MeasurePreserving (Prod.snd : E × E → E) (μ.toMeasure.prod μ.toMeasure) μ.toMeasure :=
    ⟨measurable_snd, Measure.snd_prod⟩
  have hfst : MemLp (fun z : E × E ↦ edist (0 : E) z.1) p (μ.toMeasure.prod μ.toMeasure) :=
    hmem.comp_measurePreserving hmp1
  have hsnd : MemLp (fun z : E × E ↦ edist (0 : E) z.2) p (μ.toMeasure.prod μ.toMeasure) :=
    hmem.comp_measurePreserving hmp2
  refine TauCeti.hasFiniteMoment_def.mpr ⟨((0 : E), (0 : E)), ?_⟩
  refine (hfst.add hsnd).of_le_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  change edist ((0 : E), (0 : E)) z ≤
    ‖(fun z : E × E ↦ edist (0 : E) z.1) z + (fun z : E × E ↦ edist (0 : E) z.2) z‖ₑ
  rw [eNorm_eq_self, Prod.edist_eq]
  exact max_le le_self_add le_add_self

/-- Continuity of `energyOnCentered n α β` on `CenteredWassersteinSpace n α` for
`1 ≤ α` and `0 < β ≤ α`. -/
theorem continuous_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) [Fact (1 ≤ ENNReal.ofReal α)] :
    Continuous (energyOnCentered n α β) := by
  let E := EuclideanSpace ℝ (Fin n)
  let p := ENNReal.ofReal α
  have hα : 0 < α := zero_lt_of_fact
  have htoReal : p.toReal = α := toReal_ofReal_of_fact
  have heq : energyOnCentered n α β = fun ν : CenteredWassersteinSpace n α ↦
      (∫ z : E × E, interactionKernel α β (z.1 - z.2) ∂(ν.toMeasure.prod ν.toMeasure)) / 2 :=
    funext fun ν ↦ energyOnCentered_eq_integral hβ hβα ν
  rw [heq, continuous_iff_continuousAt]
  intro μ
  refine Tendsto.div_const ?_ 2
  have hW : Tendsto
      (fun ν : CenteredWassersteinSpace n α ↦
        TauCeti.wassersteinEDist p (ν.toMeasure.prod ν.toMeasure)
          (μ.toMeasure.prod μ.toMeasure))
      (𝓝 μ) (𝓝 0) := by
    have hed_lim : Tendsto (fun ν : CenteredWassersteinSpace n α ↦ 2 * edist ν μ) (𝓝 μ) (𝓝 0) := by
      have h0 : Tendsto (fun ν : CenteredWassersteinSpace n α ↦ edist ν μ) (𝓝 μ) (𝓝 0) :=
        tendsto_iff_edist_tendsto_0.mp tendsto_id
      simpa using (ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hed_lim
      (.of_forall fun _ ↦ bot_le) (.of_forall fun ν ↦ ?_)
    rw [CenteredWassersteinSpace.edist_def]
    exact wassersteinEDist_prod_self_le_two_mul (Fact.out : 1 ≤ ENNReal.ofReal α)
      ν.toMeasure μ.toMeasure
  let C : ℝ := (2 : ℝ) ^ α / α + (2 : ℝ) ^ α / β + 1 / β
  refine MeasureTheory.tendsto_integral_of_tendsto_wassersteinEDist
    (X := E × E) (p := p) Fact.out ENNReal.ofReal_ne_top
    (.of_forall fun ν ↦ inferInstance) (hasFiniteMoment_prod_self μ) hW ((0 : E), (0 : E))
    (q := α) (C := C) hα.le htoReal.symm.le
    (f := fun z : E × E ↦ interactionKernel α β (z.1 - z.2))
    ((continuous_interactionKernel hα.le hβ.le).comp (continuous_fst.sub continuous_snd))
    fun z ↦ ?_
  have hz_norm : ‖z.1 - z.2‖ ≤ 2 * dist z ((0 : E), (0 : E)) := by
    have hd : dist z ((0 : E), (0 : E)) = max ‖z.1‖ ‖z.2‖ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    rw [hd]
    calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
      _ ≤ max ‖z.1‖ ‖z.2‖ + max ‖z.1‖ ‖z.2‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖z.1‖ ‖z.2‖ := by ring
  have hα_le : ‖z.1 - z.2‖ ^ α ≤ (2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α := by
    calc ‖z.1 - z.2‖ ^ α
        ≤ (2 * dist z ((0 : E), (0 : E))) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hz_norm hα.le
      _ = (2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α :=
          Real.mul_rpow (by norm_num) dist_nonneg
  have hβ_le : ‖z.1 - z.2‖ ^ β ≤ 1 + (2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α := by
    rcases le_or_gt ‖z.1 - z.2‖ 1 with h1 | h1
    · exact (Real.rpow_le_one (norm_nonneg _) h1 hβ.le).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)))
    · exact (Real.rpow_le_rpow_of_exponent_le h1.le hβα).trans
        (le_add_of_nonneg_of_le zero_le_one hα_le)
  rw [Real.norm_eq_abs, interactionKernel_apply, powerKernel_apply, powerKernel_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα.le),
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hβ.le)]
  calc ‖z.1 - z.2‖ ^ α / α + ‖z.1 - z.2‖ ^ β / β
      ≤ ((2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α) / α +
          (1 + (2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α) / β := by gcongr
    _ ≤ C * (1 + dist z ((0 : E), (0 : E)) ^ α) := by
        dsimp only [C]
        have hring :
            ((2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α) / α +
              (1 + (2 : ℝ) ^ α * dist z ((0 : E), (0 : E)) ^ α) / β +
              ((2 : ℝ) ^ α / α + (2 : ℝ) ^ α / β +
                dist z ((0 : E), (0 : E)) ^ α / β) =
              ((2 : ℝ) ^ α / α + (2 : ℝ) ^ α / β + 1 / β) *
                (1 + dist z ((0 : E), (0 : E)) ^ α) := by ring
        rw [← hring]
        exact le_add_of_nonneg_right (by positivity)

/-- Centered Jensen inequality: for `1 ≤ α` and a centered finite-`α`-moment measure `μ`,
`∫ ‖x‖ ^ α dμ ≤ ∫∫ ‖x - y‖ ^ α dμ(x) dμ(y)`. -/
theorem integral_norm_rpow_le_prod_sub_of_isCentered {n : ℕ} {α : ℝ}
    (μ : CenteredWassersteinSpace n α) [Fact (1 ≤ ENNReal.ofReal α)] :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α ∂μ.toMeasure ≤
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure) := by
  let E := EuclideanSpace ℝ (Fin n)
  let p := ENNReal.ofReal α
  have hα1 : 1 ≤ α := one_le_of_fact
  have hα : 0 < α := zero_lt_one.trans_le hα1
  have htoReal : p.toReal = α := toReal_ofReal_of_fact
  have hx_int : Integrable (fun x : E ↦ ‖x‖ ^ α) μ.toMeasure := by
    simpa only [dist_zero_right] using
      MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment μ.hasFiniteMoment hα.le
        htoReal.symm.le 0
  have hprod_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α)
      (μ.toMeasure.prod μ.toMeasure) := by
    refine (((hx_int.comp_fst μ.toMeasure).add (hx_int.comp_snd μ.toMeasure)).const_mul
      ((2 : ℝ) ^ α)).mono'
      (((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦
        Or.inr hα.le).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_sub_rpow_le hα.le z.1 z.2
  have hpt : ∀ x : E, ‖x‖ ^ α ≤ ∫ y : E, ‖x - y‖ ^ α ∂μ.toMeasure := fun x ↦ by
    have hmean_sub : ∫ y : E, (x - y) ∂μ.toMeasure = x := by
      have hid := μ.isCentered.integrable_id
      change ∫ y : E, (x - id y) ∂μ.toMeasure = x
      rw [integral_sub (integrable_const x) hid, integral_const, probReal_univ, one_smul,
        show ∫ y : E, id y ∂μ.toMeasure = ∫ y : E, y ∂μ.toMeasure from rfl,
        μ.isCentered.integral_eq_zero, sub_zero]
    have hnorm1 : ‖x‖ ≤ ∫ y : E, ‖x - y‖ ∂μ.toMeasure := by
      calc ‖x‖ = ‖∫ y : E, (x - y) ∂μ.toMeasure‖ := by rw [hmean_sub]
        _ ≤ ∫ y : E, ‖x - y‖ ∂μ.toMeasure := norm_integral_le_integral_norm _
    have h1_int : ∫ y : E, ‖x - y‖ ∂μ.toMeasure =
        (eLpNorm (fun y : E ↦ edist x y) 1 μ.toMeasure).toReal := by
      have h1 := MeasureTheory.integral_dist_rpow_eq_toReal_lintegral μ.hasFiniteMoment
        zero_le_one (by rw [htoReal]; exact hα1) x
      simp_rw [Real.rpow_one, dist_eq_norm, norm_sub_rev] at h1
      have hel1 := eLpNorm_rpow_eq_lintegral (μ := μ.toMeasure)
        (f := fun y : E ↦ edist x y) one_ne_zero ENNReal.one_ne_top
        (measurable_const.edist measurable_id).aemeasurable
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hel1
      rw [h1]
      congr 1
      simp_rw [ENNReal.rpow_one]
      exact hel1.symm
    have hle_lp : eLpNorm (fun y : E ↦ edist x y) 1 μ.toMeasure ≤
        eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure :=
      eLpNorm_le_eLpNorm_of_exponent_le Fact.out
    have hp_ne_top : eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure ≠ ∞ :=
      (μ.hasFiniteMoment.memLp measurable_edist_right.aestronglyMeasurable).eLpNorm_ne_top
    have hrpow_lp :
        (eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure).toReal ^ α =
          ∫ y : E, ‖x - y‖ ^ α ∂μ.toMeasure := by
      have h1 := MeasureTheory.integral_dist_rpow_eq_toReal_lintegral μ.hasFiniteMoment
        hα.le htoReal.symm.le x
      simp_rw [dist_eq_norm, norm_sub_rev] at h1
      have hel := eLpNorm_rpow_eq_lintegral (μ := μ.toMeasure)
        (f := fun y : E ↦ edist x y) (ofReal_ne_zero_of_fact (α := α)) ENNReal.ofReal_ne_top
        (measurable_const.edist measurable_id).aemeasurable
      change (eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure) ^ p.toReal =
        ∫⁻ y : E, ‖edist x y‖ₑ ^ p.toReal ∂μ.toMeasure at hel
      simp only [htoReal, eNorm_eq_self] at hel
      let e := eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure
      have he : ENNReal.ofReal e.toReal = e := ENNReal.ofReal_toReal hp_ne_top
      have hpow : e.toReal ^ α = (e ^ α).toReal := by
        calc e.toReal ^ α = (ENNReal.ofReal (e.toReal ^ α)).toReal :=
              (ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg α)).symm
          _ = ((ENNReal.ofReal e.toReal) ^ α).toReal := by
              rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le]
          _ = (e ^ α).toReal := by rw [he]
      change e.toReal ^ α = _
      rw [h1, hpow, show e ^ α = ∫⁻ y : E, edist x y ^ α ∂μ.toMeasure from hel]
    have hnorm_lp : ‖x‖ ≤ (eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure).toReal :=
      hnorm1.trans (h1_int ▸ ENNReal.toReal_mono hp_ne_top hle_lp)
    calc ‖x‖ ^ α ≤ (eLpNorm (fun y : E ↦ edist x y) p μ.toMeasure).toReal ^ α :=
          Real.rpow_le_rpow (norm_nonneg x) hnorm_lp hα.le
      _ = ∫ y : E, ‖x - y‖ ^ α ∂μ.toMeasure := hrpow_lp
  calc ∫ x : E, ‖x‖ ^ α ∂μ.toMeasure
      ≤ ∫ x : E, (∫ y : E, ‖x - y‖ ^ α ∂μ.toMeasure) ∂μ.toMeasure :=
        integral_mono hx_int hprod_int.integral_prod_left hpt
    _ = ∫ z : E × E, ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure) :=
        (integral_prod _ hprod_int).symm

/-- Closed energy sublevels `{μ | energyOnCentered n α β μ ≤ h}` are `d_α`-bounded for
`1 ≤ α` and `0 < β < α`. -/
theorem isBounded_sublevel_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] (h : ℝ) :
    Bornology.IsBounded {μ : CenteredWassersteinSpace n α | energyOnCentered n α β μ ≤ h} := by
  have hα : 0 < α := zero_lt_of_fact
  obtain ⟨C, _, hC⟩ := exists_pos_interactionKernel_ge_norm_rpow (n := n) hβ hβα
  let R : ℝ := ((2 * α) * max (2 * h + C) 0) ^ (1 / α)
  rw [Metric.isBounded_iff_subset_closedBall (CenteredWassersteinSpace.diracZero n α)]
  refine ⟨R, fun μ hμ ↦ ?_⟩
  rw [Metric.mem_closedBall]
  have hμ_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) μ.toMeasure := by
    simpa only [dist_zero_right] using
      MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment μ.hasFiniteMoment hα.le
        toReal_ofReal_of_fact.symm.le 0
  have hprod_norm : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ α)
      (μ.toMeasure.prod μ.toMeasure) := by
    refine (((hμ_int.comp_fst μ.toMeasure).add (hμ_int.comp_snd μ.toMeasure)).const_mul
      ((2 : ℝ) ^ α)).mono'
      (((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦
        Or.inr hα.le).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_sub_rpow_le hα.le z.1 z.2
  have hprod_W := μ.toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα.le
  have hint_le : (1 / (2 * α)) *
      (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure)) - C ≤ 2 * h := by
    have hmono := integral_mono
      ((hprod_norm.const_mul (1 / (2 * α))).sub (integrable_const C)) hprod_W
      fun z ↦ hC (z.1 - z.2)
    change ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        1 / (2 * α) * ‖z.1 - z.2‖ ^ α - C ∂(μ.toMeasure.prod μ.toMeasure) ≤ _ at hmono
    rw [integral_sub (hprod_norm.const_mul _) (integrable_const C), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hE := energyOnCentered_eq_integral hβ hβα.le μ
    have hle2 : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        interactionKernel α β (z.1 - z.2) ∂(μ.toMeasure.prod μ.toMeasure) ≤ 2 * h := by
      linarith [show energyOnCentered n α β μ ≤ h from hμ]
    exact hmono.trans hle2
  have hbound_prod : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure) ≤ (2 * α) * max (2 * h + C) 0 := by
    have h1 : (1 / (2 * α)) *
        (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure)) ≤ max (2 * h + C) 0 := by
      linarith [le_max_left (2 * h + C) 0]
    have hpos : (0 : ℝ) < 2 * α := by positivity
    calc ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure)
        = (2 * α) * ((1 / (2 * α)) *
            ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
              ‖z.1 - z.2‖ ^ α ∂(μ.toMeasure.prod μ.toMeasure)) := by field_simp
      _ ≤ (2 * α) * max (2 * h + C) 0 := mul_le_mul_of_nonneg_left h1 hpos.le
  have hdrpow : dist μ (CenteredWassersteinSpace.diracZero n α) ^ α ≤
      (2 * α) * max (2 * h + C) 0 := by
    rw [CenteredWassersteinSpace.dist_diracZero_rpow]
    exact (integral_norm_rpow_le_prod_sub_of_isCentered μ).trans hbound_prod
  have hle_R := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg α) hdrpow (one_div_nonneg.mpr hα.le)
  rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one] at hle_R

end ContinuityAndBoundedness

end Papers.arxiv_2107_11718
