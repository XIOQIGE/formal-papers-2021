module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Quasi-Ahlfors Measures, Coverings, and Mixed Multifractal Measures

Foundational measure-theoretic constructions under standard Lean axioms for the mixed multifractal
analysis of vector-valued measures controlled by a quasi-Ahlfors gauge measure on $\mathbb{R}^d$:

1. **Quasi-Ahlfors and Ahlfors measures**: regularity predicates `IsQuasiAhlforsMeasure` and
   `IsAhlforsMeasure`, singleton nullity, uniform ball-decay bounds, the bridge to
   `MeasureTheory.IsUnifLocAhlforsRegularOn`, and Euclidean interval and Dirac witnesses.
2. **Vector supports, coverings, packings, and Besicovitch bridge**: `vectorSupport`,
   `jointSupport`, `commonSupport`, $\mu$-$\varepsilon$-coverings (`IsMuCovering`,
   `IsCenteredMuCovering`), centered $\varepsilon$-coverings and $\varepsilon$-packings
   (`IsCenteredCovering`, `IsCenteredPacking`), and countable Besicovitch packing-cover
   extraction (`exists_besicovitch_centeredPackings_covering`).
3. **Mixed generalized Hausdorff and packing measures**: `mixedBallWeight`,
   `mixedHausdorffPreAux`, `mixedHausdorffPre`, `mixedHausdorffMeasure`, `mixedPackingPreAux`,
   `mixedPackingPre`, `mixedPackingMeasure`, their metric outer-measure bundles and Borel
   measures, and the Besicovitch comparison inequalities.

## Main declarations

- `IsQuasiAhlforsMeasure`, `IsAhlforsMeasure`, `IsQuasiAhlforsMeasure.measure_singleton_eq_zero`,
  `IsQuasiAhlforsMeasure.exists_bound_ball`, `IsQuasiAhlforsMeasure.measure_ball_lt_one_eventually`,
  `IsAhlforsMeasure.toIsUnifLocAhlforsRegularOn`
- `isQuasiAhlforsMeasure_volume_restrict_closedBall`, `isAhlforsMeasure_volume_restrict_closedBall`,
  `not_isQuasiAhlforsMeasure_dirac_zero`
- `vectorSupport`, `vectorSupport_eq_iUnion`, `jointSupport`, `commonSupport`, `IsMuCovering`,
  `IsCenteredMuCovering`, `IsCenteredCovering`, `IsCenteredPacking`,
  `exists_besicovitch_centeredPackings_covering`, `iInf_isCenteredCovering_le_besicovitch_sum`
- `mixedBallWeight`, `mixedHausdorffPreAux`, `mixedHausdorffPre`, `mixedHausdorffMeasure`,
  `mixedPackingPreAux`, `mixedPackingPre`, `mixedPackingMeasure`, `mixedHausdorffOuterMeasure`,
  `mixedPackingOuterMeasure`, `isMetric_mixedHausdorffOuterMeasure`,
  `isMetric_mixedPackingOuterMeasure`, `mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre`,
  `mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingMeasure`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): `\label{quasiahlforsmeasure}`,
  `\label{epsiloncovering}`, `\label{mixedhausdorffandpackinggeneralisationsmeasures}`,
  `\label{HandPborneeslunparlautre}`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Helpers -/

private lemma ediam_ball_le_two_mul {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) :=
  Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ by
    rw [Metric.mem_ball] at hy hz; have htri := dist_triangle y x z
    rw [dist_comm x z] at htri; linarith

private lemma ediam_closedBall_le_two_mul {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) :=
  Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ by
    rw [Metric.mem_closedBall] at hy hz; have htri := dist_triangle y x z
    rw [dist_comm x z] at htri; linarith

private lemma gamma_fin1 : √Real.pi / Real.Gamma ((1 : ℝ) / 2 + 1) = 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma add_iSup_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, c + g i ≤ M) : c + (⨆ i, g i) ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using hc
  · rw [ENNReal.add_iSup]; exact iSup_le h

private lemma iSup_add_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {f : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, f i + c ≤ M) : (⨆ i, f i) + c ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using hc
  · rw [ENNReal.iSup_add]; exact iSup_le h

/-! ### Quasi-Ahlfors and Ahlfors Measures -/

section QuasiAhlfors

/-- A Borel measure $\nu$ on $\mathbb{R}^d$ is *quasi-Ahlfors with regularity index $\alpha > 0$*
if there exist $M > 0$ and $\delta > 0$ such that
$\nu(U) \le M \cdot \mathrm{diam}(U)^\alpha$ whenever $\mathrm{diam}(U) < \delta$. -/
def IsQuasiAhlforsMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Prop :=
  0 < α ∧ ∃ M > 0, ∃ δ > 0, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
    Metric.ediam U < ENNReal.ofReal δ → ν U ≤ ENNReal.ofReal M * (Metric.ediam U) ^ α

/-- Definitional unfolding of `IsQuasiAhlforsMeasure`. -/
theorem isQuasiAhlforsMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsQuasiAhlforsMeasure ν α = (0 < α ∧ ∃ M > 0, ∃ δ > 0, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      Metric.ediam U < ENNReal.ofReal δ → ν U ≤ ENNReal.ofReal M * (Metric.ediam U) ^ α) := rfl

/-- Characterization of `IsQuasiAhlforsMeasure` by its defining conditions. -/
@[simp, grind =]
theorem isQuasiAhlforsMeasure_iff {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} :
    IsQuasiAhlforsMeasure ν α ↔ 0 < α ∧ ∃ M > 0, ∃ δ > 0, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      Metric.ediam U < ENNReal.ofReal δ → ν U ≤ ENNReal.ofReal M * (Metric.ediam U) ^ α :=
  Iff.rfl

/-- Strict positivity $\alpha > 0$ of the quasi-Ahlfors regularity index. -/
theorem IsQuasiAhlforsMeasure.alpha_pos {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) : 0 < α := hν.1

/-- Every quasi-Ahlfors measure has zero mass on singletons. -/
theorem IsQuasiAhlforsMeasure.measure_singleton_eq_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (x : EuclideanSpace ℝ (Fin d)) : ν {x} = 0 := by
  obtain ⟨hα, M, _, δ, hδ, hbound⟩ := hν
  have hdiam : Metric.ediam ({x} : Set (EuclideanSpace ℝ (Fin d))) < ENNReal.ofReal δ := by
    simpa [Metric.ediam_singleton] using ENNReal.ofReal_pos.mpr hδ
  have hle := hbound {x} hdiam
  rw [Metric.ediam_singleton, ENNReal.zero_rpow_of_pos hα, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Uniform open-ball upper bound for a quasi-Ahlfors measure: there exist $M > 0$ and $\delta > 0$
such that $\nu(B(x, r)) \le M (2 r)^\alpha$ for all $x \in \mathbb{R}^d$ and $0 < 2 r < \delta$. -/
theorem IsQuasiAhlforsMeasure.exists_bound_ball {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) :
    ∃ M > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r → 2 * r < δ →
      ν (Metric.ball x r) ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * r) ^ α := by
  obtain ⟨hα, M, hM, δ, hδ, hbound⟩ := hν
  refine ⟨M, hM, δ, hδ, fun x r _ hrδ ↦ ?_⟩
  have hdiam_le : Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) :=
    ediam_ball_le_two_mul x r
  have hdiam_lt := hdiam_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hrδ)
  exact (hbound _ hdiam_lt).trans (mul_right_mono (ENNReal.rpow_le_rpow hdiam_le hα.le))

/-- Small balls have $\nu$-measure strictly less than $1$ uniformly in the center for any
quasi-Ahlfors measure. -/
theorem IsQuasiAhlforsMeasure.measure_ball_lt_one_eventually {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ x : EuclideanSpace ℝ (Fin d),
      ν (Metric.ball x r) < 1 := by
  obtain ⟨M, hM, δ₀, hδ₀, hball⟩ := hν.exists_bound_ball
  let c : ℝ := (1 / (2 * M)) ^ (1 / α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (δ₀ / 2) (c / 2), lt_min (half_pos hδ₀) (half_pos hc_pos), fun r hr hrδ x ↦ ?_⟩
  have h2r_lt_δ₀ : 2 * r < δ₀ := by linarith [hrδ, min_le_left (δ₀ / 2) (c / 2)]
  have h2r_lt_c : 2 * r < c := by linarith [hrδ, min_le_right (δ₀ / 2) (c / 2)]
  have h2r_pos : 0 < 2 * r := by positivity
  have hc_pow : c ^ α = 1 / (2 * M) := by
    dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.alpha_pos.ne',
      Real.rpow_one]
  have hM_lt : M * (2 * r) ^ α < 1 := by
    have hmul := mul_lt_mul_of_pos_left
      (hc_pow ▸ Real.rpow_lt_rpow h2r_pos.le h2r_lt_c hν.alpha_pos) hM
    have hsimp : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM.ne']
    linarith
  have hbound_lt : ENNReal.ofReal M * ENNReal.ofReal (2 * r) ^ α < 1 := by
    rw [ENNReal.ofReal_rpow_of_pos h2r_pos, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hM_lt
  exact (hball x r hr h2r_lt_δ₀).trans_lt hbound_lt

/-- A Borel measure $\nu$ on $\mathbb{R}^d$ is *Ahlfors with regularity index $\alpha > 0$* if it
is quasi-Ahlfors with index $\alpha$ and satisfies a uniform local lower bound
$c r^\alpha \le \nu(B(x, r))$ for all $x \in \mathrm{supp}(\nu)$ and sufficiently small $r > 0$. -/
def IsAhlforsMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Prop :=
  IsQuasiAhlforsMeasure ν α ∧ ∃ c > 0, ∃ δ > 0, ∀ x ∈ ν.support, ∀ r : ℝ,
    0 < r → r < δ → ENNReal.ofReal (c * r ^ α) ≤ ν (Metric.ball x r)

/-- Definitional unfolding of `IsAhlforsMeasure`. -/
theorem isAhlforsMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsAhlforsMeasure ν α = (IsQuasiAhlforsMeasure ν α ∧ ∃ c > 0, ∃ δ > 0,
      ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → r < δ →
        ENNReal.ofReal (c * r ^ α) ≤ ν (Metric.ball x r)) := rfl

/-- Characterization of `IsAhlforsMeasure` by its defining conditions. -/
@[simp, grind =]
theorem isAhlforsMeasure_iff {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} :
    IsAhlforsMeasure ν α ↔ IsQuasiAhlforsMeasure ν α ∧ ∃ c > 0, ∃ δ > 0,
      ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → r < δ →
        ENNReal.ofReal (c * r ^ α) ≤ ν (Metric.ball x r) := Iff.rfl

/-- Every Ahlfors measure is quasi-Ahlfors. -/
theorem IsAhlforsMeasure.isQuasiAhlforsMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsAhlforsMeasure ν α) :
    IsQuasiAhlforsMeasure ν α := hν.1

/-- An Ahlfors measure of index $\alpha > 0$ is uniformly locally Ahlfors $\alpha$-regular on
its topological support $\mathrm{supp}(\nu)$. -/
theorem IsAhlforsMeasure.toIsUnifLocAhlforsRegularOn {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsAhlforsMeasure ν α) :
    MeasureTheory.IsUnifLocAhlforsRegularOn ν α ν.support := by
  classical
  obtain ⟨⟨hα, M, hM, δ₁, hδ₁, hup⟩, c, hc, δ₂, hδ₂, hlow⟩ := hν
  let δ : ℝ := min (δ₁ / 2) δ₂
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) hδ₂
  refine ⟨c, M * (2 : ℝ) ^ α, ENNReal.ofReal δ, hα.le, hc,
    mul_pos hM (Real.rpow_pos_of_pos zero_lt_two α), ENNReal.ofReal_pos.mpr hδ_pos,
    fun x hx r hr hrδ ↦ ?_⟩
  have hr_lt_δ : r < δ := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hrδ
  have hr_lt_δ₂ : r < δ₂ := hr_lt_δ.trans_le (min_le_right _ _)
  have h2r_lt_δ₁ : 2 * r < δ₁ := by linarith [hr_lt_δ, min_le_left (δ₁ / 2) δ₂]
  have hinter : ν (ν.support ∩ Metric.closedBall x r) = ν (Metric.closedBall x r) := by
    have h0 : ν (ν.supportᶜ ∩ Metric.closedBall x r) = 0 :=
      measure_mono_null inter_subset_left Measure.measure_compl_support
    have hunion : Metric.closedBall x r ⊆
        (ν.support ∩ Metric.closedBall x r) ∪ (ν.supportᶜ ∩ Metric.closedBall x r) :=
      fun y hy ↦ if hys : y ∈ ν.support then Or.inl ⟨hys, hy⟩ else Or.inr ⟨hys, hy⟩
    exact le_antisymm (measure_mono inter_subset_right)
      ((measure_mono hunion).trans ((measure_union_le _ _).trans (by rw [h0, add_zero])))
  rw [hinter]
  refine ⟨(hlow x hx r hr hr_lt_δ₂).trans (measure_mono Metric.ball_subset_closedBall), ?_⟩
  have hdiam_le : Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) :=
    ediam_closedBall_le_two_mul x r
  have hdiam_lt := hdiam_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ₁).mpr h2r_lt_δ₁)
  have h2r_pos : 0 < 2 * r := by positivity
  calc ν (Metric.closedBall x r)
      ≤ ENNReal.ofReal M * (Metric.ediam (Metric.closedBall x r)) ^ α :=
        hup (Metric.closedBall x r) hdiam_lt
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * r) ^ α :=
        mul_right_mono (ENNReal.rpow_le_rpow hdiam_le hα.le)
    _ = ENNReal.ofReal (M * (2 : ℝ) ^ α * r ^ α) := by
        rw [ENNReal.ofReal_rpow_of_pos h2r_pos, Real.mul_rpow zero_le_two hr.le,
          ← ENNReal.ofReal_mul hM.le, mul_assoc]

private lemma volume_closedBall_fin1 (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, pow_one, Nat.cast_one, gamma_fin1, ← ENNReal.ofReal_mul hr, mul_comm]

/-- Positive witness: Lebesgue measure restricted to the closed unit interval ball
$\overline{B}(0, 1/2)$ in $\mathbb{R}^1$ is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_closedBall :
    IsProbabilityMeasure
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, volume_closedBall_fin1 _ (by norm_num)]
  norm_num

/-- Positive witness: Lebesgue measure restricted to $\overline{B}(0, 1/2)$ in $\mathbb{R}^1$
is quasi-Ahlfors with regularity index $\alpha = 1$. -/
theorem isQuasiAhlforsMeasure_volume_restrict_closedBall :
    IsQuasiAhlforsMeasure
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) 1 := by
  refine ⟨zero_lt_one, 2, zero_lt_two, 1, zero_lt_one, fun U hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hU_top : Metric.ediam U ≠ ⊤ := (hU.trans ENNReal.ofReal_lt_top).ne
  let r : ℝ := (Metric.ediam U).toReal
  have hU_sub : U ⊆ Metric.closedBall x₀ r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_edist]
    exact ENNReal.toReal_mono hU_top (Metric.edist_le_ediam_of_mem hy hx₀)
  calc volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) U
      ≤ volume (Metric.closedBall x₀ r) :=
        (Measure.restrict_apply_le _ _).trans (measure_mono hU_sub)
    _ = ENNReal.ofReal (2 * r) := volume_closedBall_fin1 x₀ ENNReal.toReal_nonneg
    _ = ENNReal.ofReal 2 * (Metric.ediam U) ^ (1 : ℝ) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hU_top, ENNReal.rpow_one]

/-- Positive witness: Lebesgue measure restricted to $\overline{B}(0, 1/2)$ in $\mathbb{R}^1$
is an Ahlfors measure with regularity index $\alpha = 1$. -/
theorem isAhlforsMeasure_volume_restrict_closedBall :
    IsAhlforsMeasure
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) 1 := by
  refine ⟨isQuasiAhlforsMeasure_volume_restrict_closedBall, 1 / 2, by norm_num, 1 / 2, by norm_num,
    fun x hx r hr hr_lt ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  have hxK : x ∈ K := by
    simpa [K, Metric.isClosed_closedBall.closure_eq] using
      (Measure.support_restrict_subset.trans inter_subset_left) hx
  have hx0 : x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hxK
    have habs : |x 0| ≤ 1 / 2 := by simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hxK
    exact abs_le.mp habs |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩
  let a : ℝ := min (x 0) (1 / 2 - r / 2)
  let box_pi : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc a (a + r / 2)
  let box_L2 : Set (EuclideanSpace ℝ (Fin 1)) := (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' box_pi
  have hbox_sub : box_L2 ⊆ Metric.ball x r ∩ K := fun y hy ↦ by
    have hy0 : y 0 ∈ Set.Icc a (a + r / 2) := hy 0 (mem_univ 0)
    have ha_ge : -1 / 2 ≤ a := le_min hx0.1 (by linarith)
    have ha_le : a + r / 2 ≤ 1 / 2 := by linarith [min_le_right (x 0) (1 / 2 - r / 2)]
    have hy_in_half : |y 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy0.1], hy0.2.trans ha_le⟩
    have hx_sub_lt : x 0 - r < a := lt_min (by linarith) (by linarith [hx0.2])
    have hy_dist : |y 0 - x 0| < r :=
      abs_lt.mpr ⟨by linarith [hy0.1], by linarith [hy0.2, min_le_left (x 0) (1 / 2 - r / 2)]⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      simpa [Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs] using hy_dist
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hy_in_half
  have hvol_box : volume box_L2 = ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (1 : ℝ)) := by
    rw [(PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp only [Fin.prod_univ_one, Real.volume_Icc, add_sub_cancel_left, Real.rpow_one]
    congr 1; ring
  rw [Measure.restrict_apply measurableSet_ball]
  exact hvol_box.symm.trans_le (measure_mono hbox_sub)

/-- Negative witness: the Dirac measure $\delta_0$ on $\mathbb{R}^1$ is not quasi-Ahlfors
for any index $\alpha \in \mathbb{R}$. -/
theorem not_isQuasiAhlforsMeasure_dirac_zero (α : ℝ) :
    ¬ IsQuasiAhlforsMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) α := by
  intro h
  have h0 := h.measure_singleton_eq_zero 0
  simp [Measure.dirac_apply_of_mem (mem_singleton (0 : EuclideanSpace ℝ (Fin 1)))] at h0

/-- Negative witness: the Dirac measure $\delta_0$ on $\mathbb{R}^1$ is not an Ahlfors measure
for any index $\alpha \in \mathbb{R}$. -/
theorem not_isAhlforsMeasure_dirac_zero (α : ℝ) :
    ¬ IsAhlforsMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) α :=
  fun h ↦ not_isQuasiAhlforsMeasure_dirac_zero α h.isQuasiAhlforsMeasure

end QuasiAhlfors

/-! ### Vector Support, Coverings, Packings, and Besicovitch Bridge -/

section SupportsAndCoverings

/-- The topological support of a vector-valued measure $\mu = (\mu_1, \dots, \mu_k)$ on
$\mathbb{R}^d$, defined as the complement of the largest open set $U \subseteq \mathbb{R}^d$
on which every component $\mu_j(U)$ vanishes. -/
def vectorSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ ∀ j : Fin k, μ j U = 0})ᶜ

/-- Definitional unfolding of `vectorSupport`. -/
theorem vectorSupport_def {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    vectorSupport μ =
      (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ ∀ j : Fin k, μ j U = 0})ᶜ := rfl

/-- The vector support of $(\mu_1, \dots, \mu_k)$ equals the union $\bigcup_{j=1}^k S_{\mu_j}$
of the component supports. -/
theorem vectorSupport_eq_iUnion {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    vectorSupport μ = ⋃ j : Fin k, (μ j).support := by
  ext x
  simp only [vectorSupport_def, Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq,
    Set.mem_iUnion, not_exists, not_and]
  constructor
  · intro hx; by_contra hnot; push Not at hnot
    have hU : ∀ j : Fin k, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
        x ∈ U ∧ IsOpen U ∧ μ j U = 0 := fun j ↦ by
      obtain ⟨V, hVx, hV0⟩ := Measure.notMem_support_iff_exists.mp (hnot j)
      obtain ⟨W, hWV, hWopen, hxW⟩ := _root_.mem_nhds_iff.mp hVx
      exact ⟨W, hxW, hWopen, measure_mono_null hWV hV0⟩
    choose U hUx hUopen hU0 using hU
    exact hx (⋂ j : Fin k, U j)
      ⟨isOpen_iInter_of_finite hUopen, fun j ↦ measure_mono_null (iInter_subset U j) (hU0 j)⟩
      (mem_iInter.mpr hUx)
  · rintro ⟨j, hxj⟩ U ⟨hUopen, hU0⟩ hxU
    exact ((Measure.mem_support_iff_forall x).mp hxj U (hUopen.mem_nhds hxU)).ne' (hU0 j)

/-- Membership characterization for `vectorSupport`. -/
@[simp, grind =]
theorem mem_vectorSupport_iff {d k : ℕ} {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ vectorSupport μ ↔ ∃ j : Fin k, x ∈ (μ j).support := by
  rw [vectorSupport_eq_iUnion, Set.mem_iUnion]

/-- The vector support of a tuple of measures is closed. -/
theorem isClosed_vectorSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    IsClosed (vectorSupport μ) :=
  isClosed_compl_iff.mpr (isOpen_sUnion fun _ hU ↦ hU.1)

/-- The joint support $S_\xi := S_\mu \cup S_\nu$ of $\xi = (\mu, \nu)$. -/
def jointSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  vectorSupport μ ∪ ν.support

/-- Definitional unfolding of `jointSupport`. -/
theorem jointSupport_def {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    jointSupport μ ν = vectorSupport μ ∪ ν.support := rfl

/-- Membership characterization for `jointSupport`. -/
@[simp, grind =]
theorem mem_jointSupport_iff {d k : ℕ} {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ jointSupport μ ν ↔ x ∈ vectorSupport μ ∨ x ∈ ν.support := Iff.rfl

/-- The joint support $S_\xi$ is closed. -/
theorem isClosed_jointSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : IsClosed (jointSupport μ ν) :=
  (isClosed_vectorSupport μ).union Measure.isClosed_support

/-- The common support $(\bigcap_j S_{\mu_j}) \cap S_\nu$. -/
def commonSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (⋂ j : Fin k, (μ j).support) ∩ ν.support

/-- Definitional unfolding of `commonSupport`. -/
theorem commonSupport_def {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    commonSupport μ ν = (⋂ j : Fin k, (μ j).support) ∩ ν.support := rfl

/-- Membership characterization for `commonSupport`. -/
@[simp, grind =]
theorem mem_commonSupport_iff {d k : ℕ} {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ commonSupport μ ν ↔ (∀ j : Fin k, x ∈ (μ j).support) ∧ x ∈ ν.support := by
  simp [commonSupport_def]

/-- The common support is closed. -/
theorem isClosed_commonSupport {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : IsClosed (commonSupport μ ν) :=
  (isClosed_iInter fun _ ↦ Measure.isClosed_support).inter Measure.isClosed_support

/-- The common support is contained in the joint support. -/
theorem commonSupport_subset_jointSupport {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : commonSupport μ ν ⊆ jointSupport μ ν :=
  fun _ hx ↦ Or.inr hx.2

/-- A *$\mu$-$\varepsilon$-covering* of $E \subseteq \mathbb{R}^d$ is an at most countable family
$(U_i)_{i \in S}$ of nonempty subsets covering $E$ with $\mu(U_i) < \varepsilon$ for all
$i \in S$. -/
def IsMuCovering {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  E ⊆ ⋃ i ∈ S, U i ∧ ∀ i ∈ S, (U i).Nonempty ∧ μ (U i) < ENNReal.ofReal ε

/-- Definitional unfolding of `IsMuCovering`. -/
theorem isMuCovering_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ) (U : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    IsMuCovering μ ε E S U =
      (E ⊆ ⋃ i ∈ S, U i ∧ ∀ i ∈ S, (U i).Nonempty ∧ μ (U i) < ENNReal.ofReal ε) := rfl

/-- Characterization of `IsMuCovering`. -/
@[simp, grind =]
theorem isMuCovering_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ} {U : ℕ → Set (EuclideanSpace ℝ (Fin d))} :
    IsMuCovering μ ε E S U ↔
      E ⊆ ⋃ i ∈ S, U i ∧ ∀ i ∈ S, (U i).Nonempty ∧ μ (U i) < ENNReal.ofReal ε := Iff.rfl

/-- Subset monotonicity of `IsMuCovering`. -/
theorem IsMuCovering.mono_set {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {E F : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ} {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (h : IsMuCovering μ ε F S U) (hEF : E ⊆ F) : IsMuCovering μ ε E S U :=
  ⟨hEF.trans h.1, h.2⟩

/-- Scale monotonicity of `IsMuCovering`. -/
theorem IsMuCovering.mono_eps {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {ε₁ ε₂ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ} {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (h : IsMuCovering μ ε₁ E S U) (hε : ε₁ ≤ ε₂) : IsMuCovering μ ε₂ E S U :=
  ⟨h.1, fun i hi ↦ ⟨(h.2 i hi).1, (h.2 i hi).2.trans_le (ENNReal.ofReal_le_ofReal hε)⟩⟩

/-- The empty index set yields a $\mu$-$\varepsilon$-covering of $\emptyset$. -/
theorem isMuCovering_empty {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin d))) : IsMuCovering μ ε ∅ ∅ U := by simp

/-- A *centered $\varepsilon$-$\mu$-covering* of $E \subseteq \mathbb{R}^d$ is an at most
countable family of balls $(B(x_i, r_i))_{i \in S}$ covering $E$ with $x_i \in E$, $r_i > 0$,
and $0 < \mu(B(x_i, r_i)) < \varepsilon$ for all $i \in S$. -/
def IsCenteredMuCovering {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧
    0 < μ (Metric.ball (x i) (r i)) ∧ μ (Metric.ball (x i) (r i)) < ENNReal.ofReal ε) ∧
    E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i)

/-- Definitional unfolding of `IsCenteredMuCovering`. -/
theorem isCenteredMuCovering_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) :
    IsCenteredMuCovering μ ε E S x r =
      ((∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧
        0 < μ (Metric.ball (x i) (r i)) ∧ μ (Metric.ball (x i) (r i)) < ENNReal.ofReal ε) ∧
        E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i)) := rfl

/-- Characterization of `IsCenteredMuCovering`. -/
@[simp, grind =]
theorem isCenteredMuCovering_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ} :
    IsCenteredMuCovering μ ε E S x r ↔
      (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧
        0 < μ (Metric.ball (x i) (r i)) ∧ μ (Metric.ball (x i) (r i)) < ENNReal.ofReal ε) ∧
        E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i) := Iff.rfl

/-- Every centered $\varepsilon$-$\mu$-covering is a $\mu$-$\varepsilon$-covering. -/
theorem IsCenteredMuCovering.toIsMuCovering {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ} (h : IsCenteredMuCovering μ ε E S x r) :
    IsMuCovering μ ε E S (fun i ↦ Metric.ball (x i) (r i)) :=
  ⟨h.2, fun i hi ↦ ⟨Metric.nonempty_ball.mpr (h.1 i hi).2.1, (h.1 i hi).2.2.2⟩⟩

/-- Scale monotonicity of `IsCenteredMuCovering`. -/
theorem IsCenteredMuCovering.mono_eps {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ε₁ ε₂ : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (h : IsCenteredMuCovering μ ε₁ E S x r) (hε : ε₁ ≤ ε₂) :
    IsCenteredMuCovering μ ε₂ E S x r :=
  ⟨fun i hi ↦ ⟨(h.1 i hi).1, (h.1 i hi).2.1, (h.1 i hi).2.2.1,
    (h.1 i hi).2.2.2.trans_le (ENNReal.ofReal_le_ofReal hε)⟩, h.2⟩

/-- The empty index set yields a centered $\varepsilon$-$\mu$-covering of $\emptyset$. -/
theorem isCenteredMuCovering_empty {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) :
    IsCenteredMuCovering μ ε ∅ ∅ x r := by simp

/-- A *centered $\varepsilon$-covering* of $E \subseteq \mathbb{R}^d$ is an at most countable
family of open balls $(B(x_i, r_i))_{i \in S}$ covering $E$ with $x_i \in E$, $r_i > 0$, and
$2 r_i < \varepsilon$ for all $i \in S$. -/
def IsCenteredCovering {d : ℕ} (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧ E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i)

/-- Definitional unfolding of `IsCenteredCovering`. -/
theorem isCenteredCovering_def {d : ℕ} (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) :
    IsCenteredCovering ε E S x r =
      ((∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧
        E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i)) := rfl

/-- Characterization of `IsCenteredCovering`. -/
@[simp, grind =]
theorem isCenteredCovering_iff {d : ℕ} {ε : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ} :
    IsCenteredCovering ε E S x r ↔
      (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧
        E ⊆ ⋃ i ∈ S, Metric.ball (x i) (r i) := Iff.rfl

/-- Scale monotonicity of `IsCenteredCovering`. -/
theorem IsCenteredCovering.mono_eps {d : ℕ} {ε₁ ε₂ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (h : IsCenteredCovering ε₁ E S x r) (hε : ε₁ ≤ ε₂) : IsCenteredCovering ε₂ E S x r :=
  ⟨fun i hi ↦ ⟨(h.1 i hi).1, (h.1 i hi).2.1, (h.1 i hi).2.2.trans_le hε⟩, h.2⟩

/-- The empty index set yields a centered $\varepsilon$-covering of $\emptyset$. -/
theorem isCenteredCovering_empty {d : ℕ} (ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) : IsCenteredCovering ε ∅ ∅ x r := by simp

/-- A *centered $\varepsilon$-packing* of $E \subseteq \mathbb{R}^d$ is an at most countable
family of pairwise disjoint open balls $(B(x_i, r_i))_{i \in S}$ with $x_i \in E$, $r_i > 0$,
and $2 r_i < \varepsilon$ for all $i \in S$. -/
def IsCenteredPacking {d : ℕ} (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) (S : Set ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧
    S.PairwiseDisjoint (fun i ↦ Metric.ball (x i) (r i))

/-- Definitional unfolding of `IsCenteredPacking`. -/
theorem isCenteredPacking_def {d : ℕ} (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) :
    IsCenteredPacking ε E S x r =
      ((∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧
        S.PairwiseDisjoint (fun i ↦ Metric.ball (x i) (r i))) := rfl

/-- Characterization of `IsCenteredPacking`. -/
@[simp, grind =]
theorem isCenteredPacking_iff {d : ℕ} {ε : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ} :
    IsCenteredPacking ε E S x r ↔
      (∀ i ∈ S, x i ∈ E ∧ 0 < r i ∧ 2 * r i < ε) ∧
        S.PairwiseDisjoint (fun i ↦ Metric.ball (x i) (r i)) := Iff.rfl

/-- Target-set monotonicity of `IsCenteredPacking`. -/
theorem IsCenteredPacking.mono_set {d : ℕ} {ε : ℝ}
    {E F : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (h : IsCenteredPacking ε E S x r) (hEF : E ⊆ F) : IsCenteredPacking ε F S x r :=
  ⟨fun i hi ↦ ⟨hEF (h.1 i hi).1, (h.1 i hi).2.1, (h.1 i hi).2.2⟩, h.2⟩

/-- Scale monotonicity of `IsCenteredPacking`. -/
theorem IsCenteredPacking.mono_eps {d : ℕ} {ε₁ ε₂ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (h : IsCenteredPacking ε₁ E S x r) (hε : ε₁ ≤ ε₂) : IsCenteredPacking ε₂ E S x r :=
  ⟨fun i hi ↦ ⟨(h.1 i hi).1, (h.1 i hi).2.1, (h.1 i hi).2.2.trans_le hε⟩, h.2⟩

/-- The empty index set yields a centered $\varepsilon$-packing of any $E \subseteq \mathbb{R}^d$.
-/
theorem isCenteredPacking_empty {d : ℕ} (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ) : IsCenteredPacking ε E ∅ x r := by simp

/-- Besicovitch covering bridge: given any subset $E \subseteq \mathbb{R}^d$, radius assignment
$r : \mathbb{R}^d \to \mathbb{R}$, and $\varepsilon > 0$ with $0 < r(x)$ and $2 r(x) < \varepsilon$
on $E$, there exist $N = \mathrm{Besicovitch.multiplicity}(\mathbb{R}^d)$ countable centered
$\varepsilon$-packings $(S_m, \mathrm{cx}_m, \mathrm{cr}_m)$ of $E$ whose balls are drawn from
$\{B(x, r(x)) : x \in E\}$ without repetition within each packing and together cover $E$. -/
theorem exists_besicovitch_centeredPackings_covering {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ}
    (_hε : 0 < ε) (hr : ∀ x ∈ E, 0 < r x ∧ 2 * r x < ε) :
    ∃ (S : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → Set ℕ)
      (cx : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → ℕ →
        EuclideanSpace ℝ (Fin d))
      (cr : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → ℕ → ℝ),
      (∀ m, IsCenteredPacking ε E (S m) (cx m) (cr m)) ∧
      (∀ m, ∀ i ∈ S m, cr m i = r (cx m i)) ∧
      (∀ m, Set.InjOn (cx m) (S m)) ∧
      E ⊆ ⋃ m, ⋃ i ∈ S m, Metric.ball (cx m i) (cr m i) := by
  classical
  let X := EuclideanSpace ℝ (Fin d)
  let N := Besicovitch.multiplicity X
  let q : Besicovitch.BallPackage E X :=
    { c := fun x ↦ x.1, r := fun x ↦ r x.1, rpos := fun x ↦ (hr x.1 x.2).1
      r_bound := ε / 2, r_le := fun x ↦ by linarith [(hr x.1 x.2).2] }
  obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ X) (Besicovitch.isEmpty_satelliteConfig_multiplicity X) q
  have hs_count : ∀ m : Fin N, (s m).Countable := fun m ↦
    ((hs_disj m).mono fun _ ↦ Metric.ball_subset_closedBall).countable_of_isOpen
      (fun _ _ ↦ Metric.isOpen_ball) fun y _ ↦ Metric.nonempty_ball.mpr (hr y.1 y.2).1
  choose e he using fun m : Fin N ↦
    let _ : Countable ↥(s m) := (hs_count m).to_subtype
    Countable.exists_injective_nat ↥(s m)
  let S : Fin N → Set ℕ := fun m ↦ Set.range (e m)
  let cx : Fin N → ℕ → X := fun m n ↦
    if h : ∃ y : ↥(s m), e m y = n then h.choose.1.1 else 0
  let cr : Fin N → ℕ → ℝ := fun m n ↦ r (cx m n)
  have hcx_eq : ∀ m (y : ↥(s m)), cx m (e m y) = y.1.1 := fun m y ↦ by
    dsimp [cx]; split_ifs with hex
    · exact congrArg (fun z : ↥(s m) ↦ z.1.1) (he m hex.choose_spec)
    · exact (hex ⟨y, rfl⟩).elim
  refine ⟨S, cx, cr, fun m ↦ ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩,
    fun _ _ _ ↦ rfl, fun m i hi j hj hxy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hi
    dsimp [cr]; rw [hcx_eq m y]; exact ⟨y.1.2, hr y.1.1 y.1.2⟩
  · obtain ⟨yi, rfl⟩ := hi; obtain ⟨yj, rfl⟩ := hj
    have hy_ne : yi ≠ yj := fun h ↦ hij (congrArg (e m) h)
    dsimp [Function.onFun, cr]; rw [hcx_eq m yi, hcx_eq m yj]
    exact ((hs_disj m) yi.2 yj.2 (fun h ↦ hy_ne (Subtype.ext h))).mono
      Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  · obtain ⟨yi, rfl⟩ := hi; obtain ⟨yj, rfl⟩ := hj
    rw [hcx_eq m yi, hcx_eq m yj] at hxy
    exact congrArg (e m) (Subtype.ext (Subtype.ext hxy))
  · have hz_range : z ∈ Set.range q.c := ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨m, y, hym, hyz⟩ : ∃ (m : Fin N) (y : E), y ∈ s m ∧ z ∈ Metric.ball y.1 (r y.1) := by
      simpa only [mem_iUnion, exists_prop] using hs_cov hz_range
    refine mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨e m ⟨y, hym⟩, ⟨⟨y, hym⟩, rfl⟩, ?_⟩⟩
    simpa [cr, hcx_eq m ⟨y, hym⟩] using hyz

/-- Packing $N$ centered families covering $E$ into a single centered $\varepsilon$-covering
yields an upper bound for the infimum over all centered $\varepsilon$-coverings. -/
theorem iInf_isCenteredCovering_le_sum_of_families {d N : ℕ}
    {ε : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {S : Fin N → Set ℕ} {cx : Fin N → ℕ → EuclideanSpace ℝ (Fin d)} {cr : Fin N → ℕ → ℝ}
    (hpack : ∀ m, IsCenteredPacking ε E (S m) (cx m) (cr m))
    (hcov : E ⊆ ⋃ m, ⋃ i ∈ S m, Metric.ball (cx m i) (cr m i))
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞) :
    (⨅ (T : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (ρ : ℕ → ℝ)
      (_ : IsCenteredCovering ε E T x ρ), ∑' i : T, w (x i) (ρ i)) ≤
      ∑ m, ∑' i : S m, w (cx m i) (cr m i) := by
  classical
  let enc : Fin N × ℕ → ℕ := fun p ↦ Nat.pair p.1.1 p.2
  let T : Set ℕ := enc '' {p : Fin N × ℕ | p.2 ∈ S p.1}
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    let p := Nat.unpair n; if h : p.1 < N then cx ⟨p.1, h⟩ p.2 else 0
  let ρ : ℕ → ℝ := fun n ↦
    let p := Nat.unpair n; if h : p.1 < N then cr ⟨p.1, h⟩ p.2 else 0
  have hx_enc : ∀ m i, x (enc (m, i)) = cx m i := fun m i ↦ by
    simp [x, enc, Nat.unpair_pair, m.isLt]
  have hρ_enc : ∀ m i, ρ (enc (m, i)) = cr m i := fun m i ↦ by
    simp [ρ, enc, Nat.unpair_pair, m.isLt]
  have hT_cov : IsCenteredCovering ε E T x ρ := by
    refine ⟨fun n hn ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hn with ⟨⟨m, i⟩, hi, rfl⟩
      rw [hx_enc, hρ_enc]; exact (hpack m).1 i hi
    · obtain ⟨m, i, hi, hzi⟩ : ∃ m i, i ∈ S m ∧ z ∈ Metric.ball (cx m i) (cr m i) := by
        simpa only [mem_iUnion, exists_prop] using hcov hz
      refine mem_iUnion₂.mpr ⟨enc (m, i), ⟨(m, i), hi, rfl⟩, ?_⟩
      rwa [hx_enc, hρ_enc]
  let φ : (Σ m : Fin N, ↥(S m)) → ↥T := fun ⟨m, i⟩ ↦ ⟨enc (m, i.1), ⟨(m, i.1), i.2, rfl⟩⟩
  have hφ : Surjective φ := by rintro ⟨n, ⟨m, i⟩, hi, rfl⟩; exact ⟨⟨m, ⟨i, hi⟩⟩, rfl⟩
  have hsum_le : (∑' n : T, w (x n) (ρ n)) ≤
      ∑ m : Fin N, ∑' i : S m, w (cx m i) (cr m i) := by
    refine (tsum_le_tsum_comp_of_surjective hφ fun i : ↥T ↦ w (x i.1) (ρ i.1)).trans_eq ?_
    rw [tsum_sigma']; simp only [φ, hx_enc, hρ_enc, tsum_fintype]
  exact ((iInf₂_le T x).trans (iInf₂_le ρ hT_cov)).trans hsum_le

/-- Besicovitch covering infimum bound: from any positive radius assignment $r$ on $E$ with
$2 r(x) < \varepsilon$, one obtains $N = \mathrm{Besicovitch.multiplicity}(\mathbb{R}^d)$ centered
$\varepsilon$-packings covering $E$ whose total weight bounds the infimum over centered
$\varepsilon$-coverings of $E$. -/
theorem iInf_isCenteredCovering_le_besicovitch_sum {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hr : ∀ x ∈ E, 0 < r x ∧ 2 * r x < ε)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞) :
    ∃ (S : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → Set ℕ)
      (cx : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → ℕ →
        EuclideanSpace ℝ (Fin d))
      (cr : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))) → ℕ → ℝ),
      (∀ m, IsCenteredPacking ε E (S m) (cx m) (cr m)) ∧
      (∀ m, ∀ i ∈ S m, cr m i = r (cx m i)) ∧
      (∀ m, Set.InjOn (cx m) (S m)) ∧
      (E ⊆ ⋃ m, ⋃ i ∈ S m, Metric.ball (cx m i) (cr m i)) ∧
      (⨅ (T : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (ρ : ℕ → ℝ)
        (_ : IsCenteredCovering ε E T x ρ), ∑' i : T, w (x i) (ρ i)) ≤
        ∑ m, ∑' i : S m, w (cx m i) (cr m i) := by
  obtain ⟨S, cx, cr, hpack, hrad, hinj, hcov⟩ :=
    exists_besicovitch_centeredPackings_covering E r hε hr
  exact ⟨S, cx, cr, hpack, hrad, hinj, hcov,
    iInf_isCenteredCovering_le_sum_of_families hpack hcov w⟩

end SupportsAndCoverings

/-! ### Mixed Generalized Hausdorff and Packing Measures -/

section MixedPreAndMeasures

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k)) (t : ℝ)

/-- The mixed multifractal ball weight
$[\mu(B(x, r))]^q \nu(B(x, r))^t = \bigl(\prod_{j=1}^k \mu_j(B(x, r))^{q_j}\bigr) \nu(B(x, r))^t$.
-/
noncomputable def mixedBallWeight (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ≥0∞ :=
  (∏ j : Fin k, (μ j (Metric.ball x r)) ^ (q.ofLp j)) * (ν (Metric.ball x r)) ^ t

/-- Definitional unfolding of `mixedBallWeight`. -/
theorem mixedBallWeight_def (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedBallWeight μ ν q t x r =
      (∏ j : Fin k, (μ j (Metric.ball x r)) ^ (q.ofLp j)) * (ν (Metric.ball x r)) ^ t := rfl

/-- The $\varepsilon$-scale mixed Hausdorff pre-measure
$\overline{\mathcal{H}}_{\xi, \varepsilon}^{q, t}(E)$, defined as the infimum of mixed weight
sums over centered $\varepsilon$-coverings of $E$. -/
noncomputable def mixedHausdorffPreAux (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ)
    (_ : IsCenteredCovering ε E S x r), ∑' i : S, mixedBallWeight μ ν q t (x i) (r i)

/-- Definitional unfolding of `mixedHausdorffPreAux`. -/
theorem mixedHausdorffPreAux_def (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPreAux μ ν q t ε E =
      ⨅ (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ)
        (_ : IsCenteredCovering ε E S x r), ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := rfl

/-- The mixed Hausdorff pre-measure $\overline{\mathcal{H}}_\xi^{q, t}(E) :=
\lim_{\varepsilon \downarrow 0} \overline{\mathcal{H}}_{\xi, \varepsilon}^{q, t}(E)$. -/
noncomputable def mixedHausdorffPre (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), mixedHausdorffPreAux μ ν q t ε E

/-- Definitional unfolding of `mixedHausdorffPre`. -/
theorem mixedHausdorffPre_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPre μ ν q t E =
      ⨆ (ε : ℝ) (_ : 0 < ε), mixedHausdorffPreAux μ ν q t ε E := rfl

/-- The mixed generalized Hausdorff measure
$\mathcal{H}_\xi^{q, t}(E) := \sup_{F \subseteq E} \overline{\mathcal{H}}_\xi^{q, t}(F)$. -/
noncomputable def mixedHausdorffMeasure (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E), mixedHausdorffPre μ ν q t F

/-- Definitional unfolding of `mixedHausdorffMeasure`. -/
theorem mixedHausdorffMeasure_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E), mixedHausdorffPre μ ν q t F := rfl

/-- The $\varepsilon$-scale mixed packing pre-measure
$\overline{\mathcal{P}}_{\xi, \varepsilon}^{q, t}(E)$, defined as the supremum of mixed weight
sums over centered $\varepsilon$-packings of $E$. -/
noncomputable def mixedPackingPreAux (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ)
    (_ : IsCenteredPacking ε E S x r), ∑' i : S, mixedBallWeight μ ν q t (x i) (r i)

/-- Definitional unfolding of `mixedPackingPreAux`. -/
theorem mixedPackingPreAux_def (ε : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreAux μ ν q t ε E =
      ⨆ (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ)
        (_ : IsCenteredPacking ε E S x r), ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := rfl

/-- The mixed packing pre-measure $\overline{\mathcal{P}}_\xi^{q, t}(E) :=
\lim_{\varepsilon \downarrow 0} \overline{\mathcal{P}}_{\xi, \varepsilon}^{q, t}(E)$. -/
noncomputable def mixedPackingPre (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), mixedPackingPreAux μ ν q t ε E

/-- Definitional unfolding of `mixedPackingPre`. -/
theorem mixedPackingPre_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν q t E =
      ⨅ (ε : ℝ) (_ : 0 < ε), mixedPackingPreAux μ ν q t ε E := rfl

/-- Empty-set vanishing of `mixedHausdorffPreAux`. -/
@[simp, grind =]
theorem mixedHausdorffPreAux_empty (ε : ℝ) :
    mixedHausdorffPreAux μ ν q t ε (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  le_antisymm ((iInf₂_le (∅ : Set ℕ) (fun _ ↦ 0)).trans
    ((iInf₂_le (fun _ ↦ 1) (isCenteredCovering_empty ε _ _)).trans (by simp))) zero_le

/-- Empty-set vanishing of `mixedHausdorffPre`. -/
@[simp, grind =]
theorem mixedHausdorffPre_empty :
    mixedHausdorffPre μ ν q t (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [mixedHausdorffPre_def]

/-- Empty-set vanishing of `mixedHausdorffMeasure`. -/
@[simp, grind =]
theorem mixedHausdorffMeasure_empty :
    mixedHausdorffMeasure μ ν q t (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) zero_le
  rw [subset_empty_iff.mp hF, mixedHausdorffPre_empty]

/-- Empty-set vanishing of `mixedPackingPreAux`. -/
@[simp, grind =]
theorem mixedPackingPreAux_empty (ε : ℝ) :
    mixedPackingPreAux μ ν q t ε (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm (iSup₂_le fun S _ ↦ iSup₂_le fun _ hp ↦ ?_) zero_le
  have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ notMem_empty _ (hp.1 i hi).1
  subst hS; simp

/-- Vanishing of `mixedPackingPreAux` at nonpositive scale $\varepsilon \le 0$. -/
theorem mixedPackingPreAux_of_nonpos {ε : ℝ} (hε : ε ≤ 0)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingPreAux μ ν q t ε E = 0 := by
  refine le_antisymm (iSup₂_le fun S _ ↦ iSup₂_le fun _ hp ↦ ?_) zero_le
  have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
    by have hr := hp.1 i hi; linarith [hr.2.1, hr.2.2]
  subst hS; simp

/-- Empty-set vanishing of `mixedPackingPre`. -/
@[simp, grind =]
theorem mixedPackingPre_empty :
    mixedPackingPre μ ν q t (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  le_antisymm (iInf₂_le_of_le 1 zero_lt_one (mixedPackingPreAux_empty μ ν q t 1).le) zero_le

/-- The mixed generalized packing measure
$\mathcal{P}_\xi^{q, t}(E) := \inf_{E \subseteq \bigcup_n E_n}
\sum_n \overline{\mathcal{P}}_\xi^{q, t}(E_n)$. -/
noncomputable def mixedPackingMeasure (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  OuterMeasure.ofFunction (mixedPackingPre μ ν q t) (mixedPackingPre_empty μ ν q t) E

/-- Definitional unfolding of `mixedPackingMeasure`. -/
theorem mixedPackingMeasure_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν q t E =
      ⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d))) (_ : E ⊆ ⋃ n, u n),
        ∑' n, mixedPackingPre μ ν q t (u n) :=
  OuterMeasure.ofFunction_apply _ _ _

/-- Empty-set vanishing of `mixedPackingMeasure`. -/
@[simp, grind =]
theorem mixedPackingMeasure_empty :
    mixedPackingMeasure μ ν q t (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  (OuterMeasure.ofFunction (mixedPackingPre μ ν q t) (mixedPackingPre_empty μ ν q t)).empty

/-- Antitonicity of `mixedHausdorffPreAux` in the scale $\varepsilon$: $\varepsilon_1 \le
\varepsilon_2$ implies $\overline{\mathcal{H}}_{\xi, \varepsilon_2}^{q, t}(E) \le
\overline{\mathcal{H}}_{\xi, \varepsilon_1}^{q, t}(E)$. -/
theorem mixedHausdorffPreAux_anti_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPreAux μ ν q t ε₂ E ≤ mixedHausdorffPreAux μ ν q t ε₁ E :=
  le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ (iInf₂_le S x).trans (iInf₂_le r (hc.mono_eps hε))

/-- Monotonicity of `mixedPackingPreAux` in the scale $\varepsilon$: $\varepsilon_1 \le
\varepsilon_2$ implies $\overline{\mathcal{P}}_{\xi, \varepsilon_1}^{q, t}(E) \le
\overline{\mathcal{P}}_{\xi, \varepsilon_2}^{q, t}(E)$. -/
theorem mixedPackingPreAux_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreAux μ ν q t ε₁ E ≤ mixedPackingPreAux μ ν q t ε₂ E :=
  iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦
    le_iSup₂_of_le S x <| le_iSup₂_of_le r (hp.mono_eps hε) le_rfl

/-- Comparison between `mixedHausdorffPreAux` and `mixedHausdorffPre` at positive scales. -/
theorem mixedHausdorffPreAux_le_mixedHausdorffPre {ε : ℝ} (hε : 0 < ε)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPreAux μ ν q t ε E ≤ mixedHausdorffPre μ ν q t E := by
  rw [mixedHausdorffPre_def]; exact le_iSup₂_of_le ε hε le_rfl

/-- Comparison between `mixedPackingPre` and `mixedPackingPreAux` at positive scales. -/
theorem mixedPackingPre_le_mixedPackingPreAux {ε : ℝ} (hε : 0 < ε)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν q t E ≤ mixedPackingPreAux μ ν q t ε E := iInf₂_le ε hε

/-- Right-hand limit $\overline{\mathcal{H}}_{\xi, \varepsilon}^{q, t}(E) \to
\overline{\mathcal{H}}_\xi^{q, t}(E)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mixedHausdorffPreAux (E : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun ε : ℝ ↦ mixedHausdorffPreAux μ ν q t ε E) (𝓝[>] 0)
      (𝓝 (mixedHausdorffPre μ ν q t E)) := by
  rw [← tendsto_comp_coe_Ioi_atBot]; simp only [mixedHausdorffPre_def, iSup_subtype']
  exact tendsto_atBot_iSup fun _ _ h ↦ mixedHausdorffPreAux_anti_eps μ ν q t h E

/-- Right-hand limit $\overline{\mathcal{P}}_{\xi, \varepsilon}^{q, t}(E) \to
\overline{\mathcal{P}}_\xi^{q, t}(E)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mixedPackingPreAux (E : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun ε : ℝ ↦ mixedPackingPreAux μ ν q t ε E) (𝓝[>] 0)
      (𝓝 (mixedPackingPre μ ν q t E)) := by
  rw [← tendsto_comp_coe_Ioi_atBot]; simp only [mixedPackingPre_def, iInf_subtype']
  exact tendsto_atBot_iInf fun _ _ h ↦ mixedPackingPreAux_mono_eps μ ν q t h E

/-- Comparison $\overline{\mathcal{H}}_\xi^{q, t}(E) \le \mathcal{H}_\xi^{q, t}(E)$. -/
theorem mixedHausdorffPre_le_mixedHausdorffMeasure (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPre μ ν q t E ≤ mixedHausdorffMeasure μ ν q t E := by
  rw [mixedHausdorffMeasure_def]; exact le_iSup₂_of_le E Subset.rfl le_rfl

/-- Set monotonicity of `mixedHausdorffMeasure`. -/
@[gcongr]
theorem mixedHausdorffMeasure_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedHausdorffMeasure μ ν q t E ≤ mixedHausdorffMeasure μ ν q t F :=
  iSup₂_mono' fun G hGE ↦ ⟨G, hGE.trans hEF, le_rfl⟩

/-- Set monotonicity of `mixedPackingPreAux`. -/
@[gcongr]
theorem mixedPackingPreAux_mono_set (ε : ℝ) {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedPackingPreAux μ ν q t ε E ≤ mixedPackingPreAux μ ν q t ε F :=
  iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦
    le_iSup₂_of_le S x <| le_iSup₂_of_le r (hp.mono_set hEF) le_rfl

/-- Set monotonicity of `mixedPackingPre`. -/
@[gcongr]
theorem mixedPackingPre_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedPackingPre μ ν q t E ≤ mixedPackingPre μ ν q t F :=
  iInf₂_mono fun ε _ ↦ mixedPackingPreAux_mono_set μ ν q t ε hEF

/-- Comparison $\mathcal{P}_\xi^{q, t}(E) \le \overline{\mathcal{P}}_\xi^{q, t}(E)$. -/
theorem mixedPackingMeasure_le_mixedPackingPre (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν q t E ≤ mixedPackingPre μ ν q t E := OuterMeasure.ofFunction_le E

/-- Set monotonicity of `mixedPackingMeasure`. -/
@[gcongr]
theorem mixedPackingMeasure_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedPackingMeasure μ ν q t E ≤ mixedPackingMeasure μ ν q t F :=
  (OuterMeasure.ofFunction (mixedPackingPre μ ν q t) (mixedPackingPre_empty μ ν q t)).mono hEF

/-- Countable subadditivity of `mixedHausdorffPreAux` on exact countable unions. -/
theorem mixedHausdorffPreAux_iUnion_le (ε : ℝ) (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPreAux μ ν q t ε (⋃ n, E n) ≤
      ∑' n, mixedHausdorffPreAux μ ν q t ε (E n) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ htop ↦ ?_
  obtain ⟨δ', hδ'_pos, hδ'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hδ).ne' ℕ
  have hlt : ∀ n : ℕ, ∃ (S : Set ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ),
      IsCenteredCovering ε (E n) S x r ∧
      ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) <
        mixedHausdorffPreAux μ ν q t ε (E n) + δ' n := fun n ↦ by
    have hfin : mixedHausdorffPreAux μ ν q t ε (E n) ≠ ⊤ :=
      ne_top_of_le_ne_top (lt_top_iff_ne_top.mp htop)
        (le_tsum (fun m ↦ mixedHausdorffPreAux μ ν q t ε (E m)) n)
    have hlt' := ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.mpr (hδ'_pos n).ne')
    simpa only [mixedHausdorffPreAux_def, iInf_lt_iff, exists_prop] using hlt'
  choose S x r hc hsum using hlt
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let T : Set ℕ := e '' {p : ℕ × ℕ | p.2 ∈ S p.1}
  let cx : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ x (e.symm m).1 (e.symm m).2
  let cr : ℕ → ℝ := fun m ↦ r (e.symm m).1 (e.symm m).2
  have hT : IsCenteredCovering ε (⋃ n, E n) T cx cr := by
    refine ⟨fun m hm ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨⟨n, i⟩, hi, rfl⟩ := hm
      simp only [cx, cr, Equiv.symm_apply_apply]
      exact ⟨mem_iUnion.mpr ⟨n, ((hc n).1 i hi).1⟩, ((hc n).1 i hi).2⟩
    · obtain ⟨n, hzn⟩ := mem_iUnion.mp hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp ((hc n).2 hzn)
      exact mem_iUnion₂.mpr ⟨e (n, i), ⟨(n, i), hi, rfl⟩, by simpa [cx, cr] using hzi⟩
  let φ : (Σ n : ℕ, ↥(S n)) → ↥T := fun ⟨n, i⟩ ↦ ⟨e (n, i.1), ⟨(n, i.1), i.2, rfl⟩⟩
  have hφ : Surjective φ := by rintro ⟨m, ⟨n, i⟩, hi, rfl⟩; exact ⟨⟨n, ⟨i, hi⟩⟩, rfl⟩
  have hsum_le : (∑' m : T, mixedBallWeight μ ν q t (cx m) (cr m)) ≤
      ∑' n : ℕ, ∑' i : S n, mixedBallWeight μ ν q t (x n i) (r n i) := by
    refine (tsum_le_tsum_comp_of_surjective hφ
      fun m : ↥T ↦ mixedBallWeight μ ν q t (cx m.1) (cr m.1)).trans_eq ?_
    rw [tsum_sigma']; simp [φ, cx, cr]
  have hle_total : mixedHausdorffPreAux μ ν q t ε (⋃ n, E n) ≤
      ∑' n : ℕ, (mixedHausdorffPreAux μ ν q t ε (E n) + δ' n) :=
    (iInf₂_le T cx).trans ((iInf₂_le cr hT).trans
      (hsum_le.trans (tsum_le_tsum fun n ↦ (hsum n).le)))
  refine hle_total.trans ?_
  rw [tsum_add]
  exact add_le_add le_rfl hδ'_sum.le

/-- Countable subadditivity of `mixedHausdorffPre` on exact countable unions. -/
theorem mixedHausdorffPre_iUnion_le (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPre μ ν q t (⋃ n, E n) ≤ ∑' n, mixedHausdorffPre μ ν q t (E n) :=
  iSup₂_le fun ε hε ↦ (mixedHausdorffPreAux_iUnion_le μ ν q t ε E).trans
    (tsum_le_tsum fun n ↦ mixedHausdorffPreAux_le_mixedHausdorffPre μ ν q t hε (E n))

/-- Countable covering intersection bound for `mixedHausdorffPre`: if $F \subseteq \bigcup_n E_n$,
then $\overline{\mathcal{H}}_\xi^{q, t}(F) \le
\sum_n \overline{\mathcal{H}}_\xi^{q, t}(F \cap E_n)$. -/
theorem mixedHausdorffPre_le_tsum_inter {F : Set (EuclideanSpace ℝ (Fin d))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hF : F ⊆ ⋃ n, E n) :
    mixedHausdorffPre μ ν q t F ≤ ∑' n, mixedHausdorffPre μ ν q t (F ∩ E n) := by
  have hF_eq : F = ⋃ n, F ∩ E n := by
    ext x; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := mem_iUnion.mp (hF hx); ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hF_eq]
  exact mixedHausdorffPre_iUnion_le μ ν q t (fun n ↦ F ∩ E n)

/-- Binary subadditivity of `mixedHausdorffPre`. -/
theorem mixedHausdorffPre_union_le (E F : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPre μ ν q t (E ∪ F) ≤
      mixedHausdorffPre μ ν q t E + mixedHausdorffPre μ ν q t F := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ match n with
    | 0 => E | 1 => F | _ + 2 => ∅
  have hunion : E ∪ F = ⋃ n, A n := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩),
      fun ⟨n, hx⟩ ↦ match n with | 0 => Or.inl hx | 1 => Or.inr hx | _ + 2 => False.elim hx⟩
  have htsum : (∑' n : ℕ, mixedHausdorffPre μ ν q t (A n)) =
      mixedHausdorffPre μ ν q t E + mixedHausdorffPre μ ν q t F := by
    rw [tsum_eq_add_tsum_ite (0 : ℕ), tsum_eq_add_tsum_ite (1 : ℕ)]
    have hzero : ∀ n : ℕ, (if n = 1 then 0 else if n = 0 then 0 else
        mixedHausdorffPre μ ν q t (A n)) = 0 := fun n ↦ by rcases n with _ | _ | n <;> simp [A]
    simp [A, hzero]
  exact hunion ▸ (mixedHausdorffPre_iUnion_le μ ν q t A).trans_eq htsum

/-- Countable subadditivity of `mixedHausdorffMeasure`. -/
theorem mixedHausdorffMeasure_iUnion_le (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t (⋃ n, E n) ≤
      ∑' n, mixedHausdorffMeasure μ ν q t (E n) :=
  iSup₂_le fun F hF ↦ (mixedHausdorffPre_le_tsum_inter μ ν q t hF).trans <|
    tsum_le_tsum fun n ↦ (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t (F ∩ E n)).trans
      (mixedHausdorffMeasure_mono μ ν q t inter_subset_right)

/-- Countable subadditivity of `mixedHausdorffMeasure` on arbitrary covers
$E \subseteq \bigcup_n F_n$. -/
theorem mixedHausdorffMeasure_le_tsum_of_subset_iUnion {E : Set (EuclideanSpace ℝ (Fin d))}
    {F : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ ⋃ n, F n) :
    mixedHausdorffMeasure μ ν q t E ≤ ∑' n, mixedHausdorffMeasure μ ν q t (F n) :=
  (mixedHausdorffMeasure_mono μ ν q t hEF).trans (mixedHausdorffMeasure_iUnion_le μ ν q t F)

/-- Binary subadditivity of `mixedHausdorffMeasure`. -/
theorem mixedHausdorffMeasure_union_le (E F : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t (E ∪ F) ≤
      mixedHausdorffMeasure μ ν q t E + mixedHausdorffMeasure μ ν q t F := by
  refine iSup₂_le fun G hG ↦ ?_
  have hG_eq : G = (G ∩ E) ∪ (G ∩ F) := by
    ext x; simp only [mem_union, mem_inter_iff]
    exact ⟨fun hx ↦ (hG hx).elim (fun hE ↦ Or.inl ⟨hx, hE⟩) (fun hF ↦ Or.inr ⟨hx, hF⟩),
      fun h ↦ h.elim And.left And.left⟩
  calc mixedHausdorffPre μ ν q t G
      = mixedHausdorffPre μ ν q t ((G ∩ E) ∪ (G ∩ F)) := by rw [← hG_eq]
    _ ≤ mixedHausdorffPre μ ν q t (G ∩ E) + mixedHausdorffPre μ ν q t (G ∩ F) :=
        mixedHausdorffPre_union_le μ ν q t (G ∩ E) (G ∩ F)
    _ ≤ mixedHausdorffMeasure μ ν q t E + mixedHausdorffMeasure μ ν q t F :=
        add_le_add ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t _).trans
          (mixedHausdorffMeasure_mono μ ν q t inter_subset_right))
          ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t _).trans
            (mixedHausdorffMeasure_mono μ ν q t inter_subset_right))

/-- Countable subadditivity of `mixedPackingMeasure`. -/
theorem mixedPackingMeasure_iUnion_le (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν q t (⋃ n, E n) ≤
      ∑' n, mixedPackingMeasure μ ν q t (E n) :=
  measure_iUnion_le (μ := OuterMeasure.ofFunction (mixedPackingPre μ ν q t)
    (mixedPackingPre_empty μ ν q t)) E

/-- Countable subadditivity of `mixedPackingMeasure` on arbitrary covers
$E \subseteq \bigcup_n F_n$. -/
theorem mixedPackingMeasure_le_tsum_of_subset_iUnion {E : Set (EuclideanSpace ℝ (Fin d))}
    {F : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ ⋃ n, F n) :
    mixedPackingMeasure μ ν q t E ≤ ∑' n, mixedPackingMeasure μ ν q t (F n) :=
  (mixedPackingMeasure_mono μ ν q t hEF).trans (mixedPackingMeasure_iUnion_le μ ν q t F)

/-- Binary subadditivity of `mixedPackingMeasure`. -/
theorem mixedPackingMeasure_union_le (E F : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν q t (E ∪ F) ≤
      mixedPackingMeasure μ ν q t E + mixedPackingMeasure μ ν q t F :=
  measure_union_le (μ := OuterMeasure.ofFunction (mixedPackingPre μ ν q t)
    (mixedPackingPre_empty μ ν q t)) E F

end MixedPreAndMeasures

/-! ### Outer Measures, Metric Outer Measure Property, and Borel Measurability -/

section OuterAndBorelMeasures

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k)) (t : ℝ)

/-- The outer measure on $\mathbb{R}^d$ associated to `mixedHausdorffMeasure`. -/
noncomputable def mixedHausdorffOuterMeasure : OuterMeasure (EuclideanSpace ℝ (Fin d)) where
  measureOf := mixedHausdorffMeasure μ ν q t
  empty := mixedHausdorffMeasure_empty μ ν q t
  mono := fun {_ _} h ↦ mixedHausdorffMeasure_mono μ ν q t h
  iUnion_nat := fun s _ ↦ mixedHausdorffMeasure_iUnion_le μ ν q t s

/-- Definitional unfolding of `mixedHausdorffOuterMeasure`. -/
theorem mixedHausdorffOuterMeasure_def :
    mixedHausdorffOuterMeasure μ ν q t =
      { measureOf := mixedHausdorffMeasure μ ν q t
        empty := mixedHausdorffMeasure_empty μ ν q t
        mono := fun {_ _} h ↦ mixedHausdorffMeasure_mono μ ν q t h
        iUnion_nat := fun s _ ↦ mixedHausdorffMeasure_iUnion_le μ ν q t s } := rfl

/-- Evaluation of `mixedHausdorffOuterMeasure` equals `mixedHausdorffMeasure`. -/
@[simp, grind =]
theorem mixedHausdorffOuterMeasure_apply (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffOuterMeasure μ ν q t E = mixedHausdorffMeasure μ ν q t E := rfl

/-- The outer measure on $\mathbb{R}^d$ associated to `mixedPackingMeasure`. -/
noncomputable def mixedPackingOuterMeasure : OuterMeasure (EuclideanSpace ℝ (Fin d)) :=
  OuterMeasure.ofFunction (mixedPackingPre μ ν q t) (mixedPackingPre_empty μ ν q t)

/-- Definitional unfolding of `mixedPackingOuterMeasure`. -/
theorem mixedPackingOuterMeasure_def :
    mixedPackingOuterMeasure μ ν q t =
      OuterMeasure.ofFunction (mixedPackingPre μ ν q t) (mixedPackingPre_empty μ ν q t) := rfl

/-- Evaluation of `mixedPackingOuterMeasure` equals `mixedPackingMeasure`. -/
@[simp, grind =]
theorem mixedPackingOuterMeasure_apply (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingOuterMeasure μ ν q t E = mixedPackingMeasure μ ν q t E := rfl

private lemma dist_ge_of_areSeparated {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b := by
  rcases hAB with ⟨r₀, hr₀_ne, hr₀⟩
  have hmin_pos : 0 < min r₀ 1 := lt_min (pos_iff_ne_zero.mpr hr₀_ne) zero_lt_one
  have hmin_ne_top : min r₀ 1 ≠ ⊤ := ((min_le_right r₀ 1).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min r₀ 1).toReal, ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top, fun a ha b hb ↦ ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left r₀ 1).trans ((hr₀ a ha b hb).trans_eq (edist_dist a b)))).trans_eq
    (ENNReal.toReal_ofReal dist_nonneg)

private lemma mixedHausdorffPreAux_add_of_areSeparated {ε η : ℝ} (hε : 0 < ε) (hεη : ε < η)
    {A B F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} (hsep : ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b)
    (hF₁ : F₁ ⊆ A) (hF₂ : F₂ ⊆ B) :
    mixedHausdorffPreAux μ ν q t ε F₁ + mixedHausdorffPreAux μ ν q t ε F₂ ≤
      mixedHausdorffPreAux μ ν q t ε (F₁ ∪ F₂) := by
  classical
  refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
  let S₁ : Set ℕ := {i ∈ S | x i ∈ F₁}
  let S₂ : Set ℕ := {i ∈ S | x i ∈ F₂}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    have hge := hsep (x i) (hF₁ hi₁.2) (x i) (hF₂ hi₂.2); rw [dist_self] at hge; linarith
  have hS_eq : S = S₁ ∪ S₂ := by
    ext i; simp only [S₁, S₂, mem_union, mem_sep_iff]
    exact ⟨fun hi ↦ ((hc.1 i hi).1).elim (fun h1 ↦ Or.inl ⟨hi, h1⟩) (fun h2 ↦ Or.inr ⟨hi, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hcov₁ : IsCenteredCovering ε F₁ S₁ x r := by
    refine ⟨fun i hi ↦ ⟨hi.2, (hc.1 i hi.1).2⟩, fun y hy ↦ ?_⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hc.2 (Or.inl hy))
    refine mem_iUnion₂.mpr ⟨i, ⟨hi, ?_⟩, hyi⟩
    rcases (hc.1 i hi).1 with h1 | h2
    · exact h1
    · have hge := hsep y (hF₁ hy) (x i) (hF₂ h2)
      rw [Metric.mem_ball] at hyi; linarith [(hc.1 i hi).2.1, (hc.1 i hi).2.2]
  have hcov₂ : IsCenteredCovering ε F₂ S₂ x r := by
    refine ⟨fun i hi ↦ ⟨hi.2, (hc.1 i hi.1).2⟩, fun y hy ↦ ?_⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hc.2 (Or.inr hy))
    refine mem_iUnion₂.mpr ⟨i, ⟨hi, ?_⟩, hyi⟩
    rcases (hc.1 i hi).1 with h1 | h2
    · have hge := hsep (x i) (hF₁ h1) y (hF₂ hy)
      rw [Metric.mem_ball, dist_comm] at hyi; linarith [(hc.1 i hi).2.1, (hc.1 i hi).2.2]
    · exact h2
  have hsum_split :
      (∑' i : S₁, mixedBallWeight μ ν q t (x i) (r i)) +
        (∑' i : S₂, mixedBallWeight μ ν q t (x i) (r i)) =
        ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := by
    have heqv := tsum_union_of_disjoint (f := fun i ↦ mixedBallWeight μ ν q t (x i) (r i)) hdisj
    rw [← hS_eq] at heqv; exact heqv.symm
  calc mixedHausdorffPreAux μ ν q t ε F₁ + mixedHausdorffPreAux μ ν q t ε F₂
      ≤ (∑' i : S₁, mixedBallWeight μ ν q t (x i) (r i)) +
          (∑' i : S₂, mixedBallWeight μ ν q t (x i) (r i)) :=
        add_le_add ((iInf₂_le S₁ x).trans (iInf₂_le r hcov₁))
          ((iInf₂_le S₂ x).trans (iInf₂_le r hcov₂))
    _ = ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := hsum_split

/-- Metric outer measure property for `mixedHausdorffOuterMeasure`: additivity on metrically
separated sets. -/
theorem isMetric_mixedHausdorffOuterMeasure :
    (mixedHausdorffOuterMeasure μ ν q t).IsMetric := by
  intro A B hAB
  refine le_antisymm (mixedHausdorffMeasure_union_le μ ν q t A B) ?_
  obtain ⟨η, hη, hsep⟩ := dist_ge_of_areSeparated hAB
  have hpre : ∀ F₁ ⊆ A, ∀ F₂ ⊆ B,
      mixedHausdorffPre μ ν q t F₁ + mixedHausdorffPre μ ν q t F₂ ≤
        mixedHausdorffPre μ ν q t (F₁ ∪ F₂) := by
    intro F₁ hF₁ F₂ hF₂
    have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
    rw [mixedHausdorffPre_def, mixedHausdorffPre_def, iSup_subtype', iSup_subtype',
      ENNReal.iSup_add]
    refine iSup_le fun ⟨ε₁, hε₁⟩ ↦ ?_; rw [ENNReal.add_iSup]
    refine iSup_le fun ⟨ε₂, hε₂⟩ ↦ ?_
    let ε : ℝ := min (min ε₁ ε₂) (η / 2)
    have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (half_pos hη)
    have hε₁_le : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hε₂_le : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hεη : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
    calc mixedHausdorffPreAux μ ν q t ε₁ F₁ + mixedHausdorffPreAux μ ν q t ε₂ F₂
        ≤ mixedHausdorffPreAux μ ν q t ε F₁ + mixedHausdorffPreAux μ ν q t ε F₂ :=
          add_le_add (mixedHausdorffPreAux_anti_eps μ ν q t hε₁_le F₁)
            (mixedHausdorffPreAux_anti_eps μ ν q t hε₂_le F₂)
      _ ≤ mixedHausdorffPreAux μ ν q t ε (F₁ ∪ F₂) :=
          mixedHausdorffPreAux_add_of_areSeparated μ ν q t hε hεη hsep hF₁ hF₂
      _ ≤ mixedHausdorffPre μ ν q t (F₁ ∪ F₂) :=
          mixedHausdorffPreAux_le_mixedHausdorffPre μ ν q t hε (F₁ ∪ F₂)
  have : Nonempty {F : Set (EuclideanSpace ℝ (Fin d)) // F ⊆ A} := ⟨⟨∅, empty_subset A⟩⟩
  have : Nonempty {F : Set (EuclideanSpace ℝ (Fin d)) // F ⊆ B} := ⟨⟨∅, empty_subset B⟩⟩
  rw [mixedHausdorffOuterMeasure_apply, mixedHausdorffOuterMeasure_apply,
    mixedHausdorffOuterMeasure_apply, mixedHausdorffMeasure_def, mixedHausdorffMeasure_def,
    iSup_subtype', iSup_subtype', ENNReal.iSup_add]
  refine iSup_le fun ⟨F₁, hF₁⟩ ↦ ?_; rw [ENNReal.add_iSup]
  refine iSup_le fun ⟨F₂, hF₂⟩ ↦ ?_
  exact (hpre F₁ hF₁ F₂ hF₂).trans
    ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t _).trans
      (mixedHausdorffMeasure_mono μ ν q t (union_subset_union hF₁ hF₂)))

private lemma mixedPackingPreAux_add_of_areSeparated {ε η : ℝ} (hεη : ε < η)
    {A B E : Set (EuclideanSpace ℝ (Fin d))} (hsep : ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b) :
    mixedPackingPreAux μ ν q t ε (E ∩ A) + mixedPackingPreAux μ ν q t ε (E ∩ B) ≤
      mixedPackingPreAux μ ν q t ε E := by
  classical
  have hB_le : mixedPackingPreAux μ ν q t ε (E ∩ B) ≤ mixedPackingPreAux μ ν q t ε E :=
    mixedPackingPreAux_mono_set μ ν q t ε inter_subset_left
  rw [mixedPackingPreAux_def μ ν q t ε (E ∩ A)]
  refine iSup_add_le_of_le hB_le fun S₁ ↦ iSup_add_le_of_le hB_le fun x₁ ↦
    iSup_add_le_of_le hB_le fun r₁ ↦ iSup_add_le_of_le hB_le fun hp₁ ↦ ?_
  have hsum₁_le : (∑' i : S₁, mixedBallWeight μ ν q t (x₁ i) (r₁ i)) ≤
      mixedPackingPreAux μ ν q t ε E := by
    rw [mixedPackingPreAux_def]
    exact le_iSup₂_of_le S₁ x₁ <| le_iSup₂_of_le r₁ (hp₁.mono_set inter_subset_left) le_rfl
  rw [mixedPackingPreAux_def μ ν q t ε (E ∩ B)]
  refine add_iSup_le_of_le hsum₁_le fun S₂ ↦ add_iSup_le_of_le hsum₁_le fun x₂ ↦
    add_iSup_le_of_le hsum₁_le fun r₂ ↦ add_iSup_le_of_le hsum₁_le fun hp₂ ↦ ?_
  let S' : Set ℕ := (fun i ↦ 2 * i) '' S₁ ∪ (fun j ↦ 2 * j + 1) '' S₂
  let x' : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ if n % 2 = 0 then x₁ (n / 2) else x₂ (n / 2)
  let r' : ℕ → ℝ := fun n ↦ if n % 2 = 0 then r₁ (n / 2) else r₂ (n / 2)
  have heven_x : ∀ i, x' (2 * i) = x₁ i := fun i ↦ by simp [x']
  have heven_r : ∀ i, r' (2 * i) = r₁ i := fun i ↦ by simp [r']
  have hodd_x : ∀ j, x' (2 * j + 1) = x₂ j := fun j ↦ by simp [x', Nat.add_div]
  have hodd_r : ∀ j, r' (2 * j + 1) = r₂ j := fun j ↦ by simp [r', Nat.add_div]
  have hp' : IsCenteredPacking ε E S' x' r' := by
    refine ⟨fun n hn ↦ ?_, fun n₁ hn₁ n₂ hn₂ hne ↦ ?_⟩
    · rcases hn with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [heven_x, heven_r]; exact ⟨(hp₁.1 i hi).1.1, (hp₁.1 i hi).2⟩
      · rw [hodd_x, hodd_r]; exact ⟨(hp₂.1 j hj).1.1, (hp₂.1 j hj).2⟩
    · have hcross : ∀ i ∈ S₁, ∀ j ∈ S₂,
          Disjoint (Metric.ball (x₁ i) (r₁ i)) (Metric.ball (x₂ j) (r₂ j)) := fun i hi j hj ↦
        disjoint_left.mpr fun z hzi hzj ↦ by
          rw [Metric.mem_ball] at hzi hzj
          have htri := dist_triangle (x₁ i) z (x₂ j); rw [dist_comm (x₁ i) z] at htri
          have hge := hsep (x₁ i) (hp₁.1 i hi).1.2 (x₂ j) (hp₂.1 j hj).1.2
          linarith [(hp₁.1 i hi).2.2, (hp₂.1 j hj).2.2]
      dsimp only [Function.onFun]
      rcases hn₁ with ⟨i₁, hi₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
        rcases hn₂ with ⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
      · dsimp only; rw [heven_x, heven_r, heven_x, heven_r]
        exact hp₁.2 hi₁ hi₂ fun h ↦ hne (congrArg (2 * ·) h)
      · dsimp only; rw [heven_x, heven_r, hodd_x, hodd_r]; exact hcross i₁ hi₁ j₂ hj₂
      · dsimp only; rw [hodd_x, hodd_r, heven_x, heven_r]; exact (hcross i₂ hi₂ j₁ hj₁).symm
      · dsimp only; rw [hodd_x, hodd_r, hodd_x, hodd_r]
        exact hp₂.2 hj₁ hj₂ fun h ↦ hne (congrArg (fun k ↦ 2 * k + 1) h)
  have hdisj_eo : Disjoint ((fun i ↦ 2 * i) '' S₁) ((fun j ↦ 2 * j + 1) '' S₂) :=
    Set.disjoint_left.mpr fun _ ⟨i, _, hi⟩ ⟨j, _, hj⟩ ↦ by dsimp only at hi hj; omega
  let eqv₁ : ↥S₁ ≃ ↥((fun i ↦ 2 * i) '' S₁) :=
    { toFun := fun i ↦ ⟨2 * i.1, i.1, i.2, rfl⟩
      invFun := fun n ↦ ⟨n.1 / 2, by
        rcases n.2 with ⟨i, hi, hi_eq⟩; dsimp only at hi_eq; rw [← hi_eq]; simpa using hi⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun n ↦ by
        rcases n.2 with ⟨i, hi, hi_eq⟩; dsimp only at hi_eq; ext; simp [← hi_eq] }
  let eqv₂ : ↥S₂ ≃ ↥((fun j ↦ 2 * j + 1) '' S₂) :=
    { toFun := fun j ↦ ⟨2 * j.1 + 1, j.1, j.2, rfl⟩
      invFun := fun n ↦ ⟨n.1 / 2, by
        rcases n.2 with ⟨j, hj, hj_eq⟩; dsimp only at hj_eq
        rw [← hj_eq]; simpa [Nat.add_div] using hj⟩
      left_inv := fun j ↦ by ext; simp [Nat.add_div]
      right_inv := fun n ↦ by
        rcases n.2 with ⟨j, hj, hj_eq⟩; dsimp only at hj_eq; ext; simp [← hj_eq, Nat.add_div] }
  have hsum_eq :
      (∑' i : S₁, mixedBallWeight μ ν q t (x₁ i) (r₁ i)) +
        (∑' j : S₂, mixedBallWeight μ ν q t (x₂ j) (r₂ j)) =
        ∑' n : S', mixedBallWeight μ ν q t (x' n) (r' n) := by
    have hs₁ : (∑' i : S₁, mixedBallWeight μ ν q t (x₁ i) (r₁ i)) =
        ∑' n : ((fun i ↦ 2 * i) '' S₁), mixedBallWeight μ ν q t (x' n) (r' n) := by
      rw [← eqv₁.tsum_eq]; simp [eqv₁, heven_x, heven_r]
    have hs₂ : (∑' j : S₂, mixedBallWeight μ ν q t (x₂ j) (r₂ j)) =
        ∑' n : ((fun j ↦ 2 * j + 1) '' S₂), mixedBallWeight μ ν q t (x' n) (r' n) := by
      rw [← eqv₂.tsum_eq]; simp [eqv₂, hodd_x, hodd_r]
    rw [hs₁, hs₂,
      ← tsum_union_of_disjoint (f := fun n ↦ mixedBallWeight μ ν q t (x' n) (r' n)) hdisj_eo]
  exact hsum_eq.le.trans (le_iSup₂_of_le S' x' <| le_iSup₂_of_le r' hp' le_rfl)

/-- Superadditivity of `mixedPackingPre` across metrically separated intersections. -/
theorem mixedPackingPre_inter_add_inter_le_of_areSeparated
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : Metric.AreSeparated A B)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν q t (E ∩ A) + mixedPackingPre μ ν q t (E ∩ B) ≤
      mixedPackingPre μ ν q t E := by
  obtain ⟨η, hη, hsep⟩ := dist_ge_of_areSeparated hAB
  refine le_iInf₂ fun ε' hε' ↦ ?_
  let ε : ℝ := min ε' (η / 2)
  have hε : 0 < ε := lt_min hε' (half_pos hη)
  have hεη : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  exact ((add_le_add (mixedPackingPre_le_mixedPackingPreAux μ ν q t hε (E ∩ A))
      (mixedPackingPre_le_mixedPackingPreAux μ ν q t hε (E ∩ B))).trans
    (mixedPackingPreAux_add_of_areSeparated μ ν q t hεη hsep)).trans
    (mixedPackingPreAux_mono_eps μ ν q t (min_le_left _ _) E)

/-- Metric outer measure property for `mixedPackingOuterMeasure`: additivity on metrically
separated sets. -/
theorem isMetric_mixedPackingOuterMeasure :
    (mixedPackingOuterMeasure μ ν q t).IsMetric := by
  intro A B hAB
  refine le_antisymm (mixedPackingMeasure_union_le μ ν q t A B) ?_
  rw [mixedPackingOuterMeasure_apply, mixedPackingMeasure_def]
  refine le_iInf₂ fun u hu ↦ ?_
  have huA : A ⊆ ⋃ n, u n ∩ A := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hu (Or.inl hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  have huB : B ⊆ ⋃ n, u n ∩ B := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hu (Or.inr hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  exact ((add_le_add (iInf₂_le (fun n ↦ u n ∩ A) huA)
    (iInf₂_le (fun n ↦ u n ∩ B) huB)).trans_eq tsum_add.symm).trans
    (tsum_le_tsum fun n ↦
      mixedPackingPre_inter_add_inter_le_of_areSeparated μ ν q t hAB (u n))

/-- Every Borel set in $\mathbb{R}^d$ is Carathéodory measurable for
`mixedHausdorffOuterMeasure`. -/
theorem borel_le_caratheodory_mixedHausdorffOuterMeasure :
    borel (EuclideanSpace ℝ (Fin d)) ≤ (mixedHausdorffOuterMeasure μ ν q t).caratheodory :=
  (isMetric_mixedHausdorffOuterMeasure μ ν q t).borel_le_caratheodory

/-- Every Borel set in $\mathbb{R}^d$ is Carathéodory measurable for
`mixedPackingOuterMeasure`. -/
theorem borel_le_caratheodory_mixedPackingOuterMeasure :
    borel (EuclideanSpace ℝ (Fin d)) ≤ (mixedPackingOuterMeasure μ ν q t).caratheodory :=
  (isMetric_mixedPackingOuterMeasure μ ν q t).borel_le_caratheodory

/-- Every measurable set in $\mathbb{R}^d$ is Carathéodory measurable for
`mixedHausdorffOuterMeasure`. -/
theorem le_caratheodory_mixedHausdorffOuterMeasure :
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
      (mixedHausdorffOuterMeasure μ ν q t).caratheodory :=
  (isMetric_mixedHausdorffOuterMeasure μ ν q t).le_caratheodory

/-- Every measurable set in $\mathbb{R}^d$ is Carathéodory measurable for
`mixedPackingOuterMeasure`. -/
theorem le_caratheodory_mixedPackingOuterMeasure :
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
      (mixedPackingOuterMeasure μ ν q t).caratheodory :=
  (isMetric_mixedPackingOuterMeasure μ ν q t).le_caratheodory

/-- The Borel measure on $\mathbb{R}^d$ induced by `mixedHausdorffOuterMeasure`. -/
noncomputable def mixedHausdorffBorelMeasure : Measure (EuclideanSpace ℝ (Fin d)) :=
  (mixedHausdorffOuterMeasure μ ν q t).toMeasure
    (le_caratheodory_mixedHausdorffOuterMeasure μ ν q t)

/-- Definitional unfolding of `mixedHausdorffBorelMeasure`. -/
theorem mixedHausdorffBorelMeasure_def :
    mixedHausdorffBorelMeasure μ ν q t =
      (mixedHausdorffOuterMeasure μ ν q t).toMeasure
        (le_caratheodory_mixedHausdorffOuterMeasure μ ν q t) := rfl

/-- On Borel measurable sets, `mixedHausdorffBorelMeasure` agrees with `mixedHausdorffMeasure`. -/
@[simp, grind =]
theorem mixedHausdorffBorelMeasure_apply {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    mixedHausdorffBorelMeasure μ ν q t E = mixedHausdorffMeasure μ ν q t E :=
  toMeasure_apply _ _ hE

/-- The Borel measure on $\mathbb{R}^d$ induced by `mixedPackingOuterMeasure`. -/
noncomputable def mixedPackingBorelMeasure : Measure (EuclideanSpace ℝ (Fin d)) :=
  (mixedPackingOuterMeasure μ ν q t).toMeasure
    (le_caratheodory_mixedPackingOuterMeasure μ ν q t)

/-- Definitional unfolding of `mixedPackingBorelMeasure`. -/
theorem mixedPackingBorelMeasure_def :
    mixedPackingBorelMeasure μ ν q t =
      (mixedPackingOuterMeasure μ ν q t).toMeasure
        (le_caratheodory_mixedPackingOuterMeasure μ ν q t) := rfl

/-- On Borel measurable sets, `mixedPackingBorelMeasure` agrees with `mixedPackingMeasure`. -/
@[simp, grind =]
theorem mixedPackingBorelMeasure_apply {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    mixedPackingBorelMeasure μ ν q t E = mixedPackingMeasure μ ν q t E :=
  toMeasure_apply _ _ hE

end OuterAndBorelMeasures

/-! ### Besicovitch Comparison Between Mixed Hausdorff and Packing Measures -/

section BesicovitchComparison

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k)) (t : ℝ)

/-- Scale-$\varepsilon$ Besicovitch comparison: for every $\varepsilon > 0$ and $E \subseteq
\mathbb{R}^d$, $\overline{\mathcal{H}}_{\xi, \varepsilon}^{q, t}(E) \le \mathcal{N}_B \,
\overline{\mathcal{P}}_{\xi, \varepsilon}^{q, t}(E)$. -/
theorem mixedHausdorffPreAux_le_multiplicity_mul_mixedPackingPreAux {ε : ℝ} (hε : 0 < ε)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPreAux μ ν q t ε E ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        mixedPackingPreAux μ ν q t ε E := by
  obtain ⟨S, cx, cr, hpack, _, _, _, hinf⟩ :=
    iInf_isCenteredCovering_le_besicovitch_sum E (fun _ ↦ ε / 4) hε
      (fun _ _ ↦ ⟨by positivity, by linarith⟩) (mixedBallWeight μ ν q t)
  refine hinf.trans ?_
  calc (∑ m : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))),
          ∑' i : S m, mixedBallWeight μ ν q t (cx m i) (cr m i))
      ≤ ∑ _ : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d))),
          mixedPackingPreAux μ ν q t ε E :=
        Finset.sum_le_sum fun m _ ↦
          le_iSup₂_of_le (S m) (cx m) <| le_iSup₂_of_le (cr m) (hpack m) le_rfl
    _ = (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
          mixedPackingPreAux μ ν q t ε E := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Pre-measure Besicovitch comparison: for every $E \subseteq \mathbb{R}^d$,
$\overline{\mathcal{H}}_\xi^{q, t}(E) \le \mathcal{N}_B \, \overline{\mathcal{P}}_\xi^{q, t}(E)$.
-/
theorem mixedHausdorffPre_le_multiplicity_mul_mixedPackingPre
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffPre μ ν q t E ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        mixedPackingPre μ ν q t E := by
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, zero_lt_one⟩⟩
  rw [mixedPackingPre_def, iInf_subtype',
    ENNReal.mul_iInf fun htop _ ↦ (ENNReal.natCast_ne_top _ htop).elim]
  refine le_iInf fun ⟨ε₂, hε₂⟩ ↦ iSup₂_le fun ε₁ hε₁ ↦ ?_
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  calc mixedHausdorffPreAux μ ν q t ε₁ E
      ≤ mixedHausdorffPreAux μ ν q t ε E :=
        mixedHausdorffPreAux_anti_eps μ ν q t (min_le_left _ _) E
    _ ≤ (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
          mixedPackingPreAux μ ν q t ε E :=
        mixedHausdorffPreAux_le_multiplicity_mul_mixedPackingPreAux μ ν q t hε E
    _ ≤ (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
          mixedPackingPreAux μ ν q t ε₂ E :=
        mul_right_mono (mixedPackingPreAux_mono_eps μ ν q t (min_le_right _ _) E)

/-- Besicovitch comparison between the mixed Hausdorff measure and mixed packing pre-measure:
$\mathcal{H}_\xi^{q, t}(E) \le \mathcal{N}_B \, \overline{\mathcal{P}}_\xi^{q, t}(E)$. -/
theorem mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t E ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        mixedPackingPre μ ν q t E :=
  iSup₂_le fun F hF ↦
    (mixedHausdorffPre_le_multiplicity_mul_mixedPackingPre μ ν q t F).trans
      (mul_right_mono (mixedPackingPre_mono μ ν q t hF))

/-- Besicovitch comparison between the mixed Hausdorff measure and mixed packing measure:
$\mathcal{H}_\xi^{q, t}(E) \le \mathcal{N}_B \, \mathcal{P}_\xi^{q, t}(E)$. -/
theorem mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingMeasure
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t E ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        mixedPackingMeasure μ ν q t E := by
  have : Nonempty {u : ℕ → Set (EuclideanSpace ℝ (Fin d)) // E ⊆ ⋃ n, u n} :=
    ⟨⟨fun _ ↦ Set.univ, fun x _ ↦ mem_iUnion.mpr ⟨0, mem_univ x⟩⟩⟩
  rw [mixedPackingMeasure_def, iInf_subtype',
    ENNReal.mul_iInf fun htop _ ↦ (ENNReal.natCast_ne_top _ htop).elim]
  refine le_iInf fun ⟨u, hu⟩ ↦ ?_
  calc mixedHausdorffMeasure μ ν q t E
      ≤ mixedHausdorffMeasure μ ν q t (⋃ n, u n) :=
        mixedHausdorffMeasure_mono μ ν q t hu
    _ ≤ ∑' n, mixedHausdorffMeasure μ ν q t (u n) :=
        mixedHausdorffMeasure_iUnion_le μ ν q t u
    _ ≤ ∑' n, (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
          mixedPackingPre μ ν q t (u n) :=
        tsum_le_tsum fun n ↦
          mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre μ ν q t (u n)
    _ = (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
          ∑' n, mixedPackingPre μ ν q t (u n) := ENNReal.tsum_mul_left

end BesicovitchComparison

end Papers.arxiv_2103_05466
