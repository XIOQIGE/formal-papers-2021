module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import Papers.arxiv_2110_03429.QuantileHelpers
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2110_03429.OneDimMomentsAndTails
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Random-Field Errata Counterexample and Non-Vacuity Witness

Constructs an explicit random-field counterexample and a non-vacuity witness on canonical metric
and probability spaces under standard Lean axioms for `arXiv:2110.03429v1`:

1. For $-1 < \gamma < 0$, the power entropic integral `metricEntropyExpIntegral` with exponent
   $(\gamma + 1)/\beta$ can converge relative to the literal natural $G\psi_\gamma(\beta)$ metric
   `naturalPseudoDist` while a measurable separable centered
   uniform-$\mathrm{MDT}(\beta, \gamma, V)$ random field is almost surely unbounded and fails
   almost-sure sample-path continuity.
2. Exhibits a non-trivial joint non-vacuity witness for the random-field chaining hypotheses on
   $[0, 1]$ with $\beta = 3$, $\gamma = 1$, and $V \equiv 1$.

## Main declarations

- `Papers.arxiv_2110_03429.counterexample_theorem3_1_neg_gamma`
- `Papers.arxiv_2110_03429.exists_nontrivial_theorem3_1_witness`

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Theorem 3.1
  (Eq. (21), Eq. (22), Eq. (23)).
-/

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Asymptotics

section RandomFieldCounterexample

private abbrev CE3Idx := Σ k : ℕ, Fin (2 ^ (5 * (k + 1)))

private inductive CE3Space : Type
  | none : CE3Space
  | some : CE3Idx → CE3Space
  deriving DecidableEq

private lemma countable_ce3Space : Countable CE3Space :=
  Function.Injective.countable
    (f := fun x : CE3Space ↦ match x with | .none => none | .some p => some p)
    (by rintro (_ | _) (_ | _) h <;> simp_all)

private noncomputable def ce3Radius : CE3Space → ℝ
  | CE3Space.none => 0
  | CE3Space.some ⟨k, _⟩ => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))

private lemma ce3Radius_nonneg (x : CE3Space) : 0 ≤ ce3Radius x := by
  cases x with
  | none => exact le_rfl
  | some p => exact Real.rpow_nonneg zero_le_two _

private lemma ce3Radius_eq_zero_iff (x : CE3Space) : ce3Radius x = 0 ↔ x = CE3Space.none := by
  cases x with
  | none => simp [ce3Radius]
  | some p =>
    simp only [ce3Radius, reduceCtorEq, iff_false]
    exact (Real.rpow_pos_of_pos zero_lt_two _).ne'

private noncomputable def ce3Dist (x y : CE3Space) : ℝ :=
  if x = y then 0 else max (ce3Radius x) (ce3Radius y)

private lemma ce3Dist_of_eq {x y : CE3Space} (h : x = y) : ce3Dist x y = 0 := by
  subst h; simp [ce3Dist]

private lemma ce3Dist_of_ne {x y : CE3Space} (h : x ≠ y) :
    ce3Dist x y = max (ce3Radius x) (ce3Radius y) := by
  rw [ce3Dist, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

@[instance_reducible]
private noncomputable def ce3MetricSpace : MetricSpace CE3Space where
  dist := ce3Dist
  dist_self x := by simp [ce3Dist]
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp [ce3Dist]
    · rw [ce3Dist_of_ne h, ce3Dist_of_ne (Ne.symm h), max_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      rw [ce3Dist_of_eq rfl]
      by_cases hxy : x = y
      · subst hxy; simp [ce3Dist]
      · rw [ce3Dist_of_ne hxy, ce3Dist_of_ne (Ne.symm hxy)]
        exact add_nonneg (le_max_of_le_left (ce3Radius_nonneg _))
          (le_max_of_le_left (ce3Radius_nonneg _))
    · rw [ce3Dist_of_ne hxz]
      by_cases hxy : x = y
      · subst hxy; rw [ce3Dist_of_eq rfl, zero_add, ce3Dist_of_ne hxz]
      · by_cases hyz : y = z
        · subst hyz; rw [ce3Dist_of_ne hxz, ce3Dist_of_eq rfl, add_zero]
        · rw [ce3Dist_of_ne hxy, ce3Dist_of_ne hyz]
          exact max_le
            (le_add_of_le_of_nonneg (le_max_left _ _) (le_max_of_le_left (ce3Radius_nonneg _)))
            (le_add_of_nonneg_of_le (le_max_of_le_left (ce3Radius_nonneg _)) (le_max_right _ _))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    change ce3Dist x y = 0 at h
    rw [ce3Dist_of_ne hne] at h
    have hx0 : ce3Radius x = 0 := le_antisymm ((le_max_left _ _).trans_eq h) (ce3Radius_nonneg x)
    have hy0 : ce3Radius y = 0 := le_antisymm ((le_max_right _ _).trans_eq h) (ce3Radius_nonneg y)
    exact hne (((ce3Radius_eq_zero_iff x).mp hx0).trans ((ce3Radius_eq_zero_iff y).mp hy0).symm)

private noncomputable local instance instCE3MetricSpace : MetricSpace CE3Space := ce3MetricSpace

private def ce3PrefixFinset (K : ℕ) : Finset CE3Space :=
  insert CE3Space.none
    ((Finset.sigma (Finset.range K) fun _ ↦ Finset.univ).image fun p ↦ CE3Space.some p)

private lemma ce3PrefixFinset_card_le (K : ℕ) :
    (ce3PrefixFinset K).card ≤ 1 + ∑ k ∈ Finset.range K, 2 ^ (5 * (k + 1)) := by
  dsimp only [ce3PrefixFinset]
  refine (Finset.card_insert_le _ _).trans ?_
  rw [add_comm]
  refine Nat.add_le_add_left (Finset.card_image_le.trans ?_) 1
  simp [Finset.card_sigma]

private lemma ce3_subset_closedBall_union (K : ℕ) :
    (Set.univ : Set CE3Space) ⊆
      ⋃ x ∈ ce3PrefixFinset K, Metric.closedBall x ((2 : ℝ) ^ (-((K + 1 : ℕ) : ℝ))) := by
  intro x _
  by_cases hx : x ∈ ce3PrefixFinset K
  · exact Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall_self (Real.rpow_nonneg zero_le_two _)⟩
  · refine Set.mem_iUnion₂.mpr ⟨CE3Space.none, Finset.mem_insert_self _ _, ?_⟩
    rw [Metric.mem_closedBall]
    cases x with
    | none => exact False.elim (hx (Finset.mem_insert_self _ _))
    | some p =>
      have hk : K ≤ p.1 := by
        by_contra hlt; push Not at hlt
        refine hx (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, ?_, rfl⟩))
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩
      change ce3Dist (CE3Space.some p) CE3Space.none ≤ _
      rw [ce3Dist_of_ne (by simp), ce3Radius, ce3Radius,
        max_eq_left (Real.rpow_nonneg zero_le_two _)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (by exact_mod_cast Nat.succ_le_succ hk))

private lemma completeSpace_ce3 : CompleteSpace CE3Space := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hconst : ∃ N, ∀ n ≥ N, u n = u N
  · obtain ⟨N, hN⟩ := hconst
    exact ⟨u N, tendsto_atTop_of_eventually_const fun n hn ↦ hN n hn⟩
  · push Not at hconst
    refine ⟨CE3Space.none, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨n, hmn, hne⟩ := hconst m
    have hmn_ne : u m ≠ u n := hne.symm
    have h1 : dist (u m) CE3Space.none ≤ ce3Radius (u m) := by
      change ce3Dist (u m) CE3Space.none ≤ ce3Radius (u m)
      by_cases h0 : u m = CE3Space.none
      · rw [ce3Dist_of_eq h0]; exact ce3Radius_nonneg _
      · rw [ce3Dist_of_ne h0, ce3Radius, max_eq_left (ce3Radius_nonneg _)]
    have h2 : ce3Radius (u m) ≤ dist (u m) (u n) := by
      change ce3Radius (u m) ≤ ce3Dist (u m) (u n)
      rw [ce3Dist_of_ne hmn_ne]
      exact le_max_left _ _
    exact (h1.trans h2).trans_lt (hN m hm n (hm.trans hmn))

private lemma compactSpace_ce3 : CompactSpace CE3Space := by
  have : CompleteSpace CE3Space := completeSpace_ce3
  refine ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isComplete_univ⟩⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hrad : (2 : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) < ε := by
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K + 1)).le
    have hpos : 0 < (2 : ℝ) ^ (K + 1 : ℕ) := by positivity
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_lt_comm₀ hpos hε, ← one_div]
    have hk1 : (1 : ℝ) / ε < (K + 1 : ℕ) := by push_cast; linarith
    exact lt_of_lt_of_le hk1 h2
  refine ⟨(ce3PrefixFinset K : Set CE3Space), Finset.finite_toSet _, ?_⟩
  refine (ce3_subset_closedBall_union K).trans ?_
  refine Set.iUnion₂_mono fun x _ ↦ Metric.closedBall_subset_ball hrad

private lemma ce3_coveringNumber_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set CE3Space) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * ε ^ (-5 : ℝ)) := by
  set L : ℝ := -Real.log ε / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_nn : 0 ≤ L := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)) hlog2.le
  set K : ℕ := ⌊L⌋₊
  have hK_le : (K : ℝ) ≤ L := Nat.floor_le hL_nn
  have hlt_K1 : L < (K : ℝ) + 1 := Nat.lt_floor_add_one L
  have hrad_le : (2 : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) ≤ ε := by
    have hlog : -((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ε := by
      have h1 := (div_lt_iff₀ hlog2).mp hlt_K1
      push_cast; linarith
    rw [← Real.exp_log hε0, Real.rpow_def_of_pos zero_lt_two]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2K_le : (2 : ℝ) ^ (K : ℝ) ≤ ε⁻¹ := by
    have hlog : (K : ℝ) * Real.log 2 ≤ Real.log ε⁻¹ := by
      rw [Real.log_inv]
      have h1 := (le_div_iff₀ hlog2).mp hK_le
      linarith
    rw [← Real.exp_log (inv_pos.mpr hε0), Real.rpow_def_of_pos zero_lt_two]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcov : Metric.IsCover (Real.toNNReal ε) (Set.univ : Set CE3Space) (ce3PrefixFinset K) := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (ce3_subset_closedBall_union K hx)
    refine ⟨c, hc, ?_⟩
    change edist x c ≤ (Real.toNNReal ε : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_coe, Real.coe_toNNReal _ hε0.le]
    exact (Metric.mem_closedBall.mp hxc).trans hrad_le
  have hcov_le : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set CE3Space) : ℝ≥0∞) ≤
      ((ce3PrefixFinset K).card : ℝ≥0∞) := by
    simpa using hcov.coveringNumber_le_encard (Set.subset_univ _)
  have hcard_nat : (ce3PrefixFinset K).card ≤ 2 ^ (5 * K + 1) := by
    have hsum : 1 + ∑ k ∈ Finset.range K, 2 ^ (5 * (k + 1)) ≤ 2 ^ (5 * K + 1) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have hstep : 2 ^ (5 * K + 1) + 2 ^ (5 * (K + 1)) ≤ 2 ^ (5 * (K + 1) + 1) := by
          rw [show 5 * (K + 1) = 5 * K + 5 by ring, show 5 * K + 5 + 1 = 5 * K + 6 by ring,
            pow_add, pow_add, pow_add]
          omega
        exact (Nat.add_le_add_right ih _).trans hstep
    exact (ce3PrefixFinset_card_le K).trans hsum
  refine hcov_le.trans ?_
  rw [← Nat.cast_ofNat]
  have hreal : ((ce3PrefixFinset K).card : ℝ) ≤ 2 * ε ^ (-5 : ℝ) := by
    have hc1 : ((ce3PrefixFinset K).card : ℝ) ≤ ((2 ^ (5 * K + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    have hc2 : ((2 ^ (5 * K + 1) : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ (K : ℝ)) ^ 5 := by
      push_cast
      rw [pow_add, pow_one, mul_comm _ (2 : ℝ), mul_comm 5 K, pow_mul, Real.rpow_natCast]
    have hc3 : ((2 : ℝ) ^ (K : ℝ)) ^ 5 ≤ ε ^ (-5 : ℝ) := by
      calc ((2 : ℝ) ^ (K : ℝ)) ^ 5 ≤ (ε⁻¹) ^ 5 :=
            pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) h2K_le 5
        _ = ε ^ (-5 : ℝ) := by
            rw [← Real.rpow_natCast, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; norm_num
    linarith
  calc ((ce3PrefixFinset K).card : ℝ≥0∞)
      = ENNReal.ofReal ((ce3PrefixFinset K).card : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (2 * ε ^ (-5 : ℝ)) := ENNReal.ofReal_le_ofReal hreal

private noncomputable def ce3Tail (u : ℝ) : ℝ :=
  u ^ (-3 : ℝ) * (Real.log u) ^ (-(1 / 2 : ℝ))

private lemma ce3Tail_pos {u : ℝ} (hu : Real.exp 1 ≤ u) : 0 < ce3Tail u := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  exact mul_pos (Real.rpow_pos_of_pos hupos _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) _)

private lemma ce3Tail_le_rpow {u : ℝ} (hu : Real.exp 1 ≤ u) : ce3Tail u ≤ u ^ (-3 : ℝ) := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  exact mul_le_of_le_one_right (Real.rpow_nonneg hupos.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by norm_num))

private lemma ce3Tail_top_lt_one : ce3Tail (Real.exp 1) < 1 :=
  lt_of_le_of_lt (ce3Tail_le_rpow le_rfl)
    (Real.rpow_lt_one_of_one_lt_of_neg (Real.one_lt_exp_iff.mpr zero_lt_one) (by norm_num))

private lemma ce3Tail_continuousOn : ContinuousOn ce3Tail (Set.Ici (Real.exp 1)) := by
  have hpos : ∀ u ∈ Set.Ici (Real.exp 1), 0 < u :=
    fun u hu ↦ lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlogpos : ∀ u ∈ Set.Ici (Real.exp 1), 0 < Real.log u := fun u hu ↦ by
    have h1 : 1 ≤ Real.log u := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
    exact zero_lt_one.trans_le h1
  refine (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hpos u hu).ne').mul ?_
  exact ContinuousOn.rpow_const (Real.continuousOn_log.mono fun u hu ↦ (hpos u hu).ne')
    fun u hu ↦ Or.inl (hlogpos u hu).ne'

private lemma ce3Tail_strictAntiOn : StrictAntiOn ce3Tail (Set.Ici (Real.exp 1)) := by
  intro u hu v hv huv
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hvpos : 0 < v := lt_trans hupos huv
  have hlogu1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hlogupos : 0 < Real.log u := zero_lt_one.trans_le hlogu1
  have hloglt : Real.log u < Real.log v := Real.log_lt_log hupos huv
  exact mul_lt_mul'' (Real.rpow_lt_rpow_of_neg hupos huv (by norm_num))
    (Real.rpow_lt_rpow_of_neg hlogupos hloglt (by norm_num))
    (Real.rpow_nonneg hvpos.le _) (Real.rpow_nonneg (lt_trans hlogupos hloglt).le _)

private lemma tendsto_ce3Tail_atTop : Tendsto ce3Tail atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with u hu using (ce3Tail_pos hu).le
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with u hu using ce3Tail_le_rpow hu

private noncomputable def ce3BaseRV : ℝ → ℝ := symmQuantileRV ce3Tail

private noncomputable def ce3StepProb : Measure ℝ := ceUnitProb.map ce3BaseRV

private lemma isProbabilityMeasure_ce3StepProb : IsProbabilityMeasure ce3StepProb := by
  have := isProbabilityMeasure_ceUnitProb
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
      (fun _ hu ↦ ce3Tail_pos hu) tendsto_ce3Tail_atTop).aemeasurable).mpr this

private abbrev CE3Omega := CE3Idx → ℝ

private noncomputable def ce3Prob : Measure CE3Omega :=
  Measure.infinitePi (fun _ : CE3Idx ↦ ce3StepProb)

private lemma isProbabilityMeasure_ce3Prob : IsProbabilityMeasure ce3Prob := by
  have : ∀ _ : CE3Idx, IsProbabilityMeasure ce3StepProb := fun _ ↦ isProbabilityMeasure_ce3StepProb
  rw [ce3Prob]
  infer_instance

private noncomputable def ce3Field (z : CE3Space) (ω : CE3Omega) : ℝ :=
  match z with
  | CE3Space.none => 0
  | CE3Space.some i => ce3Radius (CE3Space.some i) * ω i

private lemma ce3_ae_unbounded_above (M : ℝ) :
    ce3Prob {ω : CE3Omega | ∀ z : CE3Space, |ce3Field z ω| ≤ M} = 0 := by
  have : IsProbabilityMeasure ce3StepProb := isProbabilityMeasure_ce3StepProb
  have : IsProbabilityMeasure ce3Prob := isProbabilityMeasure_ce3Prob
  set M₀ : ℝ := max M (Real.exp 1)
  have hM₀_ge : Real.exp 1 ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Real.exp_pos 1) hM₀_ge
  let B : ℕ → Set CE3Omega := fun k ↦
    ⋂ j : Fin (2 ^ (5 * (k + 1))),
      {ω : CE3Omega | |ω ⟨k, j⟩| ≤ M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)}
  have hsub : {ω : CE3Omega | ∀ z : CE3Space, |ce3Field z ω| ≤ M} ⊆ ⋂ k : ℕ, B k := by
    intro ω hω
    rw [Set.mem_iInter]; intro k; rw [Set.mem_iInter]; intro j
    have hz : |ce3Field (CE3Space.some ⟨k, j⟩) ω| ≤ M₀ :=
      (hω (CE3Space.some ⟨k, j⟩)).trans (le_max_left _ _)
    dsimp only [ce3Field, ce3Radius] at hz
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg zero_le_two _), Real.rpow_neg zero_le_two,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _), mul_comm] at hz
    simpa [B] using hz
  have hB_meas : ∀ k : ℕ, ce3Prob (B k) = ENNReal.ofReal
      ((1 - ce3Tail (M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ))) ^ (2 ^ (5 * (k + 1)))) := by
    intro k
    set uk : ℝ := M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)
    have huk_ge : Real.exp 1 ≤ uk := by
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
        Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
      nlinarith [Real.exp_pos 1]
    let s : Finset CE3Idx :=
      Finset.univ.image fun j : Fin (2 ^ (5 * (k + 1))) ↦ (⟨k, j⟩ : CE3Idx)
    have hs_card : s.card = 2 ^ (5 * (k + 1)) := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2,
        Finset.card_fin]
    have hB_eq : B k = Set.pi (s : Set CE3Idx) (fun _ ↦ {x : ℝ | ‖x‖ ≤ uk}) := by
      ext ω; simp [B, s, uk, Real.norm_eq_abs]
    rw [ce3Prob, hB_eq, Measure.infinitePi_pi (fun _ : CE3Idx ↦ ce3StepProb)
      fun _ _ ↦ measurableSet_le measurable_norm measurable_const, Finset.prod_const, hs_card]
    have hcomp : {x : ℝ | ‖x‖ ≤ uk} = {x : ℝ | uk < ‖x‖}ᶜ := by ext x; simp
    rw [hcomp, prob_compl_eq_one_sub (measurableSet_lt measurable_const measurable_norm)]
    have htp := tailProb_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
      (fun _ hu ↦ ce3Tail_pos hu) ce3Tail_top_lt_one tendsto_ce3Tail_atTop huk_ge
    have hm_base : Measurable ce3BaseRV :=
      measurable_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
        (fun _ hu ↦ ce3Tail_pos hu) tendsto_ce3Tail_atTop
    have hmap_eq : ce3StepProb {x : ℝ | uk < ‖x‖} = ENNReal.ofReal (ce3Tail uk) := by
      rw [ce3StepProb,
        Measure.map_apply hm_base (measurableSet_lt measurable_const measurable_norm)]
      rw [tailProb_def, Measure.real] at htp
      have := isProbabilityMeasure_ceUnitProb
      have hfin : ceUnitProb (ce3BaseRV ⁻¹' {x : ℝ | uk < ‖x‖}) ≠ ⊤ := measure_ne_top _ _
      have h1 := ENNReal.ofReal_toReal hfin
      rw [show ce3BaseRV ⁻¹' {x : ℝ | uk < ‖x‖} =
          {ω : ℝ | uk < ‖symmQuantileRV ce3Tail ω‖} from rfl, htp] at h1
      exact h1.symm
    have htail_le1 : ce3Tail uk ≤ 1 := (ce3Tail_le_rpow huk_ge).trans
      ((Real.rpow_le_rpow_of_exponent_le (lt_of_lt_of_le
        (Real.one_lt_exp_iff.mpr zero_lt_one) huk_ge).le (by norm_num : (-3 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero _))
    rw [hmap_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (ce3Tail_pos huk_ge).le,
      ENNReal.ofReal_pow (sub_nonneg.mpr htail_le1)]
  have hlim0 : Tendsto (fun k : ℕ ↦ ce3Prob (B k)) atTop (𝓝 0) := by
    have hrate : Tendsto (fun k : ℕ ↦ ((2 ^ (5 * (k + 1)) : ℕ) : ℝ) *
        ce3Tail (M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ))) atTop atTop := by
      set cM : ℝ := M₀ ^ (-3 : ℝ) * (Real.log M₀ + 1) ^ (-(1 / 2 : ℝ))
      have hcM_pos : 0 < cM := by
        have hlog1 : 1 ≤ Real.log M₀ := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM₀_ge
        exact mul_pos (Real.rpow_pos_of_pos hM₀_pos _) (Real.rpow_pos_of_pos (by linarith) _)
      have hpow_top : Tendsto (fun k : ℕ ↦ cM * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        refine Tendsto.const_mul_atTop hcM_pos ?_
        have hnat : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
        refine hnat.congr fun k ↦ ?_
        rw [← Real.rpow_natCast]
      refine tendsto_atTop_mono (fun k ↦ ?_) hpow_top
      set uk : ℝ := M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
        Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
      have huk_ge : Real.exp 1 ≤ uk := by nlinarith [Real.exp_pos 1]
      have hlogM1 : 1 ≤ Real.log M₀ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM₀_ge
      have hlog_uk_pos : 0 < Real.log uk :=
        zero_lt_one.trans_le (by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) huk_ge)
      have hlog_le : Real.log uk ≤ (Real.log M₀ + 1) * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp 1])
        have h1 : Real.log uk = Real.log M₀ + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          dsimp only [uk]
          rw [Real.log_mul hM₀_pos.ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
            Real.log_rpow zero_lt_two]
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        nlinarith
      have hlog_rpow : (Real.log M₀ + 1) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) ≤
          (Real.log uk) ^ (-(1 / 2 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hlog_uk_pos hlog_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul zero_le_two] at h1
        refine h1.trans_eq' ?_
        congr 1; congr 1; ring
      have huk_rpow : uk ^ (-3 : ℝ) = M₀ ^ (-3 : ℝ) * (2 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) := by
        dsimp only [uk]
        rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two]
        ring_nf
      have hN_eq : ((2 ^ (5 * (k + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hN_eq]
      dsimp only [ce3Tail, cM]
      rw [huk_rpow]
      have hbase_le : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
      have hsplit2 : (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
      calc M₀ ^ (-3 : ℝ) * (Real.log M₀ + 1) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)
          ≤ M₀ ^ (-3 : ℝ) * (Real.log M₀ + 1) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ ((3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase_le
              (mul_nonneg (Real.rpow_nonneg hM₀_pos.le _) (Real.rpow_nonneg (by linarith) _))
        _ = M₀ ^ (-3 : ℝ) *
              ((2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ))) *
              ((Real.log M₀ + 1) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2)) := by
            rw [hsplit2]; ring
        _ ≤ M₀ ^ (-3 : ℝ) *
              ((2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ))) *
              (Real.log uk) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
        _ = (2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℝ)) *
              (M₀ ^ (-3 : ℝ) * (2 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) *
                (Real.log uk) ^ (-(1 / 2 : ℝ))) := by ring
    have hexp0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp
        (-(((2 ^ (5 * (k + 1)) : ℕ) : ℝ) * ce3Tail (M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ))))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.tendsto 0 |>.comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrate))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
      (fun _ ↦ zero_le) (fun k ↦ ?_)
    rw [hB_meas k]
    refine ENNReal.ofReal_le_ofReal ?_
    set uk : ℝ := M₀ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
      Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
    have huk_ge : Real.exp 1 ≤ uk := by nlinarith [Real.exp_pos 1]
    have hsub_nn : 0 ≤ 1 - ce3Tail uk := by
      have hle1 : ce3Tail uk ≤ 1 := (ce3Tail_le_rpow huk_ge).trans
        ((Real.rpow_le_rpow_of_exponent_le (lt_of_lt_of_le
          (Real.one_lt_exp_iff.mpr zero_lt_one) huk_ge).le (by norm_num : (-3 : ℝ) ≤ 0)).trans_eq
          (Real.rpow_zero _))
      linarith
    calc (1 - ce3Tail uk) ^ (2 ^ (5 * (k + 1)))
        ≤ (Real.exp (-ce3Tail uk)) ^ (2 ^ (5 * (k + 1))) :=
          pow_le_pow_left₀ hsub_nn (by linarith [Real.add_one_le_exp (-ce3Tail uk)]) _
      _ = Real.exp (-(((2 ^ (5 * (k + 1)) : ℕ) : ℝ) * ce3Tail uk)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  refine le_antisymm ?_ zero_le
  exact ge_of_tendsto' hlim0 fun k ↦
    (measure_mono (hsub.trans (Set.iInter_subset _ k)))

private noncomputable def ce3Psi (p : ℝ) : ℝ :=
  naturalGenFun 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) p

private lemma ce3Psi_pos {p : ℝ} (hp : p < 3) : 0 < ce3Psi p :=
  naturalGenFun_pos_of_gt_neg_one (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    (fun _ _ ↦ zero_lt_one) hp

private lemma measurable_ce3BaseRV : Measurable ce3BaseRV :=
  measurable_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
    (fun _ hu ↦ ce3Tail_pos hu) tendsto_ce3Tail_atTop

private lemma ce3_identDistrib_coord (i : CE3Idx) :
    IdentDistrib (fun ω : CE3Omega ↦ ω i) ce3BaseRV ce3Prob ceUnitProb :=
  ⟨(measurable_pi_apply i).aemeasurable, measurable_ce3BaseRV.aemeasurable,
    @Measure.infinitePi_map_eval CE3Idx (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ ↦ ce3StepProb) (fun _ ↦ isProbabilityMeasure_ce3StepProb) i⟩

private lemma isWeaklyCentered_ce3BaseRV : IsWeaklyCentered ceUnitProb ce3BaseRV :=
  isWeaklyCentered_symmQuantileRV_of_le_rpow ce3Tail_continuousOn ce3Tail_strictAntiOn
    (fun _ hu ↦ ce3Tail_pos hu) ce3Tail_top_lt_one tendsto_ce3Tail_atTop
    (fun _ hu ↦ ce3Tail_le_rpow hu)

private lemma hasMDT_ce3BaseRV : HasMDT ceUnitProb ce3BaseRV 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) := by
  refine ⟨by norm_num, Asymptotics.isSlowlyVarying_const zero_lt_one, continuousOn_const,
    fun _ _ ↦ zero_lt_one, fun u hu ↦ ?_⟩
  change tailProb ceUnitProb (symmQuantileRV ce3Tail) u ≤ _
  rw [tailProb_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
    (fun _ h ↦ ce3Tail_pos h) ce3Tail_top_lt_one tendsto_ce3Tail_atTop hu, ce3Tail, mul_one]

private lemma ce3BaseRV_gls_and_two :
    0 < eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ∧
      MemLp ce3BaseRV 2 ceUnitProb ∧
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi ce3BaseRV ceUnitProb < ⊤ := by
  have : IsProbabilityMeasure ceUnitProb := isProbabilityMeasure_ceUnitProb
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one
    measurable_ce3BaseRV.aemeasurable (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) hasMDT_ce3BaseRV
  have hmem2 : MemLp ce3BaseRV 2 ceUnitProb := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (hC₀ 2 ⟨le_rfl, by norm_num⟩).2.2
  set M₀ : ℝ := (max 1 C₀) ^ (1 / 2 : ℝ)
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 C₀)) _
  have hgls_le :
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi ce3BaseRV ceUnitProb ≤
        ENNReal.ofReal M₀ := by
    rw [grandLebesgueIntervalENorm_le_iff fun p _ hpb ↦ ce3Psi_pos (EReal.coe_lt_coe_iff.mp hpb)]
    intro p hp hpb
    have hpβ : p < 3 := EReal.coe_lt_coe_iff.mp hpb
    have hp_pos : 0 < p := by linarith
    have hθ_pos : 0 < thetaProfile 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) p :=
      thetaProfile_pos_of_gt_neg_one (by norm_num) (fun _ _ ↦ zero_lt_one) hpβ
    have hrpow := ENNReal.rpow_le_rpow (hC₀ p ⟨hp, hpβ⟩).2.1 (by positivity : 0 ≤ 1 / p)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀_pos.le hθ_pos.le) (by positivity),
      Real.mul_rpow hC₀_pos.le hθ_pos.le] at hrpow
    change eLpNorm ce3BaseRV (ENNReal.ofReal p) ceUnitProb ≤
        ENNReal.ofReal (C₀ ^ (1 / p) * ce3Psi p) at hrpow
    have hC_p : C₀ ^ (1 / p) ≤ M₀ :=
      (Real.rpow_le_rpow hC₀_pos.le (le_max_right 1 C₀) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C₀)
          (one_div_le_one_div_of_le zero_lt_two hp))
    refine hrpow.trans ?_
    rw [← ENNReal.ofReal_mul (ce3Psi_pos hpβ).le, mul_comm (ce3Psi p) M₀]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_p (ce3Psi_pos hpβ).le)
  have htail_pos : 0 < tailProb ceUnitProb ce3BaseRV (Real.exp 1) := by
    change 0 < tailProb ceUnitProb (symmQuantileRV ce3Tail) (Real.exp 1)
    rw [tailProb_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
      (fun _ h ↦ ce3Tail_pos h) ce3Tail_top_lt_one tendsto_ce3Tail_atTop le_rfl]
    exact ce3Tail_pos le_rfl
  have hmeas_ne0 : ceUnitProb {ω | ENNReal.ofReal (Real.exp 1) ≤ ‖ce3BaseRV ω‖ₑ} ≠ 0 := by
    intro h0
    have hsub : {ω | Real.exp 1 < ‖ce3BaseRV ω‖} ⊆
        {ω | ENNReal.ofReal (Real.exp 1) ≤ ‖ce3BaseRV ω‖ₑ} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs] at hω ⊢
      exact ENNReal.ofReal_le_ofReal hω.le
    have hnull := measure_mono_null hsub h0
    rw [tailProb_def, Measure.real, hnull, ENNReal.toReal_zero] at htail_pos
    exact lt_irrefl 0 htail_pos
  have hmarkov := MeasureTheory.mul_meas_ge_le_pow_eLpNorm'
    (μ := ceUnitProb) (f := ce3BaseRV)
    (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal (Real.exp 1))
  rw [ENNReal.toReal_ofReal zero_le_two] at hmarkov
  have hlhs_pos :
      0 < ENNReal.ofReal (Real.exp 1) ^ (2 : ℝ) *
        ceUnitProb {ω | ENNReal.ofReal (Real.exp 1) ≤ ‖ce3BaseRV ω‖ₑ} :=
    ENNReal.mul_pos
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos 1)) ENNReal.ofReal_ne_top).ne'
      hmeas_ne0
  have hpow_pos := hlhs_pos.trans_le hmarkov
  have hL2_ne0 : eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ≠ 0 := by
    intro h0
    rw [h0, ENNReal.zero_rpow_of_pos zero_lt_two] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  exact ⟨pos_iff_ne_zero.mpr hL2_ne0, hmem2, hgls_le.trans_lt ENNReal.ofReal_lt_top⟩

private noncomputable def ce3BaseNorm : ℝ :=
  (grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi ce3BaseRV ceUnitProb).toReal

private noncomputable def ce3BaseLow : ℝ :=
  (eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb).toReal / ce3Psi 2

private lemma ofReal_ce3BaseNorm_eq :
    ENNReal.ofReal ce3BaseNorm =
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi ce3BaseRV ceUnitProb :=
  ENNReal.ofReal_toReal ce3BaseRV_gls_and_two.2.2.ne

private lemma ce3BaseLow_pos : 0 < ce3BaseLow := by
  have hL2_ne_top : eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ≠ ⊤ := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact ce3BaseRV_gls_and_two.2.1.eLpNorm_ne_top
  exact div_pos (ENNReal.toReal_pos ce3BaseRV_gls_and_two.1.ne' hL2_ne_top)
    (ce3Psi_pos (by norm_num))

private lemma ce3BaseLow_le_ce3BaseNorm : ce3BaseLow ≤ ce3BaseNorm := by
  have hL2_ne_top : eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ≠ ⊤ := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact ce3BaseRV_gls_and_two.2.1.eLpNorm_ne_top
  have hterm : ENNReal.ofReal ce3BaseLow ≤
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi ce3BaseRV ceUnitProb := by
    dsimp only [ce3BaseLow]
    rw [ENNReal.ofReal_div_of_pos (ce3Psi_pos (by norm_num)), ENNReal.ofReal_toReal hL2_ne_top]
    exact le_iSup₂_of_le (2 : ℝ) le_rfl (le_iSup
      (f := fun _ : ((2 : ℝ) : EReal) < ((3 : ℝ) : EReal) ↦
        eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb / ENNReal.ofReal (ce3Psi 2))
      (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  exact (ENNReal.toReal_mono ce3BaseRV_gls_and_two.2.2.ne hterm).trans_eq'
    (ENNReal.toReal_ofReal ce3BaseLow_pos.le)

private lemma ce3BaseNorm_pos : 0 < ce3BaseNorm :=
  ce3BaseLow_pos.trans_le ce3BaseLow_le_ce3BaseNorm

private lemma ce3Radius_le_half (z : CE3Space) : ce3Radius z ≤ 1 / 2 := by
  cases z with
  | none => dsimp [ce3Radius]; norm_num
  | some p =>
    dsimp only [ce3Radius]
    have h1 : (2 : ℝ) ^ (-((p.1 + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    refine h1.trans_eq ?_
    norm_num

private lemma ce3Field_gls_eq (z : CE3Space) :
    grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi (ce3Field z) ce3Prob =
      ENNReal.ofReal (ce3Radius z * ce3BaseNorm) := by
  cases z with
  | none =>
    have h0 : ce3Field CE3Space.none = (0 : CE3Omega → ℝ) := funext fun _ ↦ rfl
    rw [h0, grandLebesgueIntervalENorm_zero, ce3Radius, zero_mul, ENNReal.ofReal_zero]
  | some i =>
    have hmul : ce3Field (CE3Space.some i) =
        fun ω : CE3Omega ↦ ce3Radius (CE3Space.some i) * ω i := rfl
    rw [hmul, grandLebesgueIntervalENorm_const_mul, abs_of_nonneg (ce3Radius_nonneg _),
      grandLebesgueIntervalENorm_congr_identDistrib (ce3_identDistrib_coord i),
      ← ofReal_ce3BaseNorm_eq, ← ENNReal.ofReal_mul (ce3Radius_nonneg _)]

private lemma ce3NatDist_bounds (x y : CE3Space) :
    ce3BaseLow * ce3Dist x y ≤
      naturalPseudoDist ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x y ∧
    naturalPseudoDist ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x y ≤
      (2 * ce3BaseNorm) * ce3Dist x y := by
  have hupper_enn :
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi (fun ω ↦ ce3Field x ω - ce3Field y ω)
        ce3Prob ≤ ENNReal.ofReal ((2 * ce3BaseNorm) * ce3Dist x y) := by
    by_cases hxy : x = y
    · subst hxy
      have h0 : (fun ω ↦ ce3Field x ω - ce3Field x ω) = (0 : CE3Omega → ℝ) :=
        funext fun _ ↦ sub_self _
      rw [h0, grandLebesgueIntervalENorm_zero, ce3Dist_of_eq rfl, mul_zero, ENNReal.ofReal_zero]
    · have hsub : (fun ω ↦ ce3Field x ω - ce3Field y ω) =
          fun ω ↦ ce3Field x ω + (-ce3Field y) ω := funext fun ω ↦ sub_eq_add_neg _ _
      rw [hsub]
      refine (grandLebesgueIntervalENorm_add_le ((3 : ℝ) : EReal) ce3Psi (ce3Field x)
        (-ce3Field y) ce3Prob).trans ?_
      rw [grandLebesgueIntervalENorm_neg, ce3Field_gls_eq x, ce3Field_gls_eq y,
        ← ENNReal.ofReal_add (mul_nonneg (ce3Radius_nonneg x) ce3BaseNorm_pos.le)
          (mul_nonneg (ce3Radius_nonneg y) ce3BaseNorm_pos.le),
        ce3Dist_of_ne hxy]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [le_max_left (ce3Radius x) (ce3Radius y), le_max_right (ce3Radius x) (ce3Radius y),
        ce3BaseNorm_pos]
  have hfin :
      grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi (fun ω ↦ ce3Field x ω - ce3Field y ω)
        ce3Prob ≠ ⊤ :=
    (hupper_enn.trans_lt ENNReal.ofReal_lt_top).ne
  have hupper :
      naturalPseudoDist ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x y ≤
        (2 * ce3BaseNorm) * ce3Dist x y := by
    rw [naturalPseudoDist_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg zero_le_two ce3BaseNorm_pos.le)
        (by
          by_cases hxy : x = y
          · rw [ce3Dist_of_eq hxy]
          · rw [ce3Dist_of_ne hxy]; exact le_max_of_le_left (ce3Radius_nonneg x))))
  refine ⟨?_, hupper⟩
  by_cases hxy : x = y
  · subst hxy
    rw [ce3Dist_of_eq rfl, mul_zero, naturalPseudoDist_self]
  · cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some j =>
        have hsub : (fun ω ↦ ce3Field CE3Space.none ω - ce3Field (CE3Space.some j) ω) =
            -ce3Field (CE3Space.some j) := by
          ext ω; simp [ce3Field]
        rw [naturalPseudoDist_def, hsub, grandLebesgueIntervalENorm_neg]
        change ce3BaseLow * ce3Dist CE3Space.none (CE3Space.some j) ≤
          (grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi
            (ce3Field (CE3Space.some j)) ce3Prob).toReal
        rw [ce3Field_gls_eq (CE3Space.some j),
          ENNReal.toReal_ofReal (mul_nonneg (ce3Radius_nonneg _) ce3BaseNorm_pos.le),
          ce3Dist_of_ne hxy, show ce3Radius CE3Space.none = 0 from rfl,
          max_eq_right (ce3Radius_nonneg _)]
        rw [mul_comm ce3BaseLow]
        exact mul_le_mul_of_nonneg_left ce3BaseLow_le_ce3BaseNorm (ce3Radius_nonneg _)
    | some i =>
      cases y with
      | none =>
        have hsub : (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field CE3Space.none ω) =
            ce3Field (CE3Space.some i) := by
          ext ω; simp [ce3Field]
        rw [naturalPseudoDist_def, hsub]
        change ce3BaseLow * ce3Dist (CE3Space.some i) CE3Space.none ≤
          (grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi
            (ce3Field (CE3Space.some i)) ce3Prob).toReal
        rw [ce3Field_gls_eq (CE3Space.some i),
          ENNReal.toReal_ofReal (mul_nonneg (ce3Radius_nonneg _) ce3BaseNorm_pos.le),
          ce3Dist_of_ne hxy, show ce3Radius CE3Space.none = 0 from rfl,
          max_eq_left (ce3Radius_nonneg _)]
        rw [mul_comm ce3BaseLow]
        exact mul_le_mul_of_nonneg_left ce3BaseLow_le_ce3BaseNorm (ce3Radius_nonneg _)
      | some j =>
        have hij : i ≠ j := fun h ↦ hxy (congrArg CE3Space.some h)
        have : ∀ _ : CE3Idx, IsProbabilityMeasure ce3StepProb :=
          fun _ ↦ isProbabilityMeasure_ce3StepProb
        have : IsProbabilityMeasure ce3StepProb := isProbabilityMeasure_ce3StepProb
        have : IsProbabilityMeasure ce3Prob := isProbabilityMeasure_ce3Prob
        let c : CE3Idx → ℝ :=
          fun k ↦ if k = i then ce3Radius (CE3Space.some i) else -ce3Radius (CE3Space.some j)
        let X : CE3Idx → CE3Omega → ℝ := fun k ω ↦ c k * ω k
        have hcoord : iIndepFun (fun k (ω : CE3Omega) ↦ ω k) ce3Prob :=
          iIndepFun_infinitePi (P := fun _ : CE3Idx ↦ ce3StepProb)
            (X := fun _ (t : ℝ) ↦ t) (fun _ ↦ measurable_id)
        have hX_indep : iIndepFun X ce3Prob :=
          hcoord.comp (fun k t ↦ c k * t) (fun k ↦ measurable_const.mul measurable_id)
        let s : Finset CE3Idx := {i, j}
        have hi_not : i ∉ ({j} : Finset CE3Idx) := Finset.notMem_singleton.mpr hij
        have hsum_eq : (fun ω : CE3Omega ↦ ∑ k ∈ s, X k ω) =
            fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω := by
          ext ω
          dsimp only [s, X, c, ce3Field]
          rw [Finset.sum_insert hi_not, Finset.sum_singleton]
          simp only [ite_true, hij.symm, ite_false]
          ring
        have hc0 := (isWeaklyCentered_real_iff _ _).mp isWeaklyCentered_ce3BaseRV
        have hmean : ∀ k ∈ s, ∫ ω, X k ω ∂ce3Prob = 0 := fun k _ ↦ by
          dsimp only [X]
          rw [integral_const_mul, (ce3_identDistrib_coord k).integral_eq, hc0.2, mul_zero]
        have hL2 : ∀ k ∈ s, MemLp (X k) 2 ce3Prob := fun k _ ↦
          ((ce3_identDistrib_coord k).memLp_iff.mpr ce3BaseRV_gls_and_two.2.1).const_smul (c k)
        have hpyth := hX_indep.eLpNorm_sum_two_eq hmean hL2
        rw [hsum_eq] at hpyth
        have hX_norm : ∀ k : CE3Idx,
            eLpNorm (X k) 2 ce3Prob = ENNReal.ofReal |c k| * eLpNorm ce3BaseRV 2 ceUnitProb :=
          fun k ↦ by
            have hXk : X k = c k • fun ω : CE3Omega ↦ ω k := rfl
            rw [hXk, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
              (ce3_identDistrib_coord k).eLpNorm_eq]
        have hsq_eq :
            (eLpNorm (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
              2 ce3Prob) ^ (2 : ℝ) =
            (ENNReal.ofReal (ce3Radius (CE3Space.some i)) *
              eLpNorm ce3BaseRV 2 ceUnitProb) ^ (2 : ℝ) +
            (ENNReal.ofReal (ce3Radius (CE3Space.some j)) *
              eLpNorm ce3BaseRV 2 ceUnitProb) ^ (2 : ℝ) := by
          rw [hpyth, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
          dsimp only [s]
          rw [Finset.sum_insert hi_not, Finset.sum_singleton, hX_norm i, hX_norm j]
          have hci : |c i| = ce3Radius (CE3Space.some i) := by
            simp only [c, ite_true, abs_of_nonneg (ce3Radius_nonneg _)]
          have hcj : |c j| = ce3Radius (CE3Space.some j) := by
            simp only [c, hij.symm, ite_false, abs_neg, abs_of_nonneg (ce3Radius_nonneg _)]
          rw [hci, hcj]
        have hsq_ge :
            (ENNReal.ofReal (ce3Dist (CE3Space.some i) (CE3Space.some j)) *
              eLpNorm ce3BaseRV 2 ceUnitProb) ^ (2 : ℝ) ≤
            (eLpNorm (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
              2 ce3Prob) ^ (2 : ℝ) := by
          rw [hsq_eq, ce3Dist_of_ne hxy]
          rcases le_total (ce3Radius (CE3Space.some i)) (ce3Radius (CE3Space.some j)) with
            hle | hle
          · rw [max_eq_right hle]; exact le_add_self
          · rw [max_eq_left hle]; exact le_self_add
        have hL2_ge :
            ENNReal.ofReal (ce3Dist (CE3Space.some i) (CE3Space.some j)) *
              eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ≤
            eLpNorm (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
              (ENNReal.ofReal 2) ce3Prob := by
          have hrpow := ENNReal.rpow_le_rpow hsq_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
          simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hrpow
        have hlow_enn :
            ENNReal.ofReal (ce3BaseLow * ce3Dist (CE3Space.some i) (CE3Space.some j)) ≤
            grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi
              (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω) ce3Prob := by
          have hL2_ne_top : eLpNorm ce3BaseRV (ENNReal.ofReal 2) ceUnitProb ≠ ⊤ := by
            rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
            exact ce3BaseRV_gls_and_two.2.1.eLpNorm_ne_top
          have hterm :
              eLpNorm (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
                (ENNReal.ofReal 2) ce3Prob / ENNReal.ofReal (ce3Psi 2) ≤
              grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi
                (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
                ce3Prob :=
            le_iSup₂_of_le (2 : ℝ) le_rfl (le_iSup
              (f := fun _ : ((2 : ℝ) : EReal) < ((3 : ℝ) : EReal) ↦
                eLpNorm (fun ω ↦ ce3Field (CE3Space.some i) ω - ce3Field (CE3Space.some j) ω)
                  (ENNReal.ofReal 2) ce3Prob / ENNReal.ofReal (ce3Psi 2))
              (EReal.coe_lt_coe_iff.mpr (by norm_num)))
          refine le_trans ?_ hterm
          have hdiv := ENNReal.div_le_div_right hL2_ge (ENNReal.ofReal (ce3Psi 2))
          refine hdiv.trans_eq' ?_
          rw [mul_comm ce3BaseLow, ce3Dist_of_ne hxy]
          have hmax_nn : 0 ≤ max (ce3Radius (CE3Space.some i)) (ce3Radius (CE3Space.some j)) :=
            le_max_of_le_left (ce3Radius_nonneg _)
          rw [ENNReal.ofReal_mul hmax_nn]
          dsimp only [ce3BaseLow]
          rw [ENNReal.ofReal_div_of_pos (ce3Psi_pos (by norm_num)),
            ENNReal.ofReal_toReal hL2_ne_top, mul_div_assoc]
        rw [naturalPseudoDist_def]
        refine (ENNReal.toReal_mono hfin hlow_enn).trans_eq' (ENNReal.toReal_ofReal ?_)
        refine mul_nonneg ce3BaseLow_pos.le ?_
        rw [ce3Dist_of_ne hxy]
        exact le_max_of_le_left (ce3Radius_nonneg _)

private structure CE3NatSpace : Type where
  val : CE3Space
  deriving DecidableEq

private lemma countable_ce3NatSpace : Countable CE3NatSpace := by
  have : Countable CE3Space := countable_ce3Space
  exact Function.Injective.countable (f := CE3NatSpace.val) fun ⟨_⟩ ⟨_⟩ h ↦
    congrArg CE3NatSpace.mk h

@[instance_reducible]
private noncomputable def ce3NatMetricSpace : MetricSpace CE3NatSpace where
  dist x y := naturalPseudoDist ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x.val y.val
  dist_self x := naturalPseudoDist_self ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x.val
  dist_comm x y := naturalPseudoDist_symm ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x.val y.val
  dist_triangle x y z :=
    naturalPseudoDist_triangle ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1)
      (fun w ↦ (ce3Field_gls_eq w).trans_lt ENNReal.ofReal_lt_top) x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    have hlow := (ce3NatDist_bounds x.val y.val).1
    change naturalPseudoDist ce3Prob ce3Field 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) x.val y.val = 0 at h
    rw [h] at hlow
    have h0 : ce3Dist x.val y.val = 0 := by
      have hnn : 0 ≤ ce3Dist x.val y.val := by
        by_cases hxy : x.val = y.val
        · rw [ce3Dist_of_eq hxy]
        · rw [ce3Dist_of_ne hxy]; exact le_max_of_le_left (ce3Radius_nonneg _)
      nlinarith [ce3BaseLow_pos]
    have heq := ce3MetricSpace.eq_of_dist_eq_zero (x := x.val) (y := y.val) h0
    cases x; cases y; exact congrArg CE3NatSpace.mk heq

private noncomputable local instance instCE3NatMetricSpace : MetricSpace CE3NatSpace :=
  ce3NatMetricSpace

private lemma ce3NatMk_lipschitz :
    LipschitzWith (Real.toNNReal (2 * ce3BaseNorm)) CE3NatSpace.mk := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (mul_nonneg zero_le_two ce3BaseNorm_pos.le)]
  exact (ce3NatDist_bounds x y).2

private lemma compactSpace_ce3Nat : CompactSpace CE3NatSpace := by
  have : CompactSpace CE3Space := compactSpace_ce3
  refine ⟨?_⟩
  have himg : CE3NatSpace.mk '' (Set.univ : Set CE3Space) = Set.univ := by
    ext ⟨x⟩; simp
  rw [← himg]
  exact isCompact_univ.image ce3NatMk_lipschitz.continuous

private lemma ce3Nat_coveringNumber_le {ε : ℝ} (hε0 : 0 < ε)
    (hεC₅ : ε ≤ (1 / 2 : ℝ) * ce3BaseNorm) :
    (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set CE3NatSpace) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (2 * ce3BaseNorm) ^ (5 : ℝ) * ε ^ (-5 : ℝ)) := by
  have hc2_pos : 0 < 2 * ce3BaseNorm := mul_pos zero_lt_two ce3BaseNorm_pos
  set ε' : ℝ := ε / (2 * ce3BaseNorm)
  have hε'0 : 0 < ε' := div_pos hε0 hc2_pos
  have hε'1 : ε' ≤ 1 := (div_le_one hc2_pos).mpr (by linarith)
  have hcov_fin : Metric.coveringNumber (Real.toNNReal ε') (Set.univ : Set CE3Space) ≠ ⊤ := by
    intro htop
    have h1 := ce3_coveringNumber_le hε'0 hε'1
    rw [htop, ENat.toENNReal_top, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  obtain ⟨C, _, _, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_fin
  have hC'_cov :
      Metric.IsCover (Real.toNNReal (2 * ce3BaseNorm) * Real.toNNReal ε')
        (Set.univ : Set CE3NatSpace) (CE3NatSpace.mk '' C) := by
    refine Metric.IsCover.image_lipschitz_of_surjective ?_ ce3NatMk_lipschitz
      fun ⟨x⟩ ↦ ⟨x, rfl⟩
    simpa only [Set.preimage_univ] using hC_cov
  have hrad_eq : Real.toNNReal (2 * ce3BaseNorm) * Real.toNNReal ε' = Real.toNNReal ε := by
    ext
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hc2_pos.le, Real.coe_toNNReal _ hε'0.le,
      Real.coe_toNNReal _ hε0.le]
    dsimp only [ε']
    exact mul_div_cancel₀ ε hc2_pos.ne'
  rw [hrad_eq] at hC'_cov
  have hnat_le :
      (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set CE3NatSpace) : ℝ≥0∞) ≤
        (Metric.coveringNumber (Real.toNNReal ε') (Set.univ : Set CE3Space) : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr
      (((hC'_cov.coveringNumber_le_encard (Set.subset_univ _)).trans
        (Set.encard_image_le CE3NatSpace.mk C)).trans_eq hC_card)
  refine hnat_le.trans ((ce3_coveringNumber_le hε'0 hε'1).trans (ENNReal.ofReal_le_ofReal ?_))
  have heq : 2 * ε' ^ (-5 : ℝ) = 2 * (2 * ce3BaseNorm) ^ (5 : ℝ) * ε ^ (-5 : ℝ) := by
    dsimp only [ε']
    rw [Real.div_rpow hε0.le hc2_pos.le, show (-5 : ℝ) = -(5 : ℝ) by rfl,
      Real.rpow_neg hc2_pos.le, div_eq_mul_inv, inv_inv]
    ring
  exact heq.le

/-- For $\beta = 3$, $\gamma = -1/2$, and $V \equiv 1$, there exist a compact countable metric space
$(Z, \rho)$ equipped with the literal natural $G\psi_{-1/2}(3)$ metric
$\rho(z_1, z_2) = \|\eta(z_1) - \eta(z_2)\|_{G\psi_{-1/2}}$, a probability space $(\Omega, \mu)$,
and a measurable separable centered random field $\eta$ on $Z$ satisfying the uniform
$\mathrm{MDT}(3, -1/2, 1)$ condition with $\sup_{z \in Z} \|\eta(z)\|_{G\psi_{-1/2}} = C_5 \in
(0, \infty)$ and finite power entropic integral
$\int_0^{C_5} N(Z, \rho, \varepsilon)^{(\gamma+1)/\beta}\,d\varepsilon < \infty$ with
$(\gamma + 1)/\beta = 1/6$, yet $\mu\{\omega : \forall M \in \mathbb{R}, \exists z \in Z,
|\eta(z, \omega)| > M\} = 1$ and $\eta$ fails almost-sure sample-path continuity. -/
public theorem counterexample_theorem3_1_neg_gamma :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (η : Z → Ω → ℝ) (C₅ : ℝ),
      0 < C₅ ∧
      (∀ z : Z, Measurable (η z)) ∧
      ProbabilityTheory.IsSeparableProcess η μ ∧
      (∀ z : Z, IsWeaklyCentered μ (η z)) ∧
      (∀ z : Z, HasMDT μ (η z) 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1)) ∧
      (∀ z : Z, grandLebesgueIntervalENorm ((3 : ℝ) : EReal)
        (naturalGenFun 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1)) (η z) μ ≤ ENNReal.ofReal C₅) ∧
      (∃ z₀ : Z, grandLebesgueIntervalENorm ((3 : ℝ) : EReal)
        (naturalGenFun 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1)) (η z₀) μ = ENNReal.ofReal C₅) ∧
      (∀ z₁ z₂ : Z, dist z₁ z₂ =
        naturalPseudoDist μ η 3 (-(1 / 2 : ℝ)) (fun _ ↦ 1) z₁ z₂) ∧
      metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((-(1 / 2 : ℝ) + 1) / 3) < ⊤ ∧
      μ {ω | ∀ M : ℝ, ∃ z : Z, M < |η z ω|} = 1 ∧
      ¬ (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) := by
  have : CompactSpace CE3NatSpace := compactSpace_ce3Nat
  have : Countable CE3Space := countable_ce3Space
  have : Countable CE3NatSpace := countable_ce3NatSpace
  have : IsProbabilityMeasure ce3StepProb := isProbabilityMeasure_ce3StepProb
  have : IsProbabilityMeasure ce3Prob := isProbabilityMeasure_ce3Prob
  let η : CE3NatSpace → CE3Omega → ℝ := fun z ω ↦ ce3Field z.val ω
  set C₅ : ℝ := (1 / 2 : ℝ) * ce3BaseNorm
  have hC₅_pos : 0 < C₅ := mul_pos (by norm_num) ce3BaseNorm_pos
  have hη_meas : ∀ z : CE3NatSpace, Measurable (η z) := fun z ↦ by
    cases z with
    | mk v =>
      cases v with
      | none => simp only [η, ce3Field]; exact measurable_const
      | some i => exact measurable_const.mul (measurable_pi_apply i)
  have hη_unbdd : ce3Prob {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3NatSpace, M < |η z ω|} = 1 := by
    have heq : {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3NatSpace, M < |η z ω|} =
        {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3Space, M < |ce3Field z ω|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      constructor
      · intro h M; obtain ⟨z, hz⟩ := h M; exact ⟨z.val, hz⟩
      · intro h M; obtain ⟨z, hz⟩ := h M; exact ⟨⟨z⟩, hz⟩
    rw [heq, ← prob_compl_eq_zero_iff]
    · have hcompl : {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3Space, M < |ce3Field z ω|}ᶜ =
          ⋃ m : ℕ, {ω : CE3Omega | ∀ z : CE3Space, |ce3Field z ω| ≤ (m : ℝ)} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_lt,
          Set.mem_iUnion]
        constructor
        · rintro ⟨M, hM⟩
          obtain ⟨m, hm⟩ := exists_nat_ge M
          exact ⟨m, fun z ↦ (hM z).trans hm⟩
        · rintro ⟨m, hm⟩
          exact ⟨(m : ℝ), hm⟩
      rw [hcompl]
      exact measure_iUnion_null fun m ↦ ce3_ae_unbounded_above (m : ℝ)
    · have hmeas_eq : {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3Space, M < |ce3Field z ω|} =
          ⋂ m : ℕ, ⋃ z : CE3Space, {ω : CE3Omega | (m : ℝ) < |ce3Field z ω|} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro h m; exact h (m : ℝ)
        · intro h M
          obtain ⟨m, hm⟩ := exists_nat_ge M
          obtain ⟨z, hz⟩ := h m
          exact ⟨z, lt_of_le_of_lt hm hz⟩
      rw [hmeas_eq]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun z ↦ ?_
      refine measurableSet_lt measurable_const ?_
      cases z with
      | none => simp only [ce3Field]; exact measurable_const
      | some i => exact (measurable_const.mul (measurable_pi_apply i)).norm
  refine ⟨CE3NatSpace, instCE3NatMetricSpace, compactSpace_ce3Nat, CE3Omega, inferInstance,
    ce3Prob, isProbabilityMeasure_ce3Prob, η, C₅, hC₅_pos, hη_meas, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hη_unbdd, ?_⟩
  · refine ⟨Set.univ, Set.countable_univ, dense_univ, ae_of_all _ fun ω z U hU ↦ ?_⟩
    exact subset_closure ⟨z, ⟨Set.mem_univ z, mem_of_mem_nhds hU⟩, rfl⟩
  · intro z
    cases z with
    | mk v =>
      cases v with
      | none =>
        rw [isWeaklyCentered_real_iff]
        exact ⟨integrable_zero _ _ _, by simp [η, ce3Field]⟩
      | some i =>
        rw [isWeaklyCentered_real_iff]
        have hid := ce3_identDistrib_coord i
        have hc0 := (isWeaklyCentered_real_iff _ _).mp isWeaklyCentered_ce3BaseRV
        have hint_i : Integrable (fun ω : CE3Omega ↦ ω i) ce3Prob := hid.integrable_iff.mpr hc0.1
        refine ⟨hint_i.const_mul _, ?_⟩
        dsimp only [η, ce3Field]
        rw [integral_const_mul, hid.integral_eq]
        change ce3Radius (CE3Space.some i) * ∫ ω, ce3BaseRV ω ∂ceUnitProb = 0
        rw [hc0.2, mul_zero]
  · intro z
    refine ⟨by norm_num, Asymptotics.isSlowlyVarying_const zero_lt_one, continuousOn_const,
      fun _ _ ↦ zero_lt_one, fun u hu ↦ ?_⟩
    cases z with
    | mk v =>
      cases v with
      | none =>
        have h0 : tailProb ce3Prob (η ⟨CE3Space.none⟩) u = 0 := by
          rw [tailProb_def, Measure.real]
          change (ce3Prob {ω | u < ‖(0 : ℝ)‖}).toReal = 0
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
          simp [not_lt_of_ge hu_pos.le]
        rw [h0]
        exact mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hu).le _)
          (Real.rpow_nonneg (by
            have : 1 ≤ Real.log u := by
              simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
            linarith) _)) zero_le_one
      | some i =>
        set r : ℝ := ce3Radius (CE3Space.some i)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
        have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (neg_nonpos.mpr (Nat.cast_nonneg _))
        have hur_ge : Real.exp 1 ≤ u / r :=
          hu.trans ((le_div_iff₀ hr_pos).mpr (mul_le_of_le_one_right
            (lt_of_lt_of_le (Real.exp_pos 1) hu).le hr_le1))
        have hid := ce3_identDistrib_coord i
        have hsmul :
            tailProb ce3Prob (η ⟨CE3Space.some i⟩) u =
              tailProb ceUnitProb ce3BaseRV (u / r) := by
          have h1 := tailProb_const_smul ce3Prob (fun ω : CE3Omega ↦ ω i) hr_pos.ne' u
          rw [abs_of_pos hr_pos] at h1
          rw [show η ⟨CE3Space.some i⟩ = fun ω : CE3Omega ↦ r • ω i from rfl, h1,
            tailProb_def, tailProb_def, Measure.real, Measure.real]
          congr 1
          rw [show {ω : CE3Omega | u / r < ‖ω i‖} = (fun ω : CE3Omega ↦ ω i) ⁻¹'
              {x : ℝ | u / r < ‖x‖} from rfl,
            show {ω : ℝ | u / r < ‖ce3BaseRV ω‖} =
              ce3BaseRV ⁻¹' {x : ℝ | u / r < ‖x‖} from rfl,
            ← Measure.map_apply (measurable_pi_apply i)
              (measurableSet_lt measurable_const measurable_norm),
            ← Measure.map_apply measurable_ce3BaseRV
              (measurableSet_lt measurable_const measurable_norm),
            hid.map_eq]
        rw [hsmul]
        change tailProb ceUnitProb (symmQuantileRV ce3Tail) (u / r) ≤ _
        rw [tailProb_symmQuantileRV ce3Tail_continuousOn ce3Tail_strictAntiOn
          (fun _ h ↦ ce3Tail_pos h) ce3Tail_top_lt_one tendsto_ce3Tail_atTop hur_ge,
          ce3Tail, mul_one]
        have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
        have hlog1 : 1 ≤ Real.log u := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
        have h1 : (u / r) ^ (-3 : ℝ) ≤ u ^ (-3 : ℝ) := by
          rw [Real.div_rpow hupos.le hr_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
          have hr_inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le1
          have hr_pow : 1 ≤ r ^ (-3 : ℝ) := by
            rw [← neg_neg (-3 : ℝ), Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le]
            exact Real.one_le_rpow hr_inv (by norm_num)
          exact le_mul_of_one_le_right (Real.rpow_nonneg hupos.le _) hr_pow
        have h2 : (Real.log (u / r)) ^ (-(1 / 2 : ℝ)) ≤ (Real.log u) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlog1)
            (Real.log_le_log hupos ((le_div_iff₀ hr_pos).mpr
              (mul_le_of_le_one_right hupos.le hr_le1))) (by norm_num)
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (by
          have := Real.log_le_log hupos ((le_div_iff₀ hr_pos).mpr
            (mul_le_of_le_one_right hupos.le hr_le1))
          linarith) _) (Real.rpow_nonneg hupos.le _)
  · intro z
    change grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi (ce3Field z.val) ce3Prob ≤
      ENNReal.ofReal C₅
    rw [ce3Field_gls_eq z.val]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (ce3Radius_le_half z.val) ce3BaseNorm_pos.le)
  · refine ⟨⟨CE3Space.some ⟨0, ⟨0, by positivity⟩⟩⟩, ?_⟩
    change grandLebesgueIntervalENorm ((3 : ℝ) : EReal) ce3Psi
      (ce3Field (CE3Space.some ⟨0, ⟨0, by positivity⟩⟩)) ce3Prob = ENNReal.ofReal C₅
    rw [ce3Field_gls_eq]
    have hr0 : ce3Radius (CE3Space.some ⟨0, ⟨0, by positivity⟩⟩) = 1 / 2 := by
      dsimp only [ce3Radius]; norm_num
    rw [hr0]
  · intro z₁ z₂; rfl
  · rw [metricEntropyExpIntegral_def]
    have hexp : (-(1 / 2 : ℝ) + 1) / 3 = 1 / 6 := by norm_num
    rw [hexp]
    have hbn_pos : 0 < ce3BaseNorm := ce3BaseNorm_pos
    have hcoef_nn : 0 ≤ 2 * (2 * ce3BaseNorm) ^ (5 : ℝ) := by positivity
    set K : ℝ := (2 * (2 * ce3BaseNorm) ^ (5 : ℝ)) ^ (1 / 6 : ℝ)
    have hK_nn : 0 ≤ K := Real.rpow_nonneg hcoef_nn _
    have hle : ∫⁻ ε in Set.Ioc (0 : ℝ) C₅,
        (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set CE3NatSpace) : ℝ≥0∞) ^
          (1 / 6 : ℝ) ≤
        ∫⁻ ε in Set.Ioc (0 : ℝ) C₅, ENNReal.ofReal K * ENNReal.ofReal (ε ^ (-(5 / 6 : ℝ))) := by
      refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ?_
      refine (ENNReal.rpow_le_rpow (ce3Nat_coveringNumber_le hε.1 hε.2)
        (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hcoef_nn (Real.rpow_nonneg hε.1.le _))
          (by norm_num),
        Real.mul_rpow hcoef_nn (Real.rpow_nonneg hε.1.le _),
        ← Real.rpow_mul hε.1.le, ENNReal.ofReal_mul hK_nn]
      congr 2; ring
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hint := intervalIntegral.intervalIntegrable_rpow' (r := -(5 / 6 : ℝ)) (by norm_num)
      (a := 0) (b := C₅)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hC₅_pos.le] at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ε hε ↦ Real.rpow_nonneg hε.1.le _)]
    exact ENNReal.ofReal_lt_top
  · intro hcont
    have hae_unbdd : ∀ᵐ ω ∂ce3Prob, ∀ M : ℝ, ∃ z : CE3NatSpace, M < |η z ω| := by
      rw [ae_iff]
      have hmeas_unbdd :
          MeasurableSet {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3NatSpace, M < |η z ω|} := by
        have hmeas_eq : {ω : CE3Omega | ∀ M : ℝ, ∃ z : CE3NatSpace, M < |η z ω|} =
            ⋂ m : ℕ, ⋃ z : CE3NatSpace, {ω : CE3Omega | (m : ℝ) < |η z ω|} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
          constructor
          · intro h m; exact h (m : ℝ)
          · intro h M
            obtain ⟨m, hm⟩ := exists_nat_ge M
            obtain ⟨z, hz⟩ := h m
            exact ⟨z, lt_of_le_of_lt hm hz⟩
        rw [hmeas_eq]
        exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun z ↦
          measurableSet_lt measurable_const (hη_meas z).norm
      have h1 := prob_compl_eq_zero_iff hmeas_unbdd |>.mpr hη_unbdd
      simpa only [Set.compl_ofPred] using h1
    obtain ⟨ω₀, hcont₀, hunbdd₀⟩ := (hcont.and hae_unbdd).exists
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hcont₀.abs.continuousOn
    obtain ⟨z, hz⟩ := hunbdd₀ M
    exact not_lt_of_ge (hM ⟨z, Set.mem_univ z, rfl⟩) hz

end RandomFieldCounterexample

section NonVacuityWitness

/-- On $Z = [0, 1]$ with $\beta = 3$, $\gamma = 1$, $V \equiv 1$, and a Rademacher random variable
$\varepsilon$, the random field $\eta(z, \omega) = z \varepsilon(\omega)$ is non-zero, separable,
weakly centered, satisfies the uniform $\mathrm{MDT}(3, 1, 1)$ condition, obeys the Lipschitz
natural-distance bound $\rho(z_1, z_2) \le |z_1 - z_2|$, and has finite entropic integral
$\int_0^1 N([0, 1], \varepsilon)^{2/3}\,d\varepsilon < \infty$. -/
public theorem exists_nontrivial_theorem3_1_witness :
    let Z := Set.Icc (0 : ℝ) 1
    let μ := TauCeti.Probability.rademacherMeasure
    let η : Z → ℝ → ℝ := fun z ω ↦ (z : ℝ) * ω
    IsProbabilityMeasure μ ∧
      (∃ z : Z, η z ≠ 0) ∧
      ProbabilityTheory.IsSeparableProcess η μ ∧
      (∀ z : Z, IsWeaklyCentered μ (η z)) ∧
      (∀ z : Z, HasMDT μ (η z) 3 1 (fun _ ↦ 1)) ∧
      (∀ z₁ z₂ : Z, naturalPseudoDist μ η 3 1 (fun _ ↦ 1) z₁ z₂ ≤ dist z₁ z₂) ∧
      metricEntropyExpIntegral (Set.univ : Set Z) 1 ((1 + 1) / 3) < ⊤ := by
  let Z := Set.Icc (0 : ℝ) 1
  let μ := TauCeti.Probability.rademacherMeasure
  let η : Z → ℝ → ℝ := fun z ω ↦ (z : ℝ) * ω
  refine ⟨inferInstance, ⟨⟨1, zero_le_one, le_rfl⟩, fun h ↦ by simpa using congr_fun h 1⟩,
    ProbabilityTheory.isSeparableProcess_of_ae_continuous
      (ae_of_all _ fun ω ↦ continuous_subtype_val.mul continuous_const),
    fun z ↦ (isWeaklyCentered_real_iff μ (η z)).mpr
      ⟨TauCeti.Probability.integrable_rademacherMeasure _, by
        dsimp only [η, μ]
        rw [integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]⟩,
    fun z ↦ ⟨by norm_num, Asymptotics.isSlowlyVarying_const zero_lt_one, continuousOn_const,
      fun _ _ ↦ zero_lt_one, fun u hu ↦ ?_⟩,
    fun z₁ z₂ ↦ ?_, ?_⟩
  · have hu1 : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hu
    have hsub : {ω : ℝ | u < ‖η z ω‖} ⊆ ({(-1 : ℝ), 1})ᶜ := by
      intro ω hω hmem
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hω hmem
      rw [abs_mul] at hω
      have hz1 : |(z : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [z.2.1], z.2.2⟩
      rcases hmem with rfl | rfl <;> norm_num at hω <;> linarith
    have hzero : μ {ω : ℝ | u < ‖η z ω‖} = 0 :=
      le_antisymm ((measure_mono hsub).trans (by
        rw [show μ = TauCeti.Probability.rademacherMeasure from rfl,
          TauCeti.Probability.rademacherMeasure_eq]
        simp)) bot_le
    rw [tailProb_def, Measure.real, hzero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hu1).le _)
      (Real.rpow_nonneg (Real.log_nonneg hu1.le) _)) zero_le_one
  · rw [naturalPseudoDist_def]
    have hle_enn : grandLebesgueIntervalENorm ((3 : ℝ) : EReal)
        (naturalGenFun 3 1 (fun _ ↦ 1)) (fun ω ↦ η z₁ ω - η z₂ ω) μ ≤
        ENNReal.ofReal (dist z₁ z₂) := by
      rw [grandLebesgueIntervalENorm_def]
      refine iSup₂_le fun p hp2 ↦ iSup_le fun hp3 ↦ ?_
      have hp3' : p < 3 := EReal.coe_lt_coe_iff.mp hp3
      have hp_pos : 0 < p := by linarith
      have hdiff : (fun ω : ℝ ↦ η z₁ ω - η z₂ ω) =
          ((z₁ : ℝ) - (z₂ : ℝ)) • (id : ℝ → ℝ) := by
        ext ω; dsimp only [η, Pi.smul_apply, id_eq, smul_eq_mul]; ring
      rw [hdiff, MeasureTheory.eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      have hrad_norm : eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) μ = 1 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
            ENNReal.ofReal_ne_top measurable_id.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le]
        have hlint : ∫⁻ ω : ℝ, ‖(id : ℝ → ℝ) ω‖ₑ ^ p ∂μ = 1 := by
          dsimp only [μ]
          rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
            lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
          simp only [id_eq, Real.eNorm_eq_ofReal_abs, abs_neg, abs_one, ENNReal.ofReal_one,
            ENNReal.one_rpow, one_div, ENNReal.smul_def, smul_eq_mul, mul_one]
          rw [← two_mul, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
            ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
        rw [hlint, ENNReal.one_rpow]
      have hψ_ge1 : 1 ≤ naturalGenFun 3 1 (fun _ ↦ 1) p := by
        rw [naturalGenFun_def, thetaProfile_of_gt_neg_one (by norm_num : (-1 : ℝ) < 1), mul_one]
        have hbp_pos : 0 < 3 - p := sub_pos.mpr hp3'
        have hbp_le1 : 3 - p ≤ 1 := by linarith
        have hθ_ge1 : 1 ≤ (3 - p) ^ (-(1 : ℝ) - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbp_pos hbp_le1 (by norm_num)
        exact Real.one_le_rpow hθ_ge1 (one_div_nonneg.mpr hp_pos.le)
      rw [hrad_norm, mul_one, Subtype.dist_eq, Real.dist_eq]
      exact ENNReal.div_le_of_le_mul (by
        calc ENNReal.ofReal |(z₁ : ℝ) - (z₂ : ℝ)|
            = ENNReal.ofReal |(z₁ : ℝ) - (z₂ : ℝ)| * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal |(z₁ : ℝ) - (z₂ : ℝ)| *
                ENNReal.ofReal (naturalGenFun 3 1 (fun _ ↦ 1) p) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hψ_ge1)
                zero_le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal dist_nonneg)
  · rw [metricEntropyExpIntegral_def]
    have hexp : ((1 : ℝ) + 1) / 3 = 2 / 3 := by norm_num
    rw [hexp]
    have hle : ∫⁻ ε in Set.Ioc (0 : ℝ) 1,
        (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ^ (2 / 3 : ℝ) ≤
        ∫⁻ ε in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (2 ^ (2 / 3 : ℝ)) * ENNReal.ofReal (ε ^ (-(2 / 3 : ℝ))) := by
      refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ?_
      have hiso : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) =
          Metric.coveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1) := by
        simpa [Z, Set.Icc_def] using
          (Isometry.coveringNumber_image (ε := Real.toNNReal ε)
            isometry_subtype_coe (A := (Set.univ : Set Z))).symm
      have hcov_ball := TauCeti.coveringNumber_le_of_subset_closedBall
        (x := (1 / 2 : ℝ)) (r := (1 / 2 : ℝ≥0)) (ε := Real.toNNReal ε)
        (Real.toNNReal_pos.mpr hε.1).ne'
        (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) ↦ by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          push_cast
          constructor <;> linarith [hx.1, hx.2])
      rw [← hiso, Module.finrank_self, pow_one] at hcov_ball
      have hhalf : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul]
        norm_cast; norm_num
      have hε_le1 : (Real.toNNReal ε : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast (Real.toNNReal_le_iff_le_coe.mpr hε.2)
      have h1_le_inv : (1 : ℝ≥0∞) ≤ 1 / (Real.toNNReal ε : ℝ≥0∞) := by
        rw [one_div, ENNReal.le_inv_iff_mul_le]
        simpa using hε_le1
      have hbound : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ≤
          ENNReal.ofReal (2 / ε) := by
        refine hcov_ball.trans ?_
        rw [hhalf]
        calc 1 + 1 / (Real.toNNReal ε : ℝ≥0∞)
            ≤ 1 / (Real.toNNReal ε : ℝ≥0∞) + 1 / (Real.toNNReal ε : ℝ≥0∞) :=
              add_le_add h1_le_inv le_rfl
          _ = (2 : ℝ≥0∞) / (Real.toNNReal ε : ℝ≥0∞) := by
              rw [← two_mul, mul_one_div]
          _ = ENNReal.ofReal (2 / ε) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                show (Real.toNNReal ε : ℝ≥0∞) = ENNReal.ofReal ε from rfl,
                ENNReal.ofReal_div_of_pos hε.1]
      refine (ENNReal.rpow_le_rpow hbound (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_two hε.1.le) (by norm_num),
        div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hε.1.le),
        Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hint := intervalIntegral.intervalIntegrable_rpow' (r := -(2 / 3 : ℝ)) (by norm_num)
      (a := 0) (b := 1)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ε hε ↦ Real.rpow_nonneg hε.1.le _)]
    exact ENNReal.ofReal_lt_top

end NonVacuityWitness

end Papers.arxiv_2110_03429
