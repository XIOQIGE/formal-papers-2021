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

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_08825.Defs
public import Papers.arxiv_2109_08825.QueueingAoI

import PaperLib.Probability.Renewal.Reward.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Excursion.MarkovChain

/-!
# Renewal-Reward Analysis of Conditional Average and Peak AoI (Lemma 1)

Formalizes Appendix A (`apn:Cndt_AoI`) and Lemma 1 (`lma:Cndt_AoI`) of `arXiv:2109.08825v1`
(Yang, Arafa, Quek, Poor) for a discrete-time Geo/Geo/1/2 LCFS-R link: moments and comparison
identities for `M ~ Geom_1(xi)` and `N ~ Geom_1(p * mu)`, excursion decomposition via
`TauCeti.Probability.pathLaw_excursionProcess_eq_infinitePi`, Tonelli/drift excursion
expectations, and renewal-reward convergence for `timeAvgAoI` and `peakAoI` from any initial
state `s₀`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `integral_of_hasLaw_geomOne`, `integral_sq_of_hasLaw_geomOne`,
  `probReal_le_of_indepFun_geomOne`, `hasLaw_min_of_indepFun_geomOne`,
  `integral_min_of_indepFun_geomOne`, `integral_mul_indicator_le_of_indepFun_geomOne`,
  `lcfspr_avg_formula_eq_condAvgAoIFormula`, `lcfspr_peak_formula_eq_condPeakAoIFormula`.
* `ae_timeAvgAoI_eq_condAvgAoIFormula`, `integral_timeAvgAoI_eq_condAvgAoIFormula`,
  `ae_peakAoI_eq_condPeakAoIFormula`, `integral_peakAoI_eq_condPeakAoIFormula`.

## Source correspondence & errata

`AoI_RAN_TWC_v3.tex`: Lemma 1 (lines 344–352), Appendix A
(lines 854–903). Appendix A (lines 880, 898) omits `p` in `P(N ≤ M)` and an intermediate
denominator of `E[N * 1_{N ≤ M}]`; we use exact `p * mu`, matching Lemma 1 verbatim.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2109_08825

/-! ### Appendix A: Intermediate geometric identities and LCFS-PR algebra -/

private lemma unitInterval_ne_zero_of_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (⟨x, hx0.le, hx1⟩ : unitInterval) ≠ 0 := fun h ↦ absurd (congrArg Subtype.val h) hx0.ne'

private lemma integrable_succ_geometricMeasure (r : unitInterval) :
    Integrable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (geometricMeasure r) :=
  (integrable_cast_geometricMeasure.add (integrable_const (1 : ℝ))).congr
    (Eventually.of_forall fun k ↦ by simp [Nat.cast_add, Nat.cast_one])

private lemma integrable_succ_sq_geometricMeasure (r : unitInterval) :
    Integrable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2) (geometricMeasure r) := by
  by_cases hr : r = 0
  · subst hr; rw [geometricMeasure_zero]; exact integrable_dirac (by simp)
  · rw [integrable_geometricMeasure_iff hr]
    have hr0 : 0 < (r : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr)
    have hn : ‖1 - (r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr r.2.2)]; linarith
    refine (((summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_left (r : ℝ)).add
      (((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (2 * (r : ℝ))).add
        ((summable_pow_mul_geometric_of_norm_lt_one 0 hn).mul_left (r : ℝ)))).congr fun k ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)]
      simp only [Nat.cast_add, Nat.cast_one, pow_zero, pow_one, one_mul]; ring

private lemma integral_succ_geometricMeasure {r : unitInterval} (hr : r ≠ 0) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂geometricMeasure r = 1 / (r : ℝ) := by
  have hrpos : (r : ℝ) ≠ 0 := (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr)).ne'
  have hcast : ∫ k : ℕ, (k : ℝ) ∂geometricMeasure r = (1 - (r : ℝ)) / (r : ℝ) := by
    simpa using (integral_map (μ := geometricMeasure r)
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
      aestronglyMeasurable_id).symm.trans integral_id_map_cast_geometricMeasure
  rw [show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 1 by ext k; simp,
    integral_add integrable_cast_geometricMeasure (integrable_const (1 : ℝ)), hcast,
    integral_const, probReal_univ, smul_eq_mul, mul_one]; field_simp [hrpos]; ring

private lemma integral_succ_sq_geometricMeasure {r : unitInterval} (hr : r ≠ 0) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 ∂geometricMeasure r = (2 - (r : ℝ)) / (r : ℝ) ^ 2 := by
  have hr0 : 0 < (r : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr)
  have hn : ‖1 - (r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr r.2.2)]; linarith
  have hs0 : Summable fun k : ℕ ↦ (r : ℝ) * (1 - (r : ℝ)) ^ k :=
    ((summable_pow_mul_geometric_of_norm_lt_one 0 hn).mul_left (r : ℝ)).congr fun k ↦ by simp
  have hs1 : Summable fun k : ℕ ↦ 2 * (r : ℝ) * ((k : ℝ) * (1 - (r : ℝ)) ^ k) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (2 * (r : ℝ))).congr
      fun k ↦ by simp
  have hs2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_left (r : ℝ)
  rw [integral_geometricMeasure hr, show (fun k : ℕ ↦
      ((1 - (r : ℝ)) ^ k * (r : ℝ)) • (((k + 1 : ℕ) : ℝ) ^ 2)) = fun k : ℕ ↦
        (r : ℝ) * ((k : ℝ) ^ 2 * (1 - (r : ℝ)) ^ k) +
        (2 * (r : ℝ) * ((k : ℝ) * (1 - (r : ℝ)) ^ k) + (r : ℝ) * (1 - (r : ℝ)) ^ k) by
        ext k; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring,
    hs2.tsum_add (hs1.add hs0), hs1.tsum_add hs0, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_sq_mul_geometric_of_norm_lt_one hn, tsum_coe_mul_geometric_of_norm_lt_one hn,
    tsum_geometric_of_lt_one (sub_nonneg.mpr r.2.2) (by linarith)]
  field_simp [hr0.ne', show (1 : ℝ) - (1 - (r : ℝ)) ≠ 0 by linarith]; ring

/-- Mean `E[M] = 1 / xi` of a 1-indexed geometric random variable `M ~ Geom_1(xi)`. -/
theorem integral_of_hasLaw_geomOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℕ} {xi : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P) :
    ∫ ω, (M ω : ℝ) ∂P = 1 / xi := by
  rw [show (fun ω ↦ (M ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ M from rfl, hM.integral_comp
    Measurable.of_discrete.aestronglyMeasurable, integral_map (Measurable.of_discrete :
      Measurable fun k : ℕ ↦ k + 1).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simpa using integral_succ_geometricMeasure (unitInterval_ne_zero_of_pos hxi0 hxi1)

/-- Second moment `E[M^2] = (2 - xi) / xi^2` of a 1-indexed geometric random variable
`M ~ Geom_1(xi)`. -/
theorem integral_sq_of_hasLaw_geomOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℕ} {xi : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P) :
    ∫ ω, (M ω : ℝ) ^ 2 ∂P = (2 - xi) / xi ^ 2 := by
  rw [show (fun ω ↦ (M ω : ℝ) ^ 2) = (fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ M from rfl, hM.integral_comp
    Measurable.of_discrete.aestronglyMeasurable, integral_map (Measurable.of_discrete :
      Measurable fun k : ℕ ↦ k + 1).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simpa using integral_succ_sq_geometricMeasure (unitInterval_ne_zero_of_pos hxi0 hxi1)

private lemma hasLaw_pair_of_indepFun_geomOne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : Ω → ℕ} {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hInd : IndepFun M N P)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P)
    (hN : HasLaw N ((geometricMeasure ⟨q, hq0.le, hq1⟩).map (· + 1)) P) :
    HasLaw (fun ω ↦ (M ω, N ω)) (((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).prod
      (geometricMeasure ⟨q, hq0.le, hq1⟩)).map (fun p ↦ (p.1 + 1, p.2 + 1))) P := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  refine ⟨hM.aemeasurable.prodMk hN.aemeasurable, ?_⟩
  rw [hInd.map_prod_eq_prod_map_map hM.aemeasurable hN.aemeasurable, hM.map_eq, hN.map_eq,
    Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]; rfl

/-- Exact comparison probability `P(N ≤ M) = (p * mu) / (1 - (1 - p * mu) * (1 - xi))` for
independent `M ~ Geom_1(xi)` and `N ~ Geom_1(p * mu)`. -/
theorem probReal_le_of_indepFun_geomOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → ℕ} {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu)
    (hpmu : p * mu ≤ 1) (hInd : IndepFun M N P)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P)
    (hN : HasLaw N ((geometricMeasure ⟨p * mu, (mul_pos hp0 hmu0).le, hpmu⟩).map (· + 1)) P) :
    P.real {ω | N ω ≤ M ω} = (p * mu) / (1 - (1 - p * mu) * (1 - xi)) := by
  set q := p * mu; have hq0 : 0 < q := mul_pos hp0 hmu0
  let uxi : unitInterval := ⟨xi, hxi0.le, hxi1⟩; let uq : unitInterval := ⟨q, hq0.le, hpmu⟩
  have hpair := hasLaw_pair_of_indepFun_geomOne hxi0 hxi1 hq0 hpmu hInd hM hN
  have hset : P.real {ω | N ω ≤ M ω} =
      ((geometricMeasure uxi).prod (geometricMeasure uq)).real {p : ℕ × ℕ | p.2 ≤ p.1} := by
    rw [show {ω | N ω ≤ M ω} = (fun ω ↦ (M ω, N ω)) ⁻¹' {p : ℕ × ℕ | p.2 ≤ p.1} from rfl,
      Measure.real_def, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable .of_discrete,
      hpair.map_eq, Measure.map_apply .of_discrete .of_discrete]
    congr 2; ext ⟨k, l⟩; simp
  have hsec (k : ℕ) : (geometricMeasure uq) (Prod.mk k ⁻¹' {p : ℕ × ℕ | p.2 ≤ p.1}) =
      ENNReal.ofReal (1 - (1 - q) ^ (k + 1)) := by
    rw [show Prod.mk k ⁻¹' {p : ℕ × ℕ | p.2 ≤ p.1} = {l : ℕ | l ≤ k} from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      geometricMeasure_real_Iic (unitInterval_ne_zero_of_pos hq0 hpmu) k]
  have hnn (k : ℕ) : 0 ≤ 1 - (1 - q) ^ (k + 1) :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hint : Integrable (fun k : ℕ ↦ 1 - (1 - q) ^ (k + 1)) (geometricMeasure uxi) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (hnn k)]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - q) (k + 1)])
  rw [hset, Measure.real_def, Measure.prod_apply MeasurableSet.of_discrete]; simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn),
    integral_geometricMeasure (unitInterval_ne_zero_of_pos hxi0 hxi1)]
  set r := (1 - q) * (1 - xi)
  have h1 := (summable_geometric_of_lt_one (r := 1 - xi) (by linarith) (by linarith)).mul_left xi
  have h2 := (summable_geometric_of_lt_one (r := r) (mul_nonneg (by linarith) (by linarith))
    (by nlinarith)).mul_left (xi * (1 - q))
  rw [show (fun k : ℕ ↦ ((1 - xi) ^ k * xi) • (1 - (1 - q) ^ (k + 1))) =
      fun k ↦ xi * (1 - xi) ^ k - xi * (1 - q) * r ^ k by
        ext k; simp only [smul_eq_mul, r, mul_pow, pow_succ]; ring,
    h1.tsum_sub h2, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith),
    tsum_geometric_of_lt_one (mul_nonneg (by linarith) (by linarith)) (by nlinarith),
    show (1 : ℝ) - (1 - xi) = xi by ring, mul_inv_cancel₀ hxi0.ne']
  dsimp only [r, q]
  have hd : 1 - (1 - p * mu) * (1 - xi) ≠ 0 := by nlinarith
  field_simp [hd]; ring

private lemma geomOne_real_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hX : HasLaw X ((geometricMeasure ⟨r, hr0.le, hr1⟩).map (· + 1)) P) (k : ℕ) :
    P.real {ω | k + 1 ≤ X ω} = (1 - r) ^ k := by
  rw [show {ω | k + 1 ≤ X ω} = X ⁻¹' {m | k + 1 ≤ m} from rfl, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.of_discrete, hX.map_eq,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← Measure.real_def]
  convert geometricMeasure_real_Ici (unitInterval_ne_zero_of_pos hr0 hr1) k using 2; ext i; simp

/-- Minimum of independent `M ~ Geom_1(xi)` and `N ~ Geom_1(p * mu)` has law
`Geom_1(1 - (1 - p * mu) * (1 - xi))`. -/
theorem hasLaw_min_of_indepFun_geomOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → ℕ} {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu)
    (hpmu : p * mu ≤ 1) (hInd : IndepFun M N P)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P)
    (hN : HasLaw N ((geometricMeasure ⟨p * mu, (mul_pos hp0 hmu0).le, hpmu⟩).map (· + 1)) P) :
    HasLaw (fun ω ↦ min (M ω) (N ω))
      ((geometricMeasure ⟨1 - (1 - p * mu) * (1 - xi),
        by nlinarith [mul_pos hp0 hmu0], by nlinarith [mul_pos hp0 hmu0]⟩).map (· + 1)) P := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  set q := p * mu; have hq0 : 0 < q := mul_pos hp0 hmu0
  let ur : unitInterval := ⟨1 - (1 - q) * (1 - xi), by nlinarith, by nlinarith⟩
  have hmin_meas : AEMeasurable (fun ω ↦ min (M ω) (N ω)) P :=
    (Measurable.of_discrete : Measurable fun p : ℕ × ℕ ↦ min p.1 p.2).comp_aemeasurable
      (hM.aemeasurable.prodMk hN.aemeasurable)
  refine ⟨hmin_meas, Measure.ext_of_singleton fun n ↦ ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply_of_aemeasurable hmin_meas (measurableSet_singleton n),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton n)]
  have hge (k : ℕ) : P.real {ω | k + 1 ≤ min (M ω) (N ω)} = ((1 - q) * (1 - xi)) ^ k := by
    have hinter := hInd.measure_inter_preimage_eq_mul {m | k + 1 ≤ m} {m | k + 1 ≤ m}
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    rw [show {ω | k + 1 ≤ min (M ω) (N ω)} = M ⁻¹' {m | k + 1 ≤ m} ∩ N ⁻¹' {m | k + 1 ≤ m} by
        ext ω; simp, Measure.real_def, hinter, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def, show (M ⁻¹' {m | k + 1 ≤ m}) = {ω | k + 1 ≤ M ω} from rfl,
      show (N ⁻¹' {m | k + 1 ≤ m}) = {ω | k + 1 ≤ N ω} from rfl,
      geomOne_real_Ici hxi0 hxi1 hM k, geomOne_real_Ici hq0 hpmu hN k, mul_pow]; ring
  cases n with
  | zero =>
    have hz {X : Ω → ℕ} {r : unitInterval} (hX : HasLaw X ((geometricMeasure r).map (· + 1)) P) :
        P {ω | X ω = 0} = 0 := by
      rw [show {ω | X ω = 0} = X ⁻¹' {0} from rfl, ← Measure.map_apply_of_aemeasurable
        hX.aemeasurable .of_discrete, hX.map_eq, Measure.map_apply .of_discrete .of_discrete,
        show (· + 1) ⁻¹' ({0} : Set ℕ) = ∅ by ext k; simp, measure_empty]
    have hlhs : P ((fun ω ↦ min (M ω) (N ω)) ⁻¹' {0}) = 0 := le_antisymm ((measure_mono
      fun ω hω ↦ by rcases min_eq_iff.mp hω with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h;
        exact Or.inr h]).trans ((measure_union_le {ω | M ω = 0} {ω | N ω = 0}).trans
          (by rw [hz hM, hz hN, add_zero]))) bot_le
    rw [hlhs, show (· + 1) ⁻¹' ({0} : Set ℕ) = ∅ by ext k; simp, measure_empty]
  | succ m =>
    have hdisj : Disjoint {ω | min (M ω) (N ω) = m + 1} {ω | m + 2 ≤ min (M ω) (N ω)} :=
      Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hm2 : NullMeasurableSet {ω | m + 2 ≤ min (M ω) (N ω)} P :=
      hmin_meas.nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {k | m + 2 ≤ k}))
    have hunion : P.real {ω | m + 1 ≤ min (M ω) (N ω)} =
        P.real {ω | min (M ω) (N ω) = m + 1} + P.real {ω | m + 2 ≤ min (M ω) (N ω)} := by
      simp only [Measure.real_def]
      rw [show {ω | m + 1 ≤ min (M ω) (N ω)} = {ω | min (M ω) (N ω) = m + 1} ∪
          {ω | m + 2 ≤ min (M ω) (N ω)} from Set.ext fun ω ↦ by simp; omega,
        measure_union₀ hm2 hdisj.aedisjoint,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [show (fun ω ↦ min (M ω) (N ω)) ⁻¹' {m + 1} = {ω | min (M ω) (N ω) = m + 1} from rfl,
      show (· + 1) ⁻¹' ({m + 1} : Set ℕ) = {m} by ext k; simp, ← Measure.real_def,
      ← Measure.real_def, geometricMeasure_real_singleton
        (unitInterval_ne_zero_of_pos (by nlinarith) (by nlinarith)) m,
      show P.real {ω | min (M ω) (N ω) = m + 1} = ((1 - q) * (1 - xi)) ^ m -
        ((1 - q) * (1 - xi)) ^ (m + 1) by linarith [hge m, hge (m + 1)],
      show (ur : ℝ) = 1 - (1 - q) * (1 - xi) from rfl]; ring

/-- Expectation `E[min M N] = 1 / (1 - (1 - p * mu) * (1 - xi))` for independent
`M ~ Geom_1(xi)` and `N ~ Geom_1(p * mu)`. -/
theorem integral_min_of_indepFun_geomOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → ℕ} {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu)
    (hpmu : p * mu ≤ 1) (hInd : IndepFun M N P)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P)
    (hN : HasLaw N ((geometricMeasure ⟨p * mu, (mul_pos hp0 hmu0).le, hpmu⟩).map (· + 1)) P) :
    ∫ ω, (min (M ω) (N ω) : ℝ) ∂P = 1 / (1 - (1 - p * mu) * (1 - xi)) := by
  have hq0 : 0 < p * mu := mul_pos hp0 hmu0
  simpa only [Nat.cast_min] using integral_of_hasLaw_geomOne (by nlinarith) (by nlinarith)
    (hasLaw_min_of_indepFun_geomOne hxi0 hxi1 hp0 hmu0 hpmu hInd hM hN)

/-- Truncated cross-expectation `E[N * 1_{N ≤ M}] = (p * mu) / (1 - (1 - p * mu) * (1 - xi))^2`
for independent `M ~ Geom_1(xi)` and `N ~ Geom_1(p * mu)`. -/
theorem integral_mul_indicator_le_of_indepFun_geomOne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : Ω → ℕ} {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1) (hInd : IndepFun M N P)
    (hM : HasLaw M ((geometricMeasure ⟨xi, hxi0.le, hxi1⟩).map (· + 1)) P)
    (hN : HasLaw N ((geometricMeasure ⟨p * mu, (mul_pos hp0 hmu0).le, hpmu⟩).map (· + 1)) P) :
    ∫ ω, (if N ω ≤ M ω then (N ω : ℝ) else 0) ∂P =
      (p * mu) / (1 - (1 - p * mu) * (1 - xi)) ^ 2 := by
  set q := p * mu; have hq0 : 0 < q := mul_pos hp0 hmu0
  let uxi : unitInterval := ⟨xi, hxi0.le, hxi1⟩; let uq : unitInterval := ⟨q, hq0.le, hpmu⟩
  have hpair := hasLaw_pair_of_indepFun_geomOne hxi0 hxi1 hq0 hpmu hInd hM hN
  let G : ℕ × ℕ → ℝ := fun p ↦ if p.2 ≤ p.1 then ((p.2 + 1 : ℕ) : ℝ) else 0
  rw [show (fun ω ↦ if N ω ≤ M ω then (N ω : ℝ) else 0) =
      (fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then (p.2 : ℝ) else 0) ∘ fun ω ↦ (M ω, N ω) from rfl,
    hpair.integral_comp Measurable.of_discrete.aestronglyMeasurable,
    integral_map (Measurable.of_discrete : Measurable fun p : ℕ × ℕ ↦
      (p.1 + 1, p.2 + 1)).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    show (fun p : ℕ × ℕ ↦ if p.2 + 1 ≤ p.1 + 1 then ((p.2 + 1 : ℕ) : ℝ) else 0) = G by
      ext ⟨k, l⟩; simp [G]]
  have hG_int : Integrable G ((geometricMeasure uxi).prod (geometricMeasure uq)) :=
    ((integrable_succ_geometricMeasure uq).comp_snd (μ := geometricMeasure uxi)).mono'
      Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun ⟨k, l⟩ ↦ by
        dsimp only [G]; split_ifs <;> [exact (Real.norm_of_nonneg (Nat.cast_nonneg _)).le;
          exact (by rw [norm_zero]; positivity)])
  have hinner (l : ℕ) :
      ∫ k : ℕ, G (k, l) ∂geometricMeasure uxi = ((l + 1 : ℕ) : ℝ) * (1 - xi) ^ l := by
    rw [show (fun k : ℕ ↦ G (k, l)) =
        fun k ↦ ((l + 1 : ℕ) : ℝ) * (({m : ℕ | l ≤ m}).indicator 1 k) by
          ext k; dsimp only [G]; by_cases hk : l ≤ k <;> simp [Set.indicator, hk],
      integral_const_mul, integral_indicator_one MeasurableSet.of_discrete,
      ← geometricMeasure_real_Ici (unitInterval_ne_zero_of_pos hxi0 hxi1) l]
  rw [integral_prod_symm G hG_int]; simp_rw [hinner]
  rw [integral_geometricMeasure (unitInterval_ne_zero_of_pos hq0 hpmu)]
  set r := (1 - q) * (1 - xi); have hr1 : r < 1 := by dsimp [r]; nlinarith
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  have hs1 : Summable fun l : ℕ ↦ q * ((l : ℝ) * r ^ l) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left q).congr fun l ↦ by simp
  have hs0 : Summable fun l : ℕ ↦ q * r ^ l :=
    ((summable_pow_mul_geometric_of_norm_lt_one 0 hn).mul_left q).congr fun l ↦ by simp
  rw [show (fun l : ℕ ↦ ((1 - q) ^ l * q) • (((l + 1 : ℕ) : ℝ) * (1 - xi) ^ l)) =
      fun l : ℕ ↦ q * ((l : ℝ) * r ^ l) + q * r ^ l by
        ext l; simp only [smul_eq_mul, r, mul_pow, Nat.cast_add, Nat.cast_one]; ring,
    hs1.tsum_add hs0, tsum_mul_left, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hn,
    tsum_geometric_of_lt_one (mul_nonneg (by linarith) (by linarith)) hr1]
  dsimp only [r]; field_simp [show 1 - (1 - q) * (1 - xi) ≠ 0 by nlinarith]; ring

/-- Algebraic verification that the LCFS-PR average AoI formula simplifies to
`condAvgAoIFormula xi p mu`. -/
theorem lcfspr_avg_formula_eq_condAvgAoIFormula {xi p mu : ℝ}
    (hxi0 : xi ≠ 0) (hp0 : p ≠ 0) (hmu0 : mu ≠ 0) (hd : 1 - (1 - p * mu) * (1 - xi) ≠ 0) :
    (1 / 2 : ℝ) * (((2 - xi) / xi ^ 2) / (1 / xi)) +
      (1 / (1 - (1 - p * mu) * (1 - xi))) / ((p * mu) / (1 - (1 - p * mu) * (1 - xi))) -
      1 / 2 = condAvgAoIFormula xi p mu := by
  rw [condAvgAoIFormula_apply]; field_simp [hxi0, hp0, hmu0, hd]; ring

/-- Algebraic verification that the LCFS-PR peak AoI formula simplifies to
`condPeakAoIFormula xi p mu`. -/
theorem lcfspr_peak_formula_eq_condPeakAoIFormula {xi p mu : ℝ}
    (hxi0 : xi ≠ 0) (hp0 : p ≠ 0) (hmu0 : mu ≠ 0) (hd : 1 - (1 - p * mu) * (1 - xi) ≠ 0) :
    (1 / xi) / ((p * mu) / (1 - (1 - p * mu) * (1 - xi))) +
      ((p * mu) / (1 - (1 - p * mu) * (1 - xi)) ^ 2) /
        ((p * mu) / (1 - (1 - p * mu) * (1 - xi))) - 1 = condPeakAoIFormula xi p mu := by
  rw [condPeakAoIFormula_apply]; field_simp [hxi0, hp0, hmu0, hd]; ring

/-! ### Prepending the base slot `(true, true)`, recurrence, and excursion law -/

private def baseSlot : Bool × Bool := (true, true)
private def prependBase (y : ℕ → Bool × Bool) : ℕ → Bool × Bool | 0 => baseSlot | n + 1 => y n
@[simp] private lemma prependBase_zero (y : ℕ → Bool × Bool) : prependBase y 0 = baseSlot := rfl
@[simp] private lemma prependBase_succ (y : ℕ → Bool × Bool) (n : ℕ) :
    prependBase y (n + 1) = y n := rfl

private lemma measurable_prependBase : Measurable prependBase :=
  measurable_pi_iff.mpr fun | 0 => measurable_const | n + 1 => measurable_pi_apply n

private lemma slotMeasure_baseSlot {xi q : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    slotMeasure xi q {baseSlot} = ENNReal.ofReal (xi * q) ∧
      slotMeasure xi q {baseSlot}ᶜ = ENNReal.ofReal (1 - xi * q) := by
  have h1 : (slotMeasure xi q).real {baseSlot} = xi * q := by
    simpa [baseSlot] using slotMeasure_real_singleton hxi0 hxi1 hq0 hq1 true true
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def, h1],
    by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      probReal_compl_eq_one_sub (measurableSet_singleton baseSlot), h1]⟩

private lemma hasLaw_prependBase_markovChainLaw (xi q : ℝ) :
    HasLaw prependBase
      (markovChainLaw (Measure.dirac baseSlot) (Kernel.const (Bool × Bool) (slotMeasure xi q)))
      (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  let κ : Kernel (Bool × Bool) (Bool × Bool) := Kernel.const (Bool × Bool) (slotMeasure xi q)
  have hX : ∀ n, AEMeasurable (fun y : ℕ → Bool × Bool ↦ prependBase y n) μ₀ := fun n ↦
    ((measurable_pi_apply n).comp measurable_prependBase).aemeasurable
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (Measure.dirac baseSlot) κ hX).mpr fun n w ↦ ?_
  rw [prefixLaw_singleton_eq_measure hX w]
  by_cases hw0 : w 0 = baseSlot
  · have hpre : {y : ℕ → Bool × Bool | ∀ i : Fin (n + 1), prependBase y i.val = w i} =
        Set.pi (Finset.range n)
          (fun j ↦ if hj : j < n then {w ⟨j + 1, Nat.succ_lt_succ hj⟩} else Set.univ) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      refine ⟨fun hy j hj ↦ by simpa [hj] using hy ⟨j + 1, Nat.succ_lt_succ hj⟩, fun hy i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simp [hw0]
      | succ j => have h := hy j j.isLt; simp only [j.isLt, ↓reduceDIte] at h; exact h
    dsimp only [μ₀]; rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ slotMeasure xi q)
      (fun _ _ ↦ MeasurableSet.of_discrete), ← Fin.prod_univ_eq_prod_range _ n,
      show (Measure.dirac baseSlot) {w 0} = 1 by simp [hw0], one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte, κ, Kernel.const_apply]; rfl
  · rw [show {y : ℕ → Bool × Bool | ∀ i : Fin (n + 1), prependBase y i.val = w i} = ∅ by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hy ↦ hw0 ((hy 0).symm.trans (prependBase_zero y)),
      measure_empty, show (Measure.dirac baseSlot) {w 0} = 0 by simp [Ne.symm hw0], zero_mul]

private lemma measurableSet_limsup_nat {α : Type*} [MeasurableSpace α] (A : ℕ → Set α)
    (hA : ∀ n, MeasurableSet (A n)) : MeasurableSet (limsup A atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact .iInter fun _ ↦ .iUnion fun i ↦ .iUnion fun _ ↦ hA i

private lemma ae_infinite_hit_infinitePi {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q), {t | y t = baseSlot}.Infinite := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  let A : ℕ → Set (ℕ → Bool × Bool) := fun n ↦ {y | y n = baseSlot}
  have hAm (n : ℕ) : MeasurableSet (A n) := (measurable_pi_apply n) (measurableSet_singleton _)
  have hind : iIndepSet A μ₀ := (iIndepSet_iff_meas_biInter hAm).mpr fun s ↦
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ slotMeasure xi q)).measure_inter_preimage_eq_mul s
      (sets := fun _ ↦ {baseSlot}) (fun _ _ ↦ measurableSet_singleton baseSlot)
  have hpos : 0 < slotMeasure xi q {baseSlot} :=
    (slotMeasure_baseSlot hxi0.le hxi1 hq0.le hq1).1 ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hmeas (n : ℕ) : μ₀ (A n) = slotMeasure xi q {baseSlot} := by
    rw [show A n = (fun y : ℕ → Bool × Bool ↦ y n) ⁻¹' {baseSlot} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ slotMeasure xi q) n).map_eq]
  filter_upwards [ae_iff.mpr (by
    rw [prob_compl_eq_one_sub (measurableSet_limsup_nat A hAm), measure_limsup_eq_one hAm hind
      (by simp_rw [hmeas]; exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'), tsub_self] :
      μ₀ (limsup A atTop)ᶜ = 0)] with y hy
  rwa [Filter.mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite] at hy

private lemma ae_infinite_hit_prependBase {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q),
      {n | prependBase y n = baseSlot}.Infinite :=
  (ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hq1).mono fun _ hy ↦
    (hy.image Nat.succ_injective.injOn).mono (by rintro _ ⟨t, ht, rfl⟩; simpa using ht)

private lemma excursion_iid_prependBase {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
    let κ := Kernel.const (Bool × Bool) (slotMeasure xi q)
    let E : ℕ → (ℕ → Bool × Bool) → List (Bool × Bool) :=
      fun k y ↦ excursion (prependBase y) baseSlot k
    (∀ k, Measurable (E k)) ∧ iIndepFun E μ₀ ∧
      (∀ k, IdentDistrib (E k) (E 0) μ₀ μ₀) ∧ (∀ k, μ₀.map (E k) = excursionLaw κ baseSlot) := by
  intro μ₀ κ E
  have hEm (k : ℕ) : Measurable (E k) :=
    (measurable_excursion baseSlot k (measurableSet_singleton _)).comp measurable_prependBase
  have hae_mc : ∀ᵐ x ∂markovChainLaw (Measure.dirac baseSlot) κ,
      {n | x n = baseSlot}.Infinite := by
    have hlaw := hasLaw_prependBase_markovChainLaw xi q; rw [← hlaw.map_eq]
    refine (ae_map_iff hlaw.aemeasurable ?_).mpr (ae_infinite_hit_prependBase hxi0 hxi1 hq0 hq1)
    rw [show {x : ℕ → Bool × Bool | {n | x n = baseSlot}.Infinite} =
        limsup (fun n : ℕ ↦ {x : ℕ → Bool × Bool | x n = baseSlot}) atTop by
      ext x; simp [Filter.mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]]
    exact measurableSet_limsup_nat _ fun n ↦
      (measurableSet_singleton baseSlot).preimage (measurable_pi_apply n)
  have hLaw : HasLaw (fun y k ↦ E k y)
      (Measure.infinitePi fun _ : ℕ ↦ excursionLaw κ baseSlot) μ₀ := by
    refine ⟨AEMeasurable.of_eval fun k ↦ (hEm k).aemeasurable, ?_⟩
    rw [show (fun y k ↦ E k y) =
        (fun x k ↦ excursionProcess (fun n y ↦ y n) baseSlot k x) ∘ prependBase by
        ext y k; simp [E, excursionProcess_apply],
      ← Measure.map_map (Measurable.of_eval fun k ↦ by
        simp_rw [excursionProcess_apply]
        exact measurable_excursion baseSlot k (measurableSet_singleton _))
      measurable_prependBase, (hasLaw_prependBase_markovChainLaw xi q).map_eq]
    simpa [pathLaw_def] using pathLaw_excursionProcess_eq_infinitePi hae_mc
  have hmap (k : ℕ) : μ₀.map (E k) = excursionLaw κ baseSlot := by
    rw [show E k = (fun b : ℕ → List (Bool × Bool) ↦ b k) ∘ (fun y m ↦ E m y) from rfl,
      ← Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr hEm), hLaw.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ excursionLaw κ baseSlot) k).map_eq]
  refine ⟨hEm, ?_, fun k ↦ ⟨(hEm k).aemeasurable, (hEm 0).aemeasurable,
    (hmap k).trans (hmap 0).symm⟩, hmap⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀
      (AEMeasurable.of_eval fun k ↦ (hEm k).aemeasurable),
    show (fun k ↦ μ₀.map (E k)) = fun _ : ℕ ↦ excursionLaw κ baseSlot from funext hmap]
  exact hLaw.map_eq

private def firstHit (y : ℕ → Bool × Bool) : ℕ := visitTime (prependBase y) baseSlot 1 - 1

private lemma measurable_firstHit : Measurable firstHit :=
  (Measurable.of_discrete : Measurable fun n : ℕ ↦ n - 1).comp
    ((measurable_visitTime baseSlot 1 (measurableSet_singleton _)).comp measurable_prependBase)

private lemma visitTime_prependBase_one_of_exists {y : ℕ → Bool × Bool}
    (h : ∃ t, y t = baseSlot) :
    visitTime (prependBase y) baseSlot 1 = firstHit y + 1 ∧ firstHit y = Nat.find h := by
  classical
  set t₀ := Nat.find h
  have hvc : visitCount (prependBase y) baseSlot (t₀ + 1) = 1 := by
    rw [Nat.add_comm t₀ 1, visitCount_add, visitCount_succ_of_eq (prependBase_zero y),
      visitCount_zero, visitCount_eq_zero_of_forall_ne fun i hi ↦ by
        rw [Nat.add_comm 1 i, prependBase_succ]; exact Nat.find_min h hi, add_zero]
  have hvt : visitTime (prependBase y) baseSlot 1 = t₀ + 1 := by
    simpa [hvc] using visitTime_visitCount (show prependBase y (t₀ + 1) = baseSlot from
      Nat.find_spec h)
  exact ⟨by simp [firstHit, hvt], by simp [firstHit, hvt]⟩

private lemma firstHit_eq_iff_of_exists {y : ℕ → Bool × Bool} (h : ∃ t, y t = baseSlot) (n : ℕ) :
    firstHit y = n ↔ (∀ k < n, y k ≠ baseSlot) ∧ y n = baseSlot := by
  classical
  rw [(visitTime_prependBase_one_of_exists h).2]
  exact ⟨fun hn ↦ hn ▸ ⟨fun k hk ↦ Nat.find_min h hk, Nat.find_spec h⟩, fun ⟨hk, hn⟩ ↦
    le_antisymm (Nat.find_le hn) (Nat.not_lt.mp fun hlt ↦ hk _ hlt (Nat.find_spec h))⟩

private lemma le_firstHit_iff_of_exists {y : ℕ → Bool × Bool} (h : ∃ t, y t = baseSlot) (t : ℕ) :
    t ≤ firstHit y ↔ ∀ k < t, y k ≠ baseSlot := by
  classical
  rw [(visitTime_prependBase_one_of_exists h).2]
  exact ⟨fun ht k hk ↦ Nat.find_min h (lt_of_lt_of_le hk ht),
    fun hk ↦ (Nat.le_find_iff h t).mpr hk⟩

private lemma hasLaw_firstHit {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    HasLaw firstHit (geometricMeasure ⟨xi * q, (mul_pos hxi0 hq0).le, by nlinarith⟩)
      (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  refine ⟨measurable_firstHit.aemeasurable, Measure.ext_of_singleton fun n ↦ ?_⟩
  rw [Measure.map_apply measurable_firstHit (measurableSet_singleton n),
    geometricMeasure_singleton (unitInterval_ne_zero_of_pos (mul_pos hxi0 hq0) (by nlinarith)) n]
  have hcongr : μ₀ (firstHit ⁻¹' {n}) =
      μ₀ {y : ℕ → Bool × Bool | (∀ k < n, y k ≠ baseSlot) ∧ y n = baseSlot} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hq1] with y hy
    simpa [Set.preimage, Set.mem_singleton_iff] using firstHit_eq_iff_of_exists hy.nonempty n
  have hpi : {y : ℕ → Bool × Bool | (∀ k < n, y k ≠ baseSlot) ∧ y n = baseSlot} =
      Set.pi (Finset.range (n + 1)) (fun k ↦ if k < n then {baseSlot}ᶜ else {baseSlot}) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ by simpa [hk] using h k (by omega),
      by simpa using h n (by omega)⟩⟩
    by_cases hkn : k < n
    · simpa [hkn] using h1 k hkn
    · simp [show k = n by omega, h2]
  have hs := slotMeasure_baseSlot hxi0.le hxi1 hq0.le hq1
  have hprod : (∏ k ∈ Finset.range n,
      slotMeasure xi q (if k < n then {baseSlot}ᶜ else {baseSlot})) =
      (ENNReal.ofReal (1 - xi * q)) ^ n :=
    (Finset.prod_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk, hs.2] :
      _ = ∏ _k ∈ Finset.range n, ENNReal.ofReal (1 - xi * q)).trans (by simp)
  rw [hcongr, hpi]; dsimp only [μ₀]
  rw [Measure.infinitePi_pi (fun _ : ℕ ↦ slotMeasure xi q) (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_range_succ, hprod, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n), hs.1,
    ← ENNReal.ofReal_pow (by nlinarith), ← ENNReal.ofReal_mul (pow_nonneg (by nlinarith) n)]

/-! ### Deterministic excursion functionals, trajectory invariants, and integrability -/

private def listNextState (s : ℕ × Option ℕ) : List (Bool × Bool) → ℕ × Option ℕ
  | [] => s | (a, b) :: xs => listNextState (lcfsrStep s a b) xs

private lemma listNextState_append (s : ℕ × Option ℕ) (xs ys : List (Bool × Bool)) :
    listNextState s (xs ++ ys) = listNextState (listNextState s xs) ys := by
  induction xs generalizing s with | nil => rfl | cons p xs ih => exact ih _

private def listSum (f : (ℕ × Option ℕ) → Bool × Bool → ℕ)
    (s : ℕ × Option ℕ) : List (Bool × Bool) → ℕ
  | [] => 0 | (a, b) :: xs => f s (a, b) + listSum f (lcfsrStep s a b) xs

private lemma listSum_append (f : (ℕ × Option ℕ) → Bool × Bool → ℕ)
    (s : ℕ × Option ℕ) (xs ys : List (Bool × Bool)) :
    listSum f s (xs ++ ys) = listSum f s xs + listSum f (listNextState s xs) ys := by
  induction xs generalizing s with
  | nil => simp [listSum, listNextState]
  | cons p xs ih => simp only [List.cons_append, listSum, listNextState]; rw [ih, add_assoc]

private lemma listNextState_and_listSum_Ico (f : (ℕ × Option ℕ) → Bool × Bool → ℕ)
    (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) {a b : ℕ} (hab : a ≤ b) :
    listNextState (lcfsrTrajectory arr tx s₀ a) ((List.Ico a b).map fun k ↦ (arr k, tx k)) =
        lcfsrTrajectory arr tx s₀ b ∧
      listSum f (lcfsrTrajectory arr tx s₀ a) ((List.Ico a b).map fun k ↦ (arr k, tx k)) =
        ∑ t ∈ Finset.Ico a b, f (lcfsrTrajectory arr tx s₀ t) (arr t, tx t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp [listNextState, listSum]
  | succ d ih =>
    rcases ih (Nat.le_add_right a d) with ⟨ih1, ih2⟩
    rw [← add_assoc, List.Ico.succ_top (Nat.le_add_right a d), List.map_append,
      List.map_singleton, listNextState_append, listSum_append, ih1, ih2,
      Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    exact ⟨by simp [listNextState, lcfsrTrajectory_succ], by simp [listSum]⟩

private lemma lcfsrStep_max_le (s : ℕ × Option ℕ) (a b : Bool) :
    max (lcfsrStep s a b).1 ((lcfsrStep s a b).2.getD 0) ≤ max s.1 (s.2.getD 0) + 1 := by
  rw [lcfsrStep_def, lcfsrPostArrivalBuffer_apply]
  cases a <;> cases hb : s.2 <;> cases b <;> simp

private lemma listSum_le_quad {f : (ℕ × Option ℕ) → Bool × Bool → ℕ}
    (hf : ∀ s ab, f s ab ≤ max s.1 (s.2.getD 0) + 1) (s : ℕ × Option ℕ)
    (xs : List (Bool × Bool)) :
    listSum f s xs ≤ xs.length * (max s.1 (s.2.getD 0) + xs.length) := by
  induction xs generalizing s with
  | nil => simp [listSum]
  | cons p xs ih =>
    have h2 : listSum f (lcfsrStep s p.1 p.2) xs ≤
        xs.length * (max s.1 (s.2.getD 0) + (xs.length + 1)) :=
      (ih (lcfsrStep s p.1 p.2)).trans (Nat.mul_le_mul_left xs.length (by
        have := lcfsrStep_max_le s p.1 p.2; omega))
    have := hf s p; simp only [listSum, List.length_cons]; nlinarith

private def stepAgeFn (s : ℕ × Option ℕ) (ab : Bool × Bool) : ℕ := (lcfsrStep s ab.1 ab.2).1
private def stepDelivFn (s : ℕ × Option ℕ) (ab : Bool × Bool) : ℕ :=
  if lcfsrPreTxBufferNonempty s.2 ab.1 && ab.2 then 1 else 0
private def stepPeakFn (s : ℕ × Option ℕ) (ab : Bool × Bool) : ℕ :=
  if lcfsrPreTxBufferNonempty s.2 ab.1 && ab.2 then s.1 else 0
private def excLen (e : List (Bool × Bool)) : ℕ := e.length + 1
private def excAgeSum (e : List (Bool × Bool)) : ℝ :=
  (listSum stepAgeFn (1, none) (e ++ [baseSlot]) : ℝ)
private def excDelivCount (e : List (Bool × Bool)) : ℕ :=
  listSum stepDelivFn (1, none) (e ++ [baseSlot])
private def excPeakSum (e : List (Bool × Bool)) : ℝ :=
  (listSum stepPeakFn (1, none) (e ++ [baseSlot]) : ℝ)

private lemma one_le_excDelivCount (e : List (Bool × Bool)) : 1 ≤ excDelivCount e := by
  rw [excDelivCount, listSum_append]; simp [listSum, stepDelivFn, baseSlot]

private lemma lcfsrStep_true_true (s : ℕ × Option ℕ) : lcfsrStep s true true = (1, none) := by
  rw [lcfsrStep_def, lcfsrPostArrivalBuffer_apply]; simp

private lemma excQuad_le (f : ℕ × Option ℕ → Bool × Bool → ℕ)
    (hf : ∀ s ab, f s ab ≤ max s.1 (s.2.getD 0) + 1) (e : List (Bool × Bool)) :
    (listSum f (1, none) (e ++ [baseSlot]) : ℝ) ≤ 2 * (excLen e : ℝ) ^ 2 := by
  have h := listSum_le_quad hf (1, none) (e ++ [baseSlot])
  rw [show (e ++ [baseSlot]).length = excLen e by simp [excLen], Option.getD_none] at h
  have hge : 1 ≤ excLen e := by simp [excLen]
  exact_mod_cast (by nlinarith [show max 1 0 = 1 by simp] :
    listSum f (1, none) (e ++ [baseSlot]) ≤ 2 * (excLen e) ^ 2)

private lemma excursion_prependBase_eq {y : ℕ → Bool × Bool}
    (hy : {n | prependBase y n = baseSlot}.Infinite) (k : ℕ) :
    let T := visitTime (prependBase y) baseSlot
    excursion (prependBase y) baseSlot k = (List.Ico (T k) (T (k + 1) - 1)).map y ∧
      excursion (prependBase y) baseSlot k ++ [baseSlot] =
        (List.Ico (T k) (T (k + 1))).map y := by
  intro T; have hlt : T k < T (k + 1) := visitTime_strictMono_of_infinite hy (Nat.lt_succ_self k)
  have hexc : excursion (prependBase y) baseSlot k = (List.Ico (T k) (T (k + 1) - 1)).map y := by
    rw [excursion_def]; change (List.Ico (T k + 1) (T (k + 1))).map (prependBase y) = _
    rw [show List.Ico (T k + 1) (T (k + 1)) = (List.Ico (T k) (T (k + 1) - 1)).map (1 + ·) by
        rw [List.Ico.map_add, Nat.sub_add_cancel (by omega)], List.map_map]
    exact List.map_congr_left fun i _ ↦ by simp [Nat.add_comm 1 i, prependBase_succ]
  have hhit : prependBase y (T (k + 1)) = baseSlot := apply_visitTime_of_infinite hy (k + 1)
  have hlast : y (T (k + 1) - 1) = baseSlot := by
    rwa [← Nat.sub_add_cancel (by omega : 1 ≤ T (k + 1)), prependBase_succ] at hhit
  have hico := List.Ico.succ_top (show T k ≤ T (k + 1) - 1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T (k + 1))] at hico
  exact ⟨hexc, by rw [hexc, ← hlast, ← List.map_singleton, ← List.map_append, hico]⟩

private lemma ae_excLen_eq_firstHit_succ {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q),
      excLen (excursion (prependBase y) baseSlot 0) = firstHit y + 1 := by
  filter_upwards [ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hq1,
    ae_infinite_hit_prependBase hxi0 hxi1 hq0 hq1] with y hy hinf
  simp [excLen, (excursion_prependBase_eq hinf 0).1, visitTime_zero_of_eq (prependBase_zero y),
    (visitTime_prependBase_one_of_exists hy.nonempty).1]

private lemma integrable_excursion_functionals {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
    let E0 := fun y : ℕ → Bool × Bool ↦ excursion (prependBase y) baseSlot 0
    Integrable (fun y ↦ (excLen (E0 y) : ℝ)) μ₀ ∧ Integrable (fun y ↦ excAgeSum (E0 y)) μ₀ ∧
      Integrable (fun y ↦ (excDelivCount (E0 y) : ℝ)) μ₀ ∧
      Integrable (fun y ↦ excPeakSum (E0 y)) μ₀ := by
  intro μ₀ E0; have hfh := hasLaw_firstHit hxi0 hxi1 hq0 hq1
  have hm_sq : Integrable (fun y ↦ ((firstHit y + 1 : ℕ) : ℝ) ^ 2) μ₀ :=
    hfh.integrable_comp (integrable_succ_sq_geometricMeasure _)
  have hae_len := ae_excLen_eq_firstHit_succ hxi0 hxi1 hq0 hq1
  have hE_m (φ : List (Bool × Bool) → ℝ) : AEStronglyMeasurable (fun y ↦ φ (E0 y)) μ₀ :=
    (Measurable.of_discrete.comp ((measurable_excursion baseSlot 0
      (measurableSet_singleton _)).comp measurable_prependBase)).aestronglyMeasurable
  have hlen_int : Integrable (fun y ↦ (excLen (E0 y) : ℝ)) μ₀ :=
    (hfh.integrable_comp (integrable_succ_geometricMeasure _)).congr'
      (hE_m fun e ↦ (excLen e : ℝ)) (hae_len.mono fun y hy ↦ by simp [E0, hy])
  have hint_quad (φ : List (Bool × Bool) → ℝ) (hnn : ∀ e, 0 ≤ φ e)
      (hb : ∀ e, φ e ≤ 2 * (excLen e : ℝ) ^ 2) : Integrable (fun y ↦ φ (E0 y)) μ₀ := by
    refine (hm_sq.const_mul 2).mono' (hE_m φ) (hae_len.mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (hnn _)]
    exact (hb (E0 y)).trans_eq (by rw [show excLen (E0 y) = firstHit y + 1 from hy])
  have hdeliv_le (e : List (Bool × Bool)) : excDelivCount e ≤ excLen e := by
    have hrec (s) (xs : List (Bool × Bool)) : listSum stepDelivFn s xs ≤ xs.length := by
      induction xs generalizing s with
      | nil => simp [listSum]
      | cons p xs ih =>
        have := ih (lcfsrStep s p.1 p.2)
        simp only [listSum, List.length_cons, stepDelivFn]; split_ifs <;> omega
    simpa [excDelivCount, excLen] using hrec (1, none) (e ++ [baseSlot])
  refine ⟨hlen_int, hint_quad excAgeSum (fun _ ↦ Nat.cast_nonneg _) (fun e ↦ excQuad_le stepAgeFn
      (fun s ab ↦ le_trans (le_max_left _ _) (lcfsrStep_max_le s ab.1 ab.2)) e),
    hlen_int.mono' (hE_m fun e ↦ (excDelivCount e : ℝ)) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hdeliv_le (E0 y)),
    hint_quad excPeakSum (fun _ ↦ Nat.cast_nonneg _) (fun e ↦ excQuad_le stepPeakFn
      (fun s ab ↦ by dsimp [stepPeakFn]; split_ifs <;>
        [exact le_trans (le_max_left _ _) (Nat.le_succ _); exact Nat.zero_le _]) e)⟩

/-! ### Tonelli and telescoping drift computation of excursion expectations -/

private def trajY (y : ℕ → Bool × Bool) (t : ℕ) : ℕ × Option ℕ :=
  lcfsrTrajectory (fun k ↦ (y k).1) (fun k ↦ (y k).2) (1, none) t

private def trajPrefix : ∀ t : ℕ, (Fin t → Bool × Bool) → ℕ × Option ℕ
  | 0, _ => (1, none)
  | t + 1, p => lcfsrStep (trajPrefix t (Fin.init p)) (p (Fin.last t)).1 (p (Fin.last t)).2

private lemma trajPrefix_eq (t : ℕ) (y : ℕ → Bool × Bool) :
    trajPrefix t (prefixProj (Bool × Bool) t y) = trajY y t := by
  induction t with
  | zero => simp [trajPrefix, trajY]
  | succ t ih =>
    exact (congrArg (fun s ↦ lcfsrStep s (y t).1 (y t).2) ih).trans
      (lcfsrTrajectory_succ (fun k ↦ (y k).1) (fun k ↦ (y k).2) (1, none) t).symm

private lemma measurable_comp_trajY (t : ℕ) (φ : ℕ × Option ℕ → ℝ) :
    Measurable fun y : ℕ → Bool × Bool ↦ φ (trajY y t) := by
  rw [show (fun y ↦ φ (trajY y t)) = (fun p ↦ φ (trajPrefix t p)) ∘ prefixProj (Bool × Bool) t
    from funext fun y ↦ congrArg φ (trajPrefix_eq t y).symm]
  exact Measurable.of_discrete.comp (measurable_prefixProj t)

private def alivePrefix (t : ℕ) (p : Fin t → Bool × Bool) : ℝ :=
  if ∀ i : Fin t, p i ≠ baseSlot then 1 else 0

private def alive (t : ℕ) (y : ℕ → Bool × Bool) : ℝ :=
  alivePrefix t (prefixProj (Bool × Bool) t y)

private lemma alive_eq_ite (t : ℕ) (y : ℕ → Bool × Bool) :
    alive t y = if ∀ k < t, y k ≠ baseSlot then 1 else 0 := by
  simp only [alive, alivePrefix, prefixProj_apply]
  congr 1; exact propext ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h i ↦ h i.val i.isLt⟩

private lemma alive_bounds (t : ℕ) (y : ℕ → Bool × Bool) : 0 ≤ alive t y ∧ alive t y ≤ 1 := by
  rw [alive_eq_ite]; split_ifs <;> norm_num

private lemma trajY_bounds (y : ℕ → Bool × Bool) (t : ℕ) :
    1 ≤ (trajY y t).1 ∧ (trajY y t).1 ≤ t + 1 ∧ (∀ a, (trajY y t).2 = some a → a ≤ t) := by
  induction t with
  | zero => simp [trajY]
  | succ t ih =>
    rcases ih with ⟨h1, h2, h3⟩; dsimp only [trajY] at h1 h2 h3 ⊢
    rw [lcfsrTrajectory_succ, lcfsrStep_def, lcfsrPostArrivalBuffer_apply]
    cases (y t).1 <;> cases hb : (lcfsrTrajectory (fun k ↦ (y k).1)
        (fun k ↦ (y k).2) (1, none) t).2 <;> cases (y t).2 <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> (try have := h3 _ hb) <;>
      refine ⟨by omega, by omega, fun a ha ↦ ?_⟩ <;> cases ha <;> omega

private lemma integral_alive_eq_pow {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (t : ℕ) :
    ∫ y, alive t y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) = (1 - xi * q) ^ t := by
  have hset : (fun y ↦ alive t y) =
      (Set.pi (Finset.range t) (fun _ ↦ {baseSlot}ᶜ)).indicator 1 := by
    ext y; rw [alive_eq_ite]; simp [Set.indicator]
  rw [hset, integral_indicator_one (MeasurableSet.pi (Finset.countable_toSet _)
    fun _ _ ↦ MeasurableSet.of_discrete), Measure.real_def,
    Measure.infinitePi_pi (fun _ : ℕ ↦ slotMeasure xi q) (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_const, Finset.card_range, (slotMeasure_baseSlot hxi0.le hxi1 hq0.le hq1).2,
    ← ENNReal.ofReal_pow (by nlinarith), ENNReal.toReal_ofReal (pow_nonneg (by nlinarith) t)]

private lemma integrable_alive_mul_real (xi q : ℝ) (t : ℕ)
    (F : (ℕ → Bool × Bool) → ℝ) (hFm : Measurable F) (C : ℝ) (hC : ∀ y, ‖alive t y * F y‖ ≤ C) :
    Integrable (fun y ↦ alive t y * F y) (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) :=
  (integrable_const C).mono'
    ((Measurable.of_discrete.comp (measurable_prefixProj t)).mul hFm).aestronglyMeasurable
    (Eventually.of_forall hC)

private def slotPair : Fin 4 → Bool × Bool
  | 0 => (true, true) | 1 => (true, false) | 2 => (false, true) | 3 => (false, false)

private lemma integral_alive_mul_step_eq (xi q : ℝ) (t : ℕ) (g : (ℕ × Option ℕ) → Bool × Bool → ℝ)
    (C : ℝ) (hC : ∀ y a b, ‖alive t y * g (trajY y t) (a, b)‖ ≤ C) :
    ∫ y, alive t y * g (trajY y t) (y t) ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) =
      ∫ y, alive t y * (∑ a : Bool, ∑ b : Bool,
        (slotMeasure xi q).real {(a, b)} * g (trajY y t) (a, b))
        ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  have hind : IndepFun (prefixProj (Bool × Bool) t) (fun y : ℕ → Bool × Bool ↦ y t) μ₀ :=
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ slotMeasure xi q)).indepFun_prefix
      (fun i ↦ measurable_pi_apply i) t
  let φ₁ : Fin 4 → (Bool × Bool) → ℝ := fun i z ↦ if z = slotPair i then 1 else 0
  let φ₂ : Fin 4 → (Fin t → Bool × Bool) → ℝ :=
    fun i p ↦ alivePrefix t p * g (trajPrefix t p) (slotPair i)
  have hm₁ (i : Fin 4) : Measurable fun y : ℕ → Bool × Bool ↦ φ₁ i (y t) :=
    (Measurable.of_discrete : Measurable (φ₁ i)).comp (measurable_pi_apply t)
  have hm₂ (i : Fin 4) : Measurable fun y ↦ φ₂ i (prefixProj (Bool × Bool) t y) :=
    (Measurable.of_discrete : Measurable (φ₂ i)).comp (measurable_prefixProj t)
  have hint_prod (i : Fin 4) :
      Integrable (fun y ↦ φ₁ i (y t) * φ₂ i (prefixProj (Bool × Bool) t y)) μ₀ := by
    refine (integrable_const C).mono' ((hm₁ i).mul (hm₂ i)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ₁, φ₂]; rw [← alive, trajPrefix_eq]; split_ifs
    · simpa using hC y (slotPair i).1 (slotPair i).2
    · simpa using (norm_nonneg _).trans (hC y (slotPair i).1 (slotPair i).2)
  have hdecomp : (fun y ↦ alive t y * g (trajY y t) (y t)) =
      fun y ↦ ∑ i : Fin 4, φ₁ i (y t) * φ₂ i (prefixProj (Bool × Bool) t y) := by
    ext y; dsimp only [φ₁, φ₂]; rw [← alive, trajPrefix_eq]
    rcases y t with ⟨a, b⟩; simp only [Fin.sum_univ_four, slotPair]; cases a <;> cases b <;> simp
  have hterm (i : Fin 4) :
      ∫ y, φ₁ i (y t) * φ₂ i (prefixProj (Bool × Bool) t y) ∂μ₀ =
        ∫ y, (slotMeasure xi q).real {slotPair i} *
          (alive t y * g (trajY y t) (slotPair i)) ∂μ₀ := by
    have hmul : ∫ y, φ₁ i (y t) * φ₂ i (prefixProj (Bool × Bool) t y) ∂μ₀ =
        (∫ y, φ₁ i (y t) ∂μ₀) * ∫ y, φ₂ i (prefixProj (Bool × Bool) t y) ∂μ₀ :=
      (hind.symm.comp (Measurable.of_discrete : Measurable (φ₁ i))
        (Measurable.of_discrete : Measurable (φ₂ i))).integral_fun_mul_eq_mul_integral
        (hm₁ i).aestronglyMeasurable (hm₂ i).aestronglyMeasurable
    have hprob : ∫ y, φ₁ i (y t) ∂μ₀ = (slotMeasure xi q).real {slotPair i} := by
      rw [show (fun y : ℕ → Bool × Bool ↦ φ₁ i (y t)) =
          ((fun y : ℕ → Bool × Bool ↦ y t) ⁻¹' {slotPair i}).indicator 1 by
            ext y; simp [φ₁, Set.indicator],
        integral_indicator_one ((measurable_pi_apply t) (measurableSet_singleton _)),
        Measure.real_def, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _),
        (measurePreserving_eval_infinitePi _ t).map_eq, ← Measure.real_def]
    rw [hmul, hprob, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [φ₂, alive, trajPrefix_eq])
  rw [hdecomp, integral_finsetSum Finset.univ fun i _ ↦ hint_prod i]; simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (integrable_alive_mul_real xi q t
    (fun y ↦ g (trajY y t) (slotPair i)) (measurable_comp_trajY t fun s ↦ g s (slotPair i)) C
    fun y ↦ hC y (slotPair i).1 (slotPair i).2).const_mul _]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp only [Fin.sum_univ_four, Fintype.sum_bool, slotPair]; ring)

private lemma summable_nat_add_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    Summable fun t : ℕ ↦ ((t : ℝ) + c) * r ^ t := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
    ((summable_pow_mul_geometric_of_norm_lt_one 0 hnorm).mul_left c)).congr fun t ↦ ?_
  simp only [pow_one, pow_zero, one_mul]; ring

private lemma integrable_and_norm_alive_mul {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (t : ℕ) (F : (ℕ → Bool × Bool) → ℝ)
    (hFm : Measurable F) (C : ℝ) (hC0 : 0 ≤ C) (hFbnd : ∀ y, 0 ≤ F y ∧ F y ≤ C) :
    Integrable (fun y ↦ alive t y * F y) (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) ∧
      ∫ y, ‖alive t y * F y‖ ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) ≤
        C * (1 - xi * q) ^ t := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  have hb := alive_bounds t
  have hInt : Integrable (fun y ↦ alive t y * F y) μ₀ :=
    integrable_alive_mul_real xi q t F hFm C fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hb y).1 (hFbnd y).1)]
      exact (mul_le_mul_of_nonneg_left (hFbnd y).2 (hb y).1).trans
        (mul_le_of_le_one_left hC0 (hb y).2)
  have halive : Integrable (fun y ↦ C * alive t y) μ₀ := (integrable_const C).mono'
    ((Measurable.of_discrete.comp (measurable_prefixProj t)).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hC0 (hb y).1)]
      exact mul_le_of_le_one_right hC0 (hb y).2)
  refine ⟨hInt, (integral_mono hInt.norm halive fun y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hb y).1 (hFbnd y).1)]
    nlinarith [(hFbnd y).2, (hb y).1]).trans_eq ?_⟩
  rw [integral_const_mul, integral_alive_eq_pow hxi0 hxi1 hq0 hq1 t]

private lemma integral_tsum_alive_mul {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (F : ℕ → (ℕ → Bool × Bool) → ℝ)
    (hFm : ∀ t, Measurable (F t)) (hFbnd : ∀ t y, 0 ≤ F t y ∧ F t y ≤ (t : ℝ) + 2) :
    ∫ y, (∑' t : ℕ, alive t y * F t y) ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) =
      ∑' t : ℕ, ∫ y, alive t y * F t y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) :=
  let h := fun t ↦ integrable_and_norm_alive_mul hxi0 hxi1 hq0 hq1 t (F t) (hFm t) ((t : ℝ) + 2)
    (by positivity) (hFbnd t)
  (integral_tsum_of_summable_integral_norm (fun t ↦ (h t).1)
    ((summable_nat_add_mul_pow (r := 1 - xi * q) (by nlinarith) (by nlinarith) 2).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ (h t).2))).symm

private lemma sum_range_firstHit_eq_tsum_alive {y : ℕ → Bool × Bool} (hy : ∃ t, y t = baseSlot)
    (F : ℕ → ℝ) : ∑ t ∈ Finset.range (firstHit y + 1), F t = ∑' t : ℕ, alive t y * F t := by
  symm; rw [tsum_eq_sum (s := Finset.range (firstHit y + 1))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hall := (le_firstHit_iff_of_exists hy t).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    rw [alive_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd hall h), one_mul]
  · intro t ht
    have hnot : ¬ ∀ k < t, y k ≠ baseSlot := fun h ↦
      ht (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((le_firstHit_iff_of_exists hy t).mpr h)))
    rw [alive_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]

private lemma sum_range_firstHit_step_eq {y : ℕ → Bool × Bool} (hy : ∃ t, y t = baseSlot)
    (f : ℕ × Option ℕ → ℝ) :
    ∑ t ∈ Finset.range (firstHit y + 1), f (trajY y (t + 1)) =
      ∑ t ∈ Finset.range (firstHit y + 1), f (trajY y t) := by
  have hreset : trajY y (firstHit y + 1) = trajY y 0 := by
    simp only [trajY, lcfsrTrajectory_succ, lcfsrTrajectory_zero]
    rw [((firstHit_eq_iff_of_exists hy (firstHit y)).mp rfl).2]; exact lcfsrStep_true_true _
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun t ↦ f (trajY y t)), hreset]

private lemma tsum_alive_summable {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : ℕ × Option ℕ → ℝ)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_bnd : ∀ t y, f (trajY y t) ≤ (t : ℝ) + 1) :
    Summable fun t : ℕ ↦
      ∫ y, alive t y * f (trajY y t) ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) :=
  Summable.of_norm_bounded
    (summable_nat_add_mul_pow (r := 1 - xi * q) (by nlinarith) (by nlinarith) 1) fun t ↦
    (norm_integral_le_integral_norm _).trans (integrable_and_norm_alive_mul hxi0 hxi1 hq0 hq1 t
      (fun y ↦ f (trajY y t)) (measurable_comp_trajY t f) ((t : ℝ) + 1) (by positivity)
      fun y ↦ ⟨hf_nn _, hf_bnd t y⟩).2

private def obsVec : Fin 5 → ℕ × Option ℕ → ℝ
  | 0, _ => 1 | 1, s => if s.2.isSome then 1 else 0 | 2, s => (s.2.getD 0 : ℝ)
  | 3, s => (s.1 : ℝ) | 4, s => if s.2.isSome then (s.1 : ℝ) else 0

private lemma obs_one_step_formulas {xi q : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ × Option ℕ) :
    (∑ a : Bool, ∑ b : Bool, (slotMeasure xi q).real {(a, b)} * obsVec 1 (lcfsrStep s a b) =
      xi * (1 - q) * obsVec 0 s + (1 - xi) * (1 - q) * obsVec 1 s) ∧
    (∑ a : Bool, ∑ b : Bool, (slotMeasure xi q).real {(a, b)} * obsVec 2 (lcfsrStep s a b) =
      xi * (1 - q) * obsVec 0 s + (1 - xi) * (1 - q) * obsVec 1 s +
        (1 - xi) * (1 - q) * obsVec 2 s) ∧
    (∑ a : Bool, ∑ b : Bool, (slotMeasure xi q).real {(a, b)} * obsVec 3 (lcfsrStep s a b) =
      obsVec 0 s + (1 - xi) * q * obsVec 2 s + (1 - xi * q) * obsVec 3 s -
        q * (1 - xi) * obsVec 4 s) ∧
    (∑ a : Bool, ∑ b : Bool, (slotMeasure xi q).real {(a, b)} * obsVec 4 (lcfsrStep s a b) =
      xi * (1 - q) * obsVec 0 s + (1 - xi) * (1 - q) * obsVec 1 s +
        xi * (1 - q) * obsVec 3 s + (1 - xi) * (1 - q) * obsVec 4 s) := by
  simp only [Fintype.sum_bool, slotMeasure_real_singleton hxi0 hxi1 hq0 hq1,
    lcfsrStep_def, lcfsrPostArrivalBuffer_apply, obsVec]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases hb : s.2 <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.getD_none, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

private lemma obsVec_nn_and_bnd (i : Fin 5) (t : ℕ) (y : ℕ → Bool × Bool) :
    (∀ s, 0 ≤ obsVec i s) ∧ obsVec i (trajY y t) ≤ (t : ℝ) + 1 := by
  fin_cases i
  · exact ⟨fun _ ↦ zero_le_one, by dsimp [obsVec]; linarith⟩
  · exact ⟨fun s ↦ by dsimp [obsVec]; split_ifs <;> norm_num,
      by dsimp [obsVec]; split_ifs <;> linarith⟩
  · refine ⟨fun _ ↦ Nat.cast_nonneg _, ?_⟩; dsimp [obsVec]
    cases hb : (trajY y t).2 with
    | none => simp only [Option.getD_none, Nat.cast_zero]; positivity
    | some a => exact_mod_cast ((trajY_bounds y t).2.2 a hb).trans (Nat.le_succ t)
  · exact ⟨fun _ ↦ Nat.cast_nonneg _, by dsimp [obsVec]; exact_mod_cast (trajY_bounds y t).2.1⟩
  · exact ⟨fun s ↦ by dsimp [obsVec]; split_ifs <;> positivity, by
      dsimp [obsVec]; split_ifs <;> [exact_mod_cast (trajY_bounds y t).2.1; positivity]⟩

private lemma trajY_step_bnd (t : ℕ) (y : ℕ → Bool × Bool) (a b : Bool) :
    ((lcfsrStep (trajY y t) a b).1 : ℝ) ≤ (t : ℝ) + 2 ∧
      ((lcfsrStep (trajY y t) a b).2.getD 0 : ℝ) ≤ (t : ℝ) + 2 := by
  have h1 := (trajY_bounds y t).2.1
  have h2 : (trajY y t).2.getD 0 ≤ t + 1 := by
    cases hb : (trajY y t).2 <;> [simp; exact ((trajY_bounds y t).2.2 _ hb).trans (Nat.le_succ t)]
  have hmax := lcfsrStep_max_le (trajY y t) a b
  exact ⟨by exact_mod_cast (le_trans (le_max_left _ _) hmax).trans (by omega),
    by exact_mod_cast (le_trans (le_max_right _ _) hmax).trans (by omega)⟩

private def sumAlive (xi q : ℝ) (f : ℕ × Option ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, ∫ y, alive t y * f (trajY y t) ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q)

private lemma integral_tsum_alive_step_obsC {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (g : ℕ × Option ℕ → Bool × Bool → ℝ)
    (hg_nn : ∀ s ab, 0 ≤ g s ab) (hg_bnd : ∀ t y a b, g (trajY y t) (a, b) ≤ (t : ℝ) + 2)
    (c0 c1 c2 c3 c4 : ℝ) (hlin : ∀ s, ∑ a : Bool, ∑ b : Bool,
      (slotMeasure xi q).real {(a, b)} * g s (a, b) =
      c0 * obsVec 0 s + c1 * obsVec 1 s + c2 * obsVec 2 s + c3 * obsVec 3 s + c4 * obsVec 4 s) :
    ∫ y, (∑' t : ℕ, alive t y * g (trajY y t) (y t))
        ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) =
      c0 * sumAlive xi q (obsVec 0) + c1 * sumAlive xi q (obsVec 1) +
        c2 * sumAlive xi q (obsVec 2) + c3 * sumAlive xi q (obsVec 3) +
        c4 * sumAlive xi q (obsVec 4) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  let c : Fin 5 → ℝ := ![c0, c1, c2, c3, c4]
  have hm (t : ℕ) : Measurable fun y : ℕ → Bool × Bool ↦ g (trajY y t) (y t) := by
    simpa only [Function.comp_def, trajPrefix_eq] using (Measurable.of_discrete :
      Measurable fun z : (Fin t → Bool × Bool) × (Bool × Bool) ↦
        g (trajPrefix t z.1) z.2).comp ((measurable_prefixProj t).prodMk (measurable_pi_apply t))
  have hsum (i : Fin 5) := (tsum_alive_summable hxi0 hxi1 hq0 hq1 (obsVec i)
    (fun s ↦ (obsVec_nn_and_bnd i 0 (fun _ ↦ baseSlot)).1 s)
    (fun t y ↦ (obsVec_nn_and_bnd i t y).2)).mul_left (c i)
  have hint (t : ℕ) (i : Fin 5) := (integrable_and_norm_alive_mul hxi0 hxi1 hq0 hq1 t
    (fun y ↦ obsVec i (trajY y t)) (measurable_comp_trajY t (obsVec i)) ((t : ℝ) + 1)
    (by positivity) fun y ↦ ⟨(obsVec_nn_and_bnd i t y).1 _,
      (obsVec_nn_and_bnd i t y).2⟩).1.const_mul (c i)
  have hterm (t : ℕ) : ∫ y, alive t y * g (trajY y t) (y t) ∂μ₀ =
      ∑ i : Fin 5, c i * ∫ y, alive t y * obsVec i (trajY y t) ∂μ₀ := by
    rw [integral_alive_mul_step_eq xi q t g ((t : ℝ) + 2) fun y a b ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (alive_bounds t y).1 (hg_nn _ _))]
      exact (mul_le_mul_of_nonneg_left (hg_bnd t y a b) (alive_bounds t y).1).trans
        (mul_le_of_le_one_left (by positivity) (alive_bounds t y).2)]
    simp_rw [show ∀ y : ℕ → Bool × Bool, alive t y * (∑ a : Bool, ∑ b : Bool,
        (slotMeasure xi q).real {(a, b)} * g (trajY y t) (a, b)) =
        ∑ i : Fin 5, c i * (alive t y * obsVec i (trajY y t)) from fun y ↦ by
      rw [hlin]; simp only [Fin.sum_univ_five]; dsimp [c]; ring]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint t i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [integral_tsum_alive_mul hxi0 hxi1 hq0 hq1 (fun t y ↦ g (trajY y t) (y t)) hm
    fun t y ↦ ⟨hg_nn _ _, hg_bnd t y (y t).1 (y t).2⟩]
  dsimp only [μ₀] at hterm; simp_rw [hterm, Fin.sum_univ_five]
  rw [((((hsum 0).add (hsum 1)).add (hsum 2)).add (hsum 3)).tsum_add (hsum 4),
    (((hsum 0).add (hsum 1)).add (hsum 2)).tsum_add (hsum 3),
    ((hsum 0).add (hsum 1)).tsum_add (hsum 2), (hsum 0).tsum_add (hsum 1)]
  simp only [tsum_mul_left]; dsimp [c]; rfl

private lemma sumAlive_drift_obsC {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : ℕ × Option ℕ → ℝ) (hf_nn : ∀ s, 0 ≤ f s)
    (hf_bnd : ∀ t y, f (trajY y t) ≤ (t : ℝ) + 1)
    (hstep_bnd : ∀ t y a b, f (lcfsrStep (trajY y t) a b) ≤ (t : ℝ) + 2) (c0 c1 c2 c3 c4 : ℝ)
    (hlin : ∀ s, ∑ a : Bool, ∑ b : Bool, (slotMeasure xi q).real {(a, b)} * f (lcfsrStep s a b) =
      c0 * obsVec 0 s + c1 * obsVec 1 s + c2 * obsVec 2 s + c3 * obsVec 3 s + c4 * obsVec 4 s) :
    sumAlive xi q f = c0 * sumAlive xi q (obsVec 0) + c1 * sumAlive xi q (obsVec 1) +
      c2 * sumAlive xi q (obsVec 2) + c3 * sumAlive xi q (obsVec 3) +
      c4 * sumAlive xi q (obsVec 4) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  have hLR : (fun y ↦ ∑' t : ℕ, alive t y * f (trajY y t)) =ᵐ[μ₀]
      fun y ↦ ∑' t : ℕ, alive t y * f (lcfsrStep (trajY y t) (y t).1 (y t).2) := by
    filter_upwards [ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hq1] with y hy
    rw [← sum_range_firstHit_eq_tsum_alive hy.nonempty (fun t ↦ f (trajY y t)),
      ← sum_range_firstHit_step_eq hy.nonempty f,
      sum_range_firstHit_eq_tsum_alive hy.nonempty (fun t ↦ f (trajY y (t + 1)))]
    simp only [trajY, lcfsrTrajectory_succ]
  rw [sumAlive, ← integral_tsum_alive_mul hxi0 hxi1 hq0 hq1 (fun t y ↦ f (trajY y t))
    (fun t ↦ measurable_comp_trajY t f) fun t y ↦ ⟨hf_nn _, (hf_bnd t y).trans (by linarith)⟩,
    integral_congr_ae hLR]
  exact integral_tsum_alive_step_obsC hxi0 hxi1 hq0 hq1 (fun s ab ↦ f (lcfsrStep s ab.1 ab.2))
    (fun _ _ ↦ hf_nn _) hstep_bnd c0 c1 c2 c3 c4 hlin

private lemma aoi_linear_system_solve {xi p mu EL N_some S_A S_Δ S_ΔB ED EP : ℝ}
    (hxi0 : 0 < xi) (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1) (hEL_pos : 0 < EL)
    (heq1 : N_some = xi * (1 - p * mu) * EL + (1 - xi) * (1 - p * mu) * N_some)
    (heq2 : S_A = xi * (1 - p * mu) * EL + (1 - xi) * (1 - p * mu) * N_some +
      (1 - xi) * (1 - p * mu) * S_A)
    (heq3 : S_Δ = EL + (1 - xi) * (p * mu) * S_A + (1 - xi * (p * mu)) * S_Δ -
      p * mu * (1 - xi) * S_ΔB)
    (heq4 : S_ΔB = xi * (1 - p * mu) * EL + (1 - xi) * (1 - p * mu) * N_some +
      xi * (1 - p * mu) * S_Δ + (1 - xi) * (1 - p * mu) * S_ΔB)
    (hED : ED = xi * (p * mu) * EL + (1 - xi) * (p * mu) * N_some)
    (hEP : EP = xi * (p * mu) * S_Δ + (1 - xi) * (p * mu) * S_ΔB) :
    (S_Δ / EL = condAvgAoIFormula xi p mu) ∧ (0 < ED) ∧
      (EP / ED = condPeakAoIFormula xi p mu) := by
  set q := p * mu; have hq0 : 0 < q := mul_pos hp0 hmu0
  set D := 1 - (1 - xi) * (1 - q); have hD_pos : 0 < D := by dsimp [D]; nlinarith [hpmu]
  have hD_eq : D = xi + q - xi * q := by dsimp [D]; ring
  have hrel1 : D * N_some = xi * (1 - q) * EL := by dsimp [D]; linarith
  have hrel2 : D * S_A = N_some := by linarith
  have hrel3 : xi * q * S_Δ + q * (1 - xi) * S_ΔB = (1 - xi) * q * S_A + EL := by linarith
  have hrel4 : D * S_ΔB = xi * (1 - q) * S_Δ + N_some := by dsimp [D]; linarith
  have hSΔ : xi * q * S_Δ = D * EL := by
    linear_combination D * hrel3 - q * (1 - xi) * hrel4 + q * (1 - xi) * hrel2 +
      (xi * q * S_Δ) * (by dsimp [D]; ring : 1 - D - (1 - xi) * (1 - q) = 0)
  have hED_eq : ED = (xi * q / D) * EL := mul_left_cancel₀ hD_pos.ne' (by
    rw [show D * ((xi * q / D) * EL) = xi * q * EL by field_simp [hD_pos.ne']]
    linear_combination D * hED + (1 - xi) * q * hrel1 +
      (xi * q * EL) * (by dsimp [D]; ring : D + (1 - xi) * (1 - q) - 1 = 0))
  have hEP_sol : D ^ 2 * EP = ((1 - xi) * q * (xi * (1 - q)) + D ^ 2) * EL := by
    linear_combination D ^ 2 * (hEP + hrel3) + D * (1 - xi) * q * hrel2 + (1 - xi) * q * hrel1
  refine ⟨?_, by rw [hED_eq]; exact mul_pos (div_pos (mul_pos hxi0 hq0) hD_pos) hEL_pos, ?_⟩
  · rw [condAvgAoIFormula_apply, show p * mu = q from rfl]
    field_simp [hxi0.ne', hq0.ne', hEL_pos.ne']
    rw [mul_assoc S_Δ xi q, mul_comm S_Δ (xi * q), hSΔ, hD_eq]; ring
  · rw [condPeakAoIFormula_apply, show p * mu = q from rfl,
      show 1 - (1 - xi) * (1 - q) = D from rfl, hED_eq, show EP = ((1 - xi) * q * (xi * (1 - q)) +
        D ^ 2) / D ^ 2 * EL by field_simp [hD_pos.ne']; linarith [hEP_sol]]
    field_simp [hxi0.ne', hq0.ne', hD_pos.ne', hEL_pos.ne']; rw [hD_eq]; ring

private lemma exc_sum_eq_sumAlive_obsC {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : ℕ × Option ℕ → Bool × Bool → ℕ)
    (g : ℕ × Option ℕ → Bool × Bool → ℝ)
    (hg_eq : ∀ s ab, (f s ab : ℝ) = g s ab) (hg_nn : ∀ s ab, 0 ≤ g s ab)
    (hg_bnd : ∀ t y a b, g (trajY y t) (a, b) ≤ (t : ℝ) + 2)
    (c0 c1 c2 c3 c4 : ℝ) (hlin : ∀ s, ∑ a : Bool, ∑ b : Bool,
      (slotMeasure xi q).real {(a, b)} * g s (a, b) =
      c0 * obsVec 0 s + c1 * obsVec 1 s + c2 * obsVec 2 s + c3 * obsVec 3 s + c4 * obsVec 4 s) :
    ∫ y, (listSum f (1, none) (excursion (prependBase y) baseSlot 0 ++ [baseSlot]) : ℝ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q) =
      c0 * sumAlive xi q (obsVec 0) + c1 * sumAlive xi q (obsVec 1) +
        c2 * sumAlive xi q (obsVec 2) + c3 * sumAlive xi q (obsVec 3) +
        c4 * sumAlive xi q (obsVec 4) := by
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  have hae_eq : (fun y ↦ (listSum f (1, none)
      (excursion (prependBase y) baseSlot 0 ++ [baseSlot]) : ℝ)) =ᵐ[μ₀]
      fun y ↦ ∑' t : ℕ, alive t y * g (trajY y t) (y t) := by
    filter_upwards [ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hq1,
      ae_infinite_hit_prependBase hxi0 hxi1 hq0 hq1] with y hy hinf
    have he := (excursion_prependBase_eq hinf 0).2
    rw [visitTime_zero_of_eq (prependBase_zero y),
      (visitTime_prependBase_one_of_exists hy.nonempty).1] at he
    have hico := (listNextState_and_listSum_Ico f (fun k ↦ (y k).1) (fun k ↦ (y k).2) (1, none)
      (Nat.zero_le (firstHit y + 1))).2
    rw [Nat.Ico_zero_eq_range, lcfsrTrajectory_zero] at hico
    rw [he, show (List.Ico 0 (firstHit y + 1)).map y =
        (List.Ico 0 (firstHit y + 1)).map fun k ↦ ((y k).1, (y k).2) from rfl, hico,
      Nat.cast_sum]; simp_rw [hg_eq]
    change (∑ t ∈ Finset.range (firstHit y + 1), g (trajY y t) (y t) : ℝ) = _
    rw [sum_range_firstHit_eq_tsum_alive hy.nonempty]
  rw [integral_congr_ae hae_eq]
  exact integral_tsum_alive_step_obsC hxi0 hxi1 hq0 hq1 g hg_nn hg_bnd c0 c1 c2 c3 c4 hlin

private lemma expectation_excursion_identities {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1) :
    let ν_exc := excursionLaw (Kernel.const (Bool × Bool) (slotMeasure xi (p * mu))) baseSlot
    (∫ e, (excLen e : ℝ) ∂ν_exc = 1 / (xi * (p * mu))) ∧ (0 < ∫ e, (excLen e : ℝ) ∂ν_exc) ∧
      ((∫ e, excAgeSum e ∂ν_exc) / (∫ e, (excLen e : ℝ) ∂ν_exc) = condAvgAoIFormula xi p mu) ∧
      (0 < ∫ e, (excDelivCount e : ℝ) ∂ν_exc) ∧
      ((∫ e, excPeakSum e ∂ν_exc) / (∫ e, (excDelivCount e : ℝ) ∂ν_exc) =
        condPeakAoIFormula xi p mu) := by
  intro ν_exc; set q := p * mu; have hq0 : 0 < q := mul_pos hp0 hmu0
  let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
  let E0 := fun y ↦ excursion (prependBase y) baseSlot 0
  let S : Fin 5 → ℝ := fun i ↦ sumAlive xi q (obsVec i)
  obtain ⟨hEm, -, -, hEmap⟩ := excursion_iid_prependBase hxi0 hxi1 hq0 hpmu
  have hE_map {φ : List (Bool × Bool) → ℝ} : ∫ e, φ e ∂ν_exc = ∫ y, φ (E0 y) ∂μ₀ := by
    have hnu : ν_exc = μ₀.map E0 := (hEmap 0).symm
    rw [hnu, integral_map (hEm 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hae_len := ae_excLen_eq_firstHit_succ hxi0 hxi1 hq0 hpmu
  have hEL_val : ∫ y, (excLen (E0 y) : ℝ) ∂μ₀ = 1 / (xi * q) := by
    rw [integral_congr_ae (hae_len.mono fun y hy ↦ show (excLen (E0 y) : ℝ) =
      ((firstHit y + 1 : ℕ) : ℝ) by rw [hy])]
    exact integral_of_hasLaw_geomOne (mul_pos hxi0 hq0) (by nlinarith)
      ((hasLaw_map (Measurable.of_discrete : Measurable (· + 1 : ℕ → ℕ)).aemeasurable).comp
        (hasLaw_firstHit hxi0 hxi1 hq0 hpmu))
  have hEL_pos : 0 < ∫ y, (excLen (E0 y) : ℝ) ∂μ₀ := by rw [hEL_val]; positivity
  have hEL_sum : ∫ y, (excLen (E0 y) : ℝ) ∂μ₀ = S 0 := by
    rw [integral_congr_ae (show (fun y ↦ (excLen (E0 y) : ℝ)) =ᵐ[μ₀]
        fun y ↦ ∑' t : ℕ, alive t y * 1 by
      filter_upwards [ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hpmu, hae_len] with y hy hlen
      rw [hlen, show ((firstHit y + 1 : ℕ) : ℝ) = ∑ _t ∈ Finset.range (firstHit y + 1), 1 by simp,
        sum_range_firstHit_eq_tsum_alive hy.nonempty])]
    exact integral_tsum_alive_mul hxi0 hxi1 hq0 hpmu (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
      fun _ _ ↦ ⟨zero_le_one, by linarith⟩
  have hobs_nn (i : Fin 5) (s) := (obsVec_nn_and_bnd i 0 (fun _ ↦ baseSlot)).1 s
  have hobs_b (i : Fin 5) (t y) := (obsVec_nn_and_bnd i t y).2
  have hstep := obs_one_step_formulas hxi0.le hxi1 hq0.le hpmu
  have heq1 : S 1 = xi * (1 - q) * S 0 + (1 - xi) * (1 - q) * S 1 :=
    (sumAlive_drift_obsC hxi0 hxi1 hq0 hpmu (obsVec 1) (hobs_nn 1) (hobs_b 1)
      (fun _ _ _ _ ↦ by dsimp [obsVec]; split_ifs <;> linarith) (xi * (1 - q))
      ((1 - xi) * (1 - q)) 0 0 0 fun s ↦ by rw [(hstep s).1]; ring).trans (by dsimp [S]; ring)
  have heq2 : S 2 = xi * (1 - q) * S 0 + (1 - xi) * (1 - q) * S 1 + (1 - xi) * (1 - q) * S 2 :=
    (sumAlive_drift_obsC hxi0 hxi1 hq0 hpmu (obsVec 2) (hobs_nn 2) (hobs_b 2)
      (fun t y a b ↦ (trajY_step_bnd t y a b).2) (xi * (1 - q)) ((1 - xi) * (1 - q))
      ((1 - xi) * (1 - q)) 0 0 fun s ↦ by rw [(hstep s).2.1]; ring).trans (by dsimp [S]; ring)
  have hΔ_eq : S 3 = S 0 + (1 - xi) * q * S 2 + (1 - xi * q) * S 3 - q * (1 - xi) * S 4 :=
    (sumAlive_drift_obsC hxi0 hxi1 hq0 hpmu (obsVec 3) (hobs_nn 3) (hobs_b 3)
      (fun t y a b ↦ (trajY_step_bnd t y a b).1) 1 0 ((1 - xi) * q) (1 - xi * q)
      (-(q * (1 - xi))) (fun s ↦ by rw [(hstep s).2.2.1]; ring)).trans (by dsimp only [S]; ring)
  have heq4 : S 4 = xi * (1 - q) * S 0 + (1 - xi) * (1 - q) * S 1 +
      xi * (1 - q) * S 3 + (1 - xi) * (1 - q) * S 4 :=
    (sumAlive_drift_obsC hxi0 hxi1 hq0 hpmu (obsVec 4) (hobs_nn 4) (hobs_b 4)
      (fun t y a b ↦ by
        dsimp [obsVec]; split_ifs <;> [exact (trajY_step_bnd t y a b).1; positivity])
      (xi * (1 - q)) ((1 - xi) * (1 - q)) 0 (xi * (1 - q)) ((1 - xi) * (1 - q))
      (fun s ↦ by rw [(hstep s).2.2.2]; ring)).trans (by dsimp only [S]; ring)
  have hAge_sum : ∫ y, excAgeSum (E0 y) ∂μ₀ = S 3 :=
    (exc_sum_eq_sumAlive_obsC hxi0 hxi1 hq0 hpmu stepAgeFn
      (fun s ab ↦ obsVec 3 (lcfsrStep s ab.1 ab.2)) (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.cast_nonneg _)
      (fun t y a b ↦ (trajY_step_bnd t y a b).1) 1 0 ((1 - xi) * q) (1 - xi * q)
      (-(q * (1 - xi))) (fun s ↦ by rw [(hstep s).2.2.1]; ring)).trans
      (by dsimp only [S] at hΔ_eq ⊢; linarith)
  have hED_eq : ∫ y, (excDelivCount (E0 y) : ℝ) ∂μ₀ = xi * q * S 0 + (1 - xi) * q * S 1 :=
    (exc_sum_eq_sumAlive_obsC hxi0 hxi1 hq0 hpmu stepDelivFn (fun s ab ↦ (stepDelivFn s ab : ℝ))
      (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.cast_nonneg _)
      (fun _ _ _ _ ↦ by dsimp [stepDelivFn]; split_ifs <;> norm_num <;> linarith)
      (xi * q) ((1 - xi) * q) 0 0 0 (fun s ↦ by
        simp only [Fintype.sum_bool, slotMeasure_real_singleton hxi0.le hxi1 hq0.le hpmu,
          stepDelivFn, lcfsrPreTxBufferNonempty_apply, obsVec]
        cases hb : s.2 <;> simp)).trans (by dsimp only [S]; ring)
  have hEP_eq : ∫ y, excPeakSum (E0 y) ∂μ₀ = xi * q * S 3 + (1 - xi) * q * S 4 :=
    (exc_sum_eq_sumAlive_obsC hxi0 hxi1 hq0 hpmu stepPeakFn (fun s ab ↦ (stepPeakFn s ab : ℝ))
      (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.cast_nonneg _)
      (fun t y _ _ ↦ by dsimp [stepPeakFn]; split_ifs <;>
        [exact_mod_cast (trajY_bounds y t).2.1.trans (Nat.le_succ _);
          (simp only [Nat.cast_zero]; positivity)])
      0 0 0 (xi * q) ((1 - xi) * q) (fun s ↦ by
        simp only [Fintype.sum_bool, slotMeasure_real_singleton hxi0.le hxi1 hq0.le hpmu,
          stepPeakFn, lcfsrPreTxBufferNonempty_apply, obsVec]
        cases hb : s.2 <;> simp)).trans (by dsimp only [S]; ring)
  have hsol := aoi_linear_system_solve hxi0 hp0 hmu0 hpmu
    (by rw [← hEL_sum]; exact hEL_pos) heq1 heq2 hΔ_eq heq4 hED_eq hEP_eq
  simp only [hE_map]
  exact ⟨hEL_val, hEL_pos, by rw [hAge_sum, hEL_sum]; exact hsol.1, hsol.2.1, hsol.2.2⟩

/-! ### Renewal-reward strong law and transfer to Lemma 1 (`lma:Cndt_AoI`) -/

private lemma ae_tendsto_excursion_renewal {xi q : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (C_fn : List (Bool × Bool) → ℝ≥0)
    (R_fn : List (Bool × Bool) → ℝ) (hC_pos : ∀ e, 0 < C_fn e)
    (hC_int : Integrable (fun y ↦ (C_fn (excursion (prependBase y) baseSlot 0) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q))
    (hR_int : Integrable (fun y ↦ R_fn (excursion (prependBase y) baseSlot 0))
      (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q)) :
    let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
    let ν_exc := excursionLaw (Kernel.const (Bool × Bool) (slotMeasure xi q)) baseSlot
    let C : ℕ → (ℕ → Bool × Bool) → ℝ≥0 :=
      fun k y ↦ C_fn (excursion (prependBase y) baseSlot (k + 1))
    let R : ℕ → (ℕ → Bool × Bool) → ℝ :=
      fun k y ↦ R_fn (excursion (prependBase y) baseSlot (k + 1))
    let ratio := (∫ e, R_fn e ∂ν_exc) / (∫ e, (C_fn e : ℝ) ∂ν_exc)
    ∀ᵐ y ∂μ₀, Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward C R t y / (t : ℝ)) atTop (𝓝 ratio) ∧
      Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward C R t y / (t : ℝ)) atTop (𝓝 ratio) := by
  intro μ₀ ν_exc C R ratio
  obtain ⟨hEm, hEi, hEd, hEmap⟩ := excursion_iid_prependBase hxi0 hxi1 hq0 hq1
  let E := fun k y ↦ excursion (prependBase y) baseSlot k
  have hCi : Pairwise fun i j ↦ IndepFun (C i) (C j) μ₀ := fun _ _ hij ↦
    ((hEi.precomp Nat.succ_injective).comp (fun _ ↦ C_fn) fun _ ↦ .of_discrete).indepFun hij
  have hRi : Pairwise fun i j ↦ IndepFun (R i) (R j) μ₀ := fun _ _ hij ↦
    ((hEi.precomp Nat.succ_injective).comp (fun _ ↦ R_fn) fun _ ↦ .of_discrete).indepFun hij
  have hCd (k : ℕ) : IdentDistrib (C k) (C 0) μ₀ μ₀ :=
    ((hEd (k + 1)).trans (hEd 1).symm).comp Measurable.of_discrete
  have hRd (k : ℕ) : IdentDistrib (R k) (R 0) μ₀ μ₀ :=
    ((hEd (k + 1)).trans (hEd 1).symm).comp Measurable.of_discrete
  have hCz : μ₀ {y | C 0 y = 0} < 1 := by
    rw [show {y | C 0 y = 0} = ∅ by ext y; simp [C, (hC_pos _).ne'], measure_empty]; norm_num
  have hC0 : Integrable (fun y ↦ (C 0 y : ℝ)) μ₀ := ((hEd 1).comp
    (Measurable.of_discrete : Measurable fun e ↦ (C_fn e : ℝ))).integrable_iff.mpr hC_int
  have hR0 : Integrable (R 0) μ₀ :=
    ((hEd 1).comp (Measurable.of_discrete : Measurable R_fn)).integrable_iff.mpr hR_int
  have hratio : (∫ y, R 0 y ∂μ₀) / (∫ y, (C 0 y : ℝ) ∂μ₀) = ratio := by
    have hL : HasLaw (E 1) ν_exc μ₀ := ⟨(hEm 1).aemeasurable, hEmap 1⟩
    change (∫ y, (R_fn ∘ E 1) y ∂μ₀) / (∫ y, ((fun e ↦ (C_fn e : ℝ)) ∘ E 1) y ∂μ₀) = ratio
    rw [hL.integral_comp Measurable.of_discrete.aestronglyMeasurable,
      hL.integral_comp Measurable.of_discrete.aestronglyMeasurable]
  filter_upwards [ae_tendsto_completedRenewalReward_div hCi hCd hCz hC0 hRi hRd hR0,
    ae_tendsto_inclusiveRenewalReward_div hCi hCd hCz hC0 hRi hRd hR0] with y hl hh
  exact ⟨hratio ▸ hl, hratio ▸ hh⟩

private lemma tendsto_shifted_renewal_bound (W : ℝ≥0 → ℝ) {limit pref : ℝ} {D₀ : ℕ}
    (hW : Tendsto (fun t : ℝ≥0 ↦ W t / (t : ℝ)) atTop (𝓝 limit)) :
    Tendsto (fun N : ℕ ↦ (pref + W ((N - D₀ : ℕ) : ℝ≥0)) / (N : ℝ)) atTop (𝓝 limit) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (D₀ : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (D₀ : ℝ))
  have hratio : Tendsto (fun N : ℕ ↦ ((N - D₀ : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    h1.congr' ((eventually_ge_atTop (D₀ + 1)).mono fun N hN ↦ by
      dsimp only; rw [Nat.cast_sub (by omega)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)])
  have hshift : Tendsto (fun N : ℕ ↦ ((N - D₀ : ℕ) : ℝ≥0)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_natCast_atTop_atTop)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + D₀, fun n hn ↦ by omega⟩)
  have htot := (tendsto_const_div_atTop_nhds_zero_nat pref).add ((hW.comp hshift).mul hratio)
  rw [zero_add, mul_one] at htot
  refine htot.congr' ((eventually_ge_atTop (D₀ + 1)).mono fun N hN ↦ ?_)
  dsimp only [Function.comp_apply]; rw [add_div]; congr 1; simp only [NNReal.coe_natCast]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N - D₀ ≠ 0),
    Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]

private lemma prependBase_visit_traj {y : ℕ → Bool × Bool}
    (hinf : {n | prependBase y n = baseSlot}.Infinite) (s₀ : ℕ × Option ℕ) (k : ℕ) :
    lcfsrTrajectory (fun m ↦ (y m).1) (fun m ↦ (y m).2) s₀
      (visitTime (prependBase y) baseSlot (k + 1)) = (1, none) := by
  let T := visitTime (prependBase y) baseSlot
  have hk : T (k + 1) - 1 + 1 = T (k + 1) := Nat.sub_add_cancel (Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) (visitTime_strictMono_of_infinite hinf (Nat.zero_lt_succ k))))
  have hhit : prependBase y (T (k + 1)) = baseSlot := apply_visitTime_of_infinite hinf (k + 1)
  have hyk : y (T (k + 1) - 1) = baseSlot := by rwa [← hk, prependBase_succ] at hhit
  change lcfsrTrajectory (fun m ↦ (y m).1) (fun m ↦ (y m).2) s₀ (T (k + 1)) = (1, none)
  rw [← hk, lcfsrTrajectory_succ, show (y (T (k + 1) - 1)).1 = true from congrArg Prod.fst hyk,
    show (y (T (k + 1) - 1)).2 = true from congrArg Prod.snd hyk]; exact lcfsrStep_true_true _

private lemma sum_range_excursion_listSum {y : ℕ → Bool × Bool}
    (hinf : {n | prependBase y n = baseSlot}.Infinite) (s₀ : ℕ × Option ℕ)
    (f : ℕ × Option ℕ → Bool × Bool → ℕ) (m : ℕ) :
    let T := visitTime (prependBase y) baseSlot
    ∑ k ∈ Finset.range m,
        listSum f (1, none) (excursion (prependBase y) baseSlot (k + 1) ++ [baseSlot]) =
      ∑ t ∈ Finset.Ico (T 1) (T (m + 1)),
        f (lcfsrTrajectory (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀ t) (y t) := by
  intro T; have hT : StrictMono T := visitTime_strictMono_of_infinite hinf
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 := hT.monotone (Nat.le_succ (m + 1))
    have hico := (listNextState_and_listSum_Ico f (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀ h2).2
    rw [prependBase_visit_traj hinf s₀ m] at hico
    rw [Finset.sum_range_succ, ih, (excursion_prependBase_eq hinf (m + 1)).2,
      show (List.Ico (T (m + 1)) (T (m + 2))).map y =
        (List.Ico (T (m + 1)) (T (m + 2))).map fun k ↦ ((y k).1, (y k).2) from rfl, hico,
      Finset.sum_Ico_consecutive _ (hT.monotone (Nat.succ_le_succ (Nat.zero_le m))) h2]

private lemma limsup_sum_range_div_of_renewal {Ω : Type*}
    {C : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {y : Ω} {limit : ℝ}
    (hlow : Tendsto (fun t : ℝ≥0 ↦ completedRenewalReward C R t y / (t : ℝ)) atTop (𝓝 limit))
    (hhigh : Tendsto (fun t : ℝ≥0 ↦ inclusiveRenewalReward C R t y / (t : ℝ)) atTop (𝓝 limit))
    {Cnat : ℕ → ℕ} (hC_eq : ∀ k, C k y = (Cnat k : ℝ≥0)) (hC_pos : ∀ k, 1 ≤ Cnat k)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) {B : ℕ → ℕ}
    (hB_step : ∀ m, B m = B 0 + ∑ k ∈ Finset.range m, Cnat k)
    (hR_eq : ∀ m, ∑ k ∈ Finset.range m, R k y = ∑ n ∈ Finset.Ico (B 0) (B m), a n) :
    Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / (N : ℝ)) atTop = limit := by
  have hnonexp : Tendsto (fun n ↦ arrival C n y) atTop atTop := NNReal.tendsto_coe_atTop.mp
    (tendsto_atTop_mono (fun n ↦ by
      rw [arrival_def, NNReal.coe_sum, show (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) by simp]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [hC_eq k, NNReal.coe_natCast]; exact_mod_cast hC_pos k) tendsto_natCast_atTop_atTop)
  have hC_arr (m : ℕ) : arrival C m y = ((∑ k ∈ Finset.range m, Cnat k : ℕ) : ℝ≥0) := by
    ext; simp [arrival_def, hC_eq]
  let pref : ℝ := ∑ n ∈ Finset.range (B 0), a n
  have hsand (N : ℕ) (hN : B 0 ≤ N) :
      (pref + completedRenewalReward C R ((N - B 0 : ℕ) : ℝ≥0) y) / (N : ℝ) ≤
        (∑ n ∈ Finset.range N, a n) / (N : ℝ) ∧
      (∑ n ∈ Finset.range N, a n) / (N : ℝ) ≤
        (pref + inclusiveRenewalReward C R ((N - B 0 : ℕ) : ℝ≥0) y) / (N : ℝ) := by
    let N' := N - B 0; let m := renewalCountNat C (N' : ℝ≥0) y
    have hm_le : ∑ k ∈ Finset.range m, Cnat k ≤ N' := by
      exact_mod_cast (hC_arr m ▸ (le_renewalCountNat_iff hnonexp).mp le_rfl)
    have hm_lt : N' < ∑ k ∈ Finset.range (m + 1), Cnat k := by
      exact_mod_cast (hC_arr (m + 1) ▸ (by
        by_contra hle; push Not at hle; have := (le_renewalCountNat_iff hnonexp).mpr hle; omega :
          (N' : ℝ≥0) < arrival C (m + 1) y))
    have hlo : completedRenewalReward C R (N' : ℝ≥0) y ≤ ∑ n ∈ Finset.Ico (B 0) N, a n := by
      rw [completedRenewalReward_def, hR_eq m]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by rw [hB_step m]; omega)) fun _ _ _ ↦ ha_nn _
    have hhi : ∑ n ∈ Finset.Ico (B 0) N, a n ≤ inclusiveRenewalReward C R (N' : ℝ≥0) y := by
      rw [inclusiveRenewalReward_def, hR_eq (m + 1)]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (by rw [hB_step (m + 1)]; omega)) fun _ _ _ ↦ ha_nn _
    rw [(Finset.sum_range_add_sum_Ico a hN).symm]
    constructor <;> exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_shifted_renewal_bound _ hlow) (tendsto_shifted_renewal_bound _ hhigh)
    ((eventually_ge_atTop (B 0)).mono fun N hN ↦ (hsand N hN).1)
    ((eventually_ge_atTop (B 0)).mono fun N hN ↦ (hsand N hN).2)).limsup_eq

private lemma ae_timeAvgAoI_canonical {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1) (s₀ : ℕ × Option ℕ) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)),
      timeAvgAoI (lcfsrAge (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀) =
        condAvgAoIFormula xi p mu := by
  have hq0 : 0 < p * mu := mul_pos hp0 hmu0
  let E := fun k y ↦ excursion (prependBase y) baseSlot k
  have hint := integrable_excursion_functionals hxi0 hxi1 hq0 hpmu
  filter_upwards [ae_tendsto_excursion_renewal hxi0 hxi1 hq0 hpmu (fun e ↦ (excLen e : ℝ≥0))
    excAgeSum (fun e ↦ by simp [excLen]) hint.1 hint.2.1,
    ae_infinite_hit_prependBase hxi0 hxi1 hq0 hpmu] with y ⟨hlow, hhigh⟩ hinf
  simp_rw [NNReal.coe_natCast] at hlow hhigh
  rw [(expectation_excursion_identities hxi0 hxi1 hp0 hmu0 hpmu).2.2.1] at hlow hhigh
  let T := visitTime (prependBase y) baseSlot
  have hT_strict : StrictMono T := visitTime_strictMono_of_infinite hinf
  have hB_step (m : ℕ) : T (m + 1) = T 1 + ∑ k ∈ Finset.range m, excLen (E (k + 1) y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : T (m + 1) < T (m + 2) := hT_strict (Nat.lt_succ_self (m + 1))
      have h1 : T 1 ≤ T (m + 1) := hT_strict.monotone (Nat.succ_le_succ (Nat.zero_le m))
      dsimp only [T] at ih hlt h1 ⊢
      rw [Finset.sum_range_succ, excLen, length_excursion (prependBase y) baseSlot (m + 1),
        show m + 1 + 1 = m + 2 from rfl]; omega
  have hR_eq (m : ℕ) : ∑ k ∈ Finset.range m, excAgeSum (E (k + 1) y) =
      ∑ t ∈ Finset.Ico (T 1) (T (m + 1)),
        lcfsrAge (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀ (t + 1) := by
    dsimp only [excAgeSum]; rw [← Nat.cast_sum, sum_range_excursion_listSum hinf s₀ stepAgeFn m,
      Nat.cast_sum]; exact Finset.sum_congr rfl fun t _ ↦ by simp [stepAgeFn]
  rw [timeAvgAoI_apply]
  exact limsup_sum_range_div_of_renewal hlow hhigh (fun _ ↦ rfl) (fun k ↦ by simp [excLen])
    (fun _ ↦ by rw [lcfsrAge_apply]; exact Nat.cast_nonneg _) hB_step hR_eq

private lemma ae_peakAoI_canonical {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1) (s₀ : ℕ × Option ℕ) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)),
      peakAoI (lcfsrAge (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀)
        (lcfsrDelivSlot (fun k ↦ (y k).1) (fun k ↦ (y k).2) s₀) =
        condPeakAoIFormula xi p mu := by
  classical
  have hq0 : 0 < p * mu := mul_pos hp0 hmu0
  let E := fun k y ↦ excursion (prependBase y) baseSlot k
  have hint := integrable_excursion_functionals hxi0 hxi1 hq0 hpmu
  filter_upwards [ae_tendsto_excursion_renewal hxi0 hxi1 hq0 hpmu
    (fun e ↦ (excDelivCount e : ℝ≥0)) excPeakSum
    (fun e ↦ by exact_mod_cast (one_le_excDelivCount e)) hint.2.2.1 hint.2.2.2,
    ae_infinite_hit_infinitePi hxi0 hxi1 hq0 hpmu,
    ae_infinite_hit_prependBase hxi0 hxi1 hq0 hpmu] with y ⟨hlow, hhigh⟩ hy_inf hinf
  simp_rw [NNReal.coe_natCast] at hlow hhigh
  rw [(expectation_excursion_identities hxi0 hxi1 hp0 hmu0 hpmu).2.2.2.2] at hlow hhigh
  let arr : ℕ → Bool := fun k ↦ (y k).1; let tx : ℕ → Bool := fun k ↦ (y k).2
  let Pdeliv : ℕ → Prop := fun t ↦ lcfsrDelivered arr tx s₀ t = true
  have hP_inf : {t : ℕ | Pdeliv t}.Infinite := hy_inf.mono fun t ht ↦ by
    change y t = (true, true) at ht; simp [Pdeliv, lcfsrDelivered_apply, arr, tx, ht]
  let T := visitTime (prependBase y) baseSlot
  have hT_strict : StrictMono T := visitTime_strictMono_of_infinite hinf
  have hC_pref (m : ℕ) : ∑ k ∈ Finset.range m, excDelivCount (E (k + 1) y) =
      ∑ t ∈ Finset.Ico (T 1) (T (m + 1)), if Pdeliv t then 1 else 0 := by
    dsimp only [excDelivCount]; rw [sum_range_excursion_listSum hinf s₀ stepDelivFn m]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [stepDelivFn, Pdeliv, arr, tx]
  have hR_pref (m : ℕ) : ∑ k ∈ Finset.range m, excPeakSum (E (k + 1) y) =
      ∑ t ∈ Finset.Ico (T 1) (T (m + 1)), if Pdeliv t then lcfsrAge arr tx s₀ t else 0 := by
    dsimp only [excPeakSum]; rw [← Nat.cast_sum, sum_range_excursion_listSum hinf s₀ stepPeakFn m,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [stepPeakFn, Pdeliv, lcfsrDelivered_apply, lcfsrAge_apply, arr, tx]
      split_ifs <;> simp
  let B : ℕ → ℕ := fun m ↦ Nat.count Pdeliv (T (m + 1))
  have hB_step (m : ℕ) : B m = B 0 + ∑ k ∈ Finset.range m, excDelivCount (E (k + 1) y) := by
    dsimp only [B]; rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Finset.card_filter, Finset.card_filter, hC_pref m,
      ← Finset.sum_range_add_sum_Ico _ (hT_strict.monotone (Nat.succ_le_succ (Nat.zero_le m)))]
  have hbij (M : ℕ) : ∑ n ∈ Finset.range (Nat.count Pdeliv M),
        lcfsrAge arr tx s₀ (lcfsrDelivSlot arr tx s₀ (n + 1)) =
      ∑ t ∈ Finset.range M, if Pdeliv t then lcfsrAge arr tx s₀ t else 0 := by
    simp_rw [lcfsrDelivSlot_succ]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ ↦ Nat.nth Pdeliv n) (fun n hn ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.nth_lt_of_lt_count (Finset.mem_range.mp hn)),
          Nat.nth_mem_of_infinite hP_inf n⟩)
      (fun _ _ _ _ hab ↦ (Nat.nth_strictMono hP_inf).injective hab)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨htM, htP⟩ := Finset.mem_filter.mp ht
    refine ⟨Nat.count Pdeliv t, Finset.mem_range.mpr ((by simp [Nat.count_succ, htP] :
      Nat.count Pdeliv t < Nat.count Pdeliv (t + 1)).trans_le
      (Nat.count_monotone Pdeliv (Finset.mem_range.mp htM))), Nat.nth_count htP⟩
  have hR_eq (m : ℕ) : ∑ k ∈ Finset.range m, excPeakSum (E (k + 1) y) =
      ∑ n ∈ Finset.Ico (B 0) (B m), lcfsrAge arr tx s₀ (lcfsrDelivSlot arr tx s₀ (n + 1)) := by
    have hT_le := hT_strict.monotone (Nat.succ_le_succ (Nat.zero_le m))
    have h1 := Finset.sum_range_add_sum_Ico (fun n ↦ lcfsrAge arr tx s₀
      (lcfsrDelivSlot arr tx s₀ (n + 1))) (Nat.count_monotone Pdeliv hT_le)
    have h2 := Finset.sum_range_add_sum_Ico
      (fun t ↦ if Pdeliv t then lcfsrAge arr tx s₀ t else 0) hT_le
    rw [hbij (T 1), hbij (T (m + 1))] at h1; rw [hR_pref m]; linarith
  rw [peakAoI_apply]
  exact limsup_sum_range_div_of_renewal hlow hhigh (fun _ ↦ rfl)
    (fun k ↦ one_le_excDelivCount (E (k + 1) y))
    (fun _ ↦ by rw [lcfsrAge_apply]; exact Nat.cast_nonneg _) hB_step hR_eq

/-- Almost-sure conditional average AoI along an i.i.d. Geo/Geo/1/2 LCFS-R trajectory starting
from any initial state `s₀`. -/
theorem ae_timeAvgAoI_eq_condAvgAoIFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    ∀ᵐ ω ∂P, timeAvgAoI (lcfsrAge (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀) =
      condAvgAoIFormula xi p mu := by
  have hae := ae_timeAvgAoI_canonical hxi0 hxi1 hp0 hmu0 hpmu s₀
  rw [← hLaw.map_eq] at hae; exact ae_of_ae_map hLaw.aemeasurable hae

/-- Expected conditional average AoI along an i.i.d. Geo/Geo/1/2 LCFS-R trajectory starting from
any initial state `s₀`. -/
theorem integral_timeAvgAoI_eq_condAvgAoIFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    ∫ ω, timeAvgAoI (lcfsrAge (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀) ∂P =
      condAvgAoIFormula xi p mu := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  rw [integral_congr_ae (ae_timeAvgAoI_eq_condAvgAoIFormula hxi0 hxi1 hp0 hmu0 hpmu hLaw s₀),
    integral_const, probReal_univ, one_smul]

/-- Almost-sure conditional peak AoI along an i.i.d. Geo/Geo/1/2 LCFS-R trajectory starting from
any initial state `s₀`. -/
theorem ae_peakAoI_eq_condPeakAoIFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    ∀ᵐ ω ∂P, peakAoI (lcfsrAge (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀)
        (lcfsrDelivSlot (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀) =
      condPeakAoIFormula xi p mu := by
  have hae := ae_peakAoI_canonical hxi0 hxi1 hp0 hmu0 hpmu s₀
  rw [← hLaw.map_eq] at hae; exact ae_of_ae_map hLaw.aemeasurable hae

/-- Expected conditional peak AoI along an i.i.d. Geo/Geo/1/2 LCFS-R trajectory starting from
any initial state `s₀`. -/
theorem integral_peakAoI_eq_condPeakAoIFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hmu0 : 0 < mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    ∫ ω, peakAoI (lcfsrAge (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀)
        (lcfsrDelivSlot (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀) ∂P =
      condPeakAoIFormula xi p mu := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  rw [integral_congr_ae (ae_peakAoI_eq_condPeakAoIFormula hxi0 hxi1 hp0 hmu0 hpmu hLaw s₀),
    integral_const, probReal_univ, one_smul]

end Papers.arxiv_2109_08825
