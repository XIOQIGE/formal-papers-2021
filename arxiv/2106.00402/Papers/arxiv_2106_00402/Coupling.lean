module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2106_00402.TailBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Quantile Coupling and Maximal-Dependence Bounds

This module constructs an explicit simultaneous probability-integral-transform coupling of the
per-vertex convergence times `frugalTauVertexReal` below identically distributed
`frugalDomMeasure` random variables on a single enlarged probability space (resolving the
marginal-to-joint coupling step at lines 524–528 of `arXiv:2106.00402`), and proves the
Lai–Robbins expectation bound and Rychlik variance bound for the maximum of arbitrarily
dependent identically distributed random variables under standard Lean axioms.

## Main definitions

- `frugalDomQuantile`, `unitUniformMeasure`, `frugalCouplingMeasure`, `randomizedCDF`,
  `coupledDomVar` — explicit quantile coupling on `(ℕ → (V → Fin k)) × ℝ`.

## Main results

- `map_frugalDomQuantile_unitUniform` and `map_randomizedCDF` — uniform pushforward and
  inverse-transform law identities.
- `hasLaw_coupledDomVar` and `ae_frugalTauVertexReal_le_coupledDomVar` — simultaneous coupling.
- `integral_sup'_le_lai_robbins` and `variance_sup'_le_card_mul` — Lai–Robbins expectation
  bound and Rychlik variance bound.
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section SimultaneousCoupling

/-- Explicit closed-form quantile function of `frugalDomMeasure` on `(0, 1)`. -/
noncomputable def frugalDomQuantile (s : ℝ) : ℝ :=
  if 1 - frugalMixProb < s ∧ s < 1 then
    1 - (2 / frugalMu) * Real.log ((1 - s) / frugalMixProb)
  else 1

/-- Measurability of `frugalDomQuantile`. -/
@[fun_prop]
theorem measurable_frugalDomQuantile : Measurable frugalDomQuantile := by
  unfold frugalDomQuantile
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  · exact measurable_const.sub
      (measurable_const.mul (Real.measurable_log.comp
        ((measurable_const.sub measurable_id).div_const frugalMixProb)))

/-- Uniform Lebesgue measure on `(0, 1)`. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniformMeasure := by
  constructor
  rw [unitUniformMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Pushing forward `unitUniformMeasure` along `frugalDomQuantile` yields `frugalDomMeasure`. -/
theorem map_frugalDomQuantile_unitUniform :
    unitUniformMeasure.map frugalDomQuantile = frugalDomMeasure := by
  have _ : IsProbabilityMeasure (unitUniformMeasure.map frugalDomQuantile) :=
    ⟨by rw [Measure.map_apply measurable_frugalDomQuantile MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real, cdf_eq_real, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi,
    measureReal_compl measurableSet_Ioi, probReal_univ, probReal_univ]
  congr 1
  rw [map_measureReal_apply measurable_frugalDomQuantile measurableSet_Ioi,
    frugalDomMeasure_real_Ioi]
  by_cases ht : t < 1
  · rw [ite_eq_left ht]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ frugalDomQuantile ⁻¹' Set.Ioi t := by
      intro s hs
      simp only [Set.mem_preimage, Set.mem_Ioi, frugalDomQuantile]
      split_ifs with hcond
      · have hratio : (1 - s) / frugalMixProb < 1 := by
          rw [div_lt_one frugalMixProb_pos]
          linarith [hcond.1]
        have hpos : 0 < (1 - s) / frugalMixProb :=
          div_pos (by linarith [hcond.2]) frugalMixProb_pos
        have hlog : Real.log ((1 - s) / frugalMixProb) < 0 := Real.log_neg hpos hratio
        have hmul : (2 / frugalMu) * Real.log ((1 - s) / frugalMixProb) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by norm_num) frugalMu_pos) hlog
        linarith
      · exact ht
    rw [unitUniformMeasure, Measure.real, Measure.restrict_apply
      (measurable_frugalDomQuantile measurableSet_Ioi),
      Set.inter_eq_right.mpr hsub, Real.volume_Ioo]
    norm_num
  · rw [ite_eq_right ht]
    have ht1 : 1 ≤ t := not_lt.mp ht
    let c : ℝ := 1 - frugalMixProb * Real.exp (-(frugalMu / 2) * (t - 1))
    have hc_ge : 1 - frugalMixProb ≤ c := by
      dsimp only [c]
      have hexp : Real.exp (-(frugalMu / 2) * (t - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [frugalMu_pos, ht1])
      nlinarith [frugalMixProb_pos]
    have hc_pos : 0 < c := by
      have : 0 < 1 - frugalMixProb := by linarith [frugalMixProb_lt_one]
      linarith
    have hc_lt1 : c < 1 := by
      dsimp only [c]
      have : 0 < frugalMixProb * Real.exp (-(frugalMu / 2) * (t - 1)) :=
        mul_pos frugalMixProb_pos (Real.exp_pos _)
      linarith
    have hinter : frugalDomQuantile ⁻¹' Set.Ioi t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo c 1 := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, frugalDomQuantile]
      constructor
      · rintro ⟨hQ, hs0, hs1⟩
        refine ⟨?_, hs1⟩
        split_ifs at hQ with hcond
        · have hlog : Real.log ((1 - s) / frugalMixProb) < -(frugalMu / 2) * (t - 1) := by
            have h2mu : 0 < 2 / frugalMu := div_pos (by norm_num) frugalMu_pos
            have h1 : (2 / frugalMu) * Real.log ((1 - s) / frugalMixProb) < -(t - 1) := by linarith
            have hmul := mul_lt_mul_of_pos_left h1 (half_pos frugalMu_pos)
            have hcancel : frugalMu / 2 * ((2 / frugalMu) * Real.log ((1 - s) / frugalMixProb)) =
                Real.log ((1 - s) / frugalMixProb) := by
              field_simp [frugalMu_pos.ne']
            linarith
          have hpos : 0 < (1 - s) / frugalMixProb :=
            div_pos (by linarith [hs1]) frugalMixProb_pos
          have hexp : (1 - s) / frugalMixProb < Real.exp (-(frugalMu / 2) * (t - 1)) := by
            rw [← Real.exp_log hpos]
            exact Real.exp_lt_exp.mpr hlog
          have := (div_lt_iff₀ frugalMixProb_pos).mp hexp
          dsimp only [c]
          linarith
        · linarith
      · rintro ⟨hcs, hs1⟩
        refine ⟨?_, hc_pos.trans hcs, hs1⟩
        have hcond : 1 - frugalMixProb < s ∧ s < 1 := ⟨lt_of_le_of_lt hc_ge hcs, hs1⟩
        rw [ite_eq_left hcond]
        have hpos : 0 < (1 - s) / frugalMixProb := div_pos (by linarith) frugalMixProb_pos
        have hexp : (1 - s) / frugalMixProb < Real.exp (-(frugalMu / 2) * (t - 1)) := by
          rw [div_lt_iff₀ frugalMixProb_pos]
          dsimp only [c] at hcs
          linarith
        have hlog : Real.log ((1 - s) / frugalMixProb) < -(frugalMu / 2) * (t - 1) := by
          have := Real.log_lt_log hpos hexp
          rwa [Real.log_exp] at this
        have hmul := mul_lt_mul_of_pos_left hlog (div_pos (by norm_num : (0 : ℝ) < 2) frugalMu_pos)
        have hcancel : (2 / frugalMu) * (-(frugalMu / 2) * (t - 1)) = -(t - 1) := by
          field_simp [frugalMu_pos.ne']
        linarith
    rw [unitUniformMeasure, Measure.real,
      Measure.restrict_apply (measurable_frugalDomQuantile measurableSet_Ioi), hinter,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [c]
    ring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Enlarged product probability space carrying both the Frugal trajectory and an auxiliary
independent `Uniform(0, 1)` variable for simultaneous quantile coupling. -/
noncomputable def frugalCouplingMeasure (k : ℕ) (hk0 : 0 < k) :
    Measure ((ℕ → (V → Fin k)) × ℝ) :=
  (frugalLaw G k hk0).prod unitUniformMeasure

instance instIsProbabilityMeasureFrugalCoupling (k : ℕ) (hk0 : 0 < k) :
    IsProbabilityMeasure (frugalCouplingMeasure G k hk0) := by
  unfold frugalCouplingMeasure
  infer_instance

/-- The first marginal of `frugalCouplingMeasure` is `frugalLaw`. -/
theorem map_fst_frugalCouplingMeasure (k : ℕ) (hk0 : 0 < k) :
    (frugalCouplingMeasure G k hk0).map Prod.fst = frugalLaw G k hk0 := by
  unfold frugalCouplingMeasure
  simp

/-- `Prod.fst` is quasi-measure-preserving from `frugalCouplingMeasure` to `frugalLaw`. -/
theorem quasiMeasurePreserving_fst_frugalCouplingMeasure (k : ℕ) (hk0 : 0 < k) :
    QuasiMeasurePreserving Prod.fst (frugalCouplingMeasure G k hk0) (frugalLaw G k hk0) := by
  unfold frugalCouplingMeasure
  exact Measure.quasiMeasurePreserving_fst

/-- Randomized probability integral transform for the discrete stopping time `frugalTauVertex`:
for `p = (ω, u)` with `n = (τ_v ω).toNat`, `W_v(ω, u) = P(τ_v < n) + u · P(τ_v = n)`. -/
noncomputable def randomizedCDF (k : ℕ) (hk0 : 0 < k) (v : V)
    (p : (ℕ → (V → Fin k)) × ℝ) : ℝ :=
  let n := (frugalTauVertex G k v p.1).toNat
  (frugalLaw G k hk0).real {ω | frugalTauVertex G k v ω < (n : ℕ∞)} +
    p.2 * (frugalLaw G k hk0).real {ω | frugalTauVertex G k v ω = (n : ℕ∞)}

/-- Measurability of `randomizedCDF`. -/
@[fun_prop]
theorem measurable_randomizedCDF (k : ℕ) (hk0 : 0 < k) (v : V) :
    Measurable (randomizedCDF G k hk0 v) := by
  unfold randomizedCDF
  have h1 : Measurable fun ω : ℕ → (V → Fin k) ↦
      (frugalLaw G k hk0).real
        {ω' | frugalTauVertex G k v ω' < ((frugalTauVertex G k v ω).toNat : ℕ∞)} :=
    (measurable_from_top : Measurable fun x : ℕ∞ ↦
      (frugalLaw G k hk0).real {ω' | frugalTauVertex G k v ω' < (x.toNat : ℕ∞)}).comp
      (measurable_frugalTauVertex G k v)
  have h2 : Measurable fun ω : ℕ → (V → Fin k) ↦
      (frugalLaw G k hk0).real
        {ω' | frugalTauVertex G k v ω' = ((frugalTauVertex G k v ω).toNat : ℕ∞)} :=
    (measurable_from_top : Measurable fun x : ℕ∞ ↦
      (frugalLaw G k hk0).real {ω' | frugalTauVertex G k v ω' = (x.toNat : ℕ∞)}).comp
      (measurable_frugalTauVertex G k v)
  exact (h1.comp measurable_fst).add (measurable_snd.mul (h2.comp measurable_fst))

private theorem measurableSet_frugalTauVertex_pred (k : ℕ) (v : V) (Q : ℕ∞ → Prop) :
    MeasurableSet {ω : ℕ → (V → Fin k) | Q (frugalTauVertex G k v ω)} := by
  have h : {ω : ℕ → (V → Fin k) | Q (frugalTauVertex G k v ω)} =
      frugalTauVertex G k v ⁻¹' {x | Q x} := by
    ext ω
    rfl
  rw [h]
  exact (measurable_frugalTauVertex G k v) MeasurableSet.of_discrete

/-- The randomized probability integral transform of `frugalTauVertex` has exact law
`Uniform(0, 1)`. -/
theorem map_randomizedCDF {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    (frugalCouplingMeasure G k (by omega)).map (randomizedCDF G k (by omega) v) =
      unitUniformMeasure := by
  have hk0 : 0 < k := by omega
  let P := frugalLaw G k hk0
  let P' := frugalCouplingMeasure G k hk0
  let U := unitUniformMeasure
  let F : ℕ → ℝ := fun n ↦ P.real {ω | frugalTauVertex G k v ω ≤ (n : ℕ∞)}
  let q : ℕ → ℝ := fun n ↦ P.real {ω | frugalTauVertex G k v ω = (n : ℕ∞)}
  have hmeas_W := measurable_randomizedCDF G k hk0 v
  have _ : IsProbabilityMeasure (P'.map (randomizedCDF G k hk0 v)) :=
    ⟨by rw [Measure.map_apply hmeas_W MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Helper properties of the discrete CDF `F` and PMF `q`.
  have hF0 : F 0 = 0 := by
    have hempty : {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω ≤ (0 : ℕ∞)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (one_le_frugalTauVertex G k v ω)
    dsimp only [F]
    rw [Nat.cast_zero, hempty, measureReal_empty]
  have hlt_eq (n : ℕ) (hn : 1 ≤ n) :
      P.real {ω | frugalTauVertex G k v ω < (n : ℕ∞)} = F (n - 1) := by
    have hset : {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω < (n : ℕ∞)} =
        {ω | frugalTauVertex G k v ω ≤ ((n - 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      induction hx : frugalTauVertex G k v ω using ENat.recTopCoe with
      | top => simp
      | coe r =>
        simp only [Nat.cast_lt, Nat.cast_le]
        omega
    rw [hset]
  have hF_succ (n : ℕ) : F (n + 1) = F n + q (n + 1) := by
    have hdisj : Disjoint
        {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω ≤ (n : ℕ∞)}
        {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω = ((n + 1 : ℕ) : ℕ∞)} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      rw [Set.mem_ofPred_eq] at h1 h2
      rw [h2] at h1
      exact absurd (Nat.cast_le.mp h1) (by omega)
    have hunion :
        {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω ≤ ((n + 1 : ℕ) : ℕ∞)} =
          {ω | frugalTauVertex G k v ω ≤ (n : ℕ∞)} ∪
            {ω | frugalTauVertex G k v ω = ((n + 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      induction hx : frugalTauVertex G k v ω using ENat.recTopCoe with
      | top =>
        have hne1 : ((n + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
        have hne0 : (n : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
        exact ⟨fun h ↦ absurd (top_le_iff.mp h) hne1, fun h ↦ by
          rcases h with h | h
          · exact absurd (top_le_iff.mp h) hne0
          · exact absurd h.symm hne1⟩
      | coe r =>
        simp only [Nat.cast_le, Nat.cast_inj]
        omega
    have hm2 : MeasurableSet
        {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω = ((n + 1 : ℕ) : ℕ∞)} :=
      (measurable_frugalTauVertex G k v) (MeasurableSet.singleton _)
    dsimp only [F, q]
    rw [hunion, measureReal_union hdisj hm2]
  have hF_mono : Monotone F := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [hF_succ]
    linarith [measureReal_nonneg (μ := P)
      (s := {ω | frugalTauVertex G k v ω = ((n + 1 : ℕ) : ℕ∞)})]
  have hF_tendsto : Filter.Tendsto F Filter.atTop (nhds 1) := by
    have h1_sub (n : ℕ) : 1 - F n = P.real {ω | (n : ℕ∞) < frugalTauVertex G k v ω} := by
      have hcompl : {ω : ℕ → (V → Fin k) | (n : ℕ∞) < frugalTauVertex G k v ω} =
          {ω | frugalTauVertex G k v ω ≤ (n : ℕ∞)}ᶜ := by
        ext ω
        simp [not_le]
      rw [hcompl,
        measureReal_compl (measurableSet_frugalTauVertex_pred G k v (· ≤ (n : ℕ∞))),
        probReal_univ]
    have htail_zero :
        Filter.Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℕ∞) < frugalTauVertex G k v ω})
          Filter.atTop (nhds 0) := by
      have hdiv_top : Filter.Tendsto (fun n : ℕ ↦ (n - 1) / 2) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨2 * b + 1, fun n hn ↦ by omega⟩
      have hupper :
          Filter.Tendsto (fun n : ℕ ↦ (1 - (Real.exp 1)⁻¹) * frugalQ ^ ((n - 1) / 2))
            Filter.atTop (nhds 0) := by
        have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one frugalQ_pos.le frugalQ_lt_one).comp
          hdiv_top
        simpa using hpow.const_mul (1 - (Real.exp 1)⁻¹)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hsub : P.real {ω | (n : ℕ∞) < frugalTauVertex G k v ω} ≤
          P.real {ω | ((2 * ((n - 1) / 2) + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        refine lt_of_le_of_lt ?_ hω
        exact_mod_cast (by omega : 2 * ((n - 1) / 2) + 1 ≤ n)
      exact hsub.trans (frugalTauVertex_tail_odd G hk v ((n - 1) / 2))
    have hsub : F = fun n : ℕ ↦ 1 - P.real {ω | (n : ℕ∞) < frugalTauVertex G k v ω} := by
      funext n
      linarith [h1_sub n]
    rw [hsub]
    simpa using tendsto_const_nhds.sub htail_zero
  -- Almost every `ω` has finite `τ_v ω` with positive point mass `q (τ_v ω).toNat > 0`.
  have hae_pos_mass :
      ∀ᵐ ω ∂P, frugalTauVertex G k v ω ≠ ⊤ ∧ 0 < q (frugalTauVertex G k v ω).toNat := by
    have hnull_union :
        P (⋃ (n : ℕ) (_ : q n = 0), {ω | frugalTauVertex G k v ω = (n : ℕ∞)}) = 0 := by
      refine measure_iUnion_null fun n ↦ measure_iUnion_null fun hqn ↦ ?_
      exact (ENNReal.toReal_eq_zero_iff _).mp hqn |>.resolve_right (measure_ne_top P _)
    have hae_not_zero :
        ∀ᵐ ω ∂P, ω ∉ ⋃ (n : ℕ) (_ : q n = 0), {ω | frugalTauVertex G k v ω = (n : ℕ∞)} :=
      compl_mem_ae_iff.mpr (by simpa using hnull_union)
    filter_upwards [ae_frugalTauVertex_ne_top G hk v, hae_not_zero] with ω hne hnot
    refine ⟨hne, ?_⟩
    have hge : 0 ≤ q (frugalTauVertex G k v ω).toNat := measureReal_nonneg
    refine lt_of_le_of_ne hge fun hzero ↦ hnot ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(frugalTauVertex G k v ω).toNat, hzero.symm, (ENat.natCast_toNat hne).symm⟩
  -- Helper: evaluate `U (Set.Iic x)` for any real `x`.
  have hU_Iic (x : ℝ) : U (Set.Iic x) =
      if x ≤ 0 then 0 else if x ≤ 1 then ENNReal.ofReal x else 1 := by
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from rfl,
      Measure.restrict_apply measurableSet_Iic]
    by_cases hx0 : x ≤ 0
    · rw [ite_eq_left hx0]
      have hempty : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        linarith
      rw [hempty, measure_empty]
    · rw [ite_eq_right hx0]
      push Not at hx0
      by_cases hx1 : x ≤ 1
      · rw [ite_eq_left hx1]
        rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · have heq : Set.Iic (1 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩
          rw [heq, Real.volume_Ioo]
          norm_num
        · have heq : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 x := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_le_of_lt h2 hx1'⟩⟩
          rw [heq, Real.volume_Ioc, sub_zero]
      · rw [ite_eq_right hx1]
        have heq : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.2], h⟩⟩
        rw [heq, Real.volume_Ioo]
        norm_num
  -- Check CDF equality for every `s : ℝ`.
  apply Measure.eq_of_cdf
  ext s
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply hmeas_W measurableSet_Iic]
  congr 1
  have hprod : P' (randomizedCDF G k hk0 v ⁻¹' Set.Iic s) =
      ∫⁻ ω, U {u : ℝ | randomizedCDF G k hk0 v (ω, u) ≤ s} ∂P := by
    have hpre : MeasurableSet (randomizedCDF G k hk0 v ⁻¹' Set.Iic s) :=
      hmeas_W measurableSet_Iic
    exact Measure.prod_apply hpre
  rw [hprod]
  -- Helper: evaluate slice `U {u | W (ω, u) ≤ s}` when `q n > 0`.
  have hslice_eq (ω : ℕ → (V → Fin k)) (hne : frugalTauVertex G k v ω ≠ ⊤)
      (hqpos : 0 < q (frugalTauVertex G k v ω).toNat) :
      let n := (frugalTauVertex G k v ω).toNat
      U {u : ℝ | randomizedCDF G k hk0 v (ω, u) ≤ s} =
        U (Set.Iic ((s - F (n - 1)) / q n)) := by
    intro n
    have hn1 : 1 ≤ n := by
      have h1 := one_le_frugalTauVertex G k v ω
      rw [← ENat.natCast_toNat hne] at h1
      exact_mod_cast h1
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, randomizedCDF]
    rw [hlt_eq n hn1]
    change F (n - 1) + u * q n ≤ s ↔ u ≤ (s - F (n - 1)) / q n
    rw [le_div_iff₀ hqpos]
    constructor <;> intro h <;> linarith
  by_cases hs0 : s ≤ 0
  · rw [hU_Iic, ite_eq_left hs0]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hmeas_W measurableSet_Iic))).mpr ?_
    filter_upwards [hae_pos_mass] with ω ⟨hne, hqpos⟩
    dsimp only [Pi.zero_apply]
    change U {u : ℝ | randomizedCDF G k hk0 v (ω, u) ≤ s} = 0
    rw [hslice_eq ω hne hqpos, hU_Iic]
    have hle0 : (s - F ((frugalTauVertex G k v ω).toNat - 1)) /
        q (frugalTauVertex G k v ω).toNat ≤ 0 := by
      have hF_nn : 0 ≤ F ((frugalTauVertex G k v ω).toNat - 1) := measureReal_nonneg
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hqpos.le
    rw [ite_eq_left hle0]
  · push Not at hs0
    by_cases hs1 : 1 ≤ s
    · have hU1 : U (Set.Iic s) = 1 := by
        rw [hU_Iic, ite_eq_right (not_le.mpr hs0)]
        rcases eq_or_lt_of_le hs1 with rfl | hlt
        · simp
        · rw [ite_eq_right (not_le.mpr hlt)]
      rw [hU1]
      have hae1 : (fun ω ↦ U {u : ℝ | randomizedCDF G k hk0 v (ω, u) ≤ s}) =ᵐ[P] fun _ ↦ 1 := by
        filter_upwards [hae_pos_mass] with ω ⟨hne, hqpos⟩
        have hn1 : 1 ≤ (frugalTauVertex G k v ω).toNat := by
          have h1 := one_le_frugalTauVertex G k v ω
          rw [← ENat.natCast_toNat hne] at h1
          exact_mod_cast h1
        rw [hslice_eq ω hne hqpos, hU_Iic]
        have hF_le1 : F (frugalTauVertex G k v ω).toNat ≤ 1 := measureReal_le_one
        have hstep : F ((frugalTauVertex G k v ω).toNat - 1) + q (frugalTauVertex G k v ω).toNat =
            F (frugalTauVertex G k v ω).toNat := by
          have := (hF_succ ((frugalTauVertex G k v ω).toNat - 1)).symm
          rwa [Nat.sub_add_cancel hn1] at this
        have hge1 : 1 ≤ (s - F ((frugalTauVertex G k v ω).toNat - 1)) /
            q (frugalTauVertex G k v ω).toNat := by
          rw [one_le_div hqpos]
          linarith
        rw [ite_eq_right (by linarith)]
        rcases eq_or_lt_of_le hge1 with hEq | hlt
        · rw [← hEq, ite_eq_left le_rfl, ENNReal.ofReal_one]
        · rw [ite_eq_right (not_le.mpr hlt)]
      rw [lintegral_congr_ae hae1, lintegral_one, measure_univ]
    · push Not at hs1
      -- Main case `0 < s < 1`: locate the unique jump index `N ≥ 1` with `F (N - 1) < s ≤ F N`.
      have hU_s : U (Set.Iic s) = ENNReal.ofReal s := by
        rw [hU_Iic, ite_eq_right (not_le.mpr hs0), ite_eq_left hs1.le]
      rw [hU_s]
      have hex : ∃ n : ℕ, s ≤ F n := by
        have hev := (tendsto_order.mp hF_tendsto).1 s hs1
        rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
        exact ⟨n, (hn n le_rfl).le⟩
      classical
      let N : ℕ := Nat.find hex
      have hFN : s ≤ F N := Nat.find_spec hex
      have hN_pos : 1 ≤ N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0, hF0] at hFN
        linarith
      have hFN1_lt : F (N - 1) < s := by
        have hmin := Nat.find_min hex (show N - 1 < N by omega)
        exact lt_of_not_ge hmin
      have hFN_eq : F N = F (N - 1) + q N := by
        have := hF_succ (N - 1)
        rwa [Nat.sub_add_cancel hN_pos] at this
      have hqN_pos : 0 < q N := by linarith
      let Blt : Set (ℕ → (V → Fin k)) := {ω | frugalTauVertex G k v ω < (N : ℕ∞)}
      let Beq : Set (ℕ → (V → Fin k)) := {ω | frugalTauVertex G k v ω = (N : ℕ∞)}
      have hBlt_m : MeasurableSet Blt := measurableSet_frugalTauVertex_pred G k v (· < (N : ℕ∞))
      have hBeq_m : MeasurableSet Beq :=
        (measurable_frugalTauVertex G k v) (MeasurableSet.singleton _)
      let c : ℝ≥0∞ := ENNReal.ofReal ((s - F (N - 1)) / q N)
      have hae_decomp :
          (fun ω ↦ U {u : ℝ | randomizedCDF G k hk0 v (ω, u) ≤ s}) =ᵐ[P]
            fun ω ↦ Blt.indicator (1 : (ℕ → (V → Fin k)) → ℝ≥0∞) ω +
              Beq.indicator (fun _ ↦ c) ω := by
        filter_upwards [hae_pos_mass] with ω ⟨hne, hqpos⟩
        let n := (frugalTauVertex G k v ω).toNat
        have hcoe : (n : ℕ∞) = frugalTauVertex G k v ω := ENat.natCast_toNat hne
        have hn1 : 1 ≤ n := by
          have h1 := one_le_frugalTauVertex G k v ω
          rw [← hcoe] at h1
          exact_mod_cast h1
        have hFn_eq : F n = F (n - 1) + q n := by
          have := hF_succ (n - 1)
          rwa [Nat.sub_add_cancel hn1] at this
        rw [hslice_eq ω hne hqpos, hU_Iic]
        rcases lt_trichotomy n N with hlt | heq | hgt
        · have hmem_lt : ω ∈ Blt := by
            simp only [Blt, Set.mem_ofPred_eq, ← hcoe]; exact_mod_cast hlt
          have hnot_eq : ω ∉ Beq := by
            simp only [Beq, Set.mem_ofPred_eq, ← hcoe]; exact_mod_cast hlt.ne
          rw [Set.indicator_of_mem hmem_lt, Set.indicator_of_notMem hnot_eq, Pi.one_apply, add_zero]
          have hFn_le : F n ≤ F (N - 1) := hF_mono (by omega)
          have hge1 : 1 < (s - F (n - 1)) / q n := by
            rw [one_lt_div hqpos]
            linarith
          rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hge1)]
        · have hnot_lt : ω ∉ Blt := by
            simp only [Blt, Set.mem_ofPred_eq, ← hcoe, heq, lt_irrefl, not_false_eq_true]
          have hmem_eq : ω ∈ Beq := by
            simp only [Beq, Set.mem_ofPred_eq, ← hcoe, heq]
          rw [Set.indicator_of_notMem hnot_lt, Set.indicator_of_mem hmem_eq, zero_add]
          have hpos_r : 0 < (s - F (n - 1)) / q n := by
            rw [heq]; exact div_pos (by linarith) hqN_pos
          have hle1_r : (s - F (n - 1)) / q n ≤ 1 := by
            rw [heq, div_le_one hqN_pos]; linarith
          rw [ite_eq_right (not_le.mpr hpos_r), ite_eq_left hle1_r]
          change ENNReal.ofReal ((s - F (n - 1)) / q n) = c
          rw [heq]
        · have hnot_lt : ω ∉ Blt := by
            simp only [Blt, Set.mem_ofPred_eq, ← hcoe, not_lt]; exact_mod_cast hgt.le
          have hnot_eq : ω ∉ Beq := by
            simp only [Beq, Set.mem_ofPred_eq, ← hcoe]; exact_mod_cast hgt.ne'
          rw [Set.indicator_of_notMem hnot_lt, Set.indicator_of_notMem hnot_eq, add_zero]
          have hFN_le : F N ≤ F (n - 1) := hF_mono (by omega)
          have hle0_r : (s - F (n - 1)) / q n ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hqpos.le
          rw [ite_eq_left hle0_r]
      rw [lintegral_congr_ae hae_decomp,
        lintegral_add_left (measurable_one.indicator hBlt_m),
        lintegral_indicator hBlt_m, lintegral_indicator hBeq_m,
        Pi.one_def, lintegral_one, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      have hP_Blt : P Blt = ENNReal.ofReal (F (N - 1)) := by
        rw [← hlt_eq N hN_pos, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P Blt)]
      have hP_Beq : P Beq = ENNReal.ofReal (q N) := by
        rw [show q N = P.real Beq from rfl, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top P Beq)]
      rw [hP_Blt, hP_Beq]
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hqN_pos.le),
        div_mul_cancel₀ _ hqN_pos.ne',
        ← ENNReal.ofReal_add measureReal_nonneg (by linarith)]
      congr 1
      ring

/-- Simultaneously coupled dominating random variable for player `v` on the enlarged product
space `(ℕ → (V → Fin k)) × ℝ`. -/
noncomputable def coupledDomVar (k : ℕ) (hk0 : 0 < k) (v : V)
    (p : (ℕ → (V → Fin k)) × ℝ) : ℝ :=
  frugalDomQuantile (randomizedCDF G k hk0 v p)

/-- Measurability of `coupledDomVar`. -/
@[fun_prop]
theorem measurable_coupledDomVar (k : ℕ) (hk0 : 0 < k) (v : V) :
    Measurable (coupledDomVar G k hk0 v) :=
  measurable_frugalDomQuantile.comp (measurable_randomizedCDF G k hk0 v)

/-- Every coupled variable `coupledDomVar G k hk0 v` has exact marginal law `frugalDomMeasure`. -/
theorem hasLaw_coupledDomVar {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    HasLaw (coupledDomVar G k (by omega) v) frugalDomMeasure
      (frugalCouplingMeasure G k (by omega)) := by
  have hk0 : 0 < k := by omega
  refine ⟨(measurable_coupledDomVar G k hk0 v).aemeasurable, ?_⟩
  change (frugalCouplingMeasure G k hk0).map (frugalDomQuantile ∘ randomizedCDF G k hk0 v) =
    frugalDomMeasure
  rw [← Measure.map_map measurable_frugalDomQuantile (measurable_randomizedCDF G k hk0 v),
    map_randomizedCDF G hk v, map_frugalDomQuantile_unitUniform]

/-- Almost surely on the enlarged product space,
`frugalTauVertexReal G k v p.1 ≤ coupledDomVar G k hk0 v p`. -/
theorem ae_frugalTauVertexReal_le_coupledDomVar {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    ∀ᵐ p ∂(frugalCouplingMeasure G k (by omega)),
      frugalTauVertexReal G k v p.1 ≤ coupledDomVar G k (by omega) v p := by
  have hk0 : 0 < k := by omega
  let P := frugalLaw G k hk0
  let q : ℕ → ℝ := fun n ↦ P.real {ω | frugalTauVertex G k v ω = (n : ℕ∞)}
  have hae_pos_mass :
      ∀ᵐ ω ∂P, frugalTauVertex G k v ω ≠ ⊤ ∧ 0 < q (frugalTauVertex G k v ω).toNat := by
    have hnull_union :
        P (⋃ (n : ℕ) (_ : q n = 0), {ω | frugalTauVertex G k v ω = (n : ℕ∞)}) = 0 := by
      refine measure_iUnion_null fun n ↦ measure_iUnion_null fun hqn ↦ ?_
      exact (ENNReal.toReal_eq_zero_iff _).mp hqn |>.resolve_right (measure_ne_top P _)
    have hae_not_zero :
        ∀ᵐ ω ∂P, ω ∉ ⋃ (n : ℕ) (_ : q n = 0), {ω | frugalTauVertex G k v ω = (n : ℕ∞)} :=
      compl_mem_ae_iff.mpr (by simpa using hnull_union)
    filter_upwards [ae_frugalTauVertex_ne_top G hk v, hae_not_zero] with ω hne hnot
    refine ⟨hne, ?_⟩
    have hge : 0 ≤ q (frugalTauVertex G k v ω).toNat := measureReal_nonneg
    refine lt_of_le_of_ne hge fun hzero ↦ hnot ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(frugalTauVertex G k v ω).toNat, hzero.symm, (ENat.natCast_toNat hne).symm⟩
  have hae_u : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hae_prod :
      ∀ᵐ p ∂(frugalCouplingMeasure G k hk0),
        (frugalTauVertex G k v p.1 ≠ ⊤ ∧ 0 < q (frugalTauVertex G k v p.1).toNat) ∧
          p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold frugalCouplingMeasure
    have h1 : ∀ᵐ p ∂(P.prod unitUniformMeasure),
        frugalTauVertex G k v p.1 ≠ ⊤ ∧ 0 < q (frugalTauVertex G k v p.1).toNat :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_pos_mass
    have h2 : ∀ᵐ p ∂(P.prod unitUniformMeasure), p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_u
    exact h1.and h2
  filter_upwards [hae_prod] with ⟨ω, u⟩ ⟨⟨hne, hqpos⟩, hu0, hu1⟩
  let n := (frugalTauVertex G k v ω).toNat
  have hcoe : (n : ℕ∞) = frugalTauVertex G k v ω := ENat.natCast_toNat hne
  have hn1 : 1 ≤ n := by
    have h1 := one_le_frugalTauVertex G k v ω
    rw [← hcoe] at h1
    exact_mod_cast h1
  rw [frugalTauVertexReal_eq_toNat, coupledDomVar]
  change (n : ℝ) ≤ frugalDomQuantile (randomizedCDF G k hk0 v (ω, u))
  -- Upper bound `W < 1`:
  have hW_lt1 : randomizedCDF G k hk0 v (ω, u) < 1 := by
    dsimp only [randomizedCDF]
    have hdisj : Disjoint
        {ω' : ℕ → (V → Fin k) | frugalTauVertex G k v ω' < (n : ℕ∞)}
        {ω' : ℕ → (V → Fin k) | frugalTauVertex G k v ω' = (n : ℕ∞)} := by
      rw [Set.disjoint_left]
      intro ω' h1 h2
      rw [Set.mem_ofPred_eq] at h1 h2
      exact (ne_of_lt h1) h2
    have hsum_le :
        P.real {ω' | frugalTauVertex G k v ω' < (n : ℕ∞)} + q n ≤ 1 := by
      have hm2 : MeasurableSet {ω' : ℕ → (V → Fin k) | frugalTauVertex G k v ω' = (n : ℕ∞)} :=
        (measurable_frugalTauVertex G k v) (MeasurableSet.singleton _)
      rw [← measureReal_union hdisj hm2]
      exact measureReal_le_one
    have hmul_lt : u * q n < q n := by nlinarith
    linarith
  rcases eq_or_lt_of_le hn1 with hn_eq1 | hn_ge2
  · rw [← hn_eq1, Nat.cast_one]
    unfold frugalDomQuantile
    split_ifs with hcond
    · have hratio : (1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb < 1 := by
        rw [div_lt_one frugalMixProb_pos]
        linarith [hcond.1]
      have hpos : 0 < (1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb :=
        div_pos (by linarith [hcond.2]) frugalMixProb_pos
      have hlog : Real.log ((1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb) < 0 :=
        Real.log_neg hpos hratio
      have hmul : (2 / frugalMu) *
          Real.log ((1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb) < 0 :=
        mul_neg_of_pos_of_neg (div_pos (by norm_num) frugalMu_pos) hlog
      linarith
    · exact le_rfl
  · -- Case `n ≥ 2`: show `P(τ_v > n - 1) ≤ p₀ * exp(-(μ / 2) * (n - 1))`.
    have htail_n1 :
        P.real {ω' | ((n - 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'} ≤
          frugalMixProb * Real.exp (-(frugalMu / 2) * ((n : ℝ) - 1)) := by
      let m := (n - 2) / 2
      have h2m1_le : 2 * m + 1 ≤ n - 1 := by omega
      have hsub : P.real {ω' | ((n - 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'} ≤
          P.real {ω' | ((2 * m + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'} := by
        refine measureReal_mono fun ω' hω' ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω' ⊢
        exact lt_of_le_of_lt (by exact_mod_cast h2m1_le) hω'
      have htail := hsub.trans (frugalTauVertex_tail_odd G hk v m)
      have hdom_eq : frugalMixProb * Real.exp (-(frugalMu / 2) * ((n : ℝ) - 1)) =
          (1 - (Real.exp 1)⁻¹) * frugalQ ^ (((n : ℝ) - 1) / 2 - 1) := by
        rw [exp_neg_half_frugalMu_mul, frugalMixProb_eq, div_mul_eq_mul_div, mul_div_assoc,
          Real.rpow_sub frugalQ_pos, Real.rpow_one]
      rw [hdom_eq]
      have hexp_le : ((n : ℝ) - 1) / 2 - 1 ≤ (m : ℝ) := by
        have hm_ge : n - 1 ≤ 2 * m + 2 := by omega
        have hm_cast : ((n - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hm_ge
        rw [Nat.cast_sub hn1, Nat.cast_one] at hm_cast
        linarith
      have h1e_nn : (0 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
        have : (Real.exp 1)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (Real.exp_pos 1)]
          exact Real.one_le_exp zero_le_one
        linarith
      calc
        P.real {ω' | ((n - 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'}
          ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := htail
        _ = (1 - (Real.exp 1)⁻¹) * frugalQ ^ (m : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ (((n : ℝ) - 1) / 2 - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge frugalQ_pos frugalQ_lt_one.le hexp_le) h1e_nn
    have hlt_eq :
        P.real {ω' | frugalTauVertex G k v ω' < (n : ℕ∞)} =
          1 - P.real {ω' | ((n - 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'} := by
      have hcompl :
          {ω' : ℕ → (V → Fin k) | frugalTauVertex G k v ω' < (n : ℕ∞)} =
            {ω' | ((n - 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω'}ᶜ := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        induction hx : frugalTauVertex G k v ω' using ENat.recTopCoe with
        | top => simp
        | coe r =>
          simp only [Nat.cast_lt, Nat.cast_le]
          omega
      rw [hcompl,
        measureReal_compl (measurableSet_frugalTauVertex_pred G k v (((n - 1 : ℕ) : ℕ∞) < ·)),
        probReal_univ]
    have hW_gt : 1 - frugalMixProb * Real.exp (-(frugalMu / 2) * ((n : ℝ) - 1)) <
        randomizedCDF G k hk0 v (ω, u) := by
      dsimp only [randomizedCDF]
      rw [hlt_eq]
      have huq : 0 < u * q n := mul_pos hu0 hqpos
      linarith
    have hcond1 : 1 - frugalMixProb < randomizedCDF G k hk0 v (ω, u) := by
      have hexp_le1 : Real.exp (-(frugalMu / 2) * ((n : ℝ) - 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [frugalMu_pos]
      nlinarith [frugalMixProb_pos]
    unfold frugalDomQuantile
    rw [ite_eq_left ⟨hcond1, hW_lt1⟩]
    have hratio_lt :
        (1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb <
          Real.exp (-(frugalMu / 2) * ((n : ℝ) - 1)) := by
      rw [div_lt_iff₀ frugalMixProb_pos]
      linarith
    have hratio_pos : 0 < (1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb :=
      div_pos (by linarith) frugalMixProb_pos
    have hlog_lt :
        Real.log ((1 - randomizedCDF G k hk0 v (ω, u)) / frugalMixProb) <
          -(frugalMu / 2) * ((n : ℝ) - 1) := by
      have := Real.log_lt_log hratio_pos hratio_lt
      rwa [Real.log_exp] at this
    have hmul_lt := mul_lt_mul_of_pos_left hlog_lt
      (div_pos (by norm_num : (0 : ℝ) < 2) frugalMu_pos)
    have hcancel : (2 / frugalMu) * (-(frugalMu / 2) * ((n : ℝ) - 1)) = -((n : ℝ) - 1) := by
      field_simp [frugalMu_pos.ne']
    linarith

end SimultaneousCoupling

section MaximalDependenceBounds

/-- `MemLp` is preserved by finite nonempty pointwise maxima (`Finset.sup'`). -/
theorem memLp_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hX : ∀ i ∈ s, MemLp (X i) p P) :
    MemLp (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hX a (Finset.mem_singleton_self a)
    · have hfn : (fun ω ↦ (insert a t).sup' hs (fun i ↦ X i ω)) =
          fun ω ↦ max (X a ω) (t.sup' ht (fun i ↦ X i ω)) := by
        ext ω
        exact Finset.sup'_insert ht (f := fun i ↦ X i ω)
      rw [hfn]
      exact (hX a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

/-- **Lai–Robbins (1976) expectation upper bound** for the maximum of arbitrarily dependent
integrable random variables: for any real threshold `a`,
`E[max_v X_v] ≤ a + ∑_v E[max(X_v - a, 0)]`. -/
theorem integral_sup'_le_lai_robbins {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V] [Nonempty V] {X : V → Ω → ℝ}
    (hX : ∀ v, Integrable (X v) P) (a : ℝ) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω) ∂P ≤
      a + ∑ v : V, ∫ ω, max (X v ω - a) 0 ∂P := by
  have hsup_int : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω)) P :=
    memLp_one_iff_integrable.mp
      (memLp_finset_sup' Finset.univ_nonempty fun v _ ↦ memLp_one_iff_integrable.mpr (hX v))
  have hmax_int (v : V) : Integrable (fun ω ↦ max (X v ω - a) 0) P :=
    ((hX v).sub (integrable_const a)).sup (integrable_const 0)
  have hrhs_int : Integrable (fun ω ↦ a + ∑ v : V, max (X v ω - a) 0) P :=
    (integrable_const a).add (integrable_finsetSum Finset.univ fun v _ ↦ hmax_int v)
  have hpt (ω : Ω) :
      Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω) ≤
        a + ∑ v : V, max (X v ω - a) 0 := by
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v ↦ X v ω)
    rw [hv₀]
    have hsingle : max (X v₀ ω - a) 0 ≤ ∑ v : V, max (X v ω - a) 0 :=
      Finset.single_le_sum (fun v _ ↦ le_max_right (X v ω - a) 0) (Finset.mem_univ v₀)
    have hle : X v₀ ω - a ≤ max (X v₀ ω - a) 0 := le_max_left _ _
    linarith
  calc
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω) ∂P
      ≤ ∫ ω, (a + ∑ v : V, max (X v ω - a) 0) ∂P :=
        integral_mono hsup_int hrhs_int hpt
    _ = a + ∑ v : V, ∫ ω, max (X v ω - a) 0 ∂P := by
        rw [integral_add (integrable_const a)
          (integrable_finsetSum Finset.univ fun v _ ↦ hmax_int v),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum Finset.univ fun v _ ↦ hmax_int v]

/-- **Rychlik (2008) variance bound** for the maximum of `n` identically distributed (possibly
dependent) square-integrable random variables: `Var[max_v X_v] ≤ n · Var[X₁]`. -/
theorem variance_sup'_le_card_mul {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype V] [Nonempty V] {X : V → Ω → ℝ} {μ₀ : Measure ℝ}
    (hX : ∀ v, HasLaw (X v) μ₀ P) (hL2 : MemLp id 2 μ₀) :
    variance (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω)) P ≤
      (Fintype.card V : ℝ) * variance id μ₀ := by
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω)
  let m : ℝ := ∫ x, x ∂μ₀
  have hX_L2 (v : V) : MemLp (X v) 2 P := by
    have hlaw := hX v
    have hL2_map : MemLp id 2 (P.map (X v)) := hlaw.map_eq.symm ▸ hL2
    have h := (memLp_map_measure_iff (p := 2) hL2_map.aestronglyMeasurable hlaw.aemeasurable).mp
      hL2_map
    simpa [Function.comp_def] using h
  have hM_L2 : MemLp M 2 P := memLp_finset_sup' Finset.univ_nonempty fun v _ ↦ hX_L2 v
  have hM_sub_L2 : MemLp (fun ω ↦ M ω - m) 2 P := hM_L2.sub (memLp_const m)
  have hX_sub_L2 (v : V) : MemLp (fun ω ↦ X v ω - m) 2 P := (hX_L2 v).sub (memLp_const m)
  have hM_sq_int : Integrable (fun ω ↦ (M ω - m) ^ 2) P :=
    (memLp_two_iff_integrable_sq hM_sub_L2.aestronglyMeasurable).mp hM_sub_L2
  have hX_sq_int (v : V) : Integrable (fun ω ↦ (X v ω - m) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hX_sub_L2 v).aestronglyMeasurable).mp (hX_sub_L2 v)
  have hpt (ω : Ω) : (M ω - m) ^ 2 ≤ ∑ v : V, (X v ω - m) ^ 2 := by
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v ↦ X v ω)
    change (Finset.univ.sup' Finset.univ_nonempty (fun v ↦ X v ω) - m) ^ 2 ≤ _
    rw [hv₀]
    exact Finset.single_le_sum (fun v _ ↦ sq_nonneg (X v ω - m)) (Finset.mem_univ v₀)
  have hvar_v (v : V) : ∫ ω, (X v ω - m) ^ 2 ∂P = variance id μ₀ := by
    have hlaw := hX v
    have hmean_v : ∫ ω, X v ω ∂P = m := hlaw.integral_eq
    rw [← hmean_v, ← variance_eq_integral hlaw.aemeasurable, ← hlaw.map_eq,
      variance_map measurable_id.aemeasurable hlaw.aemeasurable]
    rfl
  calc
    variance M P = variance (fun ω ↦ M ω - m) P :=
      (variance_sub_const hM_L2.aestronglyMeasurable m).symm
    _ ≤ ∫ ω, (M ω - m) ^ 2 ∂P :=
      variance_le_expectation_sq hM_sub_L2.aestronglyMeasurable
    _ ≤ ∫ ω, ∑ v : V, (X v ω - m) ^ 2 ∂P :=
      integral_mono hM_sq_int (integrable_finsetSum Finset.univ fun v _ ↦ hX_sq_int v) hpt
    _ = ∑ v : V, ∫ ω, (X v ω - m) ^ 2 ∂P :=
      integral_finsetSum Finset.univ fun v _ ↦ hX_sq_int v
    _ = (Fintype.card V : ℝ) * variance id μ₀ := by
      simp_rw [hvar_v]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end MaximalDependenceBounds

end Papers.arxiv_2106_00402

