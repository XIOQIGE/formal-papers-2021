module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.SingleChangeConsistency

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Concrete Intended-Domain Witness for Single Change-Point Consistency

This module constructs an explicit product-Bernoulli probability space witness for Theorem 1
(`single_change_point_consistency`) of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.exists_single_change_point_consistency_witness`: concrete product-
  Bernoulli model (`Measure.pi` and `Measure.infinitePi`) with `V = 2`, `u = 1`, `\gamma^* = 1 / 2`,
  `p_1 = (3/4, 1/2)`, and `p_2 = (1/4, 1/2)` satisfying all hypotheses and the consistency
  conclusion of `single_change_point_consistency` simultaneously.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Non-vacuity witness for Theorem 1 (lines 283–289):
  `exists_single_change_point_consistency_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

namespace Papers.arxiv_2105_05341

private noncomputable def witnessBernoulliParam (N : ℕ) (j : Fin 2) (t : Fin N) : unitInterval :=
  let q1 : Fin 2 → unitInterval := ![⟨3 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩]
  let q2 : Fin 2 → unitInterval := ![⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩]
  if t.1 + 1 ≤ N / 2 then q1 j else q2 j

private noncomputable def witnessRowMeasure (N : ℕ) : Measure (Fin 2 → Fin N → ℕ) :=
  Measure.pi fun j : Fin 2 ↦ Measure.pi fun t : Fin N ↦
    Ber((1 : ℕ), 0, witnessBernoulliParam N j t)

private lemma isProbabilityMeasure_witnessRowMeasure (N : ℕ) :
    IsProbabilityMeasure (witnessRowMeasure N) := by
  dsimp only [witnessRowMeasure]; infer_instance

private noncomputable def argminPrefix (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      let best := argminPrefix f (k + 1)
      if f (k + 2) < f best then k + 2 else best

private lemma argminPrefix_bounds (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ argminPrefix f m ∧ argminPrefix f m ≤ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases m with _ | k
      · simp [argminPrefix]
      · obtain ⟨h1, h2⟩ := ih (Nat.succ_pos k); dsimp only [argminPrefix]; split_ifs <;> omega

private lemma argminPrefix_min (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτm : τ ≤ m) :
    f (argminPrefix f m) ≤ f τ := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases m with _ | k
      · have hτ : τ = 1 := by omega
        subst hτ; simp [argminPrefix]
      · dsimp only [argminPrefix]
        split_ifs with hlt
        · by_cases hτ : τ = k + 2
          · subst hτ; exact le_rfl
          · exact hlt.le.trans (ih (Nat.succ_pos k) (by omega))
        · push Not at hlt
          by_cases hτ : τ = k + 2
          · subst hτ; exact hlt
          · exact ih (Nat.succ_pos k) (by omega)

private lemma measurable_argminPrefix {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℕ → ℝ)
    (hf : ∀ τ, Measurable (fun ω ↦ f ω τ)) (m : ℕ) :
    Measurable (fun ω ↦ argminPrefix (f ω) m) := by
  induction m with
  | zero => simp [argminPrefix, measurable_const]
  | succ m ih =>
      rcases m with _ | k
      · simp [argminPrefix, measurable_const]
      · have heq : (fun ω ↦ argminPrefix (f ω) (k + 2)) =
            fun ω ↦ if f ω (k + 2) < f ω (argminPrefix (f ω) (k + 1))
              then k + 2 else argminPrefix (f ω) (k + 1) := rfl
        rw [heq]
        have hcomp : Measurable (fun ω ↦ f ω (argminPrefix (f ω) (k + 1))) := by
          have hfin : (fun ω ↦ f ω (argminPrefix (f ω) (k + 1))) =
              fun ω ↦ ∑ τ ∈ Finset.range (k + 2),
                if argminPrefix (f ω) (k + 1) = τ then f ω τ else 0 := by
            ext ω
            have hmem := Finset.mem_range.mpr
              (Nat.lt_succ_of_le (argminPrefix_bounds (f ω) (Nat.succ_pos k)).2)
            rw [Finset.sum_eq_single (argminPrefix (f ω) (k + 1))]
            · simp
            · intro τ _ hne; simp [hne.symm]
            · intro hnot; exact absurd hmem hnot
          rw [hfin]
          exact Finset.measurable_sum _ fun τ _ ↦
            Measurable.ite (ih (measurableSet_singleton τ)) (hf τ) measurable_const
        exact Measurable.ite (measurableSet_lt (hf (k + 2)) hcomp) measurable_const ih

private lemma measurable_singleCutVariance_obj {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (E : Fin V → ℕ → Ω → ℕ) (hE : ∀ j t, Measurable (E j t))
    (N : ℕ) (τHat : Fin V → ℕ) (τ : ℕ) :
    Measurable (fun ω ↦ singleCutVariance
      (singleCutParamSeq (fun j t ↦ E j t ω) N τHat) N ((τ : ℝ) / (N : ℝ))) := by
  simp only [singleCutVariance_def]
  have hleft : ∀ j, Measurable (fun ω ↦ singleCutLeftEst (fun t ↦ E j t ω) (τHat j)) := by
    intro j; simp only [singleCutLeftEst_def]
    exact (Finset.measurable_sum _ fun t _ ↦ Measurable.ite ((hE j t) (measurableSet_singleton 1))
      measurable_const measurable_const).div_const _
  have hright : ∀ j, Measurable (fun ω ↦ singleCutRightEst (fun t ↦ E j t ω) (τHat j) N) := by
    intro j; simp only [singleCutRightEst_def]
    exact (Finset.measurable_sum _ fun t _ ↦ Measurable.ite
      ((hE j t) (measurableSet_singleton 1)) measurable_const measurable_const).div_const _
  have hcoord : ∀ t j, Measurable (fun ω ↦
      singleCutParamSeq (fun j t ↦ E j t ω) N τHat t j) := fun t j ↦ by
    simp only [singleCutParamSeq_apply]; split_ifs <;> [exact hleft j; exact hright j]
  have hmean : ∀ a b j, Measurable (fun ω ↦
      segmentMeanVec (singleCutParamSeq (fun j t ↦ E j t ω) N τHat) a b j) := fun a b j ↦ by
    simp_rw [segmentMeanVec_apply]; exact (Finset.measurable_sum _ fun t _ ↦ hcoord t j).const_mul _
  have hnorm : ∀ a b t, Measurable (fun ω ↦
      ‖singleCutParamSeq (fun j t ↦ E j t ω) N τHat t -
        segmentMeanVec (singleCutParamSeq (fun j t ↦ E j t ω) N τHat) a b‖ ^ 2) := fun a b t ↦ by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
    exact Finset.measurable_sum _ fun j _ ↦ ((hcoord t j).sub (hmean a b j)).pow_const 2
  exact ((Finset.measurable_sum _ fun t _ ↦ hnorm 0 _ t).div_const _).add
    ((Finset.measurable_sum _ fun t _ ↦ hnorm _ N t).div_const _)

/-- Concrete intended-domain witness on a product-Bernoulli probability space (`Measure.pi` and
`Measure.infinitePi`) with `V = 2`, `u = 1`, `γStar = 1 / 2`, `p₁ = ![3 / 4, 1 / 2]`, and
`p₂ = ![1 / 4, 1 / 2]`, simultaneously satisfying all hypotheses and the consistency conclusion of
`single_change_point_consistency`. -/
theorem exists_single_change_point_consistency_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (τStar : ℕ → ℕ) (E : ℕ → Fin 2 → ℕ → Ω → ℕ)
      (τHatSeq : ℕ → Fin 2 → Ω → ℕ) (τHat : ℕ → Ω → ℕ),
      let p₁ : Fin 2 → ℝ := ![3 / 4, 1 / 2]
      let p₂ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
      let γStar : ℝ := 1 / 2
      Nontrivial Ω ∧
      (0 < γStar ∧ γStar < 1) ∧
      (∀ N, 2 ≤ N → 0 < τStar N ∧ τStar N < N) ∧
      Tendsto (fun N ↦ (τStar N : ℝ) / (N : ℝ)) atTop (𝓝 γStar) ∧
      (∀ N j t, Measurable (E N j t)) ∧
      (∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1) ∧
      (∀ N j, ProbabilityTheory.iIndepFun
        (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P) ∧
      (∀ N j t, 1 ≤ t → t ≤ τStar N → ∫ ω, (E N j t ω : ℝ) ∂P = p₁ j) ∧
      (∀ N j t, τStar N < t → t ≤ N → ∫ ω, (E N j t ω : ℝ) ∂P = p₂ j) ∧
      (∀ j, p₁ j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, p₂ j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin 2, j.1 < 1 → p₁ j ≠ p₂ j) ∧
      (∀ j : Fin 2, 1 ≤ j.1 → p₁ j = p₂ j) ∧
      (∀ N j, Measurable (τHatSeq N j)) ∧
      (∀ N j ω, τHatSeq N j ω ≤ N) ∧
      (∀ j : Fin 2, j.1 < 1 → ∀ δ > 0, Tendsto
        (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1)) ∧
      (∀ j : Fin 2, 1 ≤ j.1 → ∀ δ > 0, Tendsto
        (fun N ↦ P.real {ω | min ((τHatSeq N j ω : ℝ) / (N : ℝ))
          (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) < δ}) atTop (𝓝 1)) ∧
      (∀ N, Measurable (τHat N)) ∧
      (∀ N ω, 2 ≤ N → 0 < τHat N ω ∧ τHat N ω < N) ∧
      (∀ N ω τ, 2 ≤ N → 0 < τ → τ < N →
        singleCutVariance (singleCutParamSeq (fun j t ↦ E N j t ω) N
          (fun j ↦ τHatSeq N j ω)) N ((τHat N ω : ℝ) / (N : ℝ)) ≤
        singleCutVariance (singleCutParamSeq (fun j t ↦ E N j t ω) N
          (fun j ↦ τHatSeq N j ω)) N ((τ : ℝ) / (N : ℝ))) ∧
      (∀ ε > 0, Tendsto
        (fun N ↦ P.real {ω | |(τHat N ω : ℝ) / (N : ℝ) - γStar| < ε}) atTop (𝓝 1)) := by
  let Ω : Type := Π N : ℕ, Fin 2 → Fin N → ℕ
  have hΩ_nontriv : Nontrivial Ω :=
    ⟨⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 1, fun h ↦ by
      have h01 := congrFun (congrFun (congrFun h 1) 0) ⟨0, by decide⟩; norm_num at h01⟩⟩
  have hrow_prob : ∀ N, IsProbabilityMeasure (witnessRowMeasure N) :=
    isProbabilityMeasure_witnessRowMeasure
  let P : Measure Ω := Measure.infinitePi witnessRowMeasure
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let τStar : ℕ → ℕ := fun N ↦ N / 2
  let p₁ : Fin 2 → ℝ := ![3 / 4, 1 / 2]; let p₂ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let γStar : ℝ := 1 / 2
  have hγ0 : 0 < γStar := by norm_num [γStar]
  have hγ1 : γStar < 1 := by norm_num [γStar]
  have hτStar_bnd : ∀ N, 2 ≤ N → 0 < τStar N ∧ τStar N < N := fun N hN ↦ by
    dsimp [τStar]; omega
  have hτStar_lim : Tendsto (fun N ↦ (τStar N : ℝ) / (N : ℝ)) atTop (𝓝 γStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε; refine ⟨M + 1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hdiv : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 2).symm
    have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt N (by decide))
    have hdiff : |(τStar N : ℝ) / (N : ℝ) - γStar| = ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
      dsimp [τStar, γStar]
      rw [show ((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 = -(((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ))) by
        field_simp; rw [hdiv]; ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [Real.dist_eq, hdiff]
    have h1 : ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ)) < 1 / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hN_pos]; nlinarith
    have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by gcongr; exact_mod_cast hN
    linarith
  let E : ℕ → Fin 2 → ℕ → Ω → ℕ := fun N j t ω ↦
    if h : 1 ≤ t ∧ t ≤ N then (if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0) else 0
  have hE_meas : ∀ N j t, Measurable (E N j t) := fun N j t ↦ by
    dsimp only [E]
    split_ifs with h
    · let s : Fin N := ⟨t - 1, by omega⟩
      have hpi : Measurable (fun ω : Ω ↦ ω N j s) :=
        (measurable_pi_apply s).comp ((measurable_pi_apply j).comp (measurable_pi_apply N))
      exact (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℕ) else 0)).comp hpi
    · exact measurable_const
  have hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1 := fun N j t ω ↦ by
    dsimp only [E]; split_ifs <;> simp
  have hmp_chan : ∀ N j, MeasurePreserving (fun ω : Ω ↦ ω N j) P
      (Measure.pi fun t : Fin N ↦ Ber((1 : ℕ), 0, witnessBernoulliParam N j t)) := fun N j ↦
    (measurePreserving_eval _ j).comp (measurePreserving_eval_infinitePi witnessRowMeasure N)
  have hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P := fun N j ↦ by
    let φ : Ω → (Fin N → ℕ) := fun ω ↦ ω N j; have hmp := hmp_chan N j
    let Y : Fin N → (Fin N → ℕ) → ℝ := fun t y ↦ if y t = 1 then 1 else 0
    have hY_indep := iIndepFun_pi (X := fun (_ : Fin N) (z : ℕ) ↦ if z = 1 then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_from_top (α := ℕ)).aemeasurable)
      (μ := fun t : Fin N ↦ Ber((1 : ℕ), 0, witnessBernoulliParam N j t))
    have hfun_eq : (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) =
        fun t : Fin N ↦ Y t ∘ φ := by
      ext t ω; have ht2 : t.1 < N := t.2
      have hcond : 1 ≤ t.1 + 1 ∧ t.1 + 1 ≤ N := ⟨by omega, ht2⟩
      dsimp only [E, Function.comp_apply, Y, φ]
      simp [hcond]
    rw [hfun_eq, iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_indep
    have hinter : (⋂ i ∈ S, (Y i ∘ φ) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) := by
      ext ω; simp
    have hY_meas : ∀ i : Fin N, Measurable (Y i) := fun i ↦
      (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ (hY_meas i) (hsets i hi)
    rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hY_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Set.preimage_comp, hmp.measure_preimage ((hY_meas i) (hsets i hi)).nullMeasurableSet]
  have hexp_eval : ∀ (N : ℕ) (j : Fin 2) (t : Fin N),
      ∫ ω, (if ω N j t = 1 then (1 : ℝ) else 0) ∂P = (witnessBernoulliParam N j t : ℝ) := by
    intro N j t; have hmp := (measurePreserving_eval _ t).comp (hmp_chan N j)
    let g : ℕ → ℕ := fun z ↦ if z = 1 then 1 else 0
    have hg_law : HasLaw (fun z : ℕ ↦ (g z : ℝ))
        Ber((1 : ℝ), 0, witnessBernoulliParam N j t)
        Ber((1 : ℕ), 0, witnessBernoulliParam N j t) := by
      have hg_map : Ber((1 : ℕ), 0, witnessBernoulliParam N j t).map g =
          Ber((1 : ℕ), 0, witnessBernoulliParam N j t) := by rw [map_bernoulliMeasure]; simp [g]
      have h1 := TauCeti.Probability.hasLaw_natCast_bernoulliMeasure
        (witnessBernoulliParam N j t)
      rw [← hg_map] at h1; exact h1.comp ⟨measurable_from_top.aemeasurable, rfl⟩
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hg_law.comp hmp.hasLaw)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) hint
    dsimp only [g, Function.comp_apply]; split_ifs <;> simp
  have hE_eq : ∀ N j t (ht1 : 1 ≤ t) (htN : t ≤ N),
      (fun ω ↦ (E N j t ω : ℝ)) = fun ω ↦ if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0 := by
    intro N j t ht1 htN; have hcond : 1 ≤ t ∧ t ≤ N := ⟨ht1, htN⟩
    ext ω; dsimp only [E]; simp [hcond]
  have hE_mean1 : ∀ N j t, 1 ≤ t → t ≤ τStar N → ∫ ω, (E N j t ω : ℝ) ∂P = p₁ j := by
    intro N j t ht1 htτ; dsimp only [τStar] at htτ
    rw [hE_eq N j t ht1 (htτ.trans (Nat.div_le_self N 2)), hexp_eval]
    simp only [witnessBernoulliParam]
    split_ifs <;> [fin_cases j <;> simp [p₁]; omega]
  have hE_mean2 : ∀ N j t, τStar N < t → t ≤ N → ∫ ω, (E N j t ω : ℝ) ∂P = p₂ j := by
    intro N j t htτ htN; dsimp only [τStar] at htτ
    rw [hE_eq N j t (by omega) htN, hexp_eval]
    simp only [witnessBernoulliParam]
    split_ifs <;> [omega; fin_cases j <;> simp [p₂]]
  have hp₁ : ∀ j, p₁ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> simp [p₁] <;> norm_num
  have hp₂ : ∀ j, p₂ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> simp [p₂] <;> norm_num
  have hp_sig : ∀ j : Fin 2, j.1 < 1 → p₁ j ≠ p₂ j := fun j hj ↦ by
    fin_cases j <;> simp [p₁, p₂] at hj ⊢; norm_num
  have hp_null : ∀ j : Fin 2, 1 ≤ j.1 → p₁ j = p₂ j := fun j hj ↦ by
    fin_cases j <;> simp [p₁, p₂] at hj ⊢
  let τHatSeq : ℕ → Fin 2 → Ω → ℕ := fun N j _ ↦ if j.1 < 1 then τStar N else 0
  have hτHatSeq_meas : ∀ N j, Measurable (τHatSeq N j) := fun _ _ ↦ measurable_const
  have hτHatSeq_bnd : ∀ N j ω, τHatSeq N j ω ≤ N := fun N j _ ↦ by
    dsimp [τHatSeq]; split_ifs; exacts [Nat.div_le_self N 2, Nat.zero_le N]
  have hτHatSeq_sig : ∀ j : Fin 2, j.1 < 1 → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | |(τHatSeq N j ω : ℝ) / (N : ℝ) - γStar| < δ}) atTop (𝓝 1) := by
    intro j hj δ hδ; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hτStar_lim δ hδ
    have hev : ∀ᶠ N in atTop,
        P.real {ω | |(τHatSeq N 0 ω : ℝ) / (N : ℝ) - γStar| < δ} = 1 :=
      (eventually_ge_atTop N₀).mono fun N hN ↦ by
        have hset : {ω : Ω | |(τHatSeq N 0 ω : ℝ) / (N : ℝ) - γStar| < δ} = Set.univ := by
          ext ω; simpa [τHatSeq, Real.dist_eq] using hN₀ N hN
        rw [hset]; simp [Measure.real_def]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hτHatSeq_null : ∀ j : Fin 2, 1 ≤ j.1 → ∀ δ > 0, Tendsto
      (fun N ↦ P.real {ω | min ((τHatSeq N j ω : ℝ) / (N : ℝ))
        (1 - (τHatSeq N j ω : ℝ) / (N : ℝ)) < δ}) atTop (𝓝 1) := by
    intro j hj δ hδ
    have h0 : ∀ N ω, τHatSeq N j ω = 0 := fun N _ ↦ by
      dsimp [τHatSeq]; split_ifs <;> [omega; rfl]
    simp [h0, hδ, Measure.real_def]
  let obj : ℕ → Ω → ℕ → ℝ := fun N ω τ ↦ singleCutVariance
    (singleCutParamSeq (fun j t ↦ E N j t ω) N (fun j ↦ τHatSeq N j ω)) N ((τ : ℝ) / (N : ℝ))
  let τHat : ℕ → Ω → ℕ := fun N ω ↦ argminPrefix (obj N ω) (N - 1)
  have hτHat_meas : ∀ N, Measurable (τHat N) := fun N ↦
    measurable_argminPrefix (obj N)
      (measurable_singleCutVariance_obj (E N) (hE_meas N) N (fun j ↦ τHatSeq N j default))
      (N - 1)
  have hτHat_bnd : ∀ N ω, 2 ≤ N → 0 < τHat N ω ∧ τHat N ω < N := fun N ω hN ↦ by
    dsimp only [τHat]
    obtain ⟨h1, h2⟩ := argminPrefix_bounds (obj N ω) (by omega : 1 ≤ N - 1)
    exact ⟨by omega, by omega⟩
  have hτHat_min : ∀ N ω τ, 2 ≤ N → 0 < τ → τ < N →
      obj N ω (τHat N ω) ≤ obj N ω τ := fun N ω τ hN hτ0 hτN ↦
    argminPrefix_min (obj N ω) (by omega : 1 ≤ N - 1) hτ0 (by omega : τ ≤ N - 1)
  have hcons := single_change_point_consistency P (V := 2) (u := 1) le_rfl (by decide)
    τStar γStar hγ0 hγ1 hτStar_bnd hτStar_lim p₁ p₂ hp_sig
    E hE_meas hE_bin hE_indep hE_mean1 hE_mean2
    τHatSeq hτHatSeq_meas hτHatSeq_bnd hτHatSeq_sig hτHatSeq_null
    τHat hτHat_meas hτHat_bnd hτHat_min
  exact ⟨Ω, inferInstance, P, hP, τStar, E, τHatSeq, τHat, hΩ_nontriv, ⟨hγ0, hγ1⟩,
    hτStar_bnd, hτStar_lim, hE_meas, hE_bin, hE_indep, hE_mean1, hE_mean2,
    hp₁, hp₂, hp_sig, hp_null, hτHatSeq_meas, hτHatSeq_bnd, hτHatSeq_sig, hτHatSeq_null,
    hτHat_meas, hτHat_bnd, hτHat_min, hcons⟩

end Papers.arxiv_2105_05341

end
