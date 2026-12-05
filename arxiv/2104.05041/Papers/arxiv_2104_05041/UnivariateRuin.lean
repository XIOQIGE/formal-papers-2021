module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05041.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Univariate Cramér–Lundberg Ruin Probability for Exponential Claims

Self-contained formalization (on `Mathlib` and `TauCeti`, under standard Lean axioms) of the exact
Cramér–Lundberg ultimate ruin formula for exponential claim sizes and the overloaded univariate
ruin remark in Section 3 (`visualize_phase_transition.tex`, line 15, citing Proposition 1.1 of
Asmussen and Albrecher, 2010) of Rukuang Huang, *A Phase Transition Phenomenon for Ruin
Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`).

## Main declarations

* `Papers.arxiv_2104_05041.expStepMeasure`, `stepEpoch`, `stepCount`, `stepCompoundSum`,
  `stepWalk`, `stepSurvSet`, `stepSurv`: canonical exponential-claim step process and survival
  probability.
* `Papers.arxiv_2104_05041.expStep_weakRuinProb_eq_of_lt`: exact exponential-claim
  Cramér–Lundberg ruin probability for `lam < β * c` and `0 < u`.
* `Papers.arxiv_2104_05041.expStep_weakRuinProb_eq_one_of_le`: ultimate weak ruin probability
  equals `1` for `β * c ≤ lam` and `0 ≤ u`.
* `Papers.arxiv_2104_05041.objectWeakRuinProb_eq_one_of_one_lt_objectLoadRatio`: specialization
  to a single risk object `j` with `1 < objectLoadRatio params j`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-! ### 1. Canonical Exponential-Claim Step Process -/

/-- Canonical i.i.d. product measure of `Exp(lam)` inter-arrival times and `Exp(β)` claim sizes. -/
@[expose] def expStepMeasure (lam β : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)

theorem expStepMeasure_def (lam β : ℝ) :
    expStepMeasure lam β =
      Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β) := rfl

/-- Arrival epoch `T_n = ∑_{m < n} ΔT_m` of the `n`-th claim. -/
@[expose] def stepEpoch (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, (z m).1

theorem stepEpoch_def (z : ℕ → ℝ × ℝ) (n : ℕ) :
    stepEpoch z n = ∑ m ∈ Finset.range n, (z m).1 := rfl

/-- Claim counting process `N(t) = sup {n : ℕ | T_n ≤ t}`. -/
@[expose] def stepCount (z : ℕ → ℝ × ℝ) (t : ℝ) : ℕ := sSup {n : ℕ | stepEpoch z n ≤ t}

theorem stepCount_def (z : ℕ → ℝ × ℝ) (t : ℝ) :
    stepCount z t = sSup {n : ℕ | stepEpoch z n ≤ t} := rfl

/-- Compound claim sum `∑_{k < N(t)} X_k` up to time `t`. -/
@[expose] def stepCompoundSum (z : ℕ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (stepCount z t), (z k).2

theorem stepCompoundSum_def (z : ℕ → ℝ × ℝ) (t : ℝ) :
    stepCompoundSum z t = ∑ k ∈ Finset.range (stepCount z t), (z k).2 := rfl

/-- Embedded random walk `S_n = ∑_{k < n} (X_k - c ΔT_k)` at arrival epochs. -/
@[expose] def stepWalk (c : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((z k).2 - c * (z k).1)

theorem stepWalk_def (c : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) :
    stepWalk c z n = ∑ k ∈ Finset.range n, ((z k).2 - c * (z k).1) := rfl

/-- Discrete-time non-ruin event `{∀ n, S_n ≤ u}`. -/
@[expose] def stepSurvSet (c u : ℝ) : Set (ℕ → ℝ × ℝ) := {z | ∀ n : ℕ, stepWalk c z n ≤ u}

theorem stepSurvSet_def (c u : ℝ) : stepSurvSet c u = {z | ∀ n : ℕ, stepWalk c z n ≤ u} := rfl

/-- Discrete-time survival probability `φ(u) = ℙ(∀ n, S_n ≤ u)`. -/
@[expose] def stepSurv (lam β c u : ℝ) : ℝ := (expStepMeasure lam β).real (stepSurvSet c u)

theorem stepSurv_def (lam β c u : ℝ) :
    stepSurv lam β c u = (expStepMeasure lam β).real (stepSurvSet c u) := rfl

/-! ### 2. Measurability, Shift Invariance, and One-Step Renewal Equation -/

private lemma isProbabilityMeasure_expStepMeasure {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    IsProbabilityMeasure (expStepMeasure lam β) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_expMeasure hβ
  unfold expStepMeasure; infer_instance

private lemma measurable_stepWalk (c : ℝ) (n : ℕ) : Measurable (fun z ↦ stepWalk c z n) :=
  Finset.measurable_sum _ fun k _ ↦
    (measurable_pi_apply k).snd.sub ((measurable_pi_apply k).fst.const_mul c)

private lemma measurableSet_stepSurvSet (c u : ℝ) : MeasurableSet (stepSurvSet c u) := by
  rw [show stepSurvSet c u = ⋂ n : ℕ, {z | stepWalk c z n ≤ u} by ext z; simp [stepSurvSet]]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le (measurable_stepWalk c n) measurable_const

private lemma stepSurv_eq_zero_of_neg {lam β c u : ℝ} (hu : u < 0) : stepSurv lam β c u = 0 := by
  have hemp : stepSurvSet c u = ∅ := by
    ext z; simp only [stepSurvSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨0, by simp [stepWalk, hu]⟩
  simp [stepSurv, hemp]

private lemma stepSurv_mono {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    Monotone (stepSurv lam β c) := by
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  exact fun _ _ huv ↦ measureReal_mono fun _ hz n ↦ (hz n).trans huv

private lemma stepSurv_nonneg (lam β c u : ℝ) : 0 ≤ stepSurv lam β c u := measureReal_nonneg

private lemma stepSurv_le_one {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (u : ℝ) :
    stepSurv lam β c u ≤ 1 := by
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ; exact measureReal_le_one

private lemma Ioi_zero_eq_Ioc_union_Ioi {a : ℝ} (ha : 0 ≤ a) :
    Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
  ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
  exact ⟨fun hx ↦ if hxa : x ≤ a then Or.inl ⟨hx, hxa⟩ else Or.inr (lt_of_not_ge hxa),
    fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)⟩

private lemma measurePreserving_headTail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : ℕ → α ↦ (z 0, fun k ↦ z (k + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  let headTail : (ℕ → α) → α × (ℕ → α) := fun z ↦ (z 0, fun k ↦ z (k + 1))
  let cons : α × (ℕ → α) → (ℕ → α) := fun p n ↦ Nat.casesOn n p.1 p.2
  have hht_meas : Measurable headTail :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  have hcons_meas : Measurable cons := measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have hcons_map : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map cons =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
    rw [Measure.map_apply hcons_meas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : cons ⁻¹' (Set.pi (↑s) t) =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (↑s') (fun k ↦ t (k + 1)) := by
      ext ⟨a, z⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s', Finset.mem_preimage]
      refine ⟨fun h ↦ ⟨if h0 : 0 ∈ s then by simp only [h0, ↓reduceIte]; exact h 0 h0
        else by simp [h0], fun k hk ↦ h (k + 1) hk⟩, fun ⟨ha, hz⟩ i hi ↦ ?_⟩
      cases i with
      | zero => simp only [hi, ↓reduceIte] at ha; exact ha
      | succ k => exact hz k hi
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (fun k _ ↦ ht (k + 1))]
    have himg : s'.image Nat.succ = s.erase 0 := by
      ext i; simp only [s', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
      cases i with
      | zero => simp
      | succ k =>
          exact ⟨by rintro ⟨m, hm, hmk⟩; cases hmk; exact ⟨Nat.succ_ne_zero k, hm⟩,
            fun ⟨_, hk⟩ ↦ ⟨k, hk, rfl⟩⟩
    rw [show ∏ k ∈ s', μ (t (k + 1)) = ∏ i ∈ s.erase 0, μ (t i) by
      rw [← himg, Finset.prod_image (f := fun i ↦ μ (t i)) (fun a _ b _ h ↦ Nat.succ.inj h)]]
    by_cases h0 : 0 ∈ s
    · simp only [h0, ↓reduceIte]; exact Finset.mul_prod_erase s (fun i ↦ μ (t i)) h0
    · simp only [h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  refine ⟨hht_meas, ?_⟩
  conv_lhs => rw [← hcons_map]
  rw [Measure.map_map hht_meas hcons_meas, show headTail ∘ cons = id by funext ⟨a, z⟩; rfl,
    Measure.map_id]

private lemma mem_stepSurvSet_iff_tail {c u : ℝ} (hu : 0 ≤ u) (z : ℕ → ℝ × ℝ) :
    z ∈ stepSurvSet c u ↔
      (fun k ↦ z (k + 1)) ∈ stepSurvSet c (u + c * (z 0).1 - (z 0).2) := by
  have hsucc : ∀ n, stepWalk c z (n + 1) =
      ((z 0).2 - c * (z 0).1) + stepWalk c (fun k ↦ z (k + 1)) n := fun n ↦ by
    simp only [stepWalk, Finset.sum_range_succ']; ring
  simp only [stepSurvSet, mem_ofPred_eq]
  refine ⟨fun h n ↦ by linarith [h (n + 1), hsucc n], fun h n ↦ ?_⟩
  cases n with | zero => simpa [stepWalk] using hu | succ k => linarith [h k, hsucc k]

private lemma stepSurv_renewal_double_integral {lam β c u : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hu : 0 ≤ u) :
    stepSurv lam β c u =
      ∫ t, (∫ x, stepSurv lam β c (u + c * t - x) ∂expMeasure β) ∂expMeasure lam := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_expMeasure hβ
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  let μ0 := (expMeasure lam).prod (expMeasure β)
  let μS := expStepMeasure lam β
  let S : Set ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) := {q | q.2 ∈ stepSurvSet c (u + c * q.1.1 - q.1.2)}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ n : ℕ, {q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) |
        stepWalk c q.2 n ≤ u + c * q.1.1 - q.1.2} by ext q; simp [S, stepSurvSet]]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le ((measurable_stepWalk c n).comp
      measurable_snd) ((measurable_const.add ((measurable_fst.comp measurable_fst).const_mul
        c)).sub (measurable_snd.comp measurable_fst))
  have hmp : MeasurePreserving (fun z : ℕ → ℝ × ℝ ↦ (z 0, fun k ↦ z (k + 1)))
      μS (μ0.prod μS) := measurePreserving_headTail μ0
  have hpre : stepSurvSet c u = (fun z : ℕ → ℝ × ℝ ↦ (z 0, fun k ↦ z (k + 1))) ⁻¹' S := by
    ext z; exact mem_stepSurvSet_iff_tail hu z
  have hind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (μ0.prod μS) :=
    (integrable_const (1 : ℝ)).mono' (measurable_const.indicator hS_meas).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ stepSurv lam β c (u + c * p.1 - p.2)) μ0 :=
    (integrable_const (1 : ℝ)).mono' ((stepSurv_mono hlam hβ).measurable.comp
      ((measurable_const.add (measurable_fst.const_mul c)).sub
        measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (stepSurv_nonneg lam β c _)]
        exact stepSurv_le_one hlam hβ _)
  calc stepSurv lam β c u
      = ∫ z, (stepSurvSet c u).indicator (fun _ ↦ (1 : ℝ)) z ∂μS := by
          rw [integral_indicator_const (1 : ℝ) (measurableSet_stepSurvSet c u), smul_eq_mul,
            mul_one]; rfl
    _ = ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) (z 0, fun k ↦ z (k + 1)) ∂μS :=
          integral_congr_ae (ae_of_all _ fun z ↦ by
            rw [hpre]; by_cases hz : (z 0, fun k ↦ z (k + 1)) ∈ S <;> simp [hz])
    _ = ∫ q, S.indicator (fun _ ↦ (1 : ℝ)) q ∂(μ0.prod μS) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hind_int.aestronglyMeasurable)]
    _ = ∫ p : ℝ × ℝ, (∫ z, S.indicator (fun _ ↦ (1 : ℝ)) (p, z) ∂μS) ∂μ0 :=
          integral_prod _ hind_int
    _ = ∫ p : ℝ × ℝ, stepSurv lam β c (u + c * p.1 - p.2) ∂μ0 :=
          integral_congr_ae (ae_of_all _ fun p ↦ by
            dsimp only
            rw [show (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) (p, z)) =
                (stepSurvSet c (u + c * p.1 - p.2)).indicator (fun _ ↦ (1 : ℝ)) by
              funext z; simp [Set.indicator, S],
              integral_indicator_const (1 : ℝ) (measurableSet_stepSurvSet c _),
              smul_eq_mul, mul_one]; rfl)
    _ = ∫ t, (∫ x, stepSurv lam β c (u + c * t - x) ∂expMeasure β) ∂expMeasure lam :=
          integral_prod _ hprod_int

private lemma intervalIntegrable_exp_mul_stepSurv {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (a b : ℝ) :
    IntervalIntegrable (fun w ↦ Real.exp (β * w) * stepSurv lam β c w) volume a b := by
  have hbound : IntervalIntegrable (fun w ↦ Real.exp (β * w)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  refine intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hbound).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (stepSurv_mono hlam hβ).measurable).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (stepSurv_nonneg lam β c w))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (stepSurv_le_one hlam hβ w)

private lemma setIntegral_add_left_Ioi (g : ℝ → ℝ) (u : ℝ) :
    ∫ y in Ioi (0 : ℝ), g (u + y) = ∫ v in Ioi u, g v := by
  calc ∫ y in Ioi (0 : ℝ), g (u + y)
      = ∫ y, (Ioi (0 : ℝ)).indicator (fun y ↦ g (u + y)) y :=
          (integral_indicator measurableSet_Ioi).symm
    _ = ∫ y, (Ioi u).indicator g (u + y) := integral_congr_ae (ae_of_all _ fun y ↦ by
          by_cases hy : 0 < y
          · simp [Set.indicator_of_mem, hy, show u < u + y by linarith]
          · simp [Set.indicator_of_notMem, hy, show ¬(u < u + y) by linarith])
    _ = ∫ v, (Ioi u).indicator g v := integral_add_left_eq_self _ u
    _ = ∫ v in Ioi u, g v := integral_indicator measurableSet_Ioi

private lemma disjoint_Ioc_Ioi (a : ℝ) : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2

private lemma stepSurv_renewal_eq {lam β c u : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c)
    (hu : 0 ≤ u) :
    stepSurv lam β c u =
      (lam * β / c) * Real.exp ((lam / c) * u) *
        ∫ v in Ioi u, Real.exp (-((lam / c) + β) * v) *
          (∫ w in (0 : ℝ)..v, Real.exp (β * w) * stepSurv lam β c w) := by
  let H : ℝ → ℝ := fun v ↦ ∫ w in (0 : ℝ)..v, Real.exp (β * w) * stepSurv lam β c w
  have hinner : ∀ t : ℝ, 0 < t →
      ∫ x, stepSurv lam β c (u + c * t - x) ∂expMeasure β =
        β * Real.exp (-β * (u + c * t)) * H (u + c * t) := fun t ht ↦ by
    set a : ℝ := u + c * t
    have ha : 0 ≤ a := by positivity
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hβ]
    simp only [smul_eq_mul]
    have hzero : ∀ x ∈ Ioi a, (β * Real.exp (-(β * x))) * stepSurv lam β c (a - x) = 0 := fun x hx ↦
      by rw [stepSurv_eq_zero_of_neg (by linarith [mem_Ioi.mp hx]), mul_zero]
    have hint_Ioc :
        IntegrableOn (fun x ↦ β * Real.exp (-(β * x)) * stepSurv lam β c (a - x)) (Ioc 0 a) :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).mono'
        ((measurable_const.mul ((measurable_const.mul measurable_id).neg.exp)).mul
          ((stepSurv_mono hlam hβ).measurable.comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hβ.le (Real.exp_pos _).le)
            (stepSurv_nonneg lam β c _))]
          exact mul_le_of_le_one_right (mul_nonneg hβ.le (Real.exp_pos _).le)
            (stepSurv_le_one hlam hβ _))
    have hint_Ioi :
        IntegrableOn (fun x ↦ β * Real.exp (-(β * x)) * stepSurv lam β c (a - x)) (Ioi a) :=
      (integrableOn_zero (μ := volume) (s := Ioi a)).congr_fun
        (fun x hx ↦ (hzero x hx).symm) measurableSet_Ioi
    rw [Ioi_zero_eq_Ioc_union_Ioi ha,
      setIntegral_union (disjoint_Ioc_Ioi a) measurableSet_Ioi hint_Ioc hint_Ioi,
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero, ← intervalIntegral.integral_of_le ha]
    rw [show ∫ x in (0 : ℝ)..a, β * Real.exp (-(β * x)) * stepSurv lam β c (a - x) =
        ∫ x in (0 : ℝ)..a,
          (fun w ↦ β * Real.exp (-β * a) * (Real.exp (β * w) * stepSurv lam β c w)) (a - x) from
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [show Real.exp (-(β * x)) = Real.exp (-β * a) * Real.exp (β * (a - x)) by
            rw [← Real.exp_add]; congr 1; ring]; ring,
      intervalIntegral.integral_comp_sub_left
        (f := fun w ↦ β * Real.exp (-β * a) * (Real.exp (β * w) * stepSurv lam β c w)) a,
      sub_self, sub_zero, intervalIntegral.integral_const_mul]
  rw [stepSurv_renewal_double_integral hlam hβ hu,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  simp only [smul_eq_mul]
  rw [show ∫ t in Ioi (0 : ℝ), lam * Real.exp (-(lam * t)) *
        (∫ x, stepSurv lam β c (u + c * t - x) ∂expMeasure β) =
      ∫ t in Ioi (0 : ℝ), (lam * β * Real.exp ((lam / c) * u)) *
          (Real.exp (-((lam / c) + β) * (u + c * t)) * H (u + c * t)) from
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [hinner t ht]
        have hexp : Real.exp (-(lam * t)) * Real.exp (-β * (u + c * t)) =
            Real.exp ((lam / c) * u) * Real.exp (-((lam / c) + β) * (u + c * t)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
        linear_combination lam * β * H (u + c * t) * hexp,
    integral_const_mul]
  let g : ℝ → ℝ := fun v ↦ Real.exp (-((lam / c) + β) * v) * H v
  have hchg : ∫ t in Ioi (0 : ℝ), g (u + c * t) = c⁻¹ * ∫ v in Ioi u, g v := by
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi (fun y ↦ g (u + y)) (0 : ℝ) hc
    simp only [smul_eq_mul, mul_zero] at hmul; rw [hmul, setIntegral_add_left_Ioi g u]
  rw [show (∫ t in Ioi (0 : ℝ),
      Real.exp (-((lam / c) + β) * (u + c * t)) * H (u + c * t)) =
      c⁻¹ * ∫ v in Ioi u, g v from hchg]; ring

/-! ### 3. First-Order ODE Solution via FTC -/

private lemma eq_at_zero_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} (hcont : Continuous f)
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f 0 x) {u : ℝ} (hu : 0 ≤ u) : f u = f 0 := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rfl
  · have hconst : ∀ x ∈ Ioi (0 : ℝ), f x = f u := fun x hx ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hderiv y hy).deriv) hx hu_pos
    have htend : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
      hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [show (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) = fun _ ↦ f u from
      funext fun n ↦ hconst _ (mem_Ioi.mpr (by positivity))] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend

private lemma stepSurv_ode_form {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c)
    (hnet : lam < β * c) {u : ℝ} (hu : 0 ≤ u) :
    stepSurv lam β c u =
      (β * stepSurv lam β c 0 / (β - lam / c)) +
        (stepSurv lam β c 0 - β * stepSurv lam β c 0 / (β - lam / c)) *
          Real.exp (-(β - lam / c) * u) := by
  let H : ℝ → ℝ := fun v ↦ ∫ w in (0 : ℝ)..v, Real.exp (β * w) * stepSurv lam β c w
  let f : ℝ → ℝ := fun v ↦ Real.exp (-((lam / c) + β) * v) * H v
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_exp_mul_stepSurv hlam hβ a b) 0)
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hlam hc)) 0).const_mul β⁻¹).mono'
      hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 ≤ v := (mem_Ioi.mp hv).le
    have hH_nn : 0 ≤ H v := intervalIntegral.integral_nonneg hv0 fun w _ ↦
      mul_nonneg (Real.exp_pos _).le (stepSurv_nonneg lam β c w)
    have hH_le : H v ≤ Real.exp (β * v) / β := by
      have h1 : H v ≤ ∫ w in (0 : ℝ)..v, Real.exp (β * w) :=
        intervalIntegral.integral_mono_on hv0 (intervalIntegrable_exp_mul_stepSurv hlam hβ 0 v)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 v)
          fun w _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le (stepSurv_le_one hlam hβ w)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun w ↦ Real.exp (β * w)) (f := fun x ↦ Real.exp (β * x) / β)
        (fun w _ ↦ by simpa [mul_div_cancel_right₀ _ hβ.ne'] using
          (((hasDerivAt_id w).const_mul β).exp).div_const β)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 v)
      simp only [mul_zero, Real.exp_zero] at hftc
      linarith [show (0 : ℝ) ≤ 1 / β by positivity]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hH_nn)]
    calc Real.exp (-((lam / c) + β) * v) * H v
        ≤ Real.exp (-((lam / c) + β) * v) * (Real.exp (β * v) / β) :=
            mul_le_mul_of_nonneg_left hH_le (Real.exp_pos _).le
      _ = β⁻¹ * (Real.exp (-((lam / c) + β) * v) * Real.exp (β * v)) := by ring
      _ = β⁻¹ * Real.exp (-(lam / c) * v) := by rw [← Real.exp_add]; congr 2; ring
  let I0 : ℝ := ∫ v in Ioi (0 : ℝ), f v
  let G : ℝ → ℝ := fun x ↦ (lam * β / c) * (I0 - ∫ v in (0 : ℝ)..x, f v)
  let ψ : ℝ → ℝ := fun x ↦ Real.exp ((lam / c) * x) * G x
  have hφ_eq_ψ : ∀ x : ℝ, 0 ≤ x → stepSurv lam β c x = ψ x := fun x hx ↦ by
    have hsum : I0 = (∫ v in (0 : ℝ)..x, f v) + ∫ v in Ioi x, f v := by
      dsimp only [I0]
      rw [Ioi_zero_eq_Ioc_union_Ioi hx,
        setIntegral_union (disjoint_Ioc_Ioi x) measurableSet_Ioi
          (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hx)),
        intervalIntegral.integral_of_le hx]
    dsimp only [ψ, G]; rw [hsum, add_sub_cancel_left, stepSurv_renewal_eq hlam hβ hc hx]; ring
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (-(lam * β / c) * f x) x := fun x ↦ by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    convert ((hasDerivAt_const x I0).sub hftc).const_mul (lam * β / c) using 1; ring
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ
      ((lam / c) * ψ x - (lam * β / c) * Real.exp (-β * x) * H x) x := fun x ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp ((lam / c) * t))
        ((lam / c) * Real.exp ((lam / c) * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (lam / c)).exp
    convert hexp.mul (hG_deriv x) using 1
    dsimp only [ψ, f]
    have hcanc : Real.exp ((lam / c) * x) * Real.exp (-((lam / c) + β) * x) = Real.exp (-β * x) :=
      by rw [← Real.exp_add]; congr 1; ring
    linear_combination (lam * β / c) * H x * hcanc
  have hψ_cont : Continuous ψ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_const.sub
        (intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0)))
  let H₀ : ℝ → ℝ := fun x ↦ ∫ w in (0 : ℝ)..x, Real.exp (β * w) * ψ w
  let J₀ : ℝ → ℝ := fun x ↦ -(lam * β / c) * Real.exp (-β * x) * H₀ x
  have hH₀_eq : ∀ x : ℝ, 0 ≤ x → H₀ x = H x := fun x hx ↦
    intervalIntegral.integral_congr fun w hw ↦ by rw [uIcc_of_le hx] at hw; rw [hφ_eq_ψ w hw.1]
  have hH₀_ic : Continuous (fun w ↦ Real.exp (β * w) * ψ w) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hψ_cont
  have hH₀_deriv : ∀ x : ℝ, HasDerivAt H₀ (Real.exp (β * x) * ψ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hH₀_ic.intervalIntegrable 0 x)
      hH₀_ic.stronglyMeasurable.stronglyMeasurableAtFilter hH₀_ic.continuousAt
  have hJ₀_deriv : ∀ x : ℝ, HasDerivAt J₀ (-β * J₀ x - (lam * β / c) * ψ x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-β * t)) (-β * Real.exp (-β * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-β)).exp
    convert (h1.const_mul (-(lam * β / c))).mul (hH₀_deriv x) using 1
    have hcanc : Real.exp (-β * x) * Real.exp (β * x) = 1 := by rw [← Real.exp_add]; simp
    dsimp only [J₀]; linear_combination (lam * β / c) * ψ x * hcanc
  let L : ℝ → ℝ := fun x ↦ J₀ x + β * ψ x
  have hL_const : ∀ x : ℝ, 0 ≤ x → L x = β * stepSurv lam β c 0 := fun x hx ↦ by
    have hL_cont : Continuous L :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hH₀_ic.intervalIntegrable a b) 0)).add
        (continuous_const.mul hψ_cont)
    have hL_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt L 0 y := fun y hy ↦ by
      convert (hJ₀_deriv y).add ((hψ_deriv y).const_mul β) using 1
      dsimp only [J₀]; rw [hH₀_eq y (mem_Ioi.mp hy).le]; ring
    rw [eq_at_zero_of_hasDerivAt_zero_Ioi hL_cont hL_deriv hx]
    dsimp only [L, J₀, H₀]; rw [intervalIntegral.integral_same, mul_zero, zero_add,
      hφ_eq_ψ 0 le_rfl]
  set α : ℝ := β - lam / c
  have hα_pos : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_iff₀ hc]; exact hnet
  let M : ℝ → ℝ := fun x ↦ Real.exp (α * x) * (ψ x - β * stepSurv lam β c 0 / α)
  have hM_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt M 0 x := fun x hx ↦ by
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hJval : lam * β / c * Real.exp (-β * x) * H x = β * ψ x - β * stepSurv lam β c 0 := by
      have hLx := hL_const x hx0
      dsimp only [L, J₀] at hLx; rw [hH₀_eq x hx0] at hLx; linarith
    have hψ' : HasDerivAt ψ (-α * (ψ x - β * stepSurv lam β c 0 / α)) x := by
      convert hψ_deriv x using 1; rw [hJval]; dsimp only [α]; field_simp [hα_pos.ne']; ring
    have hexp : HasDerivAt (fun t ↦ Real.exp (α * t)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    convert hexp.mul (hψ'.sub_const (β * stepSurv lam β c 0 / α)) using 1; ring
  have hM_cont : Continuous M :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hψ_cont.sub continuous_const)
  have hMu := eq_at_zero_of_hasDerivAt_zero_Ioi hM_cont hM_deriv hu
  dsimp only [M] at hMu; simp only [mul_zero, Real.exp_zero, one_mul] at hMu
  rw [← hφ_eq_ψ 0 le_rfl] at hMu
  have h1 := congrArg (fun t ↦ t * Real.exp (-α * u)) hMu
  rw [mul_right_comm, ← Real.exp_add, show α * u + -α * u = 0 by ring, Real.exp_zero,
    one_mul] at h1
  rw [hφ_eq_ψ u hu]; linarith

/-! ### 4. Strong Law of Large Numbers and Exact Formula for `stepSurv` -/

private lemma expStep_linear_slln_ae {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (a b : ℝ) :
    ∀ᵐ z ∂expStepMeasure lam β,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (a * (z k).1 + b * (z k).2)) / n)
        atTop (𝓝 (a * lam⁻¹ + b * β⁻¹)) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_expMeasure hβ
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  let μ0 := (expMeasure lam).prod (expMeasure β)
  let μS := expStepMeasure lam β
  let g : ℝ × ℝ → ℝ := fun p ↦ a * p.1 + b * p.2
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k z ↦ g (z k)
  have hg_meas : Measurable g := (measurable_fst.const_mul a).add (measurable_snd.const_mul b)
  have hint1 : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
  have hint2 : Integrable (fun x : ℝ ↦ x) (expMeasure β) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hβ 1
  have hprod_int : Integrable g μ0 :=
    ((hint1.comp_fst (ν := expMeasure β)).const_mul a).add
      ((hint2.comp_snd (μ := expMeasure lam)).const_mul b)
  have hmp0 : MeasurePreserving (Function.eval 0) μS μ0 :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ0) 0
  have hmean : ∫ z, X 0 z ∂μS = a * lam⁻¹ + b * β⁻¹ := by
    calc ∫ z, X 0 z ∂μS
        = ∫ y, g y ∂(μS.map (Function.eval 0)) :=
            (integral_map hmp0.measurable.aemeasurable
              (hmp0.map_eq.symm ▸ hprod_int.aestronglyMeasurable)).symm
      _ = ∫ y, g y ∂μ0 := by rw [hmp0.map_eq]
      _ = a * (∫ p : ℝ × ℝ, p.1 ∂μ0) + b * (∫ p : ℝ × ℝ, p.2 ∂μ0) := by
            rw [integral_add ((hint1.comp_fst (ν := expMeasure β)).const_mul a)
              ((hint2.comp_snd (μ := expMeasure lam)).const_mul b),
              integral_const_mul, integral_const_mul]
      _ = a * lam⁻¹ + b * β⁻¹ := by
            rw [integral_prod _ (hint1.comp_fst (ν := expMeasure β)),
              integral_prod _ (hint2.comp_snd (μ := expMeasure lam))]
            simp [TauCeti.Probability.integral_id_expMeasure hlam,
              TauCeti.Probability.integral_id_expMeasure hβ]
  have hsl := strong_law_ae_real X
    ((hmp0.integrable_comp hprod_int.aestronglyMeasurable).mpr hprod_int)
    (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ0) (X := fun _ ↦ g)
      (fun _ ↦ hg_meas)).indepFun hij)
    (fun k ↦ ((hasLaw_map hg_meas.aemeasurable).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ0) k).hasLaw).identDistrib
      ((hasLaw_map hg_meas.aemeasurable).comp hmp0.hasLaw))
  filter_upwards [hsl] with z hz; rwa [hmean] at hz

private lemma stepWalk_slln_ae {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (c : ℝ) :
    ∀ᵐ z ∂expStepMeasure lam β,
      Tendsto (fun n : ℕ ↦ stepWalk c z n / n) atTop (𝓝 (β⁻¹ - c * lam⁻¹)) := by
  filter_upwards [expStep_linear_slln_ae hlam hβ (-c) 1] with z hz
  rw [show (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (-c * (z k).1 + 1 * (z k).2)) / n) =
      fun n : ℕ ↦ stepWalk c z n / n from
      funext fun n ↦ congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun _ _ ↦ by ring)] at hz
  simpa [sub_eq_add_neg, add_comm] using hz

private lemma stepSurv_tendsto_one_of_lt {lam β c : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hnet : lam < β * c) :
    Tendsto (fun M : ℕ ↦ stepSurv lam β c (M : ℝ)) atTop (𝓝 1) := by
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  have hmean_neg : β⁻¹ - c * lam⁻¹ < 0 := by
    have h1 : lam * β⁻¹ < c := by rw [← div_eq_mul_inv, div_lt_iff₀ hβ]; linarith
    have h2 : β⁻¹ < c * lam⁻¹ := by rw [← div_eq_mul_inv, lt_div_iff₀ hlam]; linarith
    linarith
  have hUnion_ae : ∀ᵐ z ∂expStepMeasure lam β, z ∈ ⋃ M : ℕ, stepSurvSet c (M : ℝ) := by
    filter_upwards [stepWalk_slln_ae hlam hβ c] with z hlim
    have hneg_atTop : Tendsto (fun n : ℕ ↦ -(stepWalk c z n)) atTop atTop :=
      ((by simpa [neg_div] using hlim.neg : Tendsto (fun n : ℕ ↦ -(stepWalk c z n) / n)
        atTop (𝓝 (-(β⁻¹ - c * lam⁻¹)))).pos_mul_atTop (neg_pos.mpr hmean_neg)
        tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [eventually_ne_atTop 0] with n hn
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hneg_atTop 0).exists_forall_of_atTop
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let B : ℝ := ((Finset.range (N + 1)).image (stepWalk c z)).max' (hne.image _)
    obtain ⟨M, hM⟩ := exists_nat_ge (max 0 B)
    refine mem_iUnion.mpr ⟨M, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))).trans ((le_max_right 0 B).trans hM)
    · exact (by linarith [hN n (Nat.le_of_not_ge hn)] : stepWalk c z n ≤ 0).trans
        ((le_max_left 0 B).trans hM)
  have hUnion_one : expStepMeasure lam β (⋃ M : ℕ, stepSurvSet c (M : ℝ)) = 1 := by
    have hcompl : expStepMeasure lam β (⋃ M : ℕ, stepSurvSet c (M : ℝ))ᶜ = 0 :=
      ae_iff.mp hUnion_ae
    rw [← measure_univ (μ := expStepMeasure lam β),
      ← measure_add_measure_compl (MeasurableSet.iUnion fun M : ℕ ↦ measurableSet_stepSurvSet c M),
      hcompl, add_zero]
  have htend_enn : Tendsto (fun M : ℕ ↦ expStepMeasure lam β (stepSurvSet c (M : ℝ)))
      atTop (𝓝 1) := by
    rw [← hUnion_one]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn _ hz k ↦ (hz k).trans (Nat.cast_le.mpr hmn)
  simpa only [Function.comp_def, stepSurv, measureReal_def, ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend_enn

private lemma stepSurv_eq_of_lt {lam β c u : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c)
    (hnet : lam < β * c) (hu : 0 ≤ u) :
    stepSurv lam β c u = 1 - (lam / (β * c)) * Real.exp (-(1 - lam / (β * c)) * β * u) := by
  set α : ℝ := β - lam / c
  have hα_pos : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_iff₀ hc]; exact hnet
  have hlim_ode : Tendsto (fun M : ℕ ↦ stepSurv lam β c (M : ℝ)) atTop
      (𝓝 (β * stepSurv lam β c 0 / α)) := by
    rw [show (fun M : ℕ ↦ stepSurv lam β c (M : ℝ)) =
        fun M : ℕ ↦ (β * stepSurv lam β c 0 / α) +
          (stepSurv lam β c 0 - β * stepSurv lam β c 0 / α) * Real.exp (-α * (M : ℝ)) from
        funext fun M ↦ stepSurv_ode_form hlam hβ hc hnet (Nat.cast_nonneg M)]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos) tendsto_natCast_atTop_atTop)))
  have hconst_one : β * stepSurv lam β c 0 / α = 1 :=
    tendsto_nhds_unique hlim_ode (stepSurv_tendsto_one_of_lt hlam hβ hnet)
  have hφ0 : stepSurv lam β c 0 = 1 - lam / (β * c) := by
    have h1 : β * stepSurv lam β c 0 = α := (div_eq_one_iff_eq hα_pos.ne').mp hconst_one
    dsimp only [α] at h1; field_simp [hβ.ne', hc.ne'] at h1 ⊢; linarith
  rw [stepSurv_ode_form hlam hβ hc hnet hu, hconst_one, hφ0,
    show -α * u = -(1 - lam / (β * c)) * β * u by dsimp only [α]; field_simp [hβ.ne', hc.ne']]
  ring

/-! ### 5. Pathwise Continuous-Time Equivalence and Main Ruin Theorems -/

private lemma ae_pos_and_epoch_atTop {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    ∀ᵐ z ∂expStepMeasure lam β,
      (∀ k : ℕ, 0 < (z k).1 ∧ 0 < (z k).2) ∧ Tendsto (stepEpoch z) atTop atTop := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_expMeasure hβ
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  let μ0 := (expMeasure lam).prod (expMeasure β)
  have hpos : ∀ᵐ z ∂expStepMeasure lam β, ∀ k : ℕ, 0 < (z k).1 ∧ 0 < (z k).2 := by
    rw [ae_all_iff]; intro k
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ0) k
    exact ((measurePreserving_fst.comp hmp).hasLaw.ae_iff measurableSet_Ioi.mem |>.mpr
      (TauCeti.Probability.ae_pos_expMeasure lam)).and
      ((measurePreserving_snd.comp hmp).hasLaw.ae_iff measurableSet_Ioi.mem |>.mpr
        (TauCeti.Probability.ae_pos_expMeasure β))
  have hepoch : ∀ᵐ z ∂expStepMeasure lam β, Tendsto (stepEpoch z) atTop atTop := by
    filter_upwards [expStep_linear_slln_ae hlam hβ 1 0] with z hz
    rw [show (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (1 * (z k).1 + 0 * (z k).2)) / n) =
        fun n : ℕ ↦ stepEpoch z n / n from
        funext fun n ↦ congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun _ _ ↦ by ring),
      one_mul, zero_mul, add_zero] at hz
    exact (hz.pos_mul_atTop (inv_pos.mpr hlam) tendsto_natCast_atTop_atTop).congr'
      (by filter_upwards [eventually_ne_atTop 0] with n hn
          exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))
  exact hpos.and hepoch

private lemma weakRuin_iff_exists_stepWalk {c u : ℝ} (hc : 0 < c) {z : ℕ → ℝ × ℝ}
    (hpos : ∀ k : ℕ, 0 < (z k).1 ∧ 0 < (z k).2)
    (hinf : Tendsto (stepEpoch z) atTop atTop) :
    (∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t) ↔ (∃ n : ℕ, u ≤ stepWalk c z n) := by
  have hstrict : StrictMono (stepEpoch z) := strictMono_nat_of_lt_succ fun n ↦ by
    simp only [stepEpoch, Finset.sum_range_succ, lt_add_iff_pos_right]; exact (hpos n).1
  have hwalk_eq : ∀ n : ℕ,
      stepWalk c z n = (∑ k ∈ Finset.range n, (z k).2) - c * stepEpoch z n := fun n ↦ by
    simp only [stepWalk, stepEpoch, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · rintro ⟨t, ht, hle⟩
    set S : Set ℕ := {n : ℕ | stepEpoch z n ≤ t}
    have hSne : S.Nonempty := ⟨0, by simp [S, stepEpoch, ht]⟩
    have hSbdd : BddAbove S := by
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hinf (t + 1)).exists_forall_of_atTop
      exact ⟨N, fun n hn ↦ by
        by_contra hgt; have h1 := hN n (Nat.le_of_not_ge hgt); linarith [mem_ofPred_eq.mp hn]⟩
    refine ⟨stepCount z t, ?_⟩
    rw [hwalk_eq]
    have hct : c * stepEpoch z (stepCount z t) ≤ c * t :=
      mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp (Nat.sSup_mem hSne hSbdd)) hc.le
    dsimp only [stepCompoundSum] at hle; linarith
  · rintro ⟨n, hn⟩
    refine ⟨stepEpoch z n, Finset.sum_nonneg fun m _ ↦ (hpos m).1.le, ?_⟩
    have hcnt : stepCount z (stepEpoch z n) = n := by
      set S : Set ℕ := {m : ℕ | stepEpoch z m ≤ stepEpoch z n}
      exact le_antisymm
        (csSup_le ⟨n,
          mem_ofPred_eq.mpr le_rfl⟩ fun _ hm ↦ hstrict.le_iff_le.mp (mem_ofPred_eq.mp hm))
        (le_csSup ⟨n,
          fun _ hm ↦ hstrict.le_iff_le.mp (mem_ofPred_eq.mp hm)⟩ (mem_ofPred_eq.mpr le_rfl))
    rw [stepCompoundSum, hcnt, ← hwalk_eq n]; exact hn

private lemma weakRuinEvent_ae_eq_exists_stepWalk {lam β c u : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) :
    {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t}
      =ᵐ[expStepMeasure lam β] {z : ℕ → ℝ × ℝ | ∃ n : ℕ, u ≤ stepWalk c z n} := by
  filter_upwards [ae_pos_and_epoch_atTop hlam hβ] with z ⟨hpos, hinf⟩
  exact weakRuin_iff_exists_stepWalk hc hpos hinf

/-- Exact Cramér–Lundberg ultimate weak ruin probability for exponential claims (`Exp(β)`) and
Poisson arrival rate `lam` under the net-profit condition `lam < β * c` and positive reserve
`0 < u`. -/
theorem expStep_weakRuinProb_eq_of_lt {lam β c u : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hnet : lam < β * c) (hu : 0 < u) :
    (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)).real
      {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t} =
      (lam / (β * c)) * Real.exp (-(1 - lam / (β * c)) * β * u) := by
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  let strictSurv : Set (ℕ → ℝ × ℝ) := {z | ∀ n : ℕ, stepWalk c z n < u}
  have hstrict_meas : MeasurableSet strictSurv := by
    rw [show strictSurv = ⋂ n : ℕ, {z | stepWalk c z n < u} by ext z; simp [strictSurv]]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt (measurable_stepWalk c n) measurable_const
  have hle_surv : (expStepMeasure lam β).real strictSurv ≤ stepSurv lam β c u :=
    measureReal_mono fun _ hz n ↦ (hz n).le
  have hge_surv : stepSurv lam β c u ≤ (expStepMeasure lam β).real strictSurv := by
    let uSeq : ℕ → ℝ := fun k ↦ u - 1 / ((k : ℝ) + 1)
    have hlim_u : Tendsto uSeq atTop (𝓝 u) := by
      simpa [uSeq] using
        (tendsto_const_nhds (x := u)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim_φ : Tendsto (fun k : ℕ ↦ stepSurv lam β c (uSeq k)) atTop
        (𝓝 (stepSurv lam β c u)) := by
      have hg_cont : Continuous (fun v : ℝ ↦
          1 - (lam / (β * c)) * Real.exp (-(1 - lam / (β * c)) * β * v)) :=
        continuous_const.sub (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      rw [stepSurv_eq_of_lt hlam hβ hc hnet hu.le]
      refine (hg_cont.continuousAt.tendsto.comp hlim_u).congr' ?_
      filter_upwards [hlim_u.eventually (Ioi_mem_nhds hu)] with k hk
      exact (stepSurv_eq_of_lt hlam hβ hc hnet (mem_Ioi.mp hk).le).symm
    exact le_of_tendsto' hlim_φ fun k ↦ measureReal_mono fun _ hz n ↦ by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hz n]
  change (expStepMeasure lam β).real
      {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t} = _
  rw [measureReal_congr (weakRuinEvent_ae_eq_exists_stepWalk hlam hβ hc),
    show {z : ℕ → ℝ × ℝ | ∃ n : ℕ, u ≤ stepWalk c z n} = strictSurvᶜ by ext z; simp [strictSurv],
    probReal_compl_eq_one_sub hstrict_meas, le_antisymm hle_surv hge_surv,
    stepSurv_eq_of_lt hlam hβ hc hnet hu.le]
  ring

private lemma expStep_weakRuinProb_eq_one_of_strict_lt {lam β c : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hlt : β * c < lam) (u : ℝ) :
    (expStepMeasure lam β).real
      {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t} = 1 := by
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  have hmean_pos : 0 < β⁻¹ - c * lam⁻¹ := by
    have h1 : c < lam * β⁻¹ := by rw [← div_eq_mul_inv, lt_div_iff₀ hβ]; linarith
    have h2 : c * lam⁻¹ < β⁻¹ := by rw [← div_eq_mul_inv, div_lt_iff₀ hlam]; linarith
    linarith
  have huniv : {z : ℕ → ℝ × ℝ | ∃ n : ℕ, u ≤ stepWalk c z n} =ᵐ[expStepMeasure lam β] Set.univ := by
    filter_upwards [stepWalk_slln_ae hlam hβ c] with z hlim
    have h_atTop : Tendsto (fun n : ℕ ↦ stepWalk c z n) atTop atTop :=
      (hlim.pos_mul_atTop hmean_pos tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [eventually_ne_atTop 0] with n hn
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))
    simp [(tendsto_atTop.mp h_atTop u).exists]
  rw [measureReal_congr (weakRuinEvent_ae_eq_exists_stepWalk hlam hβ hc),
    measureReal_congr huniv, probReal_univ]

/-- Ultimate weak ruin probability equals `1` for exponential claim sizes (`Exp(β)`) and Poisson
arrival rate `lam` whenever `β * c ≤ lam` and `0 ≤ u`. -/
theorem expStep_weakRuinProb_eq_one_of_le {lam β c u : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hge : β * c ≤ lam) (hu : 0 ≤ u) :
    (Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod (expMeasure β)).real
      {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ u ≤ stepCompoundSum z t - c * t} = 1 := by
  have _ := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_expMeasure hβ
  have _ := isProbabilityMeasure_expStepMeasure hlam hβ
  rcases hge.lt_or_eq with hlt | heq
  · exact expStep_weakRuinProb_eq_one_of_strict_lt hlam hβ hc hlt u
  · rcases hu.eq_or_lt with rfl | hu_pos
    · change (expStepMeasure lam β).real
          {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ stepCompoundSum z t - c * t} = 1
      have h_ae : {z : ℕ → ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ stepCompoundSum z t - c * t}
          =ᵐ[expStepMeasure lam β] Set.univ := by
        filter_upwards [ae_pos_and_epoch_atTop hlam hβ] with z ⟨hpos, _⟩
        simp only [mem_univ, iff_true]
        refine ⟨0, le_rfl, ?_⟩
        rw [mul_zero, sub_zero]
        exact Finset.sum_nonneg fun k _ ↦ (hpos k).2.le
      rw [measureReal_congr h_ae, probReal_univ]
    · let cSeq : ℕ → ℝ := fun n ↦ c + 1 / ((n : ℝ) + 1)
      have hlim_c : Tendsto cSeq atTop (𝓝 c) := by
        simpa [cSeq] using
          (tendsto_const_nhds (x := c)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlim_rho : Tendsto (fun n : ℕ ↦ lam / (β * cSeq n)) atTop (𝓝 1) := by
        have h1 := (tendsto_const_nhds (x := lam)).div (tendsto_const_nhds.mul hlim_c)
          (mul_pos hβ hc).ne'
        rwa [show lam / (β * c) = 1 by rw [← heq, div_self (mul_pos hβ hc).ne']] at h1
      have hlim_rhs : Tendsto (fun n : ℕ ↦
          (lam / (β * cSeq n)) * Real.exp (-(1 - lam / (β * cSeq n)) * β * u)) atTop (𝓝 1) := by
        have harg : Tendsto (fun n : ℕ ↦ -(1 - lam / (β * cSeq n)) * β * u) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ -(1 - lam / (β * cSeq n)) * β * u) atTop
              (𝓝 (-(1 - 1) * β * u)) :=
            ((tendsto_const_nhds.sub hlim_rho).neg.mul tendsto_const_nhds).mul tendsto_const_nhds
          simpa using h1
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(1 - lam / (β * cSeq n)) * β * u))
            atTop (𝓝 1) := by
          have hcomp := (Real.continuous_exp.continuousAt.tendsto.comp harg).congr fun _ ↦ rfl
          rwa [Real.exp_zero] at hcomp
        simpa using hlim_rho.mul hexp
      refine le_antisymm measureReal_le_one (le_of_tendsto' hlim_rhs fun n ↦ ?_)
      have hcSeq : 0 < cSeq n := by dsimp only [cSeq]; positivity
      have hnetSeq : lam < β * cSeq n := by
        dsimp only [cSeq]; linarith [show 0 < β * (1 / ((n : ℝ) + 1)) by positivity]
      rw [← expStep_weakRuinProb_eq_of_lt hlam hβ hcSeq hnetSeq hu_pos]
      refine measureReal_mono fun z ⟨t, ht, hle⟩ ↦ ⟨t, ht, ?_⟩
      have hc_le : c ≤ cSeq n := by
        dsimp only [cSeq]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      nlinarith

/-- **Univariate ruin in the overloaded regime** (`visualize_phase_transition.tex`, line 15):
for any single object `j` with `1 < objectLoadRatio params j` (`ρ_j = λ μ_j / c_j > 1`),
`ℙ(∃ t ≥ 0, u ≤ V_j(t)) = 1` for every initial reserve `u : ℝ`. -/
theorem objectWeakRuinProb_eq_one_of_one_lt_objectLoadRatio (params : RiskParams)
    (j : Fin params.d) (u : ℝ) (h_overload : 1 < objectLoadRatio params j) :
    (riskProcessMeasure params).real
      {ω : RiskOmega params.d | ∃ t : ℝ, 0 ≤ t ∧ u ≤ objectRiskProcess params ω j t} = 1 := by
  have hβ : 0 < (params.mu j)⁻¹ := inv_pos.mpr (params.hmu j)
  have _ := isProbabilityMeasure_expMeasure params.hlam
  have _ : ∀ i : Fin params.d, IsProbabilityMeasure (expMeasure (params.mu i)⁻¹) := fun i ↦
    isProbabilityMeasure_expMeasure (inv_pos.mpr (params.hmu i))
  have hlt : (params.mu j)⁻¹ * params.c j < params.lam := by
    rw [objectLoadRatio_def, one_lt_div (params.hc j)] at h_overload
    rw [inv_mul_eq_div, div_lt_iff₀ (params.hmu j)]; linarith
  have hmp : MeasurePreserving (fun ω : RiskOmega params.d ↦ ω j)
      (riskProcessMeasure params) (expStepMeasure params.lam (params.mu j)⁻¹) :=
    measurePreserving_eval _ j
  have hrange_icc : ∀ (f : ℕ → ℝ) (M : ℕ),
      ∑ i ∈ Finset.range M, f i = ∑ k ∈ Finset.Icc 1 M, f (k - 1) := fun f M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]; simp [add_comm]
  let D : Set (ℕ → ℝ × ℝ) := {z | ∃ n : ℕ, u ≤ stepWalk (params.c j) z n}
  have hD_meas : MeasurableSet D := by
    rw [show D = ⋃ n : ℕ, {z | u ≤ stepWalk (params.c j) z n} by ext z; simp [D]]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const (measurable_stepWalk (params.c j) n)
  have h_ae : {ω : RiskOmega params.d | ∃ t : ℝ, 0 ≤ t ∧ u ≤ objectRiskProcess params ω j t}
      =ᵐ[riskProcessMeasure params] (fun ω : RiskOmega params.d ↦ ω j) ⁻¹' D := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pos_and_epoch_atTop params.hlam hβ)] with
      ω ⟨hpos, hinf⟩
    have hproc : ∀ t : ℝ, objectRiskProcess params ω j t =
        stepCompoundSum (ω j) t - params.c j * t := fun t ↦ by
      simp only [objectRiskProcess_def, stepCompoundSum_def, objectPoissonCount_def, stepCount_def,
        objectArrivalEpoch_def, stepEpoch_def]
      rw [hrange_icc (fun i ↦ (ω j i).2)]
    simp only [mem_ofPred_eq, mem_preimage, hproc, D]
    exact weakRuin_iff_exists_stepWalk (params.hc j) hpos hinf
  rw [measureReal_congr h_ae, hmp.measureReal_preimage hD_meas.nullMeasurableSet,
    ← measureReal_congr (weakRuinEvent_ae_eq_exists_stepWalk params.hlam hβ (params.hc j))]
  exact expStep_weakRuinProb_eq_one_of_strict_lt params.hlam hβ (params.hc j) hlt u

end Papers.arxiv_2104_05041
