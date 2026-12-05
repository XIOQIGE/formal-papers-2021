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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2104_05041.Model
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential-Race Merge of Two Independent Renewal Streams

Formalizes the two-stream compound Poisson merge step used in Section 2 (`model_setting.tex`,
lines 82–96) of Rukuang Huang, *A Phase Transition Phenomenon for Ruin Probabilities in a Network
of Agents and Objects* (`arXiv:2104.05041`):

* `stepMeasure` defines the product probability law of i.i.d. jump-claim pairs `(ΔT_n, U_n)_{n ∈ ℕ}`
  with exponential inter-arrival times of rate `lam` and claim-size law `μU`.
* `mergeStep` and `mergeSeq` merge two independent jump-claim sequences `(ΔT₁_n, U₁_n)_{n ∈ ℕ}`
  and `(ΔT₂_n, U₂_n)_{n ∈ ℕ}` by repeatedly selecting the stream with the smaller remaining
  inter-arrival time and subtracting that minimum from the other stream's remaining inter-arrival
  time.
* `map_mergeSeq_eq` proves via the memoryless property of `expMeasure` that pushing
  `(stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)` forward along `mergeSeq` yields
  `stepMeasure (lam₁ + lam₂) μU`.

## Main declarations

* `Papers.arxiv_2104_05041.stepMeasure`: i.i.d. jump-claim sequence law with rate `lam` and
  claim distribution `μU`.
* `Papers.arxiv_2104_05041.mergeStep`, `Papers.arxiv_2104_05041.mergeIter`,
  `Papers.arxiv_2104_05041.mergeSeq`: single-step, iterated, and full merged jump-claim stream.
* `Papers.arxiv_2104_05041.map_mergeSeq_eq`: distributional superposition law
  `((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)).map mergeSeq = stepMeasure (lam₁ + lam₂) μU`.

## Source correspondence

* `model_setting.tex`: independent Poisson superposition step in
  the proof of Theorem 2.1 (lines 82–96).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-- Product measure of i.i.d. jump-claim pairs `(ΔT_n, U_n)_{n ∈ ℕ}` with exponential
inter-arrival times of rate `lam` and claim-size distribution `μU`. -/
def stepMeasure (lam : ℝ) (μU : Measure ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μU

theorem stepMeasure_def (lam : ℝ) (μU : Measure ℝ) :
    stepMeasure lam μU = Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μU := rfl

theorem isProbabilityMeasure_stepMeasure {lam : ℝ} (hlam : 0 < lam) (μU : Measure ℝ)
    [IsProbabilityMeasure μU] : IsProbabilityMeasure (stepMeasure lam μU) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  unfold stepMeasure
  infer_instance

/-! ### 1. Product Measure Rectangle Uniqueness Helpers -/

section ProductRectangles

private lemma prod_eq_of_rectangles {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsProbabilityMeasure μ]
    (h : ∀ {A : Set α} {B : Set β}, MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = ν (A ×ˢ B)) :
    μ = ν :=
  Measure.ext_prod fun hA hB ↦ h hA hB

private lemma prod_eq_of_left_rectangles {α₁ α₂ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    (μ : Measure ((α₁ × α₂) × β)) [IsProbabilityMeasure μ]
    (ν₁ : Measure α₁) (ν₂ : Measure α₂) (ρ : Measure β)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ρ]
    (h : ∀ {A₁ : Set α₁} {A₂ : Set α₂} {B : Set β},
      MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet B →
      μ ((A₁ ×ˢ A₂) ×ˢ B) = ν₁ A₁ * ν₂ A₂ * ρ B) :
    μ = (ν₁.prod ν₂).prod ρ := by
  refine prod_eq_of_rectangles _ _ fun {S} {B} hS hB ↦ ?_
  rw [Measure.prod_prod]
  by_cases hρ0 : ρ B = 0
  · have huniv : μ (Set.univ ×ˢ B) = 0 := by
      rw [← Set.univ_prod_univ, h MeasurableSet.univ MeasurableSet.univ hB, hρ0, mul_zero]
    rw [hρ0, mul_zero]
    exact le_antisymm
      ((measure_mono (Set.prod_mono_left (Set.subset_univ _))).trans_eq huniv) zero_le
  · have hρ_top : ρ B ≠ ⊤ := measure_ne_top ρ B
    let c := (ρ B)⁻¹
    let μ_l : Measure (α₁ × α₂) := Measure.ofMeasurable
      (fun A _ ↦ c * μ (A ×ˢ B))
      (by simp)
      (fun f hf hdisj ↦ by
        have hunion : (⋃ n, f n) ×ˢ B = ⋃ n, (f n ×ˢ B) := by ext x; simp
        rw [hunion, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun ⟨x₁, _⟩ hx1 hx2 ↦
              Set.disjoint_left.mp (hdisj hij) hx1.1 hx2.1)
            (fun n ↦ (hf n).prod hB),
          ENNReal.tsum_mul_left])
    have hμl_prob : IsProbabilityMeasure μ_l := ⟨by
      rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, ← Set.univ_prod_univ,
        h MeasurableSet.univ MeasurableSet.univ hB, measure_univ, measure_univ, one_mul, one_mul]
      exact ENNReal.inv_mul_cancel hρ0 hρ_top⟩
    have hμl_eq : μ_l = ν₁.prod ν₂ := by
      refine prod_eq_of_rectangles _ _ fun {A₁} {A₂} hA₁ hA₂ ↦ ?_
      rw [Measure.ofMeasurable_apply _ (hA₁.prod hA₂), h hA₁ hA₂ hB, Measure.prod_prod]
      dsimp only [c]
      rw [mul_comm (ν₁ A₁ * ν₂ A₂), ← mul_assoc, ENNReal.inv_mul_cancel hρ0 hρ_top, one_mul]
    have hS_val := congrArg (fun m ↦ m S) hμl_eq
    rw [Measure.ofMeasurable_apply _ hS] at hS_val
    calc μ (S ×ˢ B) = ρ B * (c * μ (S ×ˢ B)) := by
          dsimp only [c]; rw [← mul_assoc, ENNReal.mul_inv_cancel hρ0 hρ_top, one_mul]
      _ = (ν₁.prod ν₂) S * ρ B := by rw [hS_val, mul_comm]

private lemma prod4_eq_of_rectangles {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure ((α₁ × α₂) × (β₁ × β₂))) [IsProbabilityMeasure μ]
    (ν₁ : Measure α₁) (ν₂ : Measure α₂) (ρ₁ : Measure β₁) (ρ₂ : Measure β₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : ∀ {A₁ : Set α₁} {A₂ : Set α₂} {B₁ : Set β₁} {B₂ : Set β₂},
      MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet B₁ → MeasurableSet B₂ →
      μ ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = ν₁ A₁ * ν₂ A₂ * (ρ₁ B₁ * ρ₂ B₂)) :
    μ = (ν₁.prod ν₂).prod (ρ₁.prod ρ₂) := by
  refine prod_eq_of_left_rectangles _ _ _ _ fun {A₁} {A₂} {T} hA₁ hA₂ hT ↦ ?_
  by_cases hν0 : ν₁ A₁ * ν₂ A₂ = 0
  · have huniv : μ ((A₁ ×ˢ A₂) ×ˢ Set.univ) = 0 := by
      rw [← Set.univ_prod_univ, h hA₁ hA₂ MeasurableSet.univ MeasurableSet.univ, hν0, zero_mul]
    rw [hν0, zero_mul]
    exact le_antisymm
      ((measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq huniv) zero_le
  · have hν_top : ν₁ A₁ * ν₂ A₂ ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    let c := (ν₁ A₁ * ν₂ A₂)⁻¹
    let μ_r : Measure (β₁ × β₂) := Measure.ofMeasurable
      (fun B _ ↦ c * μ ((A₁ ×ˢ A₂) ×ˢ B))
      (by simp)
      (fun f hf hdisj ↦ by
        have hunion : (A₁ ×ˢ A₂) ×ˢ ⋃ n, f n = ⋃ n, ((A₁ ×ˢ A₂) ×ˢ f n) := by ext x; simp
        rw [hunion, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun ⟨_, x₂⟩ hx1 hx2 ↦
              Set.disjoint_left.mp (hdisj hij) hx1.2 hx2.2)
            (fun n ↦ (hA₁.prod hA₂).prod (hf n)),
          ENNReal.tsum_mul_left])
    have hμr_prob : IsProbabilityMeasure μ_r := ⟨by
      rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, ← Set.univ_prod_univ,
        h hA₁ hA₂ MeasurableSet.univ MeasurableSet.univ, measure_univ, measure_univ,
        mul_one, mul_one]
      exact ENNReal.inv_mul_cancel hν0 hν_top⟩
    have hμr_eq : μ_r = ρ₁.prod ρ₂ := by
      refine prod_eq_of_rectangles _ _ fun {B₁} {B₂} hB₁ hB₂ ↦ ?_
      rw [Measure.ofMeasurable_apply _ (hB₁.prod hB₂), h hA₁ hA₂ hB₁ hB₂,
        Measure.prod_prod, ← mul_assoc, ENNReal.inv_mul_cancel hν0 hν_top, one_mul]
    have hT_val := congrArg (fun m ↦ m T) hμr_eq
    rw [Measure.ofMeasurable_apply _ hT] at hT_val
    calc μ ((A₁ ×ˢ A₂) ×ˢ T) =
          (ν₁ A₁ * ν₂ A₂) * (c * μ ((A₁ ×ˢ A₂) ×ˢ T)) := by
            dsimp only [c]; rw [← mul_assoc, ENNReal.mul_inv_cancel hν0 hν_top, one_mul]
      _ = ν₁ A₁ * ν₂ A₂ * (ρ₁.prod ρ₂) T := by rw [hT_val]

end ProductRectangles

/-! ### 2. Exponential-Race Merge of Two Renewal Streams -/

section ExponentialRaceMerge

/-- Single-step exponential-race merge of two step sequences `(z₁, z₂)`. -/
def mergeStep (p : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) :=
  if (p.1 0).1 ≤ (p.2 0).1 then
    (p.1 0, (fun n ↦ p.1 (n + 1),
      fun n ↦ if n = 0 then ((p.2 0).1 - (p.1 0).1, (p.2 0).2) else p.2 n))
  else
    (p.2 0, (fun n ↦ if n = 0 then ((p.1 0).1 - (p.2 0).1, (p.1 0).2) else p.1 n,
      fun n ↦ p.2 (n + 1)))

theorem mergeStep_def (p : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    mergeStep p =
      if (p.1 0).1 ≤ (p.2 0).1 then
        (p.1 0, (fun n ↦ p.1 (n + 1),
          fun n ↦ if n = 0 then ((p.2 0).1 - (p.1 0).1, (p.2 0).2) else p.2 n))
      else
        (p.2 0, (fun n ↦ if n = 0 then ((p.1 0).1 - (p.2 0).1, (p.1 0).2) else p.1 n,
          fun n ↦ p.2 (n + 1))) := rfl

@[fun_prop]
lemma measurable_mergeStep : Measurable mergeStep := by
  unfold mergeStep
  refine Measurable.ite (measurableSet_le
      (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst))
      (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd))) ?_ ?_
  · refine ((measurable_pi_apply 0).comp measurable_fst).prodMk ?_
    refine (measurable_pi_iff.mpr fun n ↦
      (measurable_pi_apply (n + 1)).comp measurable_fst).prodMk ?_
    refine measurable_pi_iff.mpr fun n ↦ ?_
    split_ifs
    · exact (((measurable_fst.comp (measurable_pi_apply 0)).comp measurable_snd).sub
        ((measurable_fst.comp (measurable_pi_apply 0)).comp measurable_fst)).prodMk
        (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd) :
          Measurable fun st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ (st.2 0).2)
    · exact (measurable_pi_apply n).comp measurable_snd
  · refine ((measurable_pi_apply 0).comp measurable_snd).prodMk ?_
    refine (measurable_pi_iff.mpr fun n ↦ ?_).prodMk
      (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply (n + 1)).comp measurable_snd)
    split_ifs
    · exact (((measurable_fst.comp (measurable_pi_apply 0)).comp measurable_fst).sub
        ((measurable_fst.comp (measurable_pi_apply 0)).comp measurable_snd)).prodMk
        (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst) :
          Measurable fun st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ (st.1 0).2)
    · exact (measurable_pi_apply n).comp measurable_fst

/-- Iterated `mergeStep` state at step `n`. -/
def mergeIter : ℕ → (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) → (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))
  | 0, st => mergeStep st
  | n + 1, st => mergeIter n (mergeStep st).2

theorem mergeIter_zero (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    mergeIter 0 st = mergeStep st := rfl

theorem mergeIter_succ (n : ℕ) (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    mergeIter (n + 1) st = mergeIter n (mergeStep st).2 := rfl

@[fun_prop]
lemma measurable_mergeIter : ∀ n : ℕ, Measurable (mergeIter n)
  | 0 => measurable_mergeStep
  | n + 1 => (measurable_mergeIter n).comp (measurable_snd.comp measurable_mergeStep)

/-- Merged sequence of jump-claim pairs `(ΔT_n, U_n)_{n ∈ ℕ}`. -/
def mergeSeq (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) (n : ℕ) : ℝ × ℝ :=
  (mergeIter n st).1

theorem mergeSeq_def (st : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) (n : ℕ) :
    mergeSeq st n = (mergeIter n st).1 := rfl

@[fun_prop]
lemma measurable_mergeSeq : Measurable mergeSeq :=
  measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_mergeIter n)

/-- First exponential wins the race: `T₁ ≤ T₂`, `T₁ ∈ A`, and `T₂ - T₁ ∈ B₂`. -/
private lemma expMeasure_race_fst {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {A B₂ : Set ℝ} (hA : MeasurableSet A) (hB₂ : MeasurableSet B₂) :
    ((expMeasure lam₁).prod (expMeasure lam₂))
        {p : ℝ × ℝ | p.1 ∈ A ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ∈ B₂} =
      ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) *
        (expMeasure (lam₁ + lam₂)) A * (expMeasure lam₂) B₂ := by
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure hlam₁
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure hlam₂
  let _ : IsProbabilityMeasure (expMeasure (lam₁ + lam₂)) :=
    isProbabilityMeasure_expMeasure (add_pos hlam₁ hlam₂)
  let E₁ : Set (ℝ × ℝ) := {p | p.1 ∈ A ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ∈ B₂}
  have hE₁_meas : MeasurableSet E₁ :=
    (hA.preimage measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (hB₂.preimage (measurable_snd.sub measurable_fst)))
  have hm_pdf1 : Measurable (exponentialPDF lam₁) := by unfold exponentialPDF; fun_prop
  rw [Measure.prod_apply hE₁_meas, TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume hm_pdf1
      (measurable_measure_prodMk_left hE₁_meas)]
  have hcongr : ∀ t₁ : ℝ,
      exponentialPDF lam₁ t₁ * (expMeasure lam₂) (Prod.mk t₁ ⁻¹' E₁) =
      (exponentialPDF (lam₁ + lam₂) * A.indicator (fun _ ↦ (1 : ℝ≥0∞))) t₁ *
        (ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) * (expMeasure lam₂) B₂) := by
    intro t₁
    rw [Pi.mul_apply]
    by_cases ht₁0 : 0 ≤ t₁
    · by_cases ht₁A : t₁ ∈ A
      · have hpre : Prod.mk t₁ ⁻¹' E₁ = Set.Ici t₁ ∩ (fun t₂ ↦ t₂ - t₁) ⁻¹' B₂ := by
          ext t₂; simp [E₁, ht₁A]
        have hIoi_eq : (expMeasure lam₂) (Set.Ici t₁ ∩ (fun t₂ ↦ t₂ - t₁) ⁻¹' B₂) =
            (expMeasure lam₂) (Set.Ioi t₁ ∩ (fun t₂ ↦ t₂ - t₁) ⁻¹' B₂) :=
          measure_congr (EventuallyEqSet.inter Ioi_ae_eq_Ici.symm EventuallyEqSet.rfl)
        have hcond := TauCeti.Probability.map_sub_cond_expMeasure
          (r := lam₂) (s := t₁) hlam₂ ht₁0
        have hcond_B₂ := congrArg (fun m ↦ m B₂) hcond
        rw [Measure.map_apply (by fun_prop) hB₂, cond_apply measurableSet_Ioi,
          TauCeti.Probability.measure_Ioi_expMeasure hlam₂ t₁, ite_eq_left ht₁0] at hcond_B₂
        have hexp_ne : ENNReal.ofReal (Real.exp (-(lam₂ * t₁))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have hslice_eq : (expMeasure lam₂) (Prod.mk t₁ ⁻¹' E₁) =
            ENNReal.ofReal (Real.exp (-(lam₂ * t₁))) * (expMeasure lam₂) B₂ := by
          rw [hpre, hIoi_eq, ← hcond_B₂, ← mul_assoc,
            ENNReal.mul_inv_cancel hexp_ne ENNReal.ofReal_ne_top, one_mul]
        rw [hslice_eq, exponentialPDF_eq, exponentialPDF_eq, ite_eq_left ht₁0,
          ite_eq_left ht₁0, Set.indicator_of_mem ht₁A, mul_one, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-(lam₁ * t₁)) * Real.exp (-(lam₂ * t₁)) =
            Real.exp (-((lam₁ + lam₂) * t₁)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hlam_sum : lam₁ + lam₂ ≠ 0 := (add_pos hlam₁ hlam₂).ne'
        calc lam₁ * Real.exp (-(lam₁ * t₁)) * Real.exp (-(lam₂ * t₁))
            = lam₁ * (Real.exp (-(lam₁ * t₁)) * Real.exp (-(lam₂ * t₁))) := by ring
          _ = lam₁ * Real.exp (-((lam₁ + lam₂) * t₁)) := by rw [hexp]
          _ = (lam₁ + lam₂) * Real.exp (-((lam₁ + lam₂) * t₁)) * (lam₁ / (lam₁ + lam₂)) := by
              field_simp [hlam_sum]
      · have hpre : Prod.mk t₁ ⁻¹' E₁ = ∅ := by ext t₂; simp [E₁, ht₁A]
        simp [ht₁A, hpre]
    · simp [exponentialPDF_eq, ht₁0]
  simp_rw [Pi.mul_apply, hcongr]
  have hm_pdf12 : Measurable (exponentialPDF (lam₁ + lam₂)) := by unfold exponentialPDF; fun_prop
  have hmeas_ind : Measurable (A.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hA
  rw [lintegral_mul_const'' _ (hm_pdf12.mul hmeas_ind).aemeasurable,
    ← lintegral_withDensity_eq_lintegral_mul volume hm_pdf12 hmeas_ind,
    ← TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_indicator_const hA, one_mul]
  ring

/-- Second exponential wins the race: `T₂ < T₁`, `T₂ ∈ A`, and `T₁ - T₂ ∈ B₁`. -/
private lemma expMeasure_race_snd {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {A B₁ : Set ℝ} (hA : MeasurableSet A) (hB₁ : MeasurableSet B₁) :
    ((expMeasure lam₁).prod (expMeasure lam₂))
        {p : ℝ × ℝ | p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 ∈ B₁} =
      ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) *
        (expMeasure (lam₁ + lam₂)) A * (expMeasure lam₁) B₁ := by
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure hlam₁
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure hlam₂
  let _ : IsProbabilityMeasure (expMeasure (lam₁ + lam₂)) :=
    isProbabilityMeasure_expMeasure (add_pos hlam₁ hlam₂)
  let E₂ : Set (ℝ × ℝ) := {p | p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 ∈ B₁}
  have hE₂_meas : MeasurableSet E₂ :=
    (hA.preimage measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (hB₁.preimage (measurable_fst.sub measurable_snd)))
  have hm_pdf2 : Measurable (exponentialPDF lam₂) := by unfold exponentialPDF; fun_prop
  rw [← Measure.prod_swap]
  change ((expMeasure lam₂).prod (expMeasure lam₁)).map MeasurableEquiv.prodComm E₂ = _
  rw [Measure.map_apply MeasurableEquiv.prodComm.measurable hE₂_meas,
    Measure.prod_apply (MeasurableEquiv.prodComm.measurable hE₂_meas),
    TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume hm_pdf2
      (measurable_measure_prodMk_left (MeasurableEquiv.prodComm.measurable hE₂_meas))]
  have hcongr : ∀ t₂ : ℝ,
      exponentialPDF lam₂ t₂ *
        (expMeasure lam₁) (Prod.mk t₂ ⁻¹' (MeasurableEquiv.prodComm ⁻¹' E₂)) =
      (exponentialPDF (lam₁ + lam₂) * A.indicator (fun _ ↦ (1 : ℝ≥0∞))) t₂ *
        (ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) * (expMeasure lam₁) B₁) := by
    intro t₂
    rw [Pi.mul_apply]
    by_cases ht₂0 : 0 ≤ t₂
    · by_cases ht₂A : t₂ ∈ A
      · have hpre : Prod.mk t₂ ⁻¹' (MeasurableEquiv.prodComm ⁻¹' E₂) =
            Set.Ioi t₂ ∩ (fun t₁ ↦ t₁ - t₂) ⁻¹' B₁ := by
          ext t₁; simp [E₂, MeasurableEquiv.prodComm, ht₂A]
        have hcond := TauCeti.Probability.map_sub_cond_expMeasure
          (r := lam₁) (s := t₂) hlam₁ ht₂0
        have hcond_B₁ := congrArg (fun m ↦ m B₁) hcond
        rw [Measure.map_apply (by fun_prop) hB₁, cond_apply measurableSet_Ioi,
          TauCeti.Probability.measure_Ioi_expMeasure hlam₁ t₂, ite_eq_left ht₂0] at hcond_B₁
        have hexp_ne : ENNReal.ofReal (Real.exp (-(lam₁ * t₂))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have hslice_eq : (expMeasure lam₁) (Prod.mk t₂ ⁻¹' (MeasurableEquiv.prodComm ⁻¹' E₂)) =
            ENNReal.ofReal (Real.exp (-(lam₁ * t₂))) * (expMeasure lam₁) B₁ := by
          rw [hpre, ← hcond_B₁, ← mul_assoc,
            ENNReal.mul_inv_cancel hexp_ne ENNReal.ofReal_ne_top, one_mul]
        rw [hslice_eq, exponentialPDF_eq, exponentialPDF_eq, ite_eq_left ht₂0,
          ite_eq_left ht₂0, Set.indicator_of_mem ht₂A, mul_one, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-(lam₂ * t₂)) * Real.exp (-(lam₁ * t₂)) =
            Real.exp (-((lam₁ + lam₂) * t₂)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hlam_sum : lam₁ + lam₂ ≠ 0 := (add_pos hlam₁ hlam₂).ne'
        calc lam₂ * Real.exp (-(lam₂ * t₂)) * Real.exp (-(lam₁ * t₂))
            = lam₂ * (Real.exp (-(lam₂ * t₂)) * Real.exp (-(lam₁ * t₂))) := by ring
          _ = lam₂ * Real.exp (-((lam₁ + lam₂) * t₂)) := by rw [hexp]
          _ = (lam₁ + lam₂) * Real.exp (-((lam₁ + lam₂) * t₂)) * (lam₂ / (lam₁ + lam₂)) := by
              field_simp [hlam_sum]
      · have hpre : Prod.mk t₂ ⁻¹' (MeasurableEquiv.prodComm ⁻¹' E₂) = ∅ := by
          ext t₁; simp [E₂, MeasurableEquiv.prodComm, ht₂A]
        simp [ht₂A, hpre]
    · simp [exponentialPDF_eq, ht₂0]
  simp_rw [Pi.mul_apply, hcongr]
  have hm_pdf12 : Measurable (exponentialPDF (lam₁ + lam₂)) := by unfold exponentialPDF; fun_prop
  have hmeas_ind : Measurable (A.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hA
  rw [lintegral_mul_const'' _ (hm_pdf12.mul hmeas_ind).aemeasurable,
    ← lintegral_withDensity_eq_lintegral_mul volume hm_pdf12 hmeas_ind,
    ← TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_indicator_const hA, one_mul]
  ring

/-- `mergeStep` preserves `(stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)` while
emitting an independent `(expMeasure (lam₁ + lam₂)).prod μU` jump-claim pair. -/
private lemma map_mergeStep_eq {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μU : Measure ℝ) [IsProbabilityMeasure μU] :
    ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)).map mergeStep =
      (((expMeasure (lam₁ + lam₂)).prod μU)).prod
        ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)) := by
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure hlam₁
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure hlam₂
  let _ : IsProbabilityMeasure (expMeasure (lam₁ + lam₂)) :=
    isProbabilityMeasure_expMeasure (add_pos hlam₁ hlam₂)
  let _ := isProbabilityMeasure_stepMeasure hlam₁ μU
  let _ := isProbabilityMeasure_stepMeasure hlam₂ μU
  have : IsProbabilityMeasure
      (((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)).map mergeStep) :=
    inferInstance
  let step₁ := (expMeasure lam₁).prod μU
  let step₂ := (expMeasure lam₂).prod μU
  let cons₁ : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ) :=
    fun q n ↦ if n = 0 then q.1 else q.2 (n - 1)
  have hcons_meas : Measurable cons₁ := measurable_pi_iff.mpr fun n ↦ by
    dsimp only [cons₁]; split_ifs
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hdecomp (lam : ℝ) (hlam : 0 < lam) :
      stepMeasure lam μU =
        (((expMeasure lam).prod μU).prod (stepMeasure lam μU)).map cons₁ := by
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    let _ := isProbabilityMeasure_stepMeasure hlam μU
    rw [stepMeasure_def]
    refine (Measure.eq_infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod μU) fun s t ht ↦ ?_).symm
    classical
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : cons₁ ⁻¹' ((s : Set ℕ).pi t) =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((s' : Set ℕ).pi fun k ↦ t (k + 1)) := by
      ext ⟨y, x⟩
      simp only [cons₁, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s', Finset.mem_preimage]
      refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial], fun k hk ↦ h (k + 1) hk⟩,
        fun ⟨h0, hs'⟩ n hn ↦ ?_⟩
      cases n with
      | zero => split_ifs at h0; exact h0
      | succ k => simpa using hs' k hn
    rw [Measure.map_apply hcons_meas (.pi s.countable_toSet fun _ _ ↦ ht _),
      hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1)]
    by_cases h0 : 0 ∈ s
    · have hs_eq : s = insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext n; cases n <;> simp [s', h0]
      rw [ite_eq_left h0, hs_eq, Finset.prod_insert (by simp), Finset.prod_map]; rfl
    · have hs_eq : s = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext n; cases n <;> simp [s', h0]
      rw [ite_eq_right h0, measure_univ, one_mul, hs_eq, Finset.prod_map]; rfl
  let P_big := (step₁.prod (stepMeasure lam₁ μU)).prod (step₂.prod (stepMeasure lam₂ μU))
  have hbig_map : P_big.map (Prod.map cons₁ cons₁) =
      (stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU) := by
    rw [← Measure.map_prod_map _ _ hcons_meas hcons_meas,
      ← hdecomp lam₁ hlam₁, ← hdecomp lam₂ hlam₂]
  let ePerm : (((ℝ × ℝ) × (ℕ → ℝ × ℝ)) × ((ℝ × ℝ) × (ℕ → ℝ × ℝ))) ≃ᵐ
      ((ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)))) :=
    { toFun := fun q ↦ ((q.1.1.1, q.2.1.1), ((q.1.1.2, q.2.1.2), (q.1.2, q.2.2)))
      invFun := fun r ↦ (((r.1.1, r.2.1.1), r.2.2.1), ((r.1.2, r.2.1.2), r.2.2.2))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  let μ_t : Measure (ℝ × ℝ) := (expMeasure lam₁).prod (expMeasure lam₂)
  let μ_rest : Measure ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) :=
    (μU.prod μU).prod ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU))
  have : IsProbabilityMeasure (P_big.map ePerm) := inferInstance
  have hperm_map : P_big.map ePerm = μ_t.prod μ_rest := by
    refine prod_eq_of_left_rectangles _ _ _ _ fun {I₁} {I₂} {R} hI₁ hI₂ hR ↦ ?_
    have hR_eq : ∀ {U' : Set (ℝ × ℝ)} {F' : Set ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))},
        MeasurableSet U' → MeasurableSet F' →
        P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ (U' ×ˢ F')) =
          (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ *
            ((μU.prod μU) U' * ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)) F') := by
      intro U' F' hU' hF'
      by_cases hI0 : (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ = 0
      · have huniv : P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ Set.univ) = 0 := by
          rw [← Set.univ_prod_univ, Measure.map_apply ePerm.measurable
            ((hI₁.prod hI₂).prod (MeasurableSet.univ.prod MeasurableSet.univ))]
          have hpre : ePerm ⁻¹' ((I₁ ×ˢ I₂) ×ˢ (Set.univ ×ˢ Set.univ)) =
              ((I₁ ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ ((I₂ ×ˢ Set.univ) ×ˢ Set.univ) := by
            ext x; simp [ePerm]
          rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
            Measure.prod_prod, Measure.prod_prod]
          simp [hI0]
        rw [hI0, zero_mul]
        exact le_antisymm
          ((measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq huniv) zero_le
      · have hI_top : (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        let c := ((expMeasure lam₁) I₁ * (expMeasure lam₂) I₂)⁻¹
        let μ_sub : Measure ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) := Measure.ofMeasurable
          (fun Q _ ↦ c * P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ Q))
          (by simp)
          (fun f hf hdisj ↦ by
            have hunion : (I₁ ×ˢ I₂) ×ˢ ⋃ n, f n = ⋃ n, ((I₁ ×ˢ I₂) ×ˢ f n) := by ext x; simp
            rw [hunion, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun ⟨_, x₂⟩ hx1 hx2 ↦
                  Set.disjoint_left.mp (hdisj hij) hx1.2 hx2.2)
                (fun n ↦ (hI₁.prod hI₂).prod (hf n)),
              ENNReal.tsum_mul_left])
        have hμsub_prob : IsProbabilityMeasure μ_sub := ⟨by
          rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, ← Set.univ_prod_univ,
            Measure.map_apply ePerm.measurable
              ((hI₁.prod hI₂).prod (MeasurableSet.univ.prod MeasurableSet.univ))]
          have hpre : ePerm ⁻¹' ((I₁ ×ˢ I₂) ×ˢ (Set.univ ×ˢ Set.univ)) =
              ((I₁ ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ ((I₂ ×ˢ Set.univ) ×ˢ Set.univ) := by
            ext x; simp [ePerm]
          rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
            Measure.prod_prod, Measure.prod_prod]
          simp only [measure_univ, mul_one]
          exact ENNReal.inv_mul_cancel hI0 hI_top⟩
        have hμsub_eq : μ_sub = μ_rest := by
          refine prod4_eq_of_rectangles _ _ _ _ _ fun {J₁} {J₂} {F₁} {F₂} hJ₁ hJ₂ hF₁ hF₂ ↦ ?_
          rw [Measure.ofMeasurable_apply _ ((hJ₁.prod hJ₂).prod (hF₁.prod hF₂)),
            Measure.map_apply ePerm.measurable
              ((hI₁.prod hI₂).prod ((hJ₁.prod hJ₂).prod (hF₁.prod hF₂)))]
          have hpre : ePerm ⁻¹' ((I₁ ×ˢ I₂) ×ˢ ((J₁ ×ˢ J₂) ×ˢ (F₁ ×ˢ F₂))) =
              ((I₁ ×ˢ J₁) ×ˢ F₁) ×ˢ ((I₂ ×ˢ J₂) ×ˢ F₂) := by
            ext ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; simp [ePerm, and_left_comm, and_assoc]
          rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
            Measure.prod_prod, Measure.prod_prod]
          have hrearr : (expMeasure lam₁ I₁ * μU J₁ * stepMeasure lam₁ μU F₁) *
              (expMeasure lam₂ I₂ * μU J₂ * stepMeasure lam₂ μU F₂) =
              (expMeasure lam₁ I₁ * expMeasure lam₂ I₂) *
                (μU J₁ * μU J₂ * (stepMeasure lam₁ μU F₁ * stepMeasure lam₂ μU F₂)) := by
            ring
          rw [hrearr, ← mul_assoc, ENNReal.inv_mul_cancel hI0 hI_top, one_mul]
        have hQ_val := congrArg (fun m ↦ m (U' ×ˢ F')) hμsub_eq
        dsimp only [μ_rest] at hQ_val
        rw [Measure.ofMeasurable_apply _ (hU'.prod hF'), Measure.prod_prod] at hQ_val
        calc P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ (U' ×ˢ F')) =
              ((expMeasure lam₁) I₁ * (expMeasure lam₂) I₂) *
                (c * P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ (U' ×ˢ F'))) := by
                  dsimp only [c]; rw [← mul_assoc, ENNReal.mul_inv_cancel hI0 hI_top, one_mul]
          _ = (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ *
                ((μU.prod μU) U' *
                  ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)) F') := by
              rw [hQ_val]
    by_cases hI0 : (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ = 0
    · have huniv : P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ Set.univ) = 0 := by
        rw [← Set.univ_prod_univ, hR_eq MeasurableSet.univ MeasurableSet.univ, hI0, zero_mul]
      rw [hI0, zero_mul]
      exact le_antisymm
        ((measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq huniv) zero_le
    · have hI_top : (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      let c := ((expMeasure lam₁) I₁ * (expMeasure lam₂) I₂)⁻¹
      let μ_sub : Measure ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) := Measure.ofMeasurable
        (fun Q _ ↦ c * P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ Q))
        (by simp)
        (fun f hf hdisj ↦ by
          have hunion : (I₁ ×ˢ I₂) ×ˢ ⋃ n, f n = ⋃ n, ((I₁ ×ˢ I₂) ×ˢ f n) := by ext x; simp
          rw [hunion, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun ⟨_, x₂⟩ hx1 hx2 ↦
                Set.disjoint_left.mp (hdisj hij) hx1.2 hx2.2)
              (fun n ↦ (hI₁.prod hI₂).prod (hf n)),
            ENNReal.tsum_mul_left])
      have hμsub_prob : IsProbabilityMeasure μ_sub := ⟨by
        rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, ← Set.univ_prod_univ,
          hR_eq MeasurableSet.univ MeasurableSet.univ, measure_univ, measure_univ,
          mul_one, mul_one]
        exact ENNReal.inv_mul_cancel hI0 hI_top⟩
      have hμsub_eq : μ_sub = μ_rest := by
        refine prod_eq_of_rectangles _ _ fun {U'} {F'} hU' hF' ↦ ?_
        rw [Measure.ofMeasurable_apply _ (hU'.prod hF'), hR_eq hU' hF',
          ← mul_assoc, ENNReal.inv_mul_cancel hI0 hI_top, one_mul, Measure.prod_prod]
      have hR_val := congrArg (fun m ↦ m R) hμsub_eq
      rw [Measure.ofMeasurable_apply _ hR] at hR_val
      calc P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ R) =
            ((expMeasure lam₁) I₁ * (expMeasure lam₂) I₂) *
              (c * P_big.map ePerm ((I₁ ×ˢ I₂) ×ˢ R)) := by
                dsimp only [c]; rw [← mul_assoc, ENNReal.mul_inv_cancel hI0 hI_top, one_mul]
        _ = (expMeasure lam₁) I₁ * (expMeasure lam₂) I₂ * μ_rest R := by rw [hR_val]
  have hmp_rest : μ_rest.map (fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
      ((r.1.1, r.2.1), (r.1.2, r.2.2))) =
      (μU.prod (stepMeasure lam₁ μU)).prod (μU.prod (stepMeasure lam₂ μU)) := by
    let fR : ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) →
        ((ℝ × (ℕ → ℝ × ℝ)) × (ℝ × (ℕ → ℝ × ℝ))) :=
      fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2))
    have hfR_meas : Measurable fR :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have : IsProbabilityMeasure (μ_rest.map fR) := inferInstance
    refine prod4_eq_of_rectangles _ _ _ _ _ fun {B'} {F₁'} {B₂'} {F₂'} hB' hF₁' hB₂' hF₂' ↦ ?_
    rw [Measure.map_apply hfR_meas ((hB'.prod hF₁').prod (hB₂'.prod hF₂'))]
    have hpre : fR ⁻¹' ((B' ×ˢ F₁') ×ˢ (B₂' ×ˢ F₂')) = (B' ×ˢ B₂') ×ˢ (F₁' ×ˢ F₂') := by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [fR, and_left_comm, and_assoc]
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    ring
  refine prod4_eq_of_rectangles _ _ _ _ _ fun {A} {B} {F₁} {F₂} hA hB hF₁ hF₂ ↦ ?_
  rw [← hbig_map, Measure.map_map measurable_mergeStep (hcons_meas.prodMap hcons_meas),
    ← Measure.map_id (μ := P_big), ← ePerm.symm_comp_self,
    ← Measure.map_map ePerm.symm.measurable ePerm.measurable, hperm_map,
    Measure.map_map (measurable_mergeStep.comp (hcons_meas.prodMap hcons_meas))
      ePerm.symm.measurable,
    Measure.map_apply
      ((measurable_mergeStep.comp (hcons_meas.prodMap hcons_meas)).comp ePerm.symm.measurable)
      ((hA.prod hB).prod (hF₁.prod hF₂)),
    Measure.prod_apply_symm ((measurable_mergeStep.comp (hcons_meas.prodMap hcons_meas)).comp
      ePerm.symm.measurable ((hA.prod hB).prod (hF₁.prod hF₂)))]
  classical
  have hslice : ∀ r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)),
      μ_t ((fun t : ℝ × ℝ ↦ (t, r)) ⁻¹'
        ((mergeStep ∘ Prod.map cons₁ cons₁ ∘ ePerm.symm) ⁻¹' ((A ×ˢ B) ×ˢ (F₁ ×ˢ F₂)))) =
      (ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
        (if r.1.1 ∈ B ∧ r.2.1 ∈ F₁ then
          (expMeasure lam₂) {s : ℝ | cons₁ ((s, r.1.2), r.2.2) ∈ F₂} else 0)) +
      (ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
        (if r.1.2 ∈ B ∧ r.2.2 ∈ F₂ then
          (expMeasure lam₁) {s : ℝ | cons₁ ((s, r.1.1), r.2.1) ∈ F₁} else 0)) := by
    intro ⟨⟨u₁, u₂⟩, ⟨f₁, f₂⟩⟩
    let B₁ : Set ℝ := {s : ℝ | cons₁ ((s, u₁), f₁) ∈ F₁}
    let B₂ : Set ℝ := {s : ℝ | cons₁ ((s, u₂), f₂) ∈ F₂}
    have hB₁_meas : MeasurableSet B₁ := hF₁.preimage
      (hcons_meas.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
    have hB₂_meas : MeasurableSet B₂ := hF₂.preimage
      (hcons_meas.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
    have hpre_r :
        (fun t : ℝ × ℝ ↦ (t, ((u₁, u₂), (f₁, f₂)))) ⁻¹'
          ((mergeStep ∘ Prod.map cons₁ cons₁ ∘ ePerm.symm) ⁻¹' ((A ×ˢ B) ×ˢ (F₁ ×ˢ F₂))) =
        ({t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} ∩ {t | u₁ ∈ B ∧ f₁ ∈ F₁}) ∪
        ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩ {t | u₂ ∈ B ∧ f₂ ∈ F₂}) := by
      ext ⟨t₁, t₂⟩
      simp only [Function.comp_apply, ePerm, MeasurableEquiv.symm_mk,
        MeasurableEquiv.coe_mk, mergeStep, cons₁,
        mem_preimage, mem_prod, mem_union, mem_inter_iff, mem_ofPred_eq, B₁, B₂]
      by_cases h12 : t₁ ≤ t₂
      · have hnot : ¬(t₂ < t₁) := not_lt.mpr h12
        have htail₂ : ∀ n, (if n = 0 then (t₂ - t₁, u₂)
            else if n = 0 then (t₂, u₂) else f₂ (n - 1)) =
            (if n = 0 then (t₂ - t₁, u₂) else f₂ (n - 1)) := fun n ↦ by
          split_ifs with h0 <;> rfl
        simp [h12, hnot, htail₂, and_left_comm, and_assoc, and_comm]
      · have h21 : t₂ < t₁ := lt_of_not_ge h12
        have htail₁ : ∀ n, (if n = 0 then (t₁ - t₂, u₁)
            else if n = 0 then (t₁, u₁) else f₁ (n - 1)) =
            (if n = 0 then (t₁ - t₂, u₁) else f₁ (n - 1)) := fun n ↦ by
          split_ifs with h0 <;> rfl
        simp [h12, h21, htail₁, and_left_comm, and_assoc, and_comm]
    have hdisj_r : Disjoint
        ({t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} ∩ {t | u₁ ∈ B ∧ f₁ ∈ F₁})
        ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩ {t | u₂ ∈ B ∧ f₂ ∈ F₂}) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h1.1.2.1 h2.1.2.1
    have hm_second : MeasurableSet
        ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩ {t | u₂ ∈ B ∧ f₂ ∈ F₂}) :=
      ((hA.preimage measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_fst).inter
          (hB₁_meas.preimage (measurable_fst.sub measurable_snd)))).inter
        (MeasurableSet.const _)
    rw [hpre_r, measure_union hdisj_r hm_second]
    have hpart1 : μ_t ({t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} ∩
        {t | u₁ ∈ B ∧ f₁ ∈ F₁}) =
        ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
          (if u₁ ∈ B ∧ f₁ ∈ F₁ then (expMeasure lam₂) B₂ else 0) := by
      by_cases hc1 : u₁ ∈ B ∧ f₁ ∈ F₁
      · have hinter : ({t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} ∩
            {t | u₁ ∈ B ∧ f₁ ∈ F₁}) =
            {t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} := by
          ext t; simp [hc1]
        rw [ite_eq_left hc1, hinter, expMeasure_race_fst hlam₁ hlam₂ hA hB₂_meas]
      · have hinter : ({t : ℝ × ℝ | t.1 ∈ A ∧ t.1 ≤ t.2 ∧ t.2 - t.1 ∈ B₂} ∩
            {t | u₁ ∈ B ∧ f₁ ∈ F₁}) = ∅ := by ext t; simp [hc1]
        rw [hinter, measure_empty, ite_eq_right hc1, mul_zero]
    have hpart2 : μ_t ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩
        {t | u₂ ∈ B ∧ f₂ ∈ F₂}) =
        ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
          (if u₂ ∈ B ∧ f₂ ∈ F₂ then (expMeasure lam₁) B₁ else 0) := by
      by_cases hc2 : u₂ ∈ B ∧ f₂ ∈ F₂
      · have hinter : ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩
            {t | u₂ ∈ B ∧ f₂ ∈ F₂}) =
            {t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} := by
          ext t; simp [hc2]
        rw [ite_eq_left hc2, hinter, expMeasure_race_snd hlam₁ hlam₂ hA hB₁_meas]
      · have hinter : ({t : ℝ × ℝ | t.2 ∈ A ∧ t.2 < t.1 ∧ t.1 - t.2 ∈ B₁} ∩
            {t | u₂ ∈ B ∧ f₂ ∈ F₂}) = ∅ := by ext t; simp [hc2]
        rw [hinter, measure_empty, ite_eq_right hc2, mul_zero]
    rw [hpart1, hpart2]
  simp_rw [Function.comp_assoc]
  rw [lintegral_congr fun r ↦ hslice r]
  have hS1_meas : MeasurableSet
      {w : ℝ × (ℝ × (ℕ → ℝ × ℝ)) | cons₁ ((w.1, w.2.1), w.2.2) ∈ F₁} :=
    hF₁.preimage (hcons_meas.comp
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))
  have hS2_meas : MeasurableSet
      {w : ℝ × (ℝ × (ℕ → ℝ × ℝ)) | cons₁ ((w.1, w.2.1), w.2.2) ∈ F₂} :=
    hF₂.preimage (hcons_meas.comp
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))
  have hm_s1 : Measurable fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
      if r.1.1 ∈ B ∧ r.2.1 ∈ F₁ then
        (expMeasure lam₂) {s : ℝ | cons₁ ((s, r.1.2), r.2.2) ∈ F₂} else 0 := by
    refine Measurable.ite ((hB.preimage (measurable_fst.comp measurable_fst)).inter
        (hF₁.preimage (measurable_fst.comp measurable_snd))) ?_ measurable_const
    have hcomp_s2 : (fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
        (expMeasure lam₂) {s : ℝ | cons₁ ((s, r.1.2), r.2.2) ∈ F₂}) =
        (fun q : ℝ × (ℕ → ℝ × ℝ) ↦ (expMeasure lam₂) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₂}) ∘
          (fun r ↦ (r.1.2, r.2.2)) := rfl
    rw [hcomp_s2]
    exact (measurable_measure_prodMk_right hS2_meas).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hm_s2 : Measurable fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
      if r.1.2 ∈ B ∧ r.2.2 ∈ F₂ then
        (expMeasure lam₁) {s : ℝ | cons₁ ((s, r.1.1), r.2.1) ∈ F₁} else 0 := by
    refine Measurable.ite ((hB.preimage (measurable_snd.comp measurable_fst)).inter
        (hF₂.preimage (measurable_snd.comp measurable_snd))) ?_ measurable_const
    have hcomp_s1 : (fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
        (expMeasure lam₁) {s : ℝ | cons₁ ((s, r.1.1), r.2.1) ∈ F₁}) =
        (fun q : ℝ × (ℕ → ℝ × ℝ) ↦ (expMeasure lam₁) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₁}) ∘
          (fun r ↦ (r.1.1, r.2.1)) := rfl
    rw [hcomp_s1]
    exact (measurable_measure_prodMk_right hS1_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  rw [lintegral_add_left (hm_s1.const_mul _), lintegral_const_mul _ hm_s1,
    lintegral_const_mul _ hm_s2]
  have h_int1 : (∫⁻ r, (if r.1.1 ∈ B ∧ r.2.1 ∈ F₁ then
        (expMeasure lam₂) {s : ℝ | cons₁ ((s, r.1.2), r.2.2) ∈ F₂} else 0) ∂μ_rest) =
      μU B * (stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂ := by
    have hF₂_decomp : (stepMeasure lam₂ μU) F₂ =
        ∫⁻ q : ℝ × (ℕ → ℝ × ℝ), (expMeasure lam₂) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₂}
          ∂(μU.prod (stepMeasure lam₂ μU)) := by
      conv_lhs => rw [hdecomp lam₂ hlam₂, Measure.map_apply hcons_meas hF₂]
      have hrot : (step₂.prod (stepMeasure lam₂ μU)) (cons₁ ⁻¹' F₂) =
          ((expMeasure lam₂).prod (μU.prod (stepMeasure lam₂ μU)))
            {w : ℝ × (ℝ × (ℕ → ℝ × ℝ)) | cons₁ ((w.1, w.2.1), w.2.2) ∈ F₂} := by
        let eAssoc : ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × (ℕ → ℝ × ℝ))) :=
          MeasurableEquiv.prodAssoc
        have hmp : (step₂.prod (stepMeasure lam₂ μU)).map eAssoc =
            (expMeasure lam₂).prod (μU.prod (stepMeasure lam₂ μU)) :=
          (measurePreserving_prodAssoc _ _ _).map_eq
        rw [← hmp, Measure.map_apply eAssoc.measurable hS2_meas]
        rfl
      rw [hrot, Measure.prod_apply_symm hS2_meas]
      rfl
    let g₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun q ↦ if q.1 ∈ B ∧ q.2 ∈ F₁ then 1 else 0
    let g₂ : ℝ × (ℕ → ℝ × ℝ) → ℝ≥0∞ :=
      fun q ↦ (expMeasure lam₂) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₂}
    have hg₁_meas : Measurable g₁ :=
      Measurable.ite ((hB.preimage measurable_fst).inter (hF₁.preimage measurable_snd))
        measurable_const measurable_const
    have hg₂_meas : Measurable g₂ := measurable_measure_prodMk_right hS2_meas
    have h_prod_eval : (∫⁻ r, (if r.1.1 ∈ B ∧ r.2.1 ∈ F₁ then
          (expMeasure lam₂) {s : ℝ | cons₁ ((s, r.1.2), r.2.2) ∈ F₂} else 0) ∂μ_rest) =
        ∫⁻ p : (ℝ × (ℕ → ℝ × ℝ)) × (ℝ × (ℕ → ℝ × ℝ)), g₁ p.1 * g₂ p.2
          ∂((μU.prod (stepMeasure lam₁ μU)).prod (μU.prod (stepMeasure lam₂ μU))) := by
      rw [← hmp_rest, lintegral_map
        (f := fun p : (ℝ × (ℕ → ℝ × ℝ)) × (ℝ × (ℕ → ℝ × ℝ)) ↦ g₁ p.1 * g₂ p.2)
        (g := fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)))
        (hg₁_meas.comp measurable_fst |>.mul (hg₂_meas.comp measurable_snd)) (by fun_prop)]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [Function.comp_apply, g₁, g₂]
      split_ifs <;> simp
    rw [h_prod_eval, lintegral_prod_mul hg₁_meas.aemeasurable hg₂_meas.aemeasurable, ← hF₂_decomp]
    have hg₁_int : (∫⁻ q, g₁ q ∂(μU.prod (stepMeasure lam₁ μU))) =
        μU B * (stepMeasure lam₁ μU) F₁ := by
      have h1 : g₁ = (B ×ˢ F₁).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext q; simp [g₁, Set.indicator_apply]
      rw [h1, lintegral_indicator_const (hB.prod hF₁) (1 : ℝ≥0∞), one_mul, Measure.prod_prod]
    rw [hg₁_int]
  have h_int2 : (∫⁻ r, (if r.1.2 ∈ B ∧ r.2.2 ∈ F₂ then
        (expMeasure lam₁) {s : ℝ | cons₁ ((s, r.1.1), r.2.1) ∈ F₁} else 0) ∂μ_rest) =
      μU B * (stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂ := by
    have hF₁_decomp : (stepMeasure lam₁ μU) F₁ =
        ∫⁻ q : ℝ × (ℕ → ℝ × ℝ), (expMeasure lam₁) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₁}
          ∂(μU.prod (stepMeasure lam₁ μU)) := by
      conv_lhs => rw [hdecomp lam₁ hlam₁, Measure.map_apply hcons_meas hF₁]
      have hrot : (step₁.prod (stepMeasure lam₁ μU)) (cons₁ ⁻¹' F₁) =
          ((expMeasure lam₁).prod (μU.prod (stepMeasure lam₁ μU)))
            {w : ℝ × (ℝ × (ℕ → ℝ × ℝ)) | cons₁ ((w.1, w.2.1), w.2.2) ∈ F₁} := by
        let eAssoc : ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × (ℕ → ℝ × ℝ))) :=
          MeasurableEquiv.prodAssoc
        have hmp : (step₁.prod (stepMeasure lam₁ μU)).map eAssoc =
            (expMeasure lam₁).prod (μU.prod (stepMeasure lam₁ μU)) :=
          (measurePreserving_prodAssoc _ _ _).map_eq
        rw [← hmp, Measure.map_apply eAssoc.measurable hS1_meas]
        rfl
      rw [hrot, Measure.prod_apply_symm hS1_meas]
      rfl
    let g₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ≥0∞ :=
      fun q ↦ (expMeasure lam₁) {s : ℝ | cons₁ ((s, q.1), q.2) ∈ F₁}
    let g₂ : ℝ × (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun q ↦ if q.1 ∈ B ∧ q.2 ∈ F₂ then 1 else 0
    have hg₁_meas : Measurable g₁ := measurable_measure_prodMk_right hS1_meas
    have hg₂_meas : Measurable g₂ :=
      Measurable.ite ((hB.preimage measurable_fst).inter (hF₂.preimage measurable_snd))
        measurable_const measurable_const
    have h_prod_eval : (∫⁻ r, (if r.1.2 ∈ B ∧ r.2.2 ∈ F₂ then
          (expMeasure lam₁) {s : ℝ | cons₁ ((s, r.1.1), r.2.1) ∈ F₁} else 0) ∂μ_rest) =
        ∫⁻ p : (ℝ × (ℕ → ℝ × ℝ)) × (ℝ × (ℕ → ℝ × ℝ)), g₁ p.1 * g₂ p.2
          ∂((μU.prod (stepMeasure lam₁ μU)).prod (μU.prod (stepMeasure lam₂ μU))) := by
      rw [← hmp_rest, lintegral_map
        (f := fun p : (ℝ × (ℕ → ℝ × ℝ)) × (ℝ × (ℕ → ℝ × ℝ)) ↦ g₁ p.1 * g₂ p.2)
        (g := fun r : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)))
        (hg₁_meas.comp measurable_fst |>.mul (hg₂_meas.comp measurable_snd)) (by fun_prop)]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [Function.comp_apply, g₁, g₂]
      split_ifs <;> simp
    rw [h_prod_eval, lintegral_prod_mul hg₁_meas.aemeasurable hg₂_meas.aemeasurable, ← hF₁_decomp]
    have hg₂_int : (∫⁻ q, g₂ q ∂(μU.prod (stepMeasure lam₂ μU))) =
        μU B * (stepMeasure lam₂ μU) F₂ := by
      have h2 : g₂ = (B ×ˢ F₂).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext q; simp [g₂, Set.indicator_apply]
      rw [h2, lintegral_indicator_const (hB.prod hF₂) (1 : ℝ≥0∞), one_mul, Measure.prod_prod]
    rw [hg₂_int]
    ring
  rw [h_int1, h_int2]
  have hsum_ratios : ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) +
      ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) = 1 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h1 : lam₁ / (lam₁ + lam₂) + lam₂ / (lam₁ + lam₂) = 1 := by
      rw [← add_div, div_self (add_pos hlam₁ hlam₂).ne']
    rw [h1, ENNReal.ofReal_one]
  calc ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
          (μU B * (stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂) +
        ENNReal.ofReal (lam₂ / (lam₁ + lam₂)) * (expMeasure (lam₁ + lam₂)) A *
          (μU B * (stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂)
      = (ENNReal.ofReal (lam₁ / (lam₁ + lam₂)) + ENNReal.ofReal (lam₂ / (lam₁ + lam₂))) *
          ((expMeasure (lam₁ + lam₂)) A * μU B *
            (stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂) := by ring
    _ = (expMeasure (lam₁ + lam₂)) A * μU B *
          ((stepMeasure lam₁ μU) F₁ * (stepMeasure lam₂ μU) F₂) := by
        rw [hsum_ratios, one_mul, mul_assoc]

/-- Pushing `(stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)` forward along `mergeSeq`
gives `stepMeasure (lam₁ + lam₂) μU`. -/
lemma map_mergeSeq_eq {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (μU : Measure ℝ) [IsProbabilityMeasure μU] :
    ((stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)).map mergeSeq =
      stepMeasure (lam₁ + lam₂) μU := by
  let _ : IsProbabilityMeasure (expMeasure lam₁) := isProbabilityMeasure_expMeasure hlam₁
  let _ : IsProbabilityMeasure (expMeasure lam₂) := isProbabilityMeasure_expMeasure hlam₂
  let _ : IsProbabilityMeasure (expMeasure (lam₁ + lam₂)) :=
    isProbabilityMeasure_expMeasure (add_pos hlam₁ hlam₂)
  let _ := isProbabilityMeasure_stepMeasure hlam₁ μU
  let _ := isProbabilityMeasure_stepMeasure hlam₂ μU
  let P₁₂ := (stepMeasure lam₁ μU).prod (stepMeasure lam₂ μU)
  let step₁₂ := (expMeasure (lam₁ + lam₂)).prod μU
  have h_prefix : ∀ n : ℕ,
      P₁₂.map (fun st ↦ (fun k : Fin n ↦ mergeSeq st k.1, mergeIter n st)) =
        (Measure.pi fun _ : Fin n ↦ step₁₂).prod (step₁₂.prod P₁₂) := by
    intro n
    induction n with
    | zero =>
        refine prod_eq_of_rectangles _ _ fun {S} {T} hS hT ↦ ?_
        have hS_univ : S = Set.univ ∨ S = ∅ := by
          by_cases h0 : (isEmptyElim : Fin 0 → ℝ × ℝ) ∈ S
          · left; ext f; simp [Subsingleton.elim f isEmptyElim, h0]
          · right; ext f; simp [Subsingleton.elim f isEmptyElim, h0]
        rcases hS_univ with rfl | rfl
        · have hpre : (fun st ↦ (fun k : Fin 0 ↦ mergeSeq st k.1, mergeIter 0 st)) ⁻¹'
              (Set.univ ×ˢ T) = mergeStep ⁻¹' T := by ext st; simp [mergeIter]
          rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hT), hpre,
            ← Measure.map_apply measurable_mergeStep hT, map_mergeStep_eq hlam₁ hlam₂ μU,
            Measure.prod_prod, measure_univ, one_mul]
        · simp
    | succ n ih =>
        let Φ_n : (ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ) →
            (Fin n → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) :=
          fun st ↦ (fun k : Fin n ↦ mergeSeq st k.1, mergeIter n st)
        let Ψ : (ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)) →
            (Fin (n + 1) → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) :=
          fun q ↦ (Fin.cons q.1 (Φ_n q.2).1, (Φ_n q.2).2)
        have hcomp :
            (fun st ↦ (fun k : Fin (n + 1) ↦ mergeSeq st k.1, mergeIter (n + 1) st)) =
            Ψ ∘ mergeStep := by
          funext st
          refine Prod.ext (funext fun k ↦ ?_) rfl
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp [Ψ, mergeSeq, mergeIter]
          · simp [Ψ, Φ_n, mergeSeq, mergeIter]
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_mergeStep,
          map_mergeStep_eq hlam₁ hlam₂ μU]
        let G : (ℝ × ℝ) × ((Fin n → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)))) →
            (Fin (n + 1) → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))) :=
          fun w ↦ (Fin.cons w.1 w.2.1, w.2.2)
        have hΨ_eq : Ψ = G ∘ Prod.map id Φ_n := rfl
        rw [hΨ_eq, ← Measure.map_map (by fun_prop) (measurable_id.prodMap (by fun_prop)),
          ← Measure.map_prod_map step₁₂ P₁₂ measurable_id (by fun_prop),
          Measure.map_id, ih]
        refine prod_eq_of_rectangles _ _ fun {S} {T} hS hT ↦ ?_
        let eCons : ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) ≃ᵐ (Fin (n + 1) → ℝ × ℝ) :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0).symm
        have hG_pre : G ⁻¹' (S ×ˢ T) =
            {w | (w.1, w.2.1) ∈ eCons ⁻¹' S ∧ w.2.2 ∈ T} := by
          ext ⟨x, ⟨v, r⟩⟩
          simp [G, eCons, MeasurableEquiv.piFinSuccAbove_symm_apply, and_comm]
        rw [Measure.map_apply (by fun_prop) (hS.prod hT), hG_pre, Measure.prod_prod]
        have hswap_meas :
            (step₁₂.prod ((Measure.pi fun _ : Fin n ↦ step₁₂).prod (step₁₂.prod P₁₂)))
            {w | (w.1, w.2.1) ∈ eCons ⁻¹' S ∧ w.2.2 ∈ T} =
            (step₁₂.prod (Measure.pi fun _ : Fin n ↦ step₁₂)) (eCons ⁻¹' S) *
              (step₁₂.prod P₁₂) T := by
          let eAssoc : ((ℝ × ℝ) × ((Fin n → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ))))) ≃ᵐ
              (((ℝ × ℝ) × (Fin n → ℝ × ℝ)) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)))) :=
            MeasurableEquiv.prodAssoc.symm
          have hpre_assoc :
              {w : (ℝ × ℝ) × ((Fin n → ℝ × ℝ) × ((ℝ × ℝ) × ((ℕ → ℝ × ℝ) × (ℕ → ℝ × ℝ)))) |
                (w.1, w.2.1) ∈ eCons ⁻¹' S ∧ w.2.2 ∈ T} =
              eAssoc ⁻¹' ((eCons ⁻¹' S) ×ˢ T) := rfl
          have hmp :
              (step₁₂.prod
                ((Measure.pi fun _ : Fin n ↦ step₁₂).prod (step₁₂.prod P₁₂))).map eAssoc =
              (step₁₂.prod (Measure.pi fun _ : Fin n ↦ step₁₂)).prod (step₁₂.prod P₁₂) :=
            (measurePreserving_prodAssoc step₁₂ (Measure.pi fun _ : Fin n ↦ step₁₂)
              (step₁₂.prod P₁₂)).symm.map_eq
          rw [hpre_assoc, ← Measure.map_apply eAssoc.measurable
            ((eCons.measurable hS).prod hT), hmp, Measure.prod_prod]
        rw [hswap_meas, ← Measure.map_apply eCons.measurable hS,
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ step₁₂) 0).symm.map_eq]
  refine (stepMeasure_def (lam₁ + lam₂) μU).symm ▸
    Measure.eq_infinitePi (fun _ : ℕ ↦ step₁₂) fun s t ht ↦ ?_
  classical
  let N := s.sup id + 1
  have hs_lt : ∀ k ∈ s, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let sFin : Finset (Fin N) := s.attach.image fun k ↦ ⟨k.1, hs_lt k.1 k.2⟩
  have hproj : P₁₂.map (fun st ↦ fun k : Fin N ↦ mergeSeq st k.1) =
      Measure.pi fun _ : Fin N ↦ step₁₂ := by
    have h1 := congrArg (Measure.map Prod.fst) (h_prefix N)
    rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod] at h1
    exact h1.trans (by simp [measure_univ, one_smul])
  have hpre_s : mergeSeq ⁻¹' ((s : Set ℕ).pi t) =
      (fun st ↦ fun k : Fin N ↦ mergeSeq st k.1) ⁻¹'
        ((sFin : Set (Fin N)).pi fun k ↦ t k.1) := by
    ext st
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, sFin, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro h _ ⟨k, hk, rfl⟩; exact h k hk
    · intro h k hk; exact h ⟨k, hs_lt k hk⟩ ⟨k, hk, rfl⟩
  have hpi_univ : ((sFin : Set (Fin N)).pi fun k ↦ t k.1) =
      Set.univ.pi fun k : Fin N ↦ if k ∈ sFin then t k.1 else Set.univ := by
    ext f; simp
  rw [Measure.map_apply measurable_mergeSeq (.pi s.countable_toSet fun _ _ ↦ ht _),
    hpre_s, ← Measure.map_apply (by fun_prop) (.pi sFin.countable_toSet fun _ _ ↦ ht _),
    hproj, hpi_univ, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ sFin) (fun k _ hk ↦ by simp [hk])]
  have hsFin_prod : (∏ k ∈ sFin, step₁₂ (if k ∈ sFin then t k.1 else Set.univ)) =
      ∏ k ∈ sFin, step₁₂ (t k.1) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hk]
  have hinj : Function.Injective (fun k : {k // k ∈ s} ↦ (⟨k.1, hs_lt k.1 k.2⟩ : Fin N)) := by
    intro a b hab; ext; exact Fin.mk.inj hab
  rw [hsFin_prod, show sFin = s.attach.map ⟨_, hinj⟩ by ext x; simp [sFin],
    Finset.prod_map]
  dsimp only [Function.Embedding.coeFn_mk]
  exact Finset.prod_attach s fun i ↦ step₁₂ (t i)

end ExponentialRaceMerge

end Papers.arxiv_2104_05041
