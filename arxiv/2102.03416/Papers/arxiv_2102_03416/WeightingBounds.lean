module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.WeightingClamped

import Mathlib.Probability.Independence.Integration

/-!
# Exponential Moment Bounds (Lemma 2)

This module proves Lemma 2 (`\label{Lem2}`, `\eqref{MI}`) for the infinite system of spiking
neurons: for every configuration `η : NeuronConfig V`, leakage parameter `γ ≥ 0`, and time
`t ≥ 0`, we establish integrability and exponential moment bounds for both `totalPotential` on
general bounded-degree graphs and `nuRho hd ρ` on homogeneous trees `regularTreeGraph d` (`d ≥ 2`,
`ρ > 0`), proved via the clamped finite-box process, one-step generator expansion, Markov restart,
exponential limit, and Fatou's lemma.

## Main declarations

* `Papers.«arxiv-2102.03416».integrable_weightFun_neuronProcess`,
  `Papers.«arxiv-2102.03416».integral_weightFun_neuronProcess_le`: general vertex-weighted
  exponential moment bound on bounded-degree graphs.
* `Papers.«arxiv-2102.03416».integrable_totalPotential_neuronProcess`,
  `Papers.«arxiv-2102.03416».integral_totalPotential_neuronProcess_le`: Lemma 2 at `ρ = 1` on
  general bounded-degree graphs.
* `Papers.«arxiv-2102.03416».integrable_nuRho_neuronProcess`,
  `Papers.«arxiv-2102.03416».integral_nuRho_neuronProcess_le`: Lemma 2 (`\label{Lem2}`,
  `\eqref{MI}`) on homogeneous trees `regularTreeGraph d` (`d ≥ 2`, `ρ > 0`).

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (`\label{Lem2}`,
  `\eqref{MI}`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section Lemma2Proof

private lemma integral_weightFun_clampedBoxProcess_add {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ s t : ℝ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (W : Finset V) (M : ℕ)
    {η : NeuronConfig V} (hη : IsBoxBounded W M η) :
    ∫ ω, weightFun α (clampedBoxProcess G w γ W M η ω (s + t)) ∂(neuronGraphicalMeasure V) =
      ∫ ω, (∫ ω', weightFun α (clampedBoxProcess G w γ W M
        (clampedBoxProcess G w γ W M η ω s) ω' t) ∂(neuronGraphicalMeasure V))
        ∂(neuronGraphicalMeasure V) := by
  let P := neuronGraphicalMeasure V
  let toCfg : (↥W → Fin (M + 1)) → NeuronConfig V := fun f ↦
    Finsupp.onFinset W (fun v ↦ if h : v ∈ W then (f ⟨v, h⟩).1 else 0)
      (fun v hv ↦ by by_contra hW; simp [hW] at hv)
  let S : Finset (NeuronConfig V) := Finset.univ.image toCfg
  have hmemS : ∀ {ξ : NeuronConfig V}, IsBoxBounded W M ξ → ξ ∈ S := fun {ξ} hξ ↦ by
    have hξ' := isBoxBounded_iff.mp hξ
    refine Finset.mem_image.mpr ⟨fun v ↦ ⟨ξ v.1, Nat.lt_succ_of_le (hξ'.2 v.1)⟩,
      Finset.mem_univ _, ?_⟩
    ext x
    simp only [toCfg, Finsupp.onFinset_apply]
    by_cases hx : x ∈ W
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      exact (Finsupp.notMem_support_iff.mp fun h ↦ hx (hξ'.1 h)).symm
  let X (ω : NeuronClockSample V) : NeuronConfig V :=
    clampedBoxProcess G w γ W M η (neuronBefore γ s ω) s
  let Y (ω : NeuronClockSample V) : NeuronClockSample V := neuronRestart γ s ω
  let g (ξ : NeuronConfig V) : ℝ :=
    ∫ ω', weightFun α (clampedBoxProcess G w γ W M ξ ω' t) ∂P
  have hX_eq : ∀ ω, X ω = clampedBoxProcess G w γ W M η ω s := fun ω ↦
    clampedBoxProcess_neuronBefore_eq G w le_rfl W M η ω
  have hadd_ae : ∀ᵐ ω ∂P,
      weightFun α (clampedBoxProcess G w γ W M η ω (s + t)) =
        weightFun α (clampedBoxProcess G w γ W M (X ω) (Y ω) t) := by
    filter_upwards [ae_mem_goodNeuronSample] with ω hgood
    rw [hX_eq ω, clampedBoxProcess_add_eq_neuronRestart G w hγ hs ht W M η hgood]
  let A (ξ : NeuronConfig V) : Set (NeuronClockSample V) := {ω | X ω = ξ}
  have hA_meas (ξ : NeuronConfig V) : MeasurableSet (A ξ) := by
    have hX_meas : Measurable fun ω ↦ decide (X ω = ξ) :=
      ((measurable_comp_clampedBoxProcess G w γ W M η s fun ζ ↦ decide (ζ = ξ)).comp
        (measurable_neuronBefore γ s))
    have hpre : A ξ = (fun ω ↦ decide (X ω = ξ)) ⁻¹' {true} := by ext ω; simp [A]
    rw [hpre]
    exact hX_meas (measurableSet_singleton true)
  have hA_disj : Set.Pairwise (S : Set (NeuronConfig V)) (Disjoint on A) := fun ξ₁ _ ξ₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hA_union : (⋃ ξ ∈ S, A ξ) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨X ω, hmemS (isBoxBounded_clampedBoxProcess G w γ hη _ s), rfl⟩
  have hmp_Y : MeasurePreserving Y P P := measurePreserving_neuronRestart γ s
  have hpiece (ξ : NeuronConfig V) :
      ∫ ω in A ξ, weightFun α (clampedBoxProcess G w γ W M ξ (Y ω) t) ∂P =
        P.real (A ξ) * g ξ := by
    let ind : NeuronClockSample V → ℝ := (A ξ).indicator fun _ ↦ 1
    let rhs : NeuronClockSample V → ℝ := fun ω ↦
      weightFun α (clampedBoxProcess G w γ W M ξ (Y ω) t)
    have hind_meas : Measurable fun ω ↦ (A ξ).indicator (fun _ ↦ (1 : ℝ)) ω :=
      measurable_const.indicator (hA_meas ξ)
    have hX_ind : IndepFun ind rhs P := by
      have hind_eq : ind = (fun ω' ↦ if clampedBoxProcess G w γ W M η ω' s = ξ then (1 : ℝ) else 0)
          ∘ neuronBefore γ s := by
        funext ω; simp [ind, A, X, Set.indicator_apply]
      have hrhs_eq : rhs = (fun ω' ↦ weightFun α (clampedBoxProcess G w γ W M ξ ω' t)) ∘
          neuronRestart γ s := rfl
      rw [hind_eq, hrhs_eq]
      refine (indepFun_neuronBefore_neuronRestart (V := V) γ s).comp ?_ ?_
      · exact measurable_comp_clampedBoxProcess G w γ W M η s fun ζ ↦ if ζ = ξ then (1 : ℝ) else 0
      · exact measurable_comp_clampedBoxProcess G w γ W M ξ t (weightFun α)
    have hmul : ∫ ω in A ξ, rhs ω ∂P = ∫ ω, ind ω * rhs ω ∂P := by
      rw [← integral_indicator (hA_meas ξ)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A ξ <;> simp [ind, hω]
    rw [hmul]
    change ∫ ω, (ind * rhs) ω ∂P = P.real (A ξ) * g ξ
    rw [hX_ind.integral_mul_eq_mul_integral hind_meas.aestronglyMeasurable
      ((measurable_comp_clampedBoxProcess G w γ W M ξ t (weightFun α)).comp
        (measurable_neuronRestart γ s)).aestronglyMeasurable]
    have h1 : ∫ ω, ind ω ∂P = P.real (A ξ) := by
      simp [ind, integral_indicator_const _ (hA_meas ξ)]
    have h2 : ∫ ω, rhs ω ∂P = g ξ := by
      dsimp only [rhs, g]
      have hmeas := (measurable_comp_clampedBoxProcess G w γ W M ξ t
        (weightFun α)).aestronglyMeasurable (μ := Measure.map Y P)
      exact (integral_map hmp_Y.measurable.aemeasurable hmeas).symm.trans (by rw [hmp_Y.map_eq])
    rw [h1, h2]
  have hLHS : ∫ ω, weightFun α (clampedBoxProcess G w γ W M η ω (s + t)) ∂P =
      ∑ ξ ∈ S, P.real (A ξ) * g ξ := by
    rw [integral_congr_ae hadd_ae]
    have hint : Integrable (fun ω ↦ weightFun α (clampedBoxProcess G w γ W M (X ω) (Y ω) t)) P :=
      (integrable_weightFun_clampedBoxProcess G w γ hα hη (s + t)).congr hadd_ae
    rw [← setIntegral_univ (μ := P), ← hA_union,
      integral_biUnion_finset S (fun ξ _ ↦ hA_meas ξ) hA_disj fun _ _ ↦ hint.integrableOn]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← hpiece ξ]
    exact setIntegral_congr_fun (hA_meas ξ) fun ω hω ↦ by rw [show X ω = ξ from hω]
  have hRHS : ∫ ω, g (clampedBoxProcess G w γ W M η ω s) ∂P =
      ∑ ξ ∈ S, P.real (A ξ) * g ξ := by
    have hcongr : (fun ω ↦ g (clampedBoxProcess G w γ W M η ω s)) = fun ω ↦ g (X ω) := by
      funext ω; rw [hX_eq ω]
    rw [hcongr]
    have hg_meas : Measurable fun ω ↦ g (X ω) :=
      (measurable_comp_clampedBoxProcess G w γ W M η s g).comp (measurable_neuronBefore γ s)
    have hB : ∀ ξ ∈ S, |g ξ| ≤ (M : ℝ) * ∑ i ∈ W, α i := fun ξ hξS ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hξS
      have hbd : IsBoxBounded W M (toCfg f) := isBoxBounded_iff.mpr ⟨by
        intro x hx
        by_contra hxW
        simp [toCfg, hxW] at hx,
        fun x ↦ by
          simp only [toCfg, Finsupp.onFinset_apply]
          split_ifs with hx
          · exact Nat.le_of_lt_succ (f ⟨x, hx⟩).2
          · exact Nat.zero_le _⟩
      have hnn : 0 ≤ g (toCfg f) := integral_nonneg fun ω' ↦ weightFun_nonneg hα _
      rw [abs_of_nonneg hnn]
      calc g (toCfg f) ≤ ∫ _ω', ((M : ℝ) * ∑ i ∈ W, α i) ∂P :=
            integral_mono (integrable_weightFun_clampedBoxProcess G w γ hα hbd t)
              (integrable_const _) fun ω' ↦ weightFun_clampedBoxProcess_le G w γ hα hbd ω' t
        _ = (M : ℝ) * ∑ i ∈ W, α i := by simp [P]
    have hg_int : Integrable (fun ω ↦ g (X ω)) P :=
      Integrable.of_bound hg_meas.aestronglyMeasurable ((M : ℝ) * ∑ i ∈ W, α i)
        (ae_of_all _ fun ω ↦ hB (X ω) (hmemS (isBoxBounded_clampedBoxProcess G w γ hη _ s)))
    rw [← setIntegral_univ (μ := P), ← hA_union,
      integral_biUnion_finset S (fun ξ _ ↦ hA_meas ξ) hA_disj fun _ _ ↦ hg_int.integrableOn]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [setIntegral_congr_fun (hA_meas ξ) fun ω hω ↦ by rw [show X ω = ξ from hω],
      setIntegral_const, smul_eq_mul]
  exact hLHS.trans hRHS.symm

private lemma integral_weightFun_clampedBoxProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (W : Finset V) (M : ℕ) {η : NeuronConfig V} (hη : IsBoxBounded W M η)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, weightFun α (clampedBoxProcess G w γ W M η ω t) ∂(neuronGraphicalMeasure V) ≤
      Real.exp ((c - 1 - γ) * t) * weightFun α η := by
  let P := neuronGraphicalMeasure V
  let B : ℝ := (M : ℝ) * ∑ i ∈ W, α i
  obtain ⟨C_err, hC_nn, hone_step⟩ :=
    exists_one_step_weightFun_clampedBoxProcess_le G w hγ hα hc W M
  let u (s : ℝ) : ℝ := ∫ ω, weightFun α (clampedBoxProcess G w γ W M η ω s) ∂P
  have hstep_u (s h : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) :
      u (s + h) ≤ (1 + (c - 1 - γ) * h) * u s + C_err * h ^ 2 := by
    dsimp only [u]
    rw [integral_weightFun_clampedBoxProcess_add G w hγ hs hh hα W M hη]
    have hpt (ω : NeuronClockSample V) :
        (∫ ω', weightFun α (clampedBoxProcess G w γ W M
            (clampedBoxProcess G w γ W M η ω s) ω' h) ∂P) ≤
          (1 + (c - 1 - γ) * h) * weightFun α (clampedBoxProcess G w γ W M η ω s) +
            C_err * h ^ 2 :=
      hone_step hh (isBoxBounded_clampedBoxProcess G w γ hη ω s)
    have hint_lhs : Integrable (fun ω ↦ ∫ ω', weightFun α (clampedBoxProcess G w γ W M
        (clampedBoxProcess G w γ W M η ω s) ω' h) ∂P) P := by
      have hmeas : Measurable fun ω ↦ ∫ ω', weightFun α (clampedBoxProcess G w γ W M
          (clampedBoxProcess G w γ W M η ω s) ω' h) ∂P :=
        measurable_comp_clampedBoxProcess G w γ W M η s fun ξ ↦
          ∫ ω', weightFun α (clampedBoxProcess G w γ W M ξ ω' h) ∂P
      refine Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
      have hbd := isBoxBounded_clampedBoxProcess G w γ hη ω s
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ weightFun_nonneg hα _)]
      calc ∫ ω', weightFun α (clampedBoxProcess G w γ W M _ ω' h) ∂P
          ≤ ∫ _ω', B ∂P := integral_mono (integrable_weightFun_clampedBoxProcess G w γ hα hbd h)
            (integrable_const B) fun ω' ↦ weightFun_clampedBoxProcess_le G w γ hα hbd ω' h
        _ = B := by simp [P]
    have hint_rhs : Integrable (fun ω ↦ (1 + (c - 1 - γ) * h) *
        weightFun α (clampedBoxProcess G w γ W M η ω s) + C_err * h ^ 2) P :=
      ((integrable_weightFun_clampedBoxProcess G w γ hα hη s).const_mul _).add
        (integrable_const _)
    calc ∫ ω, (∫ ω', weightFun α (clampedBoxProcess G w γ W M
            (clampedBoxProcess G w γ W M η ω s) ω' h) ∂P) ∂P
        ≤ ∫ ω, ((1 + (c - 1 - γ) * h) *
            weightFun α (clampedBoxProcess G w γ W M η ω s) + C_err * h ^ 2) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (1 + (c - 1 - γ) * h) * u s + C_err * h ^ 2 := by
          rw [integral_add ((integrable_weightFun_clampedBoxProcess G w γ hα hη s).const_mul _)
            (integrable_const _), integral_const_mul, integral_const]; simp [P, u]
  have hiter (h : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ 1 + (c - 1 - γ) * h) :
      ∀ k : ℕ, u ((k : ℝ) * h) ≤
        (1 + (c - 1 - γ) * h) ^ k * weightFun α η +
          (k : ℝ) * max 1 ((1 + (c - 1 - γ) * h) ^ k) * (C_err * h ^ 2) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, add_zero, u,
        clampedBoxProcess_of_nonpos G w γ W M η _ le_rfl]
      simp [P]
    | succ k ih =>
      let r := 1 + (c - 1 - γ) * h
      have hsucc : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      rw [hsucc]
      have h1 := hstep_u ((k : ℝ) * h) h (mul_nonneg (Nat.cast_nonneg _) hh) hh
      have h2 : r * u ((k : ℝ) * h) + C_err * h ^ 2 ≤
          r * (r ^ k * weightFun α η +
            (k : ℝ) * max 1 (r ^ k) * (C_err * h ^ 2)) + C_err * h ^ 2 := by
        gcongr
      have hrmax : r * max 1 (r ^ k) ≤ max 1 (r ^ (k + 1)) := by
        rcases le_total 1 r with h1r | hr1
        · have hk : 1 ≤ r ^ k := one_le_pow₀ h1r
          have hk1 : 1 ≤ r ^ (k + 1) := one_le_pow₀ h1r
          rw [max_eq_right hk, max_eq_right hk1, pow_succ']
        · have hk : r ^ k ≤ 1 := pow_le_one₀ hr hr1
          have hk1 : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr hr1
          rw [max_eq_left hk, max_eq_left hk1, mul_one]; exact hr1
      have hcoeff : r * ((k : ℝ) * max 1 (r ^ k)) + 1 ≤
          ((k + 1 : ℕ) : ℝ) * max 1 (r ^ (k + 1)) := by
        push_cast
        have h1m : 1 ≤ max 1 (r ^ (k + 1)) := le_max_left _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc u ((k : ℝ) * h + h)
          ≤ r * (r ^ k * weightFun α η +
              (k : ℝ) * max 1 (r ^ k) * (C_err * h ^ 2)) + C_err * h ^ 2 := h1.trans h2
        _ = r ^ (k + 1) * weightFun α η +
              (r * ((k : ℝ) * max 1 (r ^ k)) + 1) * (C_err * h ^ 2) := by rw [pow_succ']; ring
        _ ≤ r ^ (k + 1) * weightFun α η +
              ((k + 1 : ℕ) : ℝ) * max 1 (r ^ (k + 1)) * (C_err * h ^ 2) := by
            gcongr
  have hlim_rhs : Tendsto (fun n : ℕ ↦ Real.exp ((c - 1 - γ) * t) * weightFun α η +
      max 1 (Real.exp ((c - 1 - γ) * t)) * (C_err * t ^ 2 / (n : ℝ))) atTop
      (𝓝 (Real.exp ((c - 1 - γ) * t) * weightFun α η)) := by
    have h2 : Tendsto (fun n : ℕ ↦ max 1 (Real.exp ((c - 1 - γ) * t)) *
        (C_err * t ^ 2 / (n : ℝ))) atTop (𝓝 (max 1 (Real.exp ((c - 1 - γ) * t)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add h2
  refine ge_of_tendsto hlim_rhs ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|c - 1 - γ| * t)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr_nn : 0 ≤ 1 + (c - 1 - γ) * (t / (n : ℝ)) := by
    have habs : -(c - 1 - γ) * t ≤ |c - 1 - γ| * t := by
      nlinarith [neg_le_abs (c - 1 - γ)]
    have hn_gt : |c - 1 - γ| * t < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left _ _).trans hn)
    have : (1 + (c - 1 - γ) * (t / (n : ℝ))) * (n : ℝ) = (n : ℝ) + (c - 1 - γ) * t := by
      field_simp
    have hpos_num : 0 ≤ (n : ℝ) + (c - 1 - γ) * t := by linarith
    exact nonneg_of_mul_nonneg_left (this ▸ hpos_num) hn_pos
  have hbound := hiter (t / (n : ℝ)) (div_nonneg ht hn_pos.le) hr_nn n
  have hnt : (n : ℝ) * (t / (n : ℝ)) = t := mul_div_cancel₀ t hn_pos.ne'
  rw [hnt] at hbound
  have hpow_le : (1 + (c - 1 - γ) * (t / (n : ℝ))) ^ n ≤ Real.exp ((c - 1 - γ) * t) := by
    calc (1 + (c - 1 - γ) * (t / (n : ℝ))) ^ n
        ≤ (Real.exp ((c - 1 - γ) * (t / (n : ℝ)))) ^ n := by
          refine pow_le_pow_left₀ hr_nn ?_ n
          linarith [Real.add_one_le_exp ((c - 1 - γ) * (t / (n : ℝ)))]
      _ = Real.exp ((n : ℝ) * ((c - 1 - γ) * (t / (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp ((c - 1 - γ) * t) := by congr 1; field_simp
  have hmax_le : max 1 ((1 + (c - 1 - γ) * (t / (n : ℝ))) ^ n) ≤
      max 1 (Real.exp ((c - 1 - γ) * t)) := max_le_max_left 1 hpow_le
  have herr : (n : ℝ) * max 1 (Real.exp ((c - 1 - γ) * t)) * (C_err * (t / (n : ℝ)) ^ 2) =
      max 1 (Real.exp ((c - 1 - γ) * t)) * (C_err * t ^ 2 / (n : ℝ)) := by
    field_simp
  calc u t
      ≤ (1 + (c - 1 - γ) * (t / (n : ℝ))) ^ n * weightFun α η +
          (n : ℝ) * max 1 ((1 + (c - 1 - γ) * (t / (n : ℝ))) ^ n) *
            (C_err * (t / (n : ℝ)) ^ 2) := hbound
    _ ≤ Real.exp ((c - 1 - γ) * t) * weightFun α η +
          (n : ℝ) * max 1 (Real.exp ((c - 1 - γ) * t)) * (C_err * (t / (n : ℝ)) ^ 2) := by
        have hw_nn : 0 ≤ weightFun α η := weightFun_nonneg hα η
        gcongr
    _ = Real.exp ((c - 1 - γ) * t) * weightFun α η +
          max 1 (Real.exp ((c - 1 - γ) * t)) * (C_err * t ^ 2 / (n : ℝ)) := by rw [herr]

private lemma clampedBoxProcess_eq_boxNeuronProcess_of_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    (γ : ℝ) (W : Finset V) {M : ℕ} {η : NeuronConfig V}
    (ω : NeuronClockSample V) (t : ℝ)
    (hM : totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card ≤ M) :
    clampedBoxProcess G w γ W M η ω t = boxNeuronProcess G w γ W η ω t := by
  let lo := neuronEventLinearOrder γ ω
  let K := totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card
  let E₁ := boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t
  let E₂ := boxSpikeEvents W ω t ∪ clampedBoxLeakEvents γ W M ω t
  have hEsub : E₁ ⊆ E₂ := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · exact Finset.mem_union_left _ hpS
    · obtain ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      exact Finset.mem_union_right _
        (mem_clampedBoxLeakEvents_iff.mpr ⟨i, hi, k, hk.trans_le hM, n, hn, rfl, h0, hle⟩)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  have hsort_eq : (let _ := lo; E₁.sort (· ≤ ·)) =
      (let _ := lo; E₂.sort (· ≤ ·)).filter q := by
    let l := (let _ := lo; E₂.sort (· ≤ ·)).filter q
    have hnd : l.Nodup := (let _ := lo; (E₂.sort_nodup (· ≤ ·)).filter _)
    have hp : l.Pairwise (fun a b ↦ lo.le a b) :=
      (let _ := lo; (E₂.pairwise_sort (· ≤ ·)).filter _)
    have hto : l.toFinset = E₁ := by
      ext x
      simp only [l, q, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hEsub h, h⟩⟩
    have hs : (let _ := lo; l.toFinset.sort (· ≤ ·)) = l :=
      (List.toFinset_sort (· ≤ ·) hnd).mpr hp
    rwa [hto] at hs
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      totalPotential ξ + lambdaSup G w * (l.filter fun r ↦ r.1.isLeft).length ≤ K →
      (∀ p ∈ l, q p = false → ∃ i k n, p = (.inr (i, k), n) ∧ K ≤ k) →
      l.foldl (applyClampedBoxEvent G w W M) ξ = (l.filter q).foldl (applyBoxEvent G w W) ξ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ ↦ rfl
    | cons p l ih =>
      intro ξ hpot hout
      by_cases hqp : q p = true
      · simp only [List.foldl_cons, List.filter_cons, hqp, ↓reduceIte]
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
        · have hsp_len : (((Sum.inl i, n) :: l).filter fun r ↦ r.1.isLeft).length =
              (l.filter fun r ↦ r.1.isLeft).length + 1 := by simp [Sum.isLeft]
          rw [hsp_len] at hpot
          have hstep : spikeJumpClamp G w W M i ξ = spikeJumpOn G w W i ξ :=
            spikeJumpClamp_eq_spikeJumpOn G w W i (by
              have : totalPotential ξ + lambdaSup G w ≤ K := by nlinarith
              exact this.trans hM)
          rw [applyClampedBoxEvent_inl, applyBoxEvent_inl, hstep]
          refine ih _ ?_ fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
          have h1 := totalPotential_spikeJumpOn_le G w W i ξ
          nlinarith
        · have hlk_len : (((Sum.inr (i, k), n) :: l).filter fun r ↦ r.1.isLeft).length =
              (l.filter fun r ↦ r.1.isLeft).length := by simp [Sum.isLeft]
          rw [hlk_len] at hpot
          rw [applyClampedBoxEvent_inr, applyBoxEvent_inr]
          refine ih _ ?_ fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
          exact (Nat.add_le_add_right (totalPotential_leakJump_le i k ξ) _).trans hpot
      · have hqf : q p = false := Bool.eq_false_iff.mpr hqp
        obtain ⟨i, k, n, rfl, hk⟩ := hout p List.mem_cons_self hqf
        have hlk_len : (((Sum.inr (i, k), n) :: l).filter fun r ↦ r.1.isLeft).length =
            (l.filter fun r ↦ r.1.isLeft).length := by simp [Sum.isLeft]
        rw [hlk_len] at hpot
        have hξk : ξ i ≤ k :=
          (apply_le_totalPotential ξ i).trans ((Nat.le_add_right _ _).trans (hpot.trans hk))
        simp only [List.foldl_cons, List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte,
          applyClampedBoxEvent_inr, leakJump_of_le i hξk]
        exact ih ξ hpot fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
  rw [clampedBoxProcess_def, boxNeuronProcess_def]
  change (let _ := lo; E₂.sort (· ≤ ·)).foldl (applyClampedBoxEvent G w W M) η =
    (let _ := lo; E₁.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η
  rw [hsort_eq]
  refine hfold (let _ := lo; E₂.sort (· ≤ ·)) η ?_ ?_
  · have hlen : ((let _ := lo; E₂.sort (· ≤ ·)).filter fun r ↦ r.1.isLeft).length =
        (boxSpikeEvents W ω t).card := by
      have hperm := ((let _ := lo; Finset.sort_perm_toList E₂ (· ≤ ·)).filter
        fun r : NeuronClockIndex V × ℕ ↦ r.1.isLeft)
      rw [hperm.length_eq]
      have hnd := (Finset.nodup_toList E₂).filter fun r : NeuronClockIndex V × ℕ ↦ r.1.isLeft
      have hto : (E₂.toList.filter fun r : NeuronClockIndex V × ℕ ↦ r.1.isLeft).toFinset =
          boxSpikeEvents W ω t := by
        ext p
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, E₂, Finset.mem_union]
        constructor
        · rintro ⟨hpS | hpL, hL⟩
          · exact hpS
          · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
            simp at hL
        · intro hpS
          obtain ⟨_, _, _, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
          exact ⟨Or.inl hpS, rfl⟩
      rw [← List.toFinset_card_of_nodup hnd, hto]
    rw [hlen]
  · intro p hp hqf
    have hpE₂ : p ∈ E₂ := (let _ := lo; (E₂.mem_sort (· ≤ ·)).mp hp)
    have hpnot : p ∉ E₁ := fun h ↦ by simp [q, h] at hqf
    rcases Finset.mem_union.mp hpE₂ with hpS | hpL
    · exact absurd (Finset.mem_union_left _ hpS) hpnot
    · obtain ⟨i, hi, k, _, n, hn, rfl, h0, hle⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
      refine ⟨i, k, n, rfl, ?_⟩
      by_contra hlt
      exact hpnot (Finset.mem_union_right _
        ((mem_boxLeakEvents_iff G w).mpr ⟨i, hi, k, not_le.mp hlt, n, hn, rfl, h0, hle⟩))

private lemma lintegral_weightFun_neuronProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (η : NeuronConfig V) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (weightFun α (neuronProcess G w γ η ω t))
        ∂(neuronGraphicalMeasure V) ≤
      ENNReal.ofReal (Real.exp ((c - 1 - γ) * t) * weightFun α η) := by
  let P := neuronGraphicalMeasure V
  let C := ENNReal.ofReal (Real.exp ((c - 1 - γ) * t) * weightFun α η)
  have hbox_le (W : Finset V) (hsupp : η.support ⊆ W) :
      ∫⁻ ω, ENNReal.ofReal (weightFun α (boxNeuronProcess G w γ W η ω t)) ∂P ≤ C := by
    let f (M : ℕ) (ω : NeuronClockSample V) : ℝ≥0∞ :=
      ENNReal.ofReal (weightFun α (clampedBoxProcess G w γ W M η ω t))
    have hf_meas (M : ℕ) : Measurable (f M) :=
      ENNReal.measurable_ofReal.comp (measurable_comp_clampedBoxProcess G w γ W M η t (weightFun α))
    have hae_lim : ∀ᵐ ω ∂P,
        ENNReal.ofReal (weightFun α (boxNeuronProcess G w γ W η ω t)) =
          Filter.liminf (fun M ↦ f M ω) atTop := by
      filter_upwards with ω
      have hev : ∀ᶠ M in atTop, f M ω =
          ENNReal.ofReal (weightFun α (boxNeuronProcess G w γ W η ω t)) := by
        refine Filter.eventually_atTop.mpr
          ⟨totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card, fun M hM ↦ ?_⟩
        simp only [f, clampedBoxProcess_eq_boxNeuronProcess_of_ge G w γ W ω t hM]
      exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
    calc ∫⁻ ω, ENNReal.ofReal (weightFun α (boxNeuronProcess G w γ W η ω t)) ∂P
        = ∫⁻ ω, Filter.liminf (fun M ↦ f M ω) atTop ∂P := lintegral_congr_ae hae_lim
      _ ≤ Filter.liminf (fun M ↦ ∫⁻ ω, f M ω ∂P) atTop := lintegral_liminf_le hf_meas
      _ ≤ C := by
          refine Filter.liminf_le_of_le ⟨0, Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ by simp⟩⟩ ?_
          intro b hb
          obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hb
          let M := max M₀ (totalPotential η)
          have hbM : b ≤ ∫⁻ ω, f M ω ∂P := hM₀ M (le_max_left _ _)
          have hM : totalPotential η ≤ M := le_max_right _ _
          have hbd : IsBoxBounded W M η := isBoxBounded_iff.mpr
            ⟨hsupp, fun i ↦ (apply_le_totalPotential η i).trans hM⟩
          have hint_eq : ∫⁻ ω, f M ω ∂P =
              ENNReal.ofReal (∫ ω, weightFun α (clampedBoxProcess G w γ W M η ω t) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal
              (integrable_weightFun_clampedBoxProcess G w γ hα hbd t)
              (ae_of_all _ fun _ ↦ weightFun_nonneg hα _)).symm
          exact hbM.trans (hint_eq.le.trans (ENNReal.ofReal_le_ofReal
            (integral_weightFun_clampedBoxProcess_le G w hγ hα hc W M hbd ht)))
  let g (n : ℕ) (ω : NeuronClockSample V) : ℝ≥0∞ :=
    ENNReal.ofReal (weightFun α (boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t))
  have hg_meas (n : ℕ) : Measurable (g n) :=
    ENNReal.measurable_ofReal.comp
      (measurable_comp_boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η t (weightFun α))
  have hae_lim : ∀ᵐ ω ∂P,
      ENNReal.ofReal (weightFun α (neuronProcess G w γ η ω t)) =
        Filter.liminf (fun n ↦ g n ω) atTop := by
    filter_upwards [ae_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ η t] with ω hev
    obtain ⟨N, hN⟩ := hev
    have hev' : ∀ᶠ n in atTop, g n ω = ENNReal.ofReal (weightFun α (neuronProcess G w γ η ω t)) :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by simp only [g, hN n hn t le_rfl]⟩
    exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev'.mono fun _ h ↦ h.symm))).symm
  calc ∫⁻ ω, ENNReal.ofReal (weightFun α (neuronProcess G w γ η ω t)) ∂P
      = ∫⁻ ω, Filter.liminf (fun n ↦ g n ω) atTop ∂P := lintegral_congr_ae hae_lim
    _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, g n ω ∂P) atTop := lintegral_liminf_le hg_meas
    _ ≤ C := by
        refine Filter.liminf_le_of_le ⟨0, Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ by simp⟩⟩ ?_
        intro b hb
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hb
        exact (hn n le_rfl).trans (hbox_le _ Finset.subset_union_right)

/-- General vertex-weighted integrability of `neuronProcess` on any bounded-degree graph. -/
theorem integrable_weightFun_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (η : NeuronConfig V) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ weightFun α (neuronProcess G w γ η ω t)) (neuronGraphicalMeasure V) := by
  have hlint := lintegral_weightFun_neuronProcess_le G w hdeg hγ hα hc η ht
  refine ⟨(measurable_comp_neuronProcess G w γ η t (weightFun α)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun ω ↦ ‖weightFun α (neuronProcess G w γ η ω t)‖ₑ) =
      fun ω ↦ ENNReal.ofReal (weightFun α (neuronProcess G w γ η ω t)) := by
    funext ω; rw [Real.eNorm_eq_ofReal (weightFun_nonneg hα _)]
  rw [hnorm]
  exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top

/-- General vertex-weighted exponential moment bound for `neuronProcess`:
`∫ ω, weightFun α (neuronProcess G w γ η ω t) ∂P ≤ exp ((c - 1 - γ) * t) * weightFun α η`. -/
theorem integral_weightFun_neuronProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (η : NeuronConfig V) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, weightFun α (neuronProcess G w γ η ω t) ∂(neuronGraphicalMeasure V) ≤
      Real.exp ((c - 1 - γ) * t) * weightFun α η := by
  have hlint := lintegral_weightFun_neuronProcess_le G w hdeg hγ hα hc η ht
  have hint := integrable_weightFun_neuronProcess G w hdeg hγ hα hc η ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ weightFun_nonneg hα _)]
    at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (weightFun_nonneg hα η))).mp
    hlint

/-- Integrability of `totalPotential (neuronProcess G w γ η ω t)` on any bounded-degree graph. -/
theorem integrable_totalPotential_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    (η : NeuronConfig V) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (totalPotential (neuronProcess G w γ η ω t) : ℝ))
      (neuronGraphicalMeasure V) := by
  simpa only [weightFun_one] using
    integrable_weightFun_neuronProcess G w hdeg hγ (α := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (c := (lambdaSup G w : ℝ)) (fun i ↦ by
        simpa using (show (∑ j ∈ G.neighborFinset i, w i j : ℝ) ≤ lambdaSup G w by
          exact_mod_cast sum_neighborFinset_le_lambdaSup (G := G) (w := w) i)) η ht

/-- **Lemma 2 (`\label{Lem2}`) at `ρ = 1` on general bounded-degree graphs:**
`𝔼_w(|ξ_t^η|) ≤ exp((λ - 1 - γ) t) |η|`. -/
theorem integral_totalPotential_neuronProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    (η : NeuronConfig V) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (totalPotential (neuronProcess G w γ η ω t) : ℝ) ∂(neuronGraphicalMeasure V) ≤
      Real.exp (((lambdaSup G w : ℝ) - 1 - γ) * t) * (totalPotential η : ℝ) := by
  simpa only [weightFun_one] using
    integral_weightFun_neuronProcess_le G w hdeg hγ (α := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (c := (lambdaSup G w : ℝ)) (fun i ↦ by
        simpa using (show (∑ j ∈ G.neighborFinset i, w i j : ℝ) ≤ lambdaSup G w by
          exact_mod_cast sum_neighborFinset_le_lambdaSup (G := G) (w := w) i)) η ht

/-- Integrability of `nuRho hd ρ (neuronProcess ... t)` on `regularTreeGraph d` (`d ≥ 2`, `ρ > 0`).
-/
theorem integrable_nuRho_neuronProcess {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    (η : NeuronConfig (RegularTreeVertex d)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ nuRho hd ρ (neuronProcess (regularTreeGraph d) w γ η ω t))
      (neuronGraphicalMeasure (RegularTreeVertex d)) := by
  simpa only [nuRho_eq_weightFun] using
    integrable_weightFun_neuronProcess (regularTreeGraph d) w
      (Δ := d) (fun v ↦ (degree_regularTreeGraph d v).le) hγ
      (fun i ↦ zpow_nonneg hρ.le _) (rowSum_zpow_le_cRho hd w hρ) η ht

/-- **Lemma 2 (`\label{Lem2}`, `\eqref{MI}`):** For any configuration `η : NeuronConfig`,
`ρ > 0`, `γ ≥ 0`, and `t ≥ 0` on `regularTreeGraph d` (`d ≥ 2`),
`𝔼_w(ν_ρ(ξ_t^η)) ≤ (φ_γ(ρ))^t ν_ρ(η)`. -/
theorem integral_nuRho_neuronProcess_le {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    (η : NeuronConfig (RegularTreeVertex d)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, nuRho hd ρ (neuronProcess (regularTreeGraph d) w γ η ω t)
        ∂(neuronGraphicalMeasure (RegularTreeVertex d)) ≤
      (phiGamma hd w γ ρ) ^ t * nuRho hd ρ η := by
  have hpow : (phiGamma hd w γ ρ) ^ t = Real.exp ((cRho hd w ρ - 1 - γ) * t) := by
    rw [phiGamma_def, ← Real.exp_mul]
  rw [hpow]
  simpa only [nuRho_eq_weightFun] using
    integral_weightFun_neuronProcess_le (regularTreeGraph d) w
      (Δ := d) (fun v ↦ (degree_regularTreeGraph d v).le) hγ
      (fun i ↦ zpow_nonneg hρ.le _) (rowSum_zpow_le_cRho hd w hρ) η ht

end Lemma2Proof

end Papers.arxiv_2102_03416
