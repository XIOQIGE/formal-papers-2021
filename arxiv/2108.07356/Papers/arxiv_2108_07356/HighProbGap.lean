module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.SelfRegulation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-Probability Equilibrium Value Tracking (`arxiv-2108.07356`)

High-probability constant-step equilibrium function-gap bounds for averaged decision-dependent
proximal stochastic gradient under sub-exponential gradient drift and conditional norm sub-Gaussian
gradient noise, formalizing Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic
Optimization under Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023) under
standard Lean axioms.

## Main declarations

* `high_prob_func_gap_precise_random_init`, `high_prob_func_gap_precise_six`,
  `high_prob_func_gap_precise` (Theorem 22 / `thm:hpbound2precise`): precise high-probability
  function-gap bound featuring `β_t` with explicit constant `c = 6` (both for arbitrary
  `ℱ 0`-measurable initial states and under `IsStochasticFramework`) as well as the universal
  `1 ≤ c` form.
* `rhoHat_mul_sqrt_eight_noiseMartingaleBeta_le` (Remark 2 / `rem:simp2`): explicit upper bound on
  `ρHat * √(8 * β_t)` isolating initial gap, noise, and drift terms.
* `high_prob_func_gap_dec_random_init`, `high_prob_func_gap_dec_shift`,
  `high_prob_func_gap_dec_explicit`, `high_prob_func_gap_dec` (Theorem 15 / `thm:hpbound2dec`):
  consolidated high-probability equilibrium function-gap guarantees (`c = 27552` and universal
  `0 < c`), including shifted `[t₀, t₀ + m)` and random-initialization versions for step-decay
  epoch induction.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 5.3 (`thm:hpbound2dec`, `ineq:hpbound2dec`): `high_prob_func_gap_dec_shift`,
  `high_prob_func_gap_dec_explicit`, `high_prob_func_gap_dec`.
* Section 6.4 (`thm:hpbound2precise`, `rem:simp2`): `high_prob_func_gap_precise_random_init`,
  `high_prob_func_gap_precise_six`, `high_prob_func_gap_precise`,
  `rhoHat_mul_sqrt_eight_noiseMartingaleBeta_le`, `high_prob_func_gap_dec_random_init`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Elementary Measure, Logarithm, and Square-Root Helpers -/

section Helpers

private lemma nonempty_of_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω :=
  not_isEmpty_iff.1 fun (h : IsEmpty Ω) ↦ (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) <| by
    simpa [Set.univ_eq_empty_iff.2 h] using measure_univ (μ := P)

private lemma one_sub_le_prob_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {ε : ℝ} (h : P.real Eᶜ ≤ ε) : 1 - ε ≤ P.real E := by
  have hu : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [Set.union_compl_self, probReal_univ]
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le _ _
  linarith

private lemma prob_compl_gt_and_le_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} {ε : ℝ} (h : P.real {ω | B ω < A ω} ≤ ε) :
    P.real {ω | B ω < A ω} ≤ ε ∧ 1 - ε ≤ P.real {ω | A ω ≤ B ω} := by
  have hc : {ω | A ω ≤ B ω}ᶜ = {ω | B ω < A ω} := by ext ω; simp [not_le]
  exact ⟨h, one_sub_le_prob_of_compl_le (E := {ω | A ω ≤ B ω}) (hc ▸ h)⟩

private lemma one_le_log_exp_one_div {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    1 ≤ Real.log (Real.exp 1 / δ) := by
  have hge : Real.exp 1 ≤ Real.exp 1 / δ := by
    simpa only [div_one] using div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ.1 hδ.2
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge

private lemma log_two_mul_exp_one_div_le {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    Real.log (2 * Real.exp 1 / δ) ≤ 2 * Real.log (Real.exp 1 / δ) := by
  have hδ0 : 0 < δ := hδ.1
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2_le_ed : 2 ≤ Real.exp 1 / δ := h2_le_e.trans (by
    simpa only [div_one] using div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ0 hδ.2)
  have hsq : 2 * Real.exp 1 / δ ≤ (Real.exp 1 / δ) ^ 2 := by
    rw [show 2 * Real.exp 1 / δ = 2 * (Real.exp 1 / δ) by ring, sq]
    exact mul_le_mul_of_nonneg_right h2_le_ed (div_pos (Real.exp_pos 1) hδ0).le
  calc Real.log (2 * Real.exp 1 / δ)
      ≤ Real.log ((Real.exp 1 / δ) ^ 2) := Real.log_le_log (by positivity) hsq
    _ = 2 * Real.log (Real.exp 1 / δ) := by rw [Real.log_pow]; norm_num

private lemma log_eight_mul_exp_one_div_le {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    Real.log (8 * Real.exp 1 / δ) ≤ 4 * Real.log (Real.exp 1 / δ) := by
  have h8_le_e3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hsq := pow_le_pow_left₀ zero_le_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 3
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
  have hlog8 : Real.log 8 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).2 h8_le_e3
  rw [show 8 * Real.exp 1 / δ = 8 * (Real.exp 1 / δ) by ring,
    Real.log_mul (by norm_num) (div_pos (Real.exp_pos 1) hδ.1).ne']
  linarith [one_le_log_exp_one_div hδ]

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + Real.sqrt c ^ 2 +
        2 * (Real.sqrt a * Real.sqrt b + Real.sqrt b * Real.sqrt c +
          Real.sqrt a * Real.sqrt c) := by
    ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]

private lemma const_norm_sq_of_stronglyMeasurable_bot {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (hℱ0 : ℱ 0 = ⊥)
    [NormedAddCommGroup H] {φ : Ω → H} (hφ : StronglyMeasurable[ℱ 0] φ) :
    ∀ ω, ‖φ ω‖ ^ 2 = ∫ ω', ‖φ ω'‖ ^ 2 ∂P := by
  rw [hℱ0] at hφ; obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 hφ
  intro ω
  rw [show (fun ω' ↦ ‖φ ω'‖ ^ 2) = fun _ ↦ ‖c‖ ^ 2 by ext ω'; simp [hc],
    integral_const, probReal_univ, one_smul]; simp [hc]

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (t₀ : ℕ) : Filtration ℕ mΩ where
  seq s := ℱ (t₀ + s); mono' _ _ h := ℱ.mono (Nat.add_le_add_left h t₀); le' s := ℱ.le (t₀ + s)

end Helpers

/-! ### Precise Function-Gap Bound (`thm:hpbound2precise`) -/

section PreciseHighProbGap

/-- **Precise high-probability equilibrium function gap (`thm:hpbound2precise`)** with explicit
constant `c = 6` and arbitrary `ℱ 0`-measurable initial state `x 0` (without assuming `ℱ 0 = ⊥`):
returns both the bad-event upper bound `P.real {...} ≤ δ` and the good-event lower bound
`1 - δ ≤ P.real {...}`. -/
theorem high_prob_func_gap_precise_random_init {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {g x xhat xBar z : ℕ → Ω → H} {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hη : η ≤ 1 / (2 * L))
    (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (xBar s))
    (hz_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i < t, ∀ s : ℝ, 0 ≤ s →
      s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ i < t, P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0)
    (hnoise_tail : ∀ i < t, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    let β_t : Ω → ℝ := fun ω ↦ noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x 0 ω - xBar 0 ω‖ ^ 2)
    let rhs : Ω → ℝ := fun ω ↦
      (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
        compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) +
      (η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
        5 * ρHat * Real.sqrt (8 * β_t ω)) * Real.log (4 * Real.exp 1 / δ)
    P.real {ω | rhs ω < TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀} ≤ δ ∧
      1 - δ ≤ P.real {ω | TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀ ≤ rhs ω} := by
  intro μHat ρHat β_t rhs
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hη_pos := (hrun ω₀).isPSGRun.pos_step 0
  have hμ := (hf ω₀ 0 0).pos_mu; have hL := (hf ω₀ 0 0).pos_L; have hμL := (hf ω₀ 0 0).mu_le_L
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  obtain ⟨_, hρ_pos, hρ_lt1, h1ρ_nn, hρ_ge⟩ :=
    rhoHat_props hμ hL hμL hμHat (by dsimp only [μHat]; linarith) hη_pos hη
  have hδ4 : δ / 4 ∈ Set.Ioc 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hlog4_ge1 : 1 ≤ Real.log (4 * Real.exp 1 / δ) := by
    rw [show 4 * Real.exp 1 / δ = Real.exp 1 / (δ / 4) by ring]
    exact one_le_log_exp_one_div hδ4
  have hlog4_pos : 0 < Real.log (4 * Real.exp 1 / δ) := lt_of_lt_of_le zero_lt_one hlog4_ge1
  refine prob_compl_gt_and_le_ge ?_
  cases t with
  | zero =>
      rw [show {ω | rhs ω < TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xhat 0 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hβ_nn : 0 ≤ β_t ω := by
          dsimp only [β_t]; rw [noiseMartingaleBeta_def]
          have h1ρ : 0 ≤ 1 - ρHat := h1ρ_nn
          positivity
        have hsum_nn : 0 ≤ (η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
            5 * ρHat * Real.sqrt (8 * β_t ω)) * Real.log (4 * Real.exp 1 / δ) := by positivity
        dsimp only [rhs]; rw [pow_zero, one_mul, (hrun ω).xhat_zero]
        have hsq_nn : 0 ≤ (μHat / 4) * ‖x 0 ω - xBar 0 ω‖ ^ 2 :=
          mul_nonneg (div_nonneg hμHat.le (by norm_num)) (sq_nonneg _)
        linarith,
        measureReal_empty]
      exact hδ.1.le
  | succ n =>
      let log4 := Real.log (4 * Real.exp 1 / δ)
      have hlog4_eq : Real.log (Real.exp 1 / (δ / 4)) = log4 := by dsimp only [log4]; congr 1; ring
      let B₁ : Set Ω := {ω | 5 * Real.sqrt (8 * β_t ω) * log4 ≤
        ∑ i ∈ Finset.range (n + 1), ⟪z i ω, x i ω - xBar (n + 1) ω⟫_ℝ * (1 - ρHat) ^ (n - i)}
      let B₂ : Set Ω := {ω | ((6 * σ) ^ 2 / ρHat) * log4 ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)}
      let B₃ : Set Ω := {ω | (2 * (μHat * ΔBar) ^ 2 / ρHat ^ 3) * log4 ≤
        ∑ i ∈ Finset.range (n + 1), gradDrift (gradf ω) i (n + 1) ^ 2 * (1 - ρHat) ^ (n - i)}
      have hB₁ : P.real B₁ ≤ δ / 2 := by
        have h := (noise_martingale_high_prob_random_init hf hr hγ0 hγ hγlip hxBar
          (fun ω ↦ (hrun ω).isPSGRun) hη hx_meas hxBar_meas hz_meas hz_eq hΔ hσ hbdd hdrift
          hnoise_ce hnoise_tail hδ4).1
        simp only [Nat.add_sub_cancel, hlog4_eq] at h
        linarith [h]
      have hxBart_meas : Measurable (xBar (n + 1)) :=
        ((hxBar_meas (n + 1) le_rfl).mono (ℱ.le (n + 1))).measurable
      have hB₂ : P.real B₂ ≤ δ / 4 := by
        have h := (sq_noise_tail (m := fun i ↦ futSigma mΩ ℱ xBar i (n + 1)) (n := n)
          (fun _ _ ↦ futSigma_le hxBart_meas)
          (fun i hi ↦ ((hz_meas i (Nat.lt_succ_of_le hi)).mono (ℱ.le (i + 1))).norm.measurable)
          hσ hρ_pos hρ_lt1 (fun i hi ↦ hnoise_tail i (Nat.lt_succ_of_le hi)) hδ4).2.2.1
        rwa [hlog4_eq] at h
      have hB₃ : P.real B₃ ≤ δ / 4 := by
        have h := (func_gap_tail (n := n) (t := n + 1) (Nat.lt_succ_self n) hμHat hΔ hρ_pos
          hρ_lt1 (fun i hi ↦ hdrift i (Nat.lt_succ_of_le hi)) hδ4).1
        simpa only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, hlog4_eq] using h
      have hsub : {ω | rhs ω < TauCeti.compositeObj (f ω (n + 1) (xBar (n + 1) ω)) r₀
            (xhat (n + 1) ω) - compMinVal (f ω (n + 1) (xBar (n + 1) ω)) r₀} ⊆
          B₁ ∪ (B₂ ∪ B₃) := fun ω hω ↦ by
        by_contra hnot
        dsimp only [B₁, B₂, B₃] at hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        rcases hnot with ⟨h1, h2, h3⟩
        let z' : ℕ → H := fun s ↦ if s < n + 1 then z s ω else gradf ω s (x s ω) (x s ω) - g s ω
        have hz' : ∀ i, z' i = gradf ω i (x i ω) (x i ω) - g i ω := fun i ↦ by
          dsimp only [z']; split_ifs with hi
          · exact hz_eq i hi ω
          · rfl
        have hprog := avg_iterate_progress (hrun ω) (hf ω) hr hγ0 hγ (hγlip ω) (hx0_dom ω) hη hz'
          (fun i hi ↦ hbdd ω i hi)
        dsimp only at hprog
        rw [← hxBar (n + 1) ω] at hprog
        have heq₁ : ∑ i ∈ Finset.range (n + 1), ⟪z' i, x i ω - xBar (n + 1) ω⟫_ℝ *
              (1 - ρHat) ^ (n - i) =
            ∑ i ∈ Finset.range (n + 1), ⟪z i ω, x i ω - xBar (n + 1) ω⟫_ℝ *
              (1 - ρHat) ^ (n - i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [z', Finset.mem_range.1 hi, ↓reduceIte]
        have heq₂ : ∑ i ∈ Finset.range (n + 1), ‖z' i‖ ^ 2 * (1 - ρHat) ^ (n - i) =
            ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [z', Finset.mem_range.1 hi, ↓reduceIte]
        simp only [Nat.add_sub_cancel] at hprog
        rw [heq₁, heq₂] at hprog
        have ht1 : ρHat * ∑ i ∈ Finset.range (n + 1),
              ⟪z i ω, x i ω - xBar (n + 1) ω⟫_ℝ * (1 - ρHat) ^ (n - i) ≤
            5 * ρHat * Real.sqrt (8 * β_t ω) * log4 :=
          (mul_le_mul_of_nonneg_left h1.le hρ_pos.le).trans_eq (by ring)
        have ht2 : ρHat * η * ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
            η * (6 * σ) ^ 2 * log4 :=
          (mul_le_mul_of_nonneg_left h2.le (mul_nonneg hρ_pos.le hη_pos.le)).trans_eq
            (by rw [show ρHat * η * ((6 * σ) ^ 2 / ρHat * log4) =
              (ρHat / ρHat) * (η * (6 * σ) ^ 2 * log4) by ring, div_self hρ_pos.ne', one_mul])
        have ht3 : (ρHat / μHat) * ∑ i ∈ Finset.range (n + 1),
              gradDrift (gradf ω) i (n + 1) ^ 2 * (1 - ρHat) ^ (n - i) ≤
            (8 * ΔBar ^ 2 / (μHat * η ^ 2)) * log4 := by
          have hm := mul_le_mul_of_nonneg_left h3.le (div_nonneg hρ_pos.le hμHat.le)
          have hrw : (ρHat / μHat) * ((2 * (μHat * ΔBar) ^ 2 / ρHat ^ 3) * log4) =
              (2 * μHat * ΔBar ^ 2 / ρHat ^ 2) * log4 := by
            field_simp [hρ_pos.ne', hμHat.ne']
          have hden : (μHat * η) ^ 2 / 4 ≤ ρHat ^ 2 := by
            have hp := pow_le_pow_left₀ (by positivity) hρ_ge 2
            rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
          have hbd : 2 * μHat * ΔBar ^ 2 / ρHat ^ 2 ≤ 8 * ΔBar ^ 2 / (μHat * η ^ 2) := by
            refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
            field_simp [hμHat.ne', hη_pos.ne']; ring
          exact hm.trans (hrw ▸ mul_le_mul_of_nonneg_right hbd hlog4_pos.le)
        simp only [Set.mem_ofPred_eq] at hω
        have hgoal : TauCeti.compositeObj (f ω (n + 1) (xBar (n + 1) ω)) r₀ (xhat (n + 1) ω) -
            compMinVal (f ω (n + 1) (xBar (n + 1) ω)) r₀ ≤ rhs ω := by
          dsimp only [rhs, μHat, ρHat] at hprog ht1 ht2 ht3 ⊢; linarith
        exact (not_le.2 hω) hgoal
      calc P.real {ω | rhs ω < TauCeti.compositeObj (f ω (n + 1) (xBar (n + 1) ω)) r₀
              (xhat (n + 1) ω) - compMinVal (f ω (n + 1) (xBar (n + 1) ω)) r₀}
          ≤ P.real B₁ + (P.real B₂ + P.real B₃) :=
              (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
                (add_le_add le_rfl (measureReal_union_le _ _)))
        _ ≤ δ := by linarith

/-- **Precise high-probability equilibrium function gap (`thm:hpbound2precise`)** under
`IsStochasticFramework` (`ℱ 0 = ⊥`) and `HasFuncGapSubgaussian` with explicit constant `c = 6`. -/
theorem high_prob_func_gap_precise_six {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {g x xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω)
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    let β_t := noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P)
    1 - δ ≤ P.real {ω |
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) - compMinVal (f ω t (xBar t ω)) r₀ ≤
        (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
          compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) +
        (η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
          5 * ρHat * Real.sqrt (8 * β_t)) * Real.log (4 * Real.exp 1 / δ)} := by
  have hconst : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 = ∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P :=
    const_norm_sq_of_stronglyMeasurable_bot (P := P) hsf.filtration_zero
      ((hsf.stronglyMeasurable_x 0).sub (hsf.stronglyMeasurable_xBar 0))
  have hraw := (high_prob_func_gap_precise_random_init (t := t) hf hr hγ0 hγ hγlip hxBar hrun
    hx0_dom hη (fun s _ ↦ hsf.stronglyMeasurable_x s) (fun s _ ↦ hsf.stronglyMeasurable_xBar s)
    (fun s _ ↦ hsf.isMartingaleDifference.stronglyMeasurable_succ s) (fun s _ ω ↦ hz_eq s ω)
    hgap.2.1 hgap.2.2.1 (fun ω i hit ↦ hgap.2.2.2.1 ω i t hit)
    (fun i hit ↦ hgap.2.2.2.2.1 i t hit) (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.1)
    (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.2) hδ).2
  dsimp only at hraw ⊢
  refine hraw.trans_eq (congrArg P.real (Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]; rw [hconst ω]))

universe u v

/-- **Theorem 22 (Function gap with high probability, `thm:hpbound2precise`)**: there exists an
absolute constant `c ≥ 1` (`c = 6`) independent of all spaces, measures, and problem parameters
such that under `IsStochasticFramework` and `HasFuncGapSubgaussian` with constant step size
`η ≤ 1 / (2 * L)`, `t : ℕ`, and `δ ∈ (0, 1)`, the precise high-probability function-gap bound
with variance scale `β_t` holds with probability at least `1 - δ`. -/
theorem high_prob_func_gap_precise :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {g x xhat xBar z : ℕ → Ω → H},
        (∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) →
        InGamma0 r₀ → 0 ≤ γ → γ < μ / 2 →
        (∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖) →
        (∀ k ω, xBar k ω = eqPoint (f ω k) r₀) →
        (∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
          (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω)) →
        (∀ ω, r₀ (x 0 ω) ≠ ⊤) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω) →
        HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
          let β_t := noiseMartingaleBeta c σ μHat ΔBar η ρHat t
            (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P)
          1 - δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
              compMinVal (f ω t (xBar t ω)) r₀ ≤
            (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
              compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) +
            (η * (c * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
              5 * ρHat * Real.sqrt (8 * β_t)) * Real.log (4 * Real.exp 1 / δ)} := by
  refine ⟨6, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ μ L γ ΔBar σ η f gradf r₀ g x xhat xBar z
    hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hsf hz_eq hgap hη t δ hδ
  exact high_prob_func_gap_precise_six hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hsf hz_eq hgap hη t
    ⟨hδ.1, hδ.2.le⟩

end PreciseHighProbGap

/-! ### Simplification Remark (`rem:simp2`) and Theorem 15 (`thm:hpbound2dec`) -/

section ConsolidatedHighProbGap

/-- **Remark 2 (`rem:simp2`) key algebraic estimate**: for `1 ≤ c`, `0 < μ ≤ L`,
`0 ≤ γ < μ / 2`, `0 < η ≤ 1 / (2 * L)`, `0 < ΔBar`, `0 < σ`, and `0 ≤ distSq₀`,
`ρHat * √(8 * β_t) ≤ 4 * c^2 * (√((1 - ρHat)^t * (distSq₀ + ΔBar^2 * t^2) * μHat * η * σ^2) +
η * σ^2 + √6 * (ΔBar * σ / √(μHat * η)))`. -/
theorem rhoHat_mul_sqrt_eight_noiseMartingaleBeta_le {c μ L γ ΔBar σ η distSq₀ : ℝ}
    (hc : 1 ≤ c) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L)) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hd0 : 0 ≤ distSq₀)
    (t : ℕ) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    ρHat * Real.sqrt (8 * noiseMartingaleBeta c σ μHat ΔBar η ρHat t distSq₀) ≤
      4 * c ^ 2 * (Real.sqrt ((1 - ρHat) ^ t * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) *
        μHat * η * σ ^ 2) + η * σ ^ 2 + Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η))) := by
  intro μHat ρHat
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  have hLη : L * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hden_ge : 3 / 2 ≤ 2 - μ * η := by nlinarith
  obtain ⟨_, hρ_pos, _, h1ρ_nn, hρ_ge⟩ :=
    rhoHat_props hμ hL hμL hμHat (by dsimp only [μHat]; linarith) hη_pos hη
  have h1ρ_ge : 2 / 3 ≤ 1 - ρHat :=
    (self_regulation_coeff_bounds hμ hL hμL hγ0 hγ hη_pos hη 0 t).2.1
  have h1ρ_pos : 0 < 1 - ρHat := by linarith
  have hρ_le : ρHat ≤ (2 / 3) * (μHat * η) := by
    dsimp only [ρHat]; rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hμHat hη_pos]
  have hzpow_le : (1 - ρHat) ^ ((t : ℤ) - 1) ≤ (3 / 2) * (1 - ρHat) ^ t := by
    have hpow_eq : (1 - ρHat) ^ t = (1 - ρHat) ^ ((t : ℤ) - 1) * (1 - ρHat) := by
      rw [← zpow_natCast (1 - ρHat) t]
      conv_lhs =>
        rw [show (t : ℤ) = ((t : ℤ) - 1) + 1 by omega, zpow_add₀ h1ρ_pos.ne', zpow_one]
    have h1 := mul_le_mul_of_nonneg_left h1ρ_ge (zpow_nonneg h1ρ_pos.le ((t : ℤ) - 1))
    linarith [h1, hpow_eq]
  have hρ_pow_le : ρHat * (1 - ρHat) ^ ((t : ℤ) - 1) ≤ μHat * η * (1 - ρHat) ^ t :=
    (mul_le_mul hρ_le hzpow_le (zpow_nonneg h1ρ_pos.le _) (by positivity)).trans_eq (by ring)
  set A : ℝ := (4 * c ^ 2) ^ 2 *
    ((1 - ρHat) ^ t * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2)
  set B : ℝ := (4 * c ^ 2 * (η * σ ^ 2)) ^ 2
  set C : ℝ := (4 * c ^ 2 * (Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η)))) ^ 2
  have hc_sq : c ^ 2 ≤ c ^ 4 := by
    have := mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ c ^ 2) (sq_nonneg c); linarith
  have hterm1 : ρHat ^ 2 * (8 * ((1 - ρHat) ^ ((t : ℤ) - 1) * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) *
      (2 * (c * σ) ^ 2 / ρHat))) ≤ A := by
    have heq : ρHat ^ 2 * (8 * ((1 - ρHat) ^ ((t : ℤ) - 1) * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) *
        (2 * (c * σ) ^ 2 / ρHat))) =
        16 * c ^ 2 * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * σ ^ 2 *
          (ρHat * (1 - ρHat) ^ ((t : ℤ) - 1)) := by
      field_simp [hρ_pos.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left hρ_pow_le
      (by positivity : 0 ≤ 16 * c ^ 2 * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * σ ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hc_sq
      (by positivity : 0 ≤ 16 * ((1 - ρHat) ^ t *
        (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2))
    linarith [heq, h1, h2, show (4 * c ^ 2) ^ 2 *
        ((1 - ρHat) ^ t * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2) =
      c ^ 4 * (16 * ((1 - ρHat) ^ t *
        (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2)) by ring,
      show 16 * c ^ 2 * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * σ ^ 2 *
        (μHat * η * (1 - ρHat) ^ t) =
      c ^ 2 * (16 * ((1 - ρHat) ^ t *
        (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2)) by ring]
  have hterm2 : ρHat ^ 2 * (8 * (2 * η ^ 2 * (c * σ) ^ 4 / ρHat ^ 2)) = B := by
    have hρ_ne : ρHat ≠ 0 := hρ_pos.ne'
    dsimp only [B]; field_simp [hρ_ne]; ring
  have hterm3 : ρHat ^ 2 * (8 * (3 * μHat * ΔBar ^ 2 * η * (c * σ) ^ 2 / ρHat ^ 4)) ≤ C := by
    have hden : (μHat * η) ^ 2 / 4 ≤ ρHat ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hρ_ge 2
      rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
    have heq : ρHat ^ 2 * (8 * (3 * μHat * ΔBar ^ 2 * η * (c * σ) ^ 2 / ρHat ^ 4)) =
        24 * c ^ 2 * μHat * ΔBar ^ 2 * η * σ ^ 2 / ρHat ^ 2 := by
      have hρ_ne : ρHat ≠ 0 := hρ_pos.ne'
      field_simp [hρ_ne]; ring
    have h1 : 24 * c ^ 2 * μHat * ΔBar ^ 2 * η * σ ^ 2 / ρHat ^ 2 ≤
        96 * c ^ 2 * ΔBar ^ 2 * σ ^ 2 / (μHat * η) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
      field_simp [hμHat.ne', hη_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_right hc_sq
      (by positivity : 0 ≤ 96 * ΔBar ^ 2 * σ ^ 2 / (μHat * η))
    have hC_eq : C = c ^ 4 * (96 * ΔBar ^ 2 * σ ^ 2 / (μHat * η)) := by
      dsimp only [C]
      simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sq_sqrt (mul_pos hμHat hη_pos).le]
      ring
    linarith [heq, h1, h2, hC_eq,
      show 96 * c ^ 2 * ΔBar ^ 2 * σ ^ 2 / (μHat * η) =
        c ^ 2 * (96 * ΔBar ^ 2 * σ ^ 2 / (μHat * η)) by ring]
  have hsq_le : ρHat ^ 2 * (8 * noiseMartingaleBeta c σ μHat ΔBar η ρHat t distSq₀) ≤
      A + B + C := by
    rw [noiseMartingaleBeta_def]; linarith
  have hsqrt_le := (Real.sqrt_le_sqrt hsq_le).trans
    (sqrt_add_three_le (by positivity) (by positivity) (by positivity))
  dsimp only [A, B, C] at hsqrt_le
  rw [Real.sqrt_mul (sq_nonneg ρHat), Real.sqrt_sq hρ_pos.le,
    Real.sqrt_mul (sq_nonneg (4 * c ^ 2)), Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_le
  linarith

private lemma five_mul_rhoHat_mul_sqrt_eight_noiseMartingaleBeta_six_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ L γ ΔBar σ η : ℝ} {f₀ : H → H → ℝ} {gradf₀ : H → H → H} {r₀ : H → EReal} {x₀ : H}
    (hf₀ : ∀ y, IsSmoothStronglyConvex μ L (f₀ y) (gradf₀ y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hγlip₀ : ∀ x' y u, ‖gradf₀ x' u - gradf₀ y u‖ ≤ γ * ‖x' - y‖)
    (hx₀ : r₀ x₀ ≠ ⊤) (hμL : μ ≤ L) (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (t : ℕ) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η); let xBar₀ := eqPoint f₀ r₀
    5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x₀ - xBar₀‖ ^ 2)) ≤
      720 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ - compMinVal (f₀ xBar₀) r₀) +
        2160 * (η * σ ^ 2) + 6840 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
  intro μHat ρHat xBar₀
  have hμ := (hf₀ x₀).pos_mu; have hL := (hf₀ x₀).pos_L
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  obtain ⟨_, hρ_pos, _, h1ρ_nn, hρ_ge⟩ :=
    rhoHat_props hμ hL hμL hμHat (by dsimp only [μHat]; linarith) hη_pos hη
  have hrmk := rhoHat_mul_sqrt_eight_noiseMartingaleBeta_le (c := 6) (distSq₀ := ‖x₀ - xBar₀‖ ^ 2)
    (by norm_num) hμ hL hμL hγ0 hγ hη_pos hη hΔ hσ (sq_nonneg _) t
  dsimp only at hrmk
  have hxBar₀_eq : xBar₀ = compMinimizer (f₀ xBar₀) r₀ :=
    eqPoint_eq_compMinimizer hf₀ hr hγ0 (by linarith) hγlip₀
  have hgrowth := half_mul_norm_sub_compMinimizer_sq_le (hf₀ xBar₀) hr hx₀
  rw [← hxBar₀_eq] at hgrowth
  have hμHat_norm : μHat * ‖x₀ - xBar₀‖ ^ 2 ≤
      2 * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ - compMinVal (f₀ xBar₀) r₀) := by
    have hm := mul_le_mul_of_nonneg_right (by dsimp only [μHat]; linarith : μHat ≤ μ)
      (sq_nonneg ‖x₀ - xBar₀‖)
    linarith
  have h1ρ_exp : (1 - ρHat) ^ t ≤ Real.exp (-μHat * η * (t : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ h1ρ_nn (sub_le_sub_left hρ_ge 1) t
    have h2 : (1 - μHat * η / 2) ^ t ≤ Real.exp (-μHat * η * (t : ℝ) / 2) := by
      simpa only [← Real.exp_nat_mul, show (t : ℝ) * (-(μHat * η / 2)) =
        -μHat * η * (t : ℝ) / 2 by ring] using pow_le_pow_left₀
          (h1ρ_nn.trans (sub_le_sub_left hρ_ge 1))
          (by linarith [Real.add_one_le_exp (-(μHat * η / 2))] :
            1 - μHat * η / 2 ≤ Real.exp (-(μHat * η / 2))) t
    exact h1.trans h2
  have hexp_sq : (1 - ρHat) ^ t * (μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) ≤
      16 * (ΔBar ^ 2 / (μHat * η ^ 2)) :=
    ((mul_le_mul_of_nonneg_right h1ρ_exp (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (exp_neg_mul_sq_le hμHat hη_pos (Nat.cast_nonneg t))
        (sq_nonneg ΔBar)).trans_eq (by ring))
  have hsqrt1 : Real.sqrt ((1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) *
      μHat * η * σ ^ 2) ≤ (1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
        compMinVal (f₀ xBar₀) r₀) + 8 * (ΔBar ^ 2 / (μHat * η ^ 2)) + (1 / 2) * (η * σ ^ 2) := by
    set X := (1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat
    set Y := η * σ ^ 2
    have hX_nn : 0 ≤ X := by positivity
    have hY_nn : 0 ≤ Y := by positivity
    have hprod_eq : (1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) *
        μHat * η * σ ^ 2 = X * Y := by dsimp only [X, Y]; ring
    have hamgm : Real.sqrt (X * Y) ≤ (X + Y) / 2 := by
      rw [Real.sqrt_mul hX_nn]
      linarith [sq_nonneg (Real.sqrt X - Real.sqrt Y), Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]
    have hX_le : X ≤ 2 * ((1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
        compMinVal (f₀ xBar₀) r₀)) + 16 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
      have hX_split : X = (1 - ρHat) ^ t * (μHat * ‖x₀ - xBar₀‖ ^ 2) +
          (1 - ρHat) ^ t * (μHat * ΔBar ^ 2 * (t : ℝ) ^ 2) := by dsimp only [X]; ring
      have hgap_mul := mul_le_mul_of_nonneg_left hμHat_norm (pow_nonneg h1ρ_nn t)
      have hgap_assoc : (1 - ρHat) ^ t * (2 * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
            compMinVal (f₀ xBar₀) r₀)) =
          2 * ((1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
            compMinVal (f₀ xBar₀) r₀)) := by ring
      linarith [hX_split, hgap_mul, hgap_assoc, hexp_sq]
    rw [hprod_eq]; linarith
  have hsqrt6 : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hyoung : Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η)) ≤
      (3 / 2) * (η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) := by
    have hsq_pos : 0 < Real.sqrt (μHat * η) := Real.sqrt_pos.2 (mul_pos hμHat hη_pos)
    have hy : 2 * (ΔBar * σ / Real.sqrt (μHat * η)) ≤ η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2) := by
      have hnonneg : 0 ≤ (Real.sqrt η * σ - ΔBar / (Real.sqrt μHat * η)) ^ 2 := sq_nonneg _
      have hcross : 2 * (Real.sqrt η * σ) * (ΔBar / (Real.sqrt μHat * η)) =
          2 * (ΔBar * σ / Real.sqrt (μHat * η)) := by
        rw [Real.sqrt_mul hμHat.le]
        have h1 : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη_pos).ne'
        have h2 : Real.sqrt μHat ≠ 0 := (Real.sqrt_pos.2 hμHat).ne'
        field_simp [h1, h2, hη_pos.ne']; rw [Real.sq_sqrt hη_pos.le]
      have hsq_lhs : (Real.sqrt η * σ) ^ 2 = η * σ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hη_pos.le]
      have hsq_rhs : (ΔBar / (Real.sqrt μHat * η)) ^ 2 = ΔBar ^ 2 / (μHat * η ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hμHat.le]
      linarith
    have hm := mul_le_mul_of_nonneg_right hsqrt6
      (by positivity : 0 ≤ ΔBar * σ / Real.sqrt (μHat * η))
    linarith
  have h5 : 5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t
        (‖x₀ - xBar₀‖ ^ 2)) ≤
      5 * (4 * (6 : ℝ) ^ 2 * (Real.sqrt ((1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 +
          ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2) + η * σ ^ 2 +
          Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η)))) := by
    dsimp only [μHat, ρHat]
    rw [mul_assoc (5 : ℝ) ((μ - 2 * γ) * η / (2 - μ * η))]
    exact mul_le_mul_of_nonneg_left hrmk (by norm_num)
  calc 5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x₀ - xBar₀‖ ^ 2))
      ≤ 5 * (4 * (6 : ℝ) ^ 2 * (Real.sqrt ((1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 +
          ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2) + η * σ ^ 2 +
          Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η)))) := h5
    _ ≤ 720 * ((1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
          compMinVal (f₀ xBar₀) r₀) + 8 * (ΔBar ^ 2 / (μHat * η ^ 2)) +
          (1 / 2) * (η * σ ^ 2) + η * σ ^ 2 +
          (3 / 2) * (η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2))) := by
        have hsum : Real.sqrt ((1 - ρHat) ^ t * (‖x₀ - xBar₀‖ ^ 2 +
              ΔBar ^ 2 * (t : ℝ) ^ 2) * μHat * η * σ ^ 2) + η * σ ^ 2 +
              Real.sqrt 6 * (ΔBar * σ / Real.sqrt (μHat * η)) ≤
            (1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
              compMinVal (f₀ xBar₀) r₀) + 8 * (ΔBar ^ 2 / (μHat * η ^ 2)) +
              (1 / 2) * (η * σ ^ 2) + η * σ ^ 2 +
              (3 / 2) * (η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) := by linarith [hsqrt1, hyoung]
        linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 720),
          show (5 : ℝ) * (4 * (6 : ℝ) ^ 2) = 720 by norm_num]
    _ = 720 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f₀ xBar₀) r₀ x₀ -
          compMinVal (f₀ xBar₀) r₀) + 2160 * (η * σ ^ 2) + 6840 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
        ring

/-- **Theorem 15 (`thm:hpbound2dec`)** for arbitrary `ℱ 0`-measurable initial states `x 0`
(without assuming `ℱ 0 = ⊥`) and explicit absolute constant `c = 27552`: returns both the
bad-event upper bound `P.real {...} ≤ δ` and the good-event lower bound `1 - δ ≤ P.real {...}`. -/
theorem high_prob_func_gap_dec_random_init {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {g x xhat xBar z : ℕ → Ω → H} {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hη : η ≤ 1 / (2 * L))
    (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (xBar s))
    (hz_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i < t, ∀ s : ℝ, 0 ≤ s →
      s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ i < t, P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0)
    (hnoise_tail : ∀ i < t, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ
    let rhs : Ω → ℝ := fun ω ↦ 27552 * ((1 - μHat * η / 2) ^ t *
      (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) +
      η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / δ)
    P.real {ω | rhs ω < TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀} ≤ δ ∧
      1 - δ ≤ P.real {ω | TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀ ≤ rhs ω} := by
  intro μHat rhs
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hη_pos := (hrun ω₀).isPSGRun.pos_step 0
  have hμ := (hf ω₀ 0 0).pos_mu; have hL := (hf ω₀ 0 0).pos_L; have hμL := (hf ω₀ 0 0).mu_le_L
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  have hμBar : 0 < μ - γ := by linarith
  let ρHat := μHat * η / (2 - μ * η)
  obtain ⟨_, hρ_pos, _, h1ρ_nn, hρ_ge⟩ :=
    rhoHat_props hμ hL hμL hμHat (by dsimp only [μHat]; linarith) hη_pos hη
  have h1ρ_pow_le : (1 - ρHat) ^ t ≤ (1 - μHat * η / 2) ^ t :=
    pow_le_pow_left₀ h1ρ_nn (sub_le_sub_left hρ_ge 1) t
  have hδ2 : δ / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / δ) := one_le_log_exp_one_div hδ
  have hlog2_le : Real.log (Real.exp 1 / (δ / 2)) ≤ 2 * Real.log (Real.exp 1 / δ) := by
    rw [show Real.exp 1 / (δ / 2) = 2 * Real.exp 1 / δ by ring]
    exact log_two_mul_exp_one_div_le hδ
  have hlog8_le : Real.log (4 * Real.exp 1 / (δ / 2)) ≤ 4 * Real.log (Real.exp 1 / δ) := by
    rw [show 4 * Real.exp 1 / (δ / 2) = 8 * Real.exp 1 / δ by ring]
    exact log_eight_mul_exp_one_div_le hδ
  let B₁ : Set Ω := {ω | (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
      compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) +
    (η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
      5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t
        (‖x 0 ω - xBar 0 ω‖ ^ 2))) * Real.log (4 * Real.exp 1 / (δ / 2)) <
    TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) - compMinVal (f ω t (xBar t ω)) r₀}
  have hB₁ : P.real B₁ ≤ δ / 2 :=
    (high_prob_func_gap_precise_random_init (t := t) hf hr hγ0 hγ hγlip hxBar hrun
      hx0_dom hη hx_meas hxBar_meas hz_meas hz_eq hΔ hσ hbdd hdrift hnoise_ce hnoise_tail hδ2).1
  let B₂ : Set Ω := {ω | (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
      compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) >
    3 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) +
      (80 * ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / (δ / 2))}
  have hB₂ : P.real B₂ ≤ δ / 2 := by
    cases t with
    | zero =>
        rw [show B₂ = ∅ by
          ext ω; simp only [B₂, gt_iff_lt, Set.mem_empty_iff_false, iff_false, not_lt, pow_zero,
            one_mul, Set.mem_ofPred_eq]
          have hinit0 := initial_func_gap_le (hf ω) hr hγ0 hγ (hγlip ω) (hx0_dom ω)
            (isGradDriftBdd_self (gradf ω) 0)
          dsimp only at hinit0
          rw [← hxBar 0 ω, gradDrift_self, zero_pow two_ne_zero, mul_zero, add_zero] at hinit0
          have hlog2_nn : 0 ≤ (80 * ΔBar ^ 2 / (μHat * η ^ 2)) *
              Real.log (Real.exp 1 / (δ / 2)) :=
            mul_nonneg (by positivity) (zero_le_one.trans (one_le_log_exp_one_div hδ2))
          linarith [hinit0], measureReal_empty]
        exact hδ2.1.le
    | succ n =>
        let W := (μHat * ΔBar * ((n + 1 : ℕ) : ℝ)) ^ 2
        have hW_pos : 0 < W := by positivity
        have hmgf := hdrift 0 (Nat.succ_pos n) W⁻¹ (inv_pos.2 hW_pos).le
          (by dsimp only [W, μHat]; simp only [Nat.cast_zero, sub_zero]; exact le_rfl)
        rw [Nat.cast_zero, sub_zero, show (μHat * ΔBar * ((n + 1 : ℕ) : ℝ)) ^ 2 = W from rfl,
          inv_mul_cancel₀ hW_pos.ne'] at hmgf
        have htail := (prob_le_of_exp_mgf_le hW_pos hmgf hδ2).1
        refine (measureReal_mono fun ω hω ↦ ?_).trans htail
        simp only [B₂, gt_iff_lt, Set.mem_ofPred_eq] at hω ⊢
        have hinit := initial_func_gap_le (hf ω) hr hγ0 hγ (hγlip ω) (hx0_dom ω)
          (hbdd ω 0 (Nat.succ_pos n))
        dsimp only at hinit; rw [← hxBar 0 ω, ← hxBar (n + 1) ω] at hinit
        have h5_le : 5 / (μ - γ) ≤ 5 / μHat :=
          div_le_div_of_nonneg_left (by norm_num) hμHat (by dsimp only [μHat]; linarith)
        have hm1 := mul_le_mul_of_nonneg_left
          (hinit.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right h5_le (sq_nonneg (gradDrift (gradf ω) 0 (n + 1))))))
          (pow_nonneg h1ρ_nn (n + 1))
        have h1ρ_exp : (1 - ρHat) ^ (n + 1) ≤ Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) := by
          have h1 := pow_le_pow_left₀ h1ρ_nn (sub_le_sub_left hρ_ge 1) (n + 1)
          have h2 : (1 - μHat * η / 2) ^ (n + 1) ≤
              Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) := by
            simpa only [← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) * (-(μHat * η / 2)) =
              -μHat * η * ((n + 1 : ℕ) : ℝ) / 2 by ring] using pow_le_pow_left₀
                (h1ρ_nn.trans (sub_le_sub_left hρ_ge 1))
                (by linarith [Real.add_one_le_exp (-(μHat * η / 2))] :
                  1 - μHat * η / 2 ≤ Real.exp (-(μHat * η / 2))) (n + 1)
          exact h1.trans h2
        have hcoef : (1 - ρHat) ^ (n + 1) * (5 / μHat) * (W * Real.log (Real.exp 1 / (δ / 2))) ≤
            (80 * ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / (δ / 2)) := by
          have hexp_le := exp_neg_mul_sq_le hμHat hη_pos (Nat.cast_nonneg (n + 1))
          have hlog_nn := zero_le_one.trans (one_le_log_exp_one_div hδ2)
          have hdiv_eq : Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) * (5 / μHat) * W =
              5 * (Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) * μHat *
                ((n + 1 : ℕ) : ℝ) ^ 2) * ΔBar ^ 2 := by
            dsimp only [W]; field_simp [hμHat.ne']
          have h5_le80 : Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) * (5 / μHat) * W ≤
              80 * ΔBar ^ 2 / (μHat * η ^ 2) := by
            rw [hdiv_eq]
            refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
              (by norm_num)) (sq_nonneg ΔBar)).trans_eq (by ring)
          have h1 := mul_le_mul_of_nonneg_right h1ρ_exp
            (mul_nonneg (by positivity : 0 ≤ 5 / μHat) (mul_nonneg hW_pos.le hlog_nn))
          calc (1 - ρHat) ^ (n + 1) * (5 / μHat) * (W * Real.log (Real.exp 1 / (δ / 2)))
              = (1 - ρHat) ^ (n + 1) *
                  (5 / μHat * (W * Real.log (Real.exp 1 / (δ / 2)))) := by ring
            _ ≤ Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) *
                  (5 / μHat * (W * Real.log (Real.exp 1 / (δ / 2)))) := h1
            _ = (Real.exp (-μHat * η * ((n + 1 : ℕ) : ℝ) / 2) * (5 / μHat) * W) *
                  Real.log (Real.exp 1 / (δ / 2)) := by ring
            _ ≤ (80 * ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / (δ / 2)) :=
                  mul_le_mul_of_nonneg_right h5_le80 hlog_nn
        have hlt_mul : (1 - ρHat) ^ (n + 1) * (5 / μHat) * (W * Real.log (Real.exp 1 / (δ / 2))) <
            (1 - ρHat) ^ (n + 1) * (5 / μHat) * gradDrift (gradf ω) 0 (n + 1) ^ 2 := by
          have h3_assoc : (1 - ρHat) ^ (n + 1) * (3 * (TauCeti.compositeObj (f ω 0 (xBar 0 ω))
                r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) +
              (5 / μHat) * gradDrift (gradf ω) 0 (n + 1) ^ 2) =
            3 * (1 - ρHat) ^ (n + 1) * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀) +
            (1 - ρHat) ^ (n + 1) * (5 / μHat) * gradDrift (gradf ω) 0 (n + 1) ^ 2 := by ring
          linarith only [hm1, hω, hcoef, h3_assoc]
        have h1ρ_strict : 0 < (1 - ρHat) ^ (n + 1) :=
          pow_pos (by linarith [self_regulation_coeff_bounds hμ hL hμL hγ0 hγ hη_pos hη 0 (n + 1)
            |>.2.1]) _
        exact (lt_of_mul_lt_mul_left hlt_mul (mul_nonneg h1ρ_strict.le (by positivity))).le
  have hsub : {ω | rhs ω < TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀} ⊆ B₁ ∪ B₂ := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    dsimp only [B₁, B₂] at h1 h2
    rw [Set.mem_ofPred_eq, not_lt] at h1 h2
    have hrmk := five_mul_rhoHat_mul_sqrt_eight_noiseMartingaleBeta_six_le (hf ω 0) hr hγ0 hγ
      (hγlip ω 0) (hx0_dom ω) hμL hη_pos hη hΔ hσ t
    dsimp only at hrmk; rw [← hxBar 0 ω] at hrmk
    have hgap0_nn : 0 ≤ TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀ := by
      have hxBar0 : xBar 0 ω = compMinimizer (f ω 0 (xBar 0 ω)) r₀ := by
        rw [hxBar 0 ω]; exact eqPoint_eq_compMinimizer (hf ω 0) hr hγ0 (by linarith) (hγlip ω 0)
      rw [hxBar0]; exact sub_nonneg.2 (compMinVal_le_compositeObj (hf ω 0 _) hr (hx0_dom ω))
    have hlog8_nn : 0 ≤ Real.log (4 * Real.exp 1 / (δ / 2)) := by
      rw [show 4 * Real.exp 1 / (δ / 2) = Real.exp 1 / (δ / 8) by ring]
      exact zero_le_one.trans (one_le_log_exp_one_div ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    have hinner : η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
          5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t
            (‖x 0 ω - xBar 0 ω‖ ^ 2)) ≤
        720 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) +
          2196 * (η * σ ^ 2) + 6848 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
      have hrmk' : 5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t
            (‖x 0 ω - xBar 0 ω‖ ^ 2)) ≤
          720 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) +
          2160 * (η * σ ^ 2) + 6840 * (ΔBar ^ 2 / (μHat * η ^ 2)) := by
        dsimp only [μHat, ρHat]; exact hrmk
      linarith only [hrmk', show η * (6 * σ) ^ 2 = 36 * (η * σ ^ 2) by ring,
        show 8 * ΔBar ^ 2 / (μHat * η ^ 2) = 8 * (ΔBar ^ 2 / (μHat * η ^ 2)) by ring]
    have hmul8 := mul_le_mul hinner hlog8_le hlog8_nn (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hlog2_le
      (by positivity : 0 ≤ 80 * ΔBar ^ 2 / (μHat * η ^ 2))
    have hcomb1 : TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
          compMinVal (f ω t (xBar t ω)) r₀ ≤
        (3 + 4 * 720 * Real.log (Real.exp 1 / δ)) * ((1 - ρHat) ^ t *
            (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀)) +
          (8784 * (η * σ ^ 2) + 27552 * (ΔBar ^ 2 / (μHat * η ^ 2))) *
            Real.log (Real.exp 1 / δ) := by
      calc TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
            compMinVal (f ω t (xBar t ω)) r₀
          ≤ (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) -
              compMinVal (f ω t (xBar t ω)) r₀ + (μHat / 4) * ‖x 0 ω - xBar t ω‖ ^ 2) +
            (η * (6 * σ) ^ 2 + 8 * ΔBar ^ 2 / (μHat * η ^ 2) +
              5 * ρHat * Real.sqrt (8 * noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t
                (‖x 0 ω - xBar 0 ω‖ ^ 2))) * Real.log (4 * Real.exp 1 / (δ / 2)) := h1
        _ ≤ (3 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀) +
              (80 * ΔBar ^ 2 / (μHat * η ^ 2)) * (2 * Real.log (Real.exp 1 / δ))) +
            (720 * (1 - ρHat) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀) + 2196 * (η * σ ^ 2) +
              6848 * (ΔBar ^ 2 / (μHat * η ^ 2))) * (4 * Real.log (Real.exp 1 / δ)) :=
            add_le_add (h2.trans (add_le_add le_rfl hmul2)) hmul8
        _ = (3 + 4 * 720 * Real.log (Real.exp 1 / δ)) * ((1 - ρHat) ^ t *
              (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀)) +
            (8784 * (η * σ ^ 2) + 27552 * (ΔBar ^ 2 / (μHat * η ^ 2))) *
              Real.log (Real.exp 1 / δ) := by ring
    have hinit_log : 3 + 4 * 720 * Real.log (Real.exp 1 / δ) ≤
        27552 * Real.log (Real.exp 1 / δ) := by linarith only [hlog_ge1]
    have hterm_init := mul_le_mul_of_nonneg_right hinit_log
      (mul_nonneg (pow_nonneg h1ρ_nn t) hgap0_nn)
    have hpow_le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1ρ_pow_le hgap0_nn)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27552) (zero_le_one.trans hlog_ge1))
    have hnoise_le : 8784 * (η * σ ^ 2) ≤ 27552 * (η * σ ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hη_pos.le (sq_nonneg σ))
    have hnoise_log : (8784 * (η * σ ^ 2) + 27552 * (ΔBar ^ 2 / (μHat * η ^ 2))) *
          Real.log (Real.exp 1 / δ) ≤
        27552 * (η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / δ) := by
      have h1 := mul_le_mul_of_nonneg_right
        (add_le_add hnoise_le (le_refl (27552 * (ΔBar ^ 2 / (μHat * η ^ 2)))))
        (zero_le_one.trans hlog_ge1)
      simpa only [mul_add] using h1
    simp only [Set.mem_ofPred_eq] at hω
    have hle_rhs : TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀ ≤ rhs ω := by
      dsimp only [rhs]
      calc TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
            compMinVal (f ω t (xBar t ω)) r₀
          ≤ (3 + 4 * 720 * Real.log (Real.exp 1 / δ)) * ((1 - ρHat) ^ t *
              (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀)) +
            (8784 * (η * σ ^ 2) + 27552 * (ΔBar ^ 2 / (μHat * η ^ 2))) *
              Real.log (Real.exp 1 / δ) := hcomb1
        _ ≤ 27552 * Real.log (Real.exp 1 / δ) *
              ((1 - μHat * η / 2) ^ t * (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀)) +
            27552 * (η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) *
              Real.log (Real.exp 1 / δ) := add_le_add (hterm_init.trans hpow_le) hnoise_log
        _ = 27552 * ((1 - μHat * η / 2) ^ t *
              (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀) +
              η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / δ) := by ring
    exact (not_le.2 hω) hle_rhs
  refine prob_compl_gt_and_le_ge ?_
  exact ((measureReal_mono hsub).trans (measureReal_union_le B₁ B₂)).trans (by linarith [hB₁, hB₂])

/-- **Shifted high-probability equilibrium function gap** over any epoch window `[t₀, t₀ + m)`
with constant step size `η₀ ≤ 1 / (2 * L)`, arbitrary `ℱ t₀`-measurable initial state `x₀'`, and
explicit absolute constant `c = 27552`. -/
theorem high_prob_func_gap_dec_shift {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η₀ : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {g x xhat xBar z : ℕ → Ω → H} {t₀ m : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η₀)
      (fun s ↦ g s ω) (fun s ↦ x s ω) (fun s ↦ xhat s ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hη : η₀ ≤ 1 / (2 * L))
    (hx_meas : ∀ s ≤ m, StronglyMeasurable[ℱ (t₀ + s)] (x s))
    (hxBar_meas : ∀ s ≤ m, StronglyMeasurable[ℱ (t₀ + s)] (xBar (t₀ + s)))
    (hz_meas : ∀ s < m, StronglyMeasurable[ℱ (t₀ + s + 1)] (z s))
    (hz_eq : ∀ s < m, ∀ ω, z s ω = gradf ω (t₀ + s) (x s ω) (x s ω) - g s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hbdd : ∀ (ω : Ω) (i t : ℕ), i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s →
      s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ s < m, P[z s | futSigma mΩ ℱ xBar (t₀ + s) (t₀ + m)] =ᵐ[P] 0)
    (hnoise_tail : ∀ s < m, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z s ω‖}.indicator (fun _ ↦ (1 : ℝ)) |
          futSigma mΩ ℱ xBar (t₀ + s) (t₀ + m)] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ
    let rhs : Ω → ℝ := fun ω ↦ 27552 * ((1 - μHat * η₀ / 2) ^ m *
      (TauCeti.compositeObj (f ω t₀ (xBar t₀ ω)) r₀ (x 0 ω) -
        compMinVal (f ω t₀ (xBar t₀ ω)) r₀) +
      η₀ * σ ^ 2 + ΔBar ^ 2 / (μHat * η₀ ^ 2)) * Real.log (Real.exp 1 / δ)
    P.real {ω | rhs ω < TauCeti.compositeObj (f ω (t₀ + m) (xBar (t₀ + m) ω)) r₀ (xhat m ω) -
        compMinVal (f ω (t₀ + m) (xBar (t₀ + m) ω)) r₀} ≤ δ ∧
      1 - δ ≤ P.real {ω |
        TauCeti.compositeObj (f ω (t₀ + m) (xBar (t₀ + m) ω)) r₀ (xhat m ω) -
          compMinVal (f ω (t₀ + m) (xBar (t₀ + m) ω)) r₀ ≤ rhs ω} := by
  have h0 := high_prob_func_gap_dec_random_init (ℱ := shiftFiltration ℱ t₀)
    (f := fun ω s ↦ f ω (t₀ + s)) (gradf := fun ω s ↦ gradf ω (t₀ + s))
    (xBar := fun s ↦ xBar (t₀ + s)) (t := m)
    (fun ω s y ↦ hf ω (t₀ + s) y) hr hγ0 hγ (fun ω s x' y u ↦ hγlip ω (t₀ + s) x' y u)
    (fun s ω ↦ hxBar (t₀ + s) ω) hrun hx0_dom hη hx_meas hxBar_meas
    (fun s hs ↦ by
      change StronglyMeasurable[ℱ (t₀ + (s + 1))] (z s)
      rw [← Nat.add_assoc]; exact hz_meas s hs)
    hz_eq hΔ hσ (fun ω i him ↦ hbdd ω (t₀ + i) (t₀ + m) (Nat.add_lt_add_left him t₀))
    (fun i him s hs0 hs1 ↦ by
      have hcast : ((t₀ + m : ℕ) : ℝ) - ((t₀ + i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
        push_cast; ring
      have hgd : ∀ ω, gradDrift (fun s ↦ gradf ω (t₀ + s)) i m =
          gradDrift (gradf ω) (t₀ + i) (t₀ + m) := fun ω ↦ by simp only [gradDrift_def]
      have hb := hdrift (t₀ + i) (t₀ + m) (Nat.add_lt_add_left him t₀) s hs0 (by rwa [hcast])
      simpa only [hgd, hcast] using hb)
    hnoise_ce hnoise_tail hδ
  simpa only [Nat.add_zero] using h0

/-- **Theorem 15 (`thm:hpbound2dec`, explicit constant `c = 27552`)**: under `IsStochasticFramework`
and `HasFuncGapSubgaussian` with static regularizer `r₀`, `0 ≤ γ < μ / 2`, and constant step size
`η ≤ 1 / (2 * L)`, for every `t : ℕ` and `δ ∈ (0, 1]`, the consolidated equilibrium function gap
bound holds with probability at least `1 - δ`. -/
theorem high_prob_func_gap_dec_explicit {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {g x xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω)
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ
    1 - δ ≤ P.real {ω |
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) - compMinVal (f ω t (xBar t ω)) r₀ ≤
        27552 * ((1 - μHat * η / 2) ^ t *
          (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) +
          η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / δ)} :=
  (high_prob_func_gap_dec_random_init (t := t) hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hη
    (fun s _ ↦ hsf.stronglyMeasurable_x s) (fun s _ ↦ hsf.stronglyMeasurable_xBar s)
    (fun s _ ↦ hsf.isMartingaleDifference.stronglyMeasurable_succ s) (fun s _ ω ↦ hz_eq s ω)
    hgap.2.1 hgap.2.2.1 (fun ω i hit ↦ hgap.2.2.2.1 ω i t hit)
    (fun i hit ↦ hgap.2.2.2.2.1 i t hit) (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.1)
    (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.2) hδ).2

universe u v

/-- **Theorem 15 (Function gap with high probability, `thm:hpbound2dec`)**: there exists an
absolute constant `c > 0` (`c = 27552`) independent of all spaces, measures, and problem parameters
such that under `IsStochasticFramework` and `HasFuncGapSubgaussian` with constant step size
`η ≤ 1 / (2 * L)`, for every `t : ℕ` and `δ ∈ (0, 1)`,
`ψ_t(xhat_t) - ψ_t⋆ ≤ c * ((1 - μHat * η / 2)^t * (ψ_0(x_0) - ψ_0⋆) + η * σ^2 +
ΔBar^2 / (μHat * η^2)) * log (e / δ)` holds with probability at least `1 - δ`. -/
theorem high_prob_func_gap_dec :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {g x xhat xBar z : ℕ → Ω → H},
        (∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) →
        InGamma0 r₀ → 0 ≤ γ → γ < μ / 2 →
        (∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖) →
        (∀ k ω, xBar k ω = eqPoint (f ω k) r₀) →
        (∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
          (fun k ↦ g k ω) (fun k ↦ x k ω) (fun k ↦ xhat k ω)) →
        (∀ ω, r₀ (x 0 ω) ≠ ⊤) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω) →
        HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          let μHat := μ - 2 * γ
          1 - δ ≤ P.real {ω |
            TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
              compMinVal (f ω t (xBar t ω)) r₀ ≤
            c * ((1 - μHat * η / 2) ^ t *
              (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
                compMinVal (f ω 0 (xBar 0 ω)) r₀) +
              η * σ ^ 2 + ΔBar ^ 2 / (μHat * η ^ 2)) * Real.log (Real.exp 1 / δ)} := by
  refine ⟨27552, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ μ L γ ΔBar σ η f gradf r₀ g x xhat xBar z
    hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hsf hz_eq hgap hη t δ hδ
  exact high_prob_func_gap_dec_explicit hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hsf hz_eq hgap hη
    t ⟨hδ.1, hδ.2.le⟩

end ConsolidatedHighProbGap

end Papers.arxiv_2108_07356

end
