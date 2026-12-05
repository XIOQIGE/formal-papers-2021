module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Bagherinejad1, S. Mohammad
   Razavizadeh, "Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO
   Networks", arXiv:2104.01856 (v1), https://arxiv.org/abs/2104.01856, DOI:
   https://doi.org/10.1049/cmu2.12190. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01856.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Upper Bound on Common Active Resolvable Path Probability (Remark 1 and Appendix A)

Formalizes the probabilistic upper bound from Remark 1 and Appendix A of Bagherinejad and
Razavizadeh (`arXiv:2104.01856v1`):

- Active resolvable path (RP) set overlap implies angular-span overlap
  (`exists_subset_nonempty_iInter_rp_imp_exists_subset_nonempty_iInter_span`).
- One-dimensional Helly equivalence for closed angular spans
  (`nonempty_iInter_angularSpan_iff_pairwise_dist_le`).
- Exact pairwise angular-span overlap probability for i.i.d. uniform average incident angles
  (`prob_abs_sub_le_uniformMeasure`, `prob_pairwise_angle_dist_le`).
- Simultaneous angular-span overlap upper bound for `g` i.i.d. uniform average incident angles
  via order-statistics decomposition and Bernoulli's inequality
  (`prob_all_pairwise_angle_dist_le`).
- Main probability upper bound `remark1_common_active_rp_prob_bound`.
- Explicit three-user counterexample `errata_appendixA_pair_events_not_indep` showing that pairwise
  angle-proximity events sharing a user are not independent (`7 / 12 ≠ 9 / 16`).

## Main declarations

- `Papers.arxiv_2104_01856.nonempty_iInter_angularSpan_iff_pairwise_dist_le`
- `Papers.arxiv_2104_01856.prob_pairwise_angle_dist_le`
- `Papers.arxiv_2104_01856.prob_all_pairwise_angle_dist_le`
- `Papers.arxiv_2104_01856.remark1_common_active_rp_prob_bound`
- `Papers.arxiv_2104_01856.errata_appendixA_pair_events_not_indep`

## Source correspondence

- `main.tex` (`arXiv:2104.01856v1`), Section III-A
  and Appendix A.
-/

public section

namespace Papers.arxiv_2104_01856

open MeasureTheory ProbabilityTheory

/-! ### Deterministic Geometry of Active RP Sets and Angular Spans -/

/-- If a `g`-element subset of terminals shares a common active resolvable path index, then their
closed angular spans have nonempty intersection. -/
theorem exists_subset_nonempty_iInter_rp_imp_exists_subset_nonempty_iInter_span
    {M K g : ℕ} {θBar : Fin K → ℝ} {Δ : ℝ}
    (h : ∃ S : Finset (Fin K), S.card = g ∧
      (⋂ k ∈ S, (activeRPSet M (θBar k) Δ : Set (Fin M))).Nonempty) :
    ∃ S : Finset (Fin K), S.card = g ∧
      (⋂ k ∈ S, angularSpan (θBar k) Δ).Nonempty := by
  rcases h with ⟨S, hcard, i, hi⟩
  refine ⟨S, hcard, sampledAngle M i, ?_⟩
  rw [Set.mem_iInter₂] at hi ⊢
  intro k hk
  exact mem_activeRPSet_iff.mp (Finset.mem_coe.mp (hi k hk))

/-- One-dimensional Helly property for closed angular spans: a nonempty finite family of closed
intervals `[θ̄_k - Δ / 2, θ̄_k + Δ / 2]` has nonempty intersection if and only if all pairwise
distances `|θ̄_i - θ̄_j|` are at most `Δ`. -/
theorem nonempty_iInter_angularSpan_iff_pairwise_dist_le
    {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {θBar : ι → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (⋂ k ∈ S, angularSpan (θBar k) Δ).Nonempty ↔
      ∀ i ∈ S, ∀ j ∈ S, |θBar i - θBar j| ≤ Δ := by
  have _ := hΔ
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    rw [Set.mem_iInter₂] at hx
    have hxi := mem_angularSpan_iff.mp (hx i hi)
    have hxj := mem_angularSpan_iff.mp (hx j hj)
    rw [abs_le]
    constructor <;> linarith
  · intro hpw
    refine ⟨S.sup' hS (fun k ↦ θBar k - Δ / 2), ?_⟩
    rw [Set.mem_iInter₂]
    intro k hk
    rw [mem_angularSpan_iff]
    refine ⟨Finset.le_sup' (fun j ↦ θBar j - Δ / 2) hk, ?_⟩
    rw [Finset.sup'_le_iff]
    intro i hi
    have hij := (abs_le.mp (hpw i hi k hk)).2
    linarith

/-! ### Measure-Theoretic Helpers for Uniform Incident Angles -/

private lemma hasLaw_prod {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {μX : Measure 𝒳} {μY : Measure 𝒴}
    (hX : HasLaw X μX P) (hY : HasLaw Y μY P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
  { aemeasurable := hX.aemeasurable.prodMk hY.aemeasurable
    map_eq := by
      have hmap :=
        (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
      rw [hmap, hX.map_eq, hY.map_eq] }

private lemma uniformMeasure_Icc {a b u v : ℝ} :
    TauCeti.Probability.uniformMeasure a b (Set.Icc u v) =
      (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (min b v - max a u) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hset : Set.Icc u v ∩ Set.Ioc a b = Set.Icc (max a u) (min b v) \ {a} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_sdiff,
      Set.mem_singleton_iff, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h3.le, h1⟩, ⟨h4, h2⟩⟩, ne_of_gt h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hne⟩
      exact ⟨⟨h2, h4⟩, lt_of_le_of_ne h1 (Ne.symm hne), h3⟩
  rw [hset, measure_sdiff_null (by simp), Real.volume_Icc]

private lemma uniformMeasure_Icc_of_le {a b u v : ℝ} (hab : a < b) :
    TauCeti.Probability.uniformMeasure a b (Set.Icc u v) =
      ENNReal.ofReal ((min b v - max a u) / (b - a)) := by
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab.le
  rw [uniformMeasure_Icc, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hba0),
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab)]

private lemma uniformMeasure_singleton_eq_zero {a b t : ℝ} :
    TauCeti.Probability.uniformMeasure a b {t} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({t} : Set ℝ) ∩ Set.Ioc a b ⊆ {t} := Set.inter_subset_left
  have hvol : volume (({t} : Set ℝ) ∩ Set.Ioc a b) = 0 :=
    measure_mono_null hsub Real.volume_singleton
  simp [hvol]

private lemma integral_min_sub_left {a b Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ b - a) :
    (∫ x in a..b, min (x - a) Δ) = Δ ^ 2 / 2 + (b - (a + Δ)) * Δ := by
  have hc1 : a ≤ a + Δ := by linarith
  have hc2 : a + Δ ≤ b := by linarith
  have hcont : Continuous (fun x : ℝ ↦ min (x - a) Δ) :=
    (continuous_id.sub continuous_const).min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a (a + Δ)) (hcont.intervalIntegrable (a + Δ) b)]
  have h1 : (∫ x in a..(a + Δ), min (x - a) Δ) = ∫ x in a..(a + Δ), (x - a) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    dsimp only
    exact min_eq_left (by linarith [hx.1, hx.2])
  have h2 : (∫ x in (a + Δ)..b, min (x - a) Δ) = ∫ _ in (a + Δ)..b, Δ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc2] at hx
    dsimp only
    exact min_eq_right (by linarith [hx.1, hx.2])
  rw [h1, h2, intervalIntegral.integral_comp_sub_right (fun u ↦ u) a, sub_self,
    add_sub_cancel_left, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_min_sub_right {a b Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ b - a) :
    (∫ x in a..b, min (b - x) Δ) = ((b - Δ) - a) * Δ + Δ ^ 2 / 2 := by
  have hc1 : a ≤ b - Δ := by linarith
  have hc2 : b - Δ ≤ b := by linarith
  have hcont : Continuous (fun x : ℝ ↦ min (b - x) Δ) :=
    (continuous_const.sub continuous_id).min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a (b - Δ)) (hcont.intervalIntegrable (b - Δ) b)]
  have h1 : (∫ x in a..(b - Δ), min (b - x) Δ) = ∫ _ in a..(b - Δ), Δ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    dsimp only
    exact min_eq_right (by linarith [hx.1, hx.2])
  have h2 : (∫ x in (b - Δ)..b, min (b - x) Δ) = ∫ x in (b - Δ)..b, (b - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc2] at hx
    dsimp only
    exact min_eq_left (by linarith [hx.1, hx.2])
  rw [h1, h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u) b, sub_self, sub_sub_cancel, integral_id]
  ring

private lemma pi_uniformMeasure_hasLaw_eval {m : ℕ} {a b : ℝ} (hab : a < b) (i : Fin m) :
    HasLaw (fun x : Fin m → ℝ ↦ x i) (TauCeti.Probability.uniformMeasure a b)
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure a b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  exact { aemeasurable := (measurable_pi_apply i).aemeasurable
          map_eq := (measurePreserving_eval
            (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure a b) i).map_eq }

private lemma pi_uniformMeasure_iIndepFun_eval {m : ℕ} {a b : ℝ} (hab : a < b) :
    iIndepFun (fun i (x : Fin m → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure a b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let Pπ := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure a b
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply i).aemeasurable]
  have hmap : Pπ.map (fun x i ↦ x i) = Pπ := Measure.map_id
  rw [hmap]
  simp only [(pi_uniformMeasure_hasLaw_eval hab _).map_eq]
  rfl

/-! ### Pairwise Angular-Span Overlap Probability -/

/-- For two independent random variables distributed uniformly on `[a, b]` with `0 ≤ Δ ≤ b - a`,
the probability that their distance is at most `Δ` equals `1 - ((b - a - Δ) / (b - a)) ^ 2`. -/
theorem prob_abs_sub_le_uniformMeasure {a b Δ : ℝ} (hab : a < b) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ b - a) :
    ((TauCeti.Probability.uniformMeasure a b).prod (TauCeti.Probability.uniformMeasure a b))
      {p : ℝ × ℝ | |p.1 - p.2| ≤ Δ} = ENNReal.ofReal (1 - ((b - a - Δ) / (b - a)) ^ 2) := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ Δ}
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  rw [Measure.prod_apply hS]
  let f : ℝ → ℝ := fun x ↦ (min (b - x) Δ + min (x - a) Δ) / (b - a)
  have hf_cont : Continuous f :=
    (((continuous_const.sub continuous_id).min continuous_const).add
      ((continuous_id.sub continuous_const).min continuous_const)).div_const (b - a)
  have hf_int : Integrable f μ :=
    TauCeti.Probability.integrable_uniformMeasure hf_cont.integrableOn_Ioc
  have hf_nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact div_nonneg
      (add_nonneg (le_min (sub_nonneg.mpr hx.2) hΔ0) (le_min (sub_nonneg.mpr hx.1.le) hΔ0))
      (sub_nonneg.mpr hab.le)
  have hae : ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' S) = ENNReal.ofReal (f x) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    have hpre : Prod.mk x ⁻¹' S = Set.Icc (x - Δ) (x + Δ) := by
      ext y
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    have hdiff : min b (x + Δ) - max a (x - Δ) = min (b - x) Δ + min (x - a) Δ := by
      have hmin : min b (x + Δ) = x + min (b - x) Δ := by
        cases le_total (b - x) Δ with
        | inl hbx => rw [min_eq_left (by linarith), min_eq_left hbx]; ring
        | inr hbx => rw [min_eq_right (by linarith), min_eq_right hbx]
      have hmax : max a (x - Δ) = x - min (x - a) Δ := by
        cases le_total (x - a) Δ with
        | inl hxa => rw [max_eq_left (by linarith), min_eq_left hxa]; ring
        | inr hxa => rw [max_eq_right (by linarith), min_eq_right hxa]
      rw [hmin, hmax]
      ring
    rw [hpre, uniformMeasure_Icc_of_le hab, hdiff]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hint_div : (∫ x in a..b, f x) =
      ((∫ x in a..b, min (b - x) Δ) + (∫ x in a..b, min (x - a) Δ)) / (b - a) := by
    simp only [f, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact intervalIntegral.integral_add
      (((continuous_const.sub continuous_id).min continuous_const).intervalIntegrable a b)
      (((continuous_id.sub continuous_const).min continuous_const).intervalIntegrable a b)
  rw [hint_div, integral_min_sub_right hΔ0 hΔ1, integral_min_sub_left hΔ0 hΔ1]
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

/-- For two independent incident angles distributed uniformly on `[-π / 2 + Δ / 2, π / 2 - Δ / 2]`
with `0 < Δ ≤ π / 2`, the probability that `|θ₁ - θ₂| ≤ Δ` is `1 - ((π - 2 * Δ) / (π - Δ)) ^ 2`. -/
theorem prob_pairwise_angle_dist_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ Real.pi / 2)
    {θ₁ θ₂ : Ω₀ → ℝ}
    (h₁ : HasLaw θ₁
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 2) + Δ / 2) (Real.pi / 2 - Δ / 2)) P)
    (h₂ : HasLaw θ₂
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 2) + Δ / 2) (Real.pi / 2 - Δ / 2)) P)
    (hind : IndepFun θ₁ θ₂ P) :
    P.real {ω | |θ₁ ω - θ₂ ω| ≤ Δ} = 1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2 := by
  let a := -(Real.pi / 2) + Δ / 2
  let b := Real.pi / 2 - Δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hΔle : Δ ≤ b - a := by dsimp [a, b]; linarith
  have hjoint := hasLaw_prod h₁ h₂ hind
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ Δ} :=
    measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  rw [hjoint.measureReal_eq hmeas, measureReal_def,
    prob_abs_sub_le_uniformMeasure hab hΔ0.le hΔle]
  have hnonneg : 0 ≤ 1 - ((b - a - Δ) / (b - a)) ^ 2 := by
    have hratio : (b - a - Δ) / (b - a) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
    have hratio0 : 0 ≤ (b - a - Δ) / (b - a) :=
      div_nonneg (sub_nonneg.mpr hΔle) (sub_nonneg.mpr hab.le)
    nlinarith
  rw [ENNReal.toReal_ofReal hnonneg]
  have hba : b - a = Real.pi - Δ := by dsimp [a, b]; ring
  have hbad : b - a - Δ = Real.pi - 2 * Δ := by dsimp [a, b]; ring
  rw [hbad, hba]

/-! ### Simultaneous Overlap Probability for `g` Users and Bernoulli Upper Bound -/

private lemma integral_pow_sub_left {a b Δ : ℝ} (n : ℕ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ b - a) :
    (∫ t in a..b, (min (b - t) Δ / (b - a)) ^ n) =
      ((b - Δ) - a) * (Δ / (b - a)) ^ n +
        (Δ / (b - a)) ^ n * (Δ / ((n : ℝ) + 1)) := by
  have hc1 : a ≤ b - Δ := by linarith
  have hc2 : b - Δ ≤ b := by linarith
  have hcont : Continuous (fun t : ℝ ↦ (min (b - t) Δ / (b - a)) ^ n) :=
    (((continuous_const.sub continuous_id).min continuous_const).div_const (b - a)).pow n
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a (b - Δ)) (hcont.intervalIntegrable (b - Δ) b)]
  have h1 : (∫ t in a..(b - Δ), (min (b - t) Δ / (b - a)) ^ n) =
      ∫ _ in a..(b - Δ), (Δ / (b - a)) ^ n := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc1] at ht
    dsimp only
    rw [min_eq_right (by linarith [ht.1, ht.2])]
  have h2 : (∫ t in (b - Δ)..b, (min (b - t) Δ / (b - a)) ^ n) =
      ∫ t in (b - Δ)..b, (b - t) ^ n * ((b - a)⁻¹) ^ n := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc2] at ht
    dsimp only
    rw [min_eq_left (by linarith [ht.1, ht.2]), div_eq_mul_inv, mul_pow]
  rw [h1, h2, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) b, sub_self, sub_sub_cancel,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  simp only [div_eq_mul_inv, mul_pow, pow_succ]
  ring

private lemma pi_uniformMeasure_coord_eq_zero
    {n : ℕ} {a b : ℝ} (hab : a < b) {k₁ k₂ : Fin (n + 1)} (hne : k₁ ≠ k₂) :
    (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure a b)
      {x : Fin (n + 1) → ℝ | x k₁ = x k₂} = 0 := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let Pπ := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hind := pi_uniformMeasure_iIndepFun_eval (m := n + 1) hab
  have hpair := hasLaw_prod (pi_uniformMeasure_hasLaw_eval hab k₁)
    (pi_uniformMeasure_hasLaw_eval hab k₂) (hind.indepFun hne)
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  change Pπ {x : Fin (n + 1) → ℝ | x k₁ = x k₂} = 0
  rw [hpair.measure_eq hdiag, Measure.prod_apply hdiag]
  simp [uniformMeasure_singleton_eq_zero]

private lemma pi_uniformMeasure_all_pairwise_le
    {n : ℕ} {a b Δ : ℝ} (hab : a < b) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ b - a) :
    (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure a b)
      {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ} ≤
      ENNReal.ofReal ((1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n) := by
  let μ := TauCeti.Probability.uniformMeasure a b
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let Pπ := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let B : Fin (n + 1) → Set (Fin (n + 1) → ℝ) :=
    fun k ↦ {x | ∀ j : Fin (n + 1), x k ≤ x j ∧ x j ≤ x k + Δ}
  have hB_meas : ∀ k : Fin (n + 1), MeasurableSet (B k) := by
    intro k
    have heq : B k = ⋂ j : Fin (n + 1), ({x | x k ≤ x j} ∩ {x | x j ≤ x k + Δ}) := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) ((measurable_pi_apply k).add measurable_const))
  have hsub : {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ} ⊆
      ⋃ k : Fin (n + 1), B k := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    refine Set.mem_iUnion.mpr ⟨k, fun j ↦ ?_⟩
    refine ⟨hk j (Finset.mem_univ j), ?_⟩
    have hjk : x j - x k ≤ Δ := (le_abs_self (x j - x k)).trans (hx j k)
    linarith
  have hdisj : Pairwise (Function.onFun (AEDisjoint Pπ) B) := by
    intro k₁ k₂ hne
    rw [Function.onFun, AEDisjoint]
    refine measure_mono_null ?_ (pi_uniformMeasure_coord_eq_zero hab hne)
    intro x ⟨hx1, hx2⟩
    exact le_antisymm (hx1 k₂).1 (hx2 k₁).1
  have hBk_val : ∀ k : Fin (n + 1), Pπ (B k) =
      ENNReal.ofReal ((b - a)⁻¹ *
        (((b - Δ) - a) * (Δ / (b - a)) ^ n + (Δ / (b - a)) ^ n * (Δ / ((n : ℝ) + 1)))) := by
    intro k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    let Pπ' := Measure.pi fun _ : Fin n ↦ μ
    have hmp : MeasurePreserving e.symm (μ.prod Pπ') Pπ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k).symm
    have hpre : e.symm ⁻¹' B k =
        {p : ℝ × (Fin n → ℝ) | p.2 ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc p.1 (p.1 + Δ))} := by
      ext ⟨t, y⟩
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_Icc]
      rw [k.forall_iff_succAbove]
      have hself : e.symm (t, y) k = t := by
        dsimp [e]
        simp
      have hsucc : ∀ i : Fin n, e.symm (t, y) (k.succAbove i) = y i := by
        intro i
        dsimp [e]
        simp
      simp [hself, hsucc, hΔ0]
    have hpre_meas : MeasurableSet (e.symm ⁻¹' B k) := e.symm.measurable (hB_meas k)
    rw [← hmp.measure_preimage (hB_meas k).nullMeasurableSet, hpre,
      Measure.prod_apply (hpre ▸ hpre_meas)]
    change ∫⁻ t, Pπ' (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc t (t + Δ))) ∂μ = _
    let g : ℝ → ℝ := fun t ↦ (min (b - t) Δ / (b - a)) ^ n
    have hg_cont : Continuous g :=
      (((continuous_const.sub continuous_id).min continuous_const).div_const (b - a)).pow n
    have hg_int : Integrable g μ :=
      TauCeti.Probability.integrable_uniformMeasure hg_cont.integrableOn_Ioc
    have hg_nn : 0 ≤ᵐ[μ] g := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
      exact pow_nonneg (div_nonneg (le_min (sub_nonneg.mpr ht.2) hΔ0) (sub_nonneg.mpr hab.le)) n
    have hae : ∀ᵐ t ∂μ,
        Pπ' (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc t (t + Δ))) = ENNReal.ofReal (g t) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdiff : min b (t + Δ) - max a t = min (b - t) Δ := by
        cases le_total (b - t) Δ with
        | inl hbt =>
          rw [min_eq_left (by linarith), min_eq_left hbt, max_eq_right ht.1.le]
        | inr hbt =>
          rw [min_eq_right (by linarith), min_eq_right hbt, max_eq_right ht.1.le]; ring
      rw [uniformMeasure_Icc_of_le hab, hdiff]
      exact (ENNReal.ofReal_pow
        (div_nonneg (le_min (sub_nonneg.mpr ht.2) hΔ0) (sub_nonneg.mpr hab.le)) n).symm
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
      integral_pow_sub_left n hΔ0 hΔ1]
  calc
    Pπ {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ}
      ≤ Pπ (⋃ k : Fin (n + 1), B k) := measure_mono hsub
    _ = ∑' k : Fin (n + 1), Pπ (B k) :=
        measure_iUnion₀ hdisj fun k ↦ (hB_meas k).nullMeasurableSet
    _ = ∑ k : Fin (n + 1), Pπ (B k) := tsum_fintype _
    _ = ENNReal.ofReal ((n + 1 : ℝ) * ((b - a)⁻¹ *
          (((b - Δ) - a) * (Δ / (b - a)) ^ n + (Δ / (b - a)) ^ n * (Δ / ((n : ℝ) + 1))))) := by
        simp only [hBk_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]
    _ ≤ ENNReal.ofReal ((1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        let r := Δ / (b - a)
        have hr0 : 0 ≤ r := div_nonneg hΔ0 (sub_nonneg.mpr hab.le)
        have hr1 : r ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr hΔ1
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        have halg : (n + 1 : ℝ) * ((b - a)⁻¹ *
            (((b - Δ) - a) * (Δ / (b - a)) ^ n + (Δ / (b - a)) ^ n * (Δ / ((n : ℝ) + 1)))) =
            r ^ n * (1 + (n : ℝ) * (1 - r)) := by
          dsimp [r]
          field_simp
          ring
        have hbern : 1 + (n : ℝ) * (1 - r) ≤ (1 + (1 - r)) ^ n :=
          one_add_mul_le_pow (by linarith) n
        have hquad : r ^ n * (1 + (1 - r)) ^ n = (1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n := by
          rw [← mul_pow]
          congr 1
          dsimp [r]
          field_simp
          ring
        rw [halg]
        calc
          r ^ n * (1 + (n : ℝ) * (1 - r))
            ≤ r ^ n * (1 + (1 - r)) ^ n := mul_le_mul_of_nonneg_left hbern (pow_nonneg hr0 n)
          _ = (1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n := hquad

/-- For `g ≥ 2` mutually independent incident angles distributed uniformly on
`[-π / 2 + Δ / 2, π / 2 - Δ / 2]` with `0 < Δ ≤ π / 2`, the probability that all pairwise
distances are at most `Δ` is bounded above by `(1 - ((π - 2 * Δ) / (π - Δ)) ^ 2) ^ (g - 1)`. -/
theorem prob_all_pairwise_angle_dist_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {g : ℕ} (hg : 2 ≤ g) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ Real.pi / 2)
    {θ : Fin g → Ω₀ → ℝ}
    (hlaw : ∀ i : Fin g, HasLaw (θ i)
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 2) + Δ / 2) (Real.pi / 2 - Δ / 2)) P)
    (hind : iIndepFun θ P) :
    P.real {ω | ∀ i j : Fin g, |θ i ω - θ j ω| ≤ Δ} ≤
      (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0) with ⟨n, rfl⟩
  simp only [Nat.succ_sub_one]
  let a := -(Real.pi / 2) + Δ / 2
  let b := Real.pi / 2 - Δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hΔle : Δ ≤ b - a := by dsimp [a, b]; linarith
  have hjoint : HasLaw (fun ω i ↦ θ i ω)
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure a b) P :=
    { aemeasurable := aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
      map_eq := by
        rw [hind.map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable]
        congr 1
        ext1 i
        exact (hlaw i).map_eq }
  have hmeas : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ} := by
    have heq : {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ} =
        ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), {x | |x i - x j| ≤ Δ} := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact measurableSet_le
      (continuous_abs.comp ((continuous_apply i).sub (continuous_apply j))).measurable
      measurable_const
  rw [hjoint.measureReal_eq hmeas, measureReal_def]
  have hbound := pi_uniformMeasure_all_pairwise_le (n := n) hab hΔ0.le hΔle
  have hnonneg : 0 ≤ (1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n := by
    have hratio : (b - a - Δ) / (b - a) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
    have hratio0 : 0 ≤ (b - a - Δ) / (b - a) :=
      div_nonneg (sub_nonneg.mpr hΔle) (sub_nonneg.mpr hab.le)
    exact pow_nonneg (by nlinarith) n
  have hreal : ((Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure a b)
      {x : Fin (n + 1) → ℝ | ∀ i j : Fin (n + 1), |x i - x j| ≤ Δ}).toReal ≤
      (1 - ((b - a - Δ) / (b - a)) ^ 2) ^ n :=
    ENNReal.toReal_le_of_le_ofReal hnonneg hbound
  have hba : b - a = Real.pi - Δ := by dsimp [a, b]; ring
  have hbad : b - a - Δ = Real.pi - 2 * Δ := by dsimp [a, b]; ring
  rw [hbad, hba] at hreal
  exact hreal

/-! ### Main Theorem: Upper Bound on Common Active RP Probability -/

/-- Upper bound on the probability that at least `g` out of `K` terminals share a common active
resolvable path when average incident angles are i.i.d. uniform on
`[-π / 2 + Δ / 2, π / 2 - Δ / 2]` with `0 < Δ ≤ π / 2`. -/
theorem remark1_common_active_rp_prob_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {M K g : ℕ} (hg2 : 2 ≤ g) (hgK : g ≤ K)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ Real.pi / 2)
    {θBar : Fin K → Ω₀ → ℝ}
    (hlaw : ∀ k : Fin K, HasLaw (θBar k)
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 2) + Δ / 2) (Real.pi / 2 - Δ / 2)) P)
    (hind : iIndepFun θBar P) :
    P.real {ω | ∃ S : Finset (Fin K), S.card = g ∧
      (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} ≤
      min 1 ((Nat.choose K g : ℝ) *
        (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1)) := by
  have _ := hgK
  refine le_min ?_ ?_
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  let ℱ : Finset (Finset (Fin K)) := Finset.powersetCard g Finset.univ
  have hevent : {ω | ∃ S : Finset (Fin K), S.card = g ∧
      (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} =
      ⋃ S ∈ ℱ, {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} := by
    ext ω
    simp [ℱ]
  rw [hevent]
  have hsingle : ∀ S ∈ ℱ,
      P.real {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} ≤
        (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1) := by
    intro S hS
    have hcard : S.card = g := (Finset.mem_powersetCard_univ.mp hS)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let e : Fin g ≃ S := (S.equivFinOfCardEq hcard).symm
    let ι : Fin g → Fin K := fun i ↦ (e i).val
    have hinj : Function.Injective ι := Subtype.val_injective.comp e.injective
    have hsub : {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} ⊆
        {ω | ∀ i j : Fin g, |θBar (ι i) ω - θBar (ι j) ω| ≤ Δ} := by
      intro ω hω
      have hspan : (⋂ k ∈ S, angularSpan (θBar k ω) Δ).Nonempty := by
        rcases hω with ⟨m, hm⟩
        refine ⟨sampledAngle M m, ?_⟩
        rw [Set.mem_iInter₂] at hm ⊢
        intro k hk
        exact mem_activeRPSet_iff.mp (Finset.mem_coe.mp (hm k hk))
      have hpw := (nonempty_iInter_angularSpan_iff_pairwise_dist_le hSne hΔ0.le).mp hspan
      intro i j
      exact hpw (ι i) (e i).property (ι j) (e j).property
    calc
      P.real {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty}
        ≤ P.real {ω | ∀ i j : Fin g, |θBar (ι i) ω - θBar (ι j) ω| ≤ Δ} :=
          measureReal_mono hsub
      _ ≤ (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1) :=
          prob_all_pairwise_angle_dist_le hg2 hΔ0 hΔ1 (fun i ↦ hlaw (ι i))
            (hind.precomp hinj)
  calc
    P.real (⋃ S ∈ ℱ, {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty})
      ≤ ∑ S ∈ ℱ, P.real {ω | (⋂ k ∈ S, (activeRPSet M (θBar k ω) Δ : Set (Fin M))).Nonempty} :=
        measureReal_biUnion_finset_le ℱ _
    _ ≤ ∑ _S ∈ ℱ, (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1) :=
        Finset.sum_le_sum hsingle
    _ = (Nat.choose K g : ℝ) * (1 - ((Real.pi - 2 * Δ) / (Real.pi - Δ)) ^ 2) ^ (g - 1) := by
        simp [ℱ]

/-! ### Erratum Counterexample: Non-Independence of Overlapping Pairwise Events -/

private lemma integral_sq_Icc_third_pi :
    (∫ t in (-Real.pi / 3)..(Real.pi / 3),
      (min (Real.pi / 3) (t + Real.pi / 3) - max (-Real.pi / 3) (t - Real.pi / 3)) ^ 2) =
      14 * (Real.pi / 3) ^ 3 / 3 := by
  let Δ := Real.pi / 3
  have hΔ0 : 0 < Δ := by dsimp [Δ]; positivity
  have hcont : Continuous (fun t : ℝ ↦ (min Δ (t + Δ) - max (-Δ) (t - Δ)) ^ 2) :=
    ((continuous_const.min (continuous_id.add continuous_const)).sub
      (continuous_const.max (continuous_id.sub continuous_const))).pow 2
  have hneg : -Real.pi / 3 = -Δ := by dsimp [Δ]; ring
  rw [hneg]
  change (∫ t in (-Δ)..Δ, (min Δ (t + Δ) - max (-Δ) (t - Δ)) ^ 2) = 14 * Δ ^ 3 / 3
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Δ) 0) (hcont.intervalIntegrable 0 Δ)]
  have h1 : (∫ t in (-Δ)..0, (min Δ (t + Δ) - max (-Δ) (t - Δ)) ^ 2) =
      ∫ t in (-Δ)..0, (t + 2 * Δ) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [min_eq_right (by linarith [ht.2]), max_eq_left (by linarith [ht.2])]
    ring
  have h2 : (∫ t in 0..Δ, (min Δ (t + Δ) - max (-Δ) (t - Δ)) ^ 2) =
      ∫ t in 0..Δ, (2 * Δ - t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hΔ0.le] at ht
    dsimp only
    rw [min_eq_left (by linarith [ht.1]), max_eq_right (by linarith [ht.1])]
    ring
  rw [h1, h2, intervalIntegral.integral_comp_add_right (fun u ↦ u ^ 2) (2 * Δ),
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) (2 * Δ)]
  have hlim1 : -Δ + 2 * Δ = Δ := by ring
  have hlim2 : (0 : ℝ) + 2 * Δ = 2 * Δ := by ring
  have hlim3 : 2 * Δ - Δ = Δ := by ring
  have hlim4 : 2 * Δ - (0 : ℝ) = 2 * Δ := by ring
  rw [hlim1, hlim2, hlim3, hlim4, integral_pow]
  norm_num
  ring

/-- Counterexample showing that for three i.i.d. uniform incident angles on `[-π / 3, π / 3]`
with angular spread `Δ = π / 3`, the pairwise proximity events `|θ₁ - θ₂| ≤ Δ` and
`|θ₁ - θ₃| ≤ Δ` are not independent: their joint probability is `7 / 12`, whereas the product
of their marginal probabilities is `9 / 16`. -/
theorem errata_appendixA_pair_events_not_indep :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-Real.pi / 3) (Real.pi / 3)
    let E₁₂ : Set (Fin 3 → ℝ) := {ω | |ω 0 - ω 1| ≤ Real.pi / 3}
    let E₁₃ : Set (Fin 3 → ℝ) := {ω | |ω 0 - ω 2| ≤ Real.pi / 3}
    P.real (E₁₂ ∩ E₁₃) = 7 / 12 ∧
      P.real E₁₂ * P.real E₁₃ = 9 / 16 ∧
      P.real (E₁₂ ∩ E₁₃) ≠ P.real E₁₂ * P.real E₁₃ ∧
      ¬ IndepSet E₁₂ E₁₃ P := by
  intro P E₁₂ E₁₃
  let Δ := Real.pi / 3
  let a := -Real.pi / 3
  let b := Real.pi / 3
  let μ := TauCeti.Probability.uniformMeasure a b
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hΔ0 : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ Real.pi / 2 := by dsimp [Δ]; linarith [Real.pi_pos]
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have ha_eq : -(Real.pi / 2) + Δ / 2 = a := by dsimp [a, Δ]; ring
  have hb_eq : Real.pi / 2 - Δ / 2 = b := by dsimp [b, Δ]; ring
  have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i)
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 2) + Δ / 2) (Real.pi / 2 - Δ / 2)) P := by
    intro i
    rw [ha_eq, hb_eq]
    exact pi_uniformMeasure_hasLaw_eval hab i
  have hind : iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) P :=
    pi_uniformMeasure_iIndepFun_eval (m := 3) hab
  have hE12 : P.real E₁₂ = 3 / 4 := by
    rw [prob_pairwise_angle_dist_le hΔ0 hΔ1 (hlaw 0) (hlaw 1) (hind.indepFun (by decide))]
    dsimp [Δ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hE13 : P.real E₁₃ = 3 / 4 := by
    rw [prob_pairwise_angle_dist_le hΔ0 hΔ1 (hlaw 0) (hlaw 2) (hind.indepFun (by decide))]
    dsimp [Δ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hprod : P.real E₁₂ * P.real E₁₃ = 9 / 16 := by
    rw [hE12, hE13]
    norm_num
  have hE12_meas : MeasurableSet E₁₂ :=
    measurableSet_le
      (continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 1))).measurable
      measurable_const
  have hE13_meas : MeasurableSet E₁₃ :=
    measurableSet_le
      (continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 2))).measurable
      measurable_const
  have hinter : P.real (E₁₂ ∩ E₁₃) = 7 / 12 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
    let P' := Measure.pi fun _ : Fin 2 ↦ μ
    have hmp : MeasurePreserving e.symm (μ.prod P') P :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0).symm
    have hpre : e.symm ⁻¹' (E₁₂ ∩ E₁₃) =
        {p : ℝ × (Fin 2 → ℝ) |
          p.2 ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (p.1 - Δ) (p.1 + Δ))} := by
      ext ⟨t, y⟩
      simp only [E₁₂, E₁₃, Δ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      have h0 : e.symm (t, y) 0 = t := rfl
      have h1 : e.symm (t, y) 1 = y 0 := rfl
      have h2 : e.symm (t, y) 2 = y 1 := rfl
      rw [h0, h1, h2, Fin.forall_fin_two]
      simp only [abs_le]
      constructor
      · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hpre_meas : MeasurableSet (e.symm ⁻¹' (E₁₂ ∩ E₁₃)) :=
      e.symm.measurable (hE12_meas.inter hE13_meas)
    rw [measureReal_def, ← hmp.measure_preimage (hE12_meas.inter hE13_meas).nullMeasurableSet,
      hpre, Measure.prod_apply (hpre ▸ hpre_meas)]
    change (∫⁻ t, P' (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (t - Δ) (t + Δ))) ∂μ).toReal = 7 / 12
    let g : ℝ → ℝ := fun t ↦ ((min b (t + Δ) - max a (t - Δ)) / (b - a)) ^ 2
    have hg_cont : Continuous g :=
      (((continuous_const.min (continuous_id.add continuous_const)).sub
        (continuous_const.max (continuous_id.sub continuous_const))).div_const (b - a)).pow 2
    have hg_int : Integrable g μ :=
      TauCeti.Probability.integrable_uniformMeasure hg_cont.integrableOn_Ioc
    have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun t ↦ sq_nonneg _
    have hae : ∀ᵐ t ∂μ,
        P' (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (t - Δ) (t + Δ))) = ENNReal.ofReal (g t) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hle : max a (t - Δ) ≤ min b (t + Δ) :=
        max_le (le_min hab.le (by linarith [ht.1])) (le_min (by linarith [ht.2]) (by linarith))
      rw [uniformMeasure_Icc_of_le hab, ← ENNReal.ofReal_pow]
      exact div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hab.le)
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ sq_nonneg _),
      TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
    have hint_g : (∫ t in a..b, g t) =
        (∫ t in a..b, (min b (t + Δ) - max a (t - Δ)) ^ 2) / (b - a) ^ 2 := by
      simp only [g, div_eq_mul_inv, mul_pow]
      rw [intervalIntegral.integral_mul_const, inv_pow]
    rw [hint_g]
    have ha_val : a = -Real.pi / 3 := rfl
    have hb_val : b = Real.pi / 3 := rfl
    have hΔ_val : Δ = Real.pi / 3 := rfl
    rw [ha_val, hb_val, hΔ_val, integral_sq_Icc_third_pi]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hne : P.real (E₁₂ ∩ E₁₃) ≠ P.real E₁₂ * P.real E₁₃ := by
    rw [hinter, hprod]
    norm_num
  refine ⟨hinter, hprod, hne, ?_⟩
  intro hind_set
  have hmul := IndepSet.measure_inter_eq_mul hind_set
  have hreal_mul : P.real (E₁₂ ∩ E₁₃) = P.real E₁₂ * P.real E₁₃ := by
    simp only [measureReal_def, hmul, ENNReal.toReal_mul]
  exact hne hreal_mul

end Papers.arxiv_2104_01856
