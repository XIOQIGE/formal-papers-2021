module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.LyapunovParams

/-!
# Single-Excursion Drift Analysis Outside the Finite Ball

Formalization of the single-excursion negative drift inequality under the innovation product law
`excLaw νA νS`, combining the reflected random walk bound (`piExc_rrw_bound`) and the convexity
bound (`sub_nat_rpow_le`) across Case 1 ($Q_{\min} \le u$) and Case 2 ($Q_{\min} > u$).

## Main declarations

* `piExcDelta_rpow_integrable`: Integrability of $\Delta(\alpha, l_0)^q$ ($q \ge 0$) under
  `excLaw νA νS`.
* `piExc_single_excursion_drift`: Single-excursion negative drift inequality under `excLaw νA νS`
  outside `lyapunovBall C_set` when $\alpha_{l_0} = 0$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, single-excursion drift analysis.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

private lemma measurePreserving_exc_coord'' {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    MeasurePreserving (fun w : ExcOmega n ↦ w m) (excLaw νA νS) (slotNoiseMeasure νA νS) :=
  ⟨measurable_pi_apply m, by
    rw [excLaw_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotNoiseMeasure νA νS) m⟩

private lemma measurePreserving_exc_srv'' {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) (i : Fin n) :
    MeasurePreserving (fun w : ExcOmega n ↦ (w m).2 i) (excLaw νA νS) (νS i) := by
  have hmp2 : MeasurePreserving (fun p : ℕ × (Fin n → ℕ) ↦ p.2)
      (slotNoiseMeasure νA νS) (Measure.pi νS) := by
    rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_snd
  exact (measurePreserving_eval νS i).comp (hmp2.comp (measurePreserving_exc_coord'' νA νS m))

private lemma ae_service_pos_exc' {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ w ∂(excLaw νA νS), ∀ (m : ℕ) (i : Fin n), 1 ≤ (w m).2 i ∧ (w m).2 i ≤ smax := by
  refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ ?_
  exact (measurePreserving_exc_srv'' νA νS m i).quasiMeasurePreserving.ae (hS_supp i)

private lemma minOtherQueue_le_smax_mul_piExcDelta {n smax : ℕ} (hn : 2 ≤ n)
    (α : FullState n) (l₀ : Fin n) {w : ExcOmega n}
    (hw : ∀ m i, 1 ≤ (w m).2 i ∧ (w m).2 i ≤ smax) :
    minOtherQueue α.1 l₀ ≤ smax * piExcDelta α l₀ w := by
  have hmem := piExcState_piExcDelta_mem_changeSet hn α l₀ fun m i ↦ (hw m i).1
  obtain ⟨j, hj0, hj_ne⟩ := (mem_changeSet_iff _).mp hmem
  have hD1 := (piExcDelta_bounds_of_pos hn α l₀ fun m i ↦ (hw m i).1).1
  rw [snd_piExcState_of_pos α l₀ hD1 w] at hj_ne
  rw [fst_piExcState_of_ne α l₀ (piExcDelta α l₀ w) w hj_ne] at hj0
  have hsum : ∑ r ∈ Finset.range (piExcDelta α l₀ w), (w r).2 j ≤
      smax * piExcDelta α l₀ w := by
    calc
      ∑ r ∈ Finset.range (piExcDelta α l₀ w), (w r).2 j
          ≤ ∑ _ ∈ Finset.range (piExcDelta α l₀ w), smax :=
            Finset.sum_le_sum fun r _ ↦ (hw r j).2
      _ = smax * piExcDelta α l₀ w := by simp [mul_comm]
  have hmin := minOtherQueue_le α.1 hj_ne
  omega

/-- Integrability of $\Delta(\alpha, l_0)^q$ ($q \ge 0$) under `excLaw νA νS`. -/
theorem piExcDelta_rpow_integrable {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (l₀ : Fin n) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w : ExcOmega n ↦ (piExcDelta α l₀ w : ℝ) ^ q) (excLaw νA νS) := by
  let M : ℕ := max (minOtherQueue α.1 l₀) 1
  refine (integrable_const ((M : ℝ) ^ q)).mono'
    ((measurable_from_top.comp (measurable_piExcDelta α l₀)).pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_service_pos_exc' νA νS hS_supp] with w hw
  have hle := (piExcDelta_bounds_of_pos hn α l₀ fun m i ↦ (hw m i).1).2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) hq

private lemma measurable_piExcServiceSum {n : ℕ} (α : FullState n) (l₀ i : Fin n) :
    Measurable (fun w : ExcOmega n ↦ ∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)) := by
  intro s hs
  have heq : (fun w : ExcOmega n ↦
      ∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)) ⁻¹' s =
      ⋃ d : ℕ, {w | piExcDelta α l₀ w = d} ∩
        {w | (∑ m ∈ Finset.range d, ((w m).2 i : ℝ)) ∈ s} := by
    ext w; simp
  rw [heq]
  refine MeasurableSet.iUnion fun d ↦
    (measurable_piExcDelta α l₀ (measurableSet_singleton d)).inter ?_
  exact (Finset.measurable_sum _ fun m _ ↦
    (measurable_of_countable (fun p : ℕ × (Fin n → ℕ) ↦ (p.2 i : ℝ))).comp
      (measurable_pi_apply m)) hs

private lemma piExc_single_excursion_case1 {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {γ ε u C_rrw C_set : ℝ}
    (hγ0 : 0 < γ) (hε : 0 < ε) (hu_gt : (smax : ℝ) ^ 2 < u) (hC_rrw_nn : 0 ≤ C_rrw)
    (hC_set_pi : (n : ℝ) * ((smax : ℝ) * u +
      (ε * u +
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
        C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ)) < C_set)
    {α : FullState n} (hα : α ∉ lyapunovBall C_set) {l₀ : Fin n} (hl₀ : α.1 l₀ = 0)
    (hQmin : (minOtherQueue α.1 l₀ : ℝ) ≤ u) :
    ∫ w, (ε * (piExcDelta α l₀ w : ℝ) +
        (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (piExcDelta α l₀ w : ℝ) ^ (1 + γ) +
        C_rrw * (piExcDelta α l₀ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
        ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ *
          min (α.1 i : ℝ) (∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)))
        ∂(excLaw νA νS) ≤ 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let Δ := piExcDelta α l₀
  let R : Fin n → ExcOmega n → ℝ := fun i w ↦ ∑ m ∈ Finset.range (Δ w), ((w m).2 i : ℝ)
  obtain ⟨i_max, _, hi_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α.1
  have hu_ge1 : (1 : ℝ) ≤ u := by
    have : (1 : ℝ) ≤ (smax : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (smax : ℝ) := by exact_mod_cast hsmax
      nlinarith
    linarith
  have hu0 : (0 : ℝ) ≤ u := le_trans zero_le_one hu_ge1
  set sup_arr : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))
  have hsup_arr_nn : 0 ≤ sup_arr :=
    (Real.rpow_nonneg (le_max_left 0 (lam νA - mu νS l₀)) _).trans
      (Finset.le_sup' (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))
        (Finset.mem_univ l₀))
  set B : ℝ := ε * u + sup_arr * u ^ (1 + γ) + C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))
  have hB_nn : 0 ≤ B := add_nonneg
    (add_nonneg (mul_nonneg (le_of_lt hε) hu0) (mul_nonneg hsup_arr_nn (Real.rpow_nonneg hu0 _)))
    (mul_nonneg hC_rrw_nn (Real.rpow_nonneg hu0 _))
  have hQ_sum : C_set < ∑ i : Fin n, (α.1 i : ℝ) := by simpa [mem_lyapunovBall_iff] using hα
  have hsum_le : ∑ i : Fin n, (α.1 i : ℝ) ≤ (n : ℝ) * (maxQueue α.1 : ℝ) := by
    calc
      ∑ i : Fin n, (α.1 i : ℝ) ≤ ∑ _ : Fin n, (maxQueue α.1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (le_maxQueue α.1 i)
      _ = (n : ℝ) * (maxQueue α.1 : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hqmax_gt : (smax : ℝ) * u + B ^ (1 / γ) < (maxQueue α.1 : ℝ) := by
    have hmul : (n : ℝ) * ((smax : ℝ) * u + B ^ (1 / γ)) < (n : ℝ) * (maxQueue α.1 : ℝ) :=
      hC_set_pi.trans (hQ_sum.trans_le hsum_le)
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  have hqmax_eq : α.1 i_max = maxQueue α.1 := by
    rw [maxQueue_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    exact hi_max_eq.symm
  have hsmax_u_ge1 : (1 : ℝ) ≤ (smax : ℝ) * u := by
    have : (1 : ℝ) ≤ (smax : ℝ) := by exact_mod_cast hsmax
    nlinarith
  have hB_pow_nn : 0 ≤ B ^ (1 / γ) := Real.rpow_nonneg hB_nn _
  have hqmax_pos : (0 : ℝ) < (maxQueue α.1 : ℝ) := by linarith
  have hi_max_ne : i_max ≠ l₀ := by
    intro heq
    rw [← hqmax_eq, heq, hl₀, Nat.cast_zero] at hqmax_pos
    exact lt_irrefl 0 hqmax_pos
  have hae_neg : ∀ᵐ w ∂(excLaw νA νS),
      ε * (Δ w : ℝ) +
        (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
        C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
        ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) ≤ 0 := by
    filter_upwards [ae_service_pos_exc' νA νS hS_supp] with w hw
    have hb := piExcDelta_bounds_of_pos hn α l₀ fun m j ↦ (hw m j).1
    have hΔ1 : 1 ≤ Δ w := hb.1
    have hΔ_le_u : (Δ w : ℝ) ≤ u := by
      have hmax_le : (max (minOtherQueue α.1 l₀) 1 : ℝ) ≤ u := max_le hQmin hu_ge1
      have hcast : (Δ w : ℝ) ≤ (max (minOtherQueue α.1 l₀) 1 : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hb.2
        simpa only [Nat.cast_max, Nat.cast_one] using this
      exact hcast.trans hmax_le
    have hR_ge1 : (1 : ℝ) ≤ R i_max w := by
      have h0_mem : 0 ∈ Finset.range (Δ w) := Finset.mem_range.mpr hΔ1
      have h1_le : (1 : ℝ) ≤ ((w 0).2 i_max : ℝ) := by exact_mod_cast (hw 0 i_max).1
      exact h1_le.trans (Finset.single_le_sum (fun m _ ↦ Nat.cast_nonneg ((w m).2 i_max)) h0_mem)
    have hmin_ge1 : (1 : ℝ) ≤ min (maxQueue α.1 : ℝ) (R i_max w) := by
      refine le_min ?_ hR_ge1
      linarith
    have hsum_ge : (maxQueue α.1 : ℝ) ^ γ ≤
        ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) := by
      have himem : i_max ∈ Finset.univ.erase l₀ :=
        Finset.mem_erase.mpr ⟨hi_max_ne, Finset.mem_univ _⟩
      let term : Fin n → ℝ := fun i ↦ (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)
      have hterm_nn : ∀ i, 0 ≤ term i := fun i ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      have hterm_ge : (maxQueue α.1 : ℝ) ^ γ ≤ term i_max := by
        dsimp only [term]
        rw [hqmax_eq]
        calc
          (maxQueue α.1 : ℝ) ^ γ = (maxQueue α.1 : ℝ) ^ γ * 1 := (mul_one _).symm
          _ ≤ (maxQueue α.1 : ℝ) ^ γ * min (maxQueue α.1 : ℝ) (R i_max w) :=
            mul_le_mul_of_nonneg_left hmin_ge1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact hterm_ge.trans (Finset.single_le_sum (fun i _ ↦ hterm_nn i) himem)
    have hqmax_pow : B < (maxQueue α.1 : ℝ) ^ γ := by
      have hB_lt : B ^ (1 / γ) < (maxQueue α.1 : ℝ) := by linarith
      calc
        B = (B ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul hB_nn, one_div_mul_cancel (ne_of_gt hγ0), Real.rpow_one]
        _ < (maxQueue α.1 : ℝ) ^ γ := Real.rpow_lt_rpow hB_pow_nn hB_lt hγ0
    have hΔ_pow_le : (Δ w : ℝ) ^ (1 + γ) ≤ u ^ (1 + γ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hΔ_le_u (by linarith)
    have hΔ_q_le : (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ≤ u ^ ((3 : ℝ) / 4 * (1 + γ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hΔ_le_u (by positivity)
    have hsup_l₀ : (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) ≤ sup_arr :=
      Finset.le_sup' (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))
        (Finset.mem_univ l₀)
    have h1 : ε * (Δ w : ℝ) ≤ ε * u := mul_le_mul_of_nonneg_left hΔ_le_u (le_of_lt hε)
    have h2 : (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) ≤
        sup_arr * u ^ (1 + γ) :=
      mul_le_mul hsup_l₀ hΔ_pow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsup_arr_nn
    have h3 : C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ≤
        C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ)) :=
      mul_le_mul_of_nonneg_left hΔ_q_le hC_rrw_nn
    have hsum_add : ε * (Δ w : ℝ) +
        (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
        C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ≤ B := by
      dsimp only [B]
      linarith
    linarith
  exact integral_nonpos_of_ae hae_neg

private lemma piExc_single_excursion_case2 {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {γ ε u C_rrw : ℝ} (hγ0 : 0 < γ) (hu_gt : (smax : ℝ) ^ 2 < u)
    (hγ_neg : ∀ j : Fin n,
      (max 0 (lam νA - mu νS j)) ^ (1 + γ) - ∑ i ∈ Finset.univ.erase j, mu νS i ≤ -2 * ε)
    (hu_neg : ∀ x : ℝ, u / (smax : ℝ) < x →
      ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
        ((n : ℝ) - 1) * (smax : ℝ) * x ^ γ < 0)
    (α : FullState n) (l₀ : Fin n) (hu_lt_min : u < (minOtherQueue α.1 l₀ : ℝ)) :
    ∫ w, (ε * (piExcDelta α l₀ w : ℝ) +
        (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (piExcDelta α l₀ w : ℝ) ^ (1 + γ) +
        C_rrw * (piExcDelta α l₀ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
        ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ *
          min (α.1 i : ℝ) (∑ m ∈ Finset.range (piExcDelta α l₀ w), ((w m).2 i : ℝ)))
        ∂(excLaw νA νS) ≤ 0 := by
  let P := excLaw νA νS
  let Δ := piExcDelta α l₀
  let R : Fin n → ExcOmega n → ℝ := fun i w ↦ ∑ m ∈ Finset.range (Δ w), ((w m).2 i : ℝ)
  let Rnat : Fin n → ExcOmega n → ℕ := fun i w ↦ ∑ m ∈ Finset.range (Δ w), (w m).2 i
  have hR_eq : ∀ i w, R i w = (Rnat i w : ℝ) := fun i w ↦ by simp [R, Rnat]
  have hae_pos := ae_service_pos_exc' νA νS hS_supp
  let M : ℕ := max (minOtherQueue α.1 l₀) 1
  have hΔ_int1 : Integrable (fun w ↦ (Δ w : ℝ)) P := by
    simpa only [Real.rpow_one] using piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ zero_le_one
  have hΔ_int_pow : Integrable (fun w ↦ (Δ w : ℝ) ^ (1 + γ)) P :=
    piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ (by linarith)
  have hΔ_int_q : Integrable (fun w ↦ (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) P :=
    piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ (by positivity)
  have hR_int : ∀ i : Fin n, Integrable (R i) P := fun i ↦ by
    refine (integrable_const ((M * smax : ℕ) : ℝ)).mono'
      (measurable_piExcServiceSum α l₀ i).aestronglyMeasurable ?_
    filter_upwards [hae_pos] with w hw
    have hD_le := (piExcDelta_bounds_of_pos hn α l₀ fun m j ↦ (hw m j).1).2
    have hle : R i w ≤ ((M * smax : ℕ) : ℝ) := by
      have : Rnat i w ≤ M * smax := calc
        Rnat i w ≤ ∑ _ ∈ Finset.range (Δ w), smax := Finset.sum_le_sum fun m _ ↦ (hw m i).2
        _ = Δ w * smax := by simp
        _ ≤ M * smax := Nat.mul_le_mul_right smax hD_le
      simpa only [hR_eq i w] using Nat.cast_le.mpr this
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    exact hle
  have hmin_meas : ∀ i : Fin n, Measurable (fun w ↦ min (α.1 i : ℝ) (R i w)) := fun i ↦
    measurable_const.min (measurable_piExcServiceSum α l₀ i)
  have hmin_int : ∀ i : Fin n, Integrable (fun w ↦ (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)) P :=
    fun i ↦ by
      refine (integrable_const ((α.1 i : ℝ) ^ γ * (α.1 i : ℝ))).mono'
        (measurable_const.mul (hmin_meas i)).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_other_sum_int : Integrable (fun w ↦
      ∑ i ∈ Finset.univ.erase l₀, ((α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w))) P :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦ hmin_int i
  have hΦ_base_int : Integrable (fun w ↦
      ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
        C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) P :=
    ((hΔ_int1.const_mul ε).add (hΔ_int_pow.const_mul _)).add (hΔ_int_q.const_mul C_rrw)
  have hmin_ge1 : 1 ≤ minOtherQueue α.1 l₀ := by
    have h1 : (1 : ℝ) < (minOtherQueue α.1 l₀ : ℝ) := by
      have hs1 : (1 : ℝ) ≤ (smax : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (smax : ℝ) := by exact_mod_cast hsmax
        nlinarith
      linarith
    exact Nat.one_le_cast.mp (le_of_lt h1)
  have hae_waste : ∀ᵐ w ∂P, ∀ i : Fin n, i ≠ l₀ →
      R i w - (smax : ℝ) ≤ min (α.1 i : ℝ) (R i w) := by
    filter_upwards [hae_pos] with w hw i hi
    have hD1 := (piExcDelta_bounds_of_pos hn α l₀ fun m j ↦ (hw m j).1).1
    have hR_le : Rnat i w ≤ α.1 i + smax := by
      by_cases hD_eq1 : Δ w = 1
      · have h0 : Rnat i w = (w 0).2 i := by simp [Rnat, hD_eq1]
        rw [h0]; have := (hw 0 i).2; omega
      · have hD_gt1 : 1 < Δ w := lt_of_le_of_ne hD1 (Ne.symm hD_eq1)
        let m : ℕ := Δ w - 1
        have hm1 : 1 ≤ m := by omega
        have hm_lt : m < Δ w := by omega
        have hnot_mem : piExcState α l₀ m w ∉ changeSet n := by
          refine MeasureTheory.notMem_of_lt_hittingAfter (u := piExcState α l₀) ?_ hm1
          cases hh : hittingAfter (piExcState α l₀) (changeSet n) 1 w with
          | top => exact WithTop.coe_lt_top m
          | coe d =>
            have hd_eq : Δ w = d := by
              dsimp only [Δ]
              rw [piExcDelta_def, hh]
              rfl
            exact WithTop.coe_lt_coe.mpr (hd_eq ▸ hm_lt)
        have hpos_m : 0 < (piExcState α l₀ m w).1 i := by
          by_contra h0
          have hq0 : (piExcState α l₀ m w).1 i = 0 := by omega
          exact hnot_mem ((mem_changeSet_iff _).mpr
            ⟨i, hq0, by rwa [snd_piExcState_of_pos α l₀ hm1 w]⟩)
        rw [fst_piExcState_of_ne α l₀ m w hi] at hpos_m
        have hsplit_sum : Rnat i w = (∑ r ∈ Finset.range m, (w r).2 i) + (w m).2 i := by
          have hDm : Δ w = m + 1 := by omega
          simp only [Rnat, hDm, Finset.sum_range_succ]
        have hwm := (hw m i).2
        omega
    have hR_cast : R i w - (smax : ℝ) ≤ (α.1 i : ℝ) := by
      have : (Rnat i w : ℝ) ≤ (α.1 i : ℝ) + (smax : ℝ) := by exact_mod_cast hR_le
      rw [hR_eq i w]; linarith
    exact le_min hR_cast (sub_le_self _ (Nat.cast_nonneg smax))
  have h_sum_min_ge :
      ∑ i ∈ Finset.univ.erase l₀,
          (α.1 i : ℝ) ^ γ * (mu νS i * ∫ w, (Δ w : ℝ) ∂P - (smax : ℝ)) ≤
        ∫ w, ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) ∂P := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hmin_int i]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ne : i ≠ l₀ := (Finset.mem_erase.mp hi).1
    have hR_ge : ∫ w, (R i w - (smax : ℝ)) ∂P ≤ ∫ w, min (α.1 i : ℝ) (R i w) ∂P :=
      integral_mono_ae ((hR_int i).sub (integrable_const _))
        (Integrable.of_bound (hmin_meas i).aestronglyMeasurable (α.1 i : ℝ)
          (Filter.Eventually.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))]
            exact min_le_left _ _))
        (hae_waste.mono fun w hw ↦ hw i hi_ne)
    have hwald := integral_sum_service_piExcDelta hn νA νS hS_supp α l₀ i
    have hsub_eq : ∫ w, (R i w - (smax : ℝ)) ∂P = mu νS i * ∫ w, (Δ w : ℝ) ∂P - (smax : ℝ) := by
      have hP1 : P.real Set.univ = 1 := by simp [Measure.real_def]
      rw [integral_sub (hR_int i) (integrable_const _), integral_const, smul_eq_mul,
        hP1, one_mul]
      simpa only [R, Δ] using congrArg (· - (smax : ℝ)) hwald
    rw [integral_const_mul, ← hsub_eq]
    exact mul_le_mul_of_nonneg_left hR_ge (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let lowerFn : ExcOmega n → ℝ := fun w ↦
    ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * (mu νS i * (Δ w : ℝ) - (smax : ℝ))
  have hlower_int : Integrable lowerFn P := MeasureTheory.integrable_finsetSum _ fun i _ ↦
    ((hΔ_int1.const_mul (mu νS i)).sub (integrable_const _)).const_mul _
  have h_lower_eq :
      ∑ i ∈ Finset.univ.erase l₀,
          (α.1 i : ℝ) ^ γ * (mu νS i * ∫ w, (Δ w : ℝ) ∂P - (smax : ℝ)) =
        ∫ w, lowerFn w ∂P := by
    have hP1 : P.real Set.univ = 1 := by simp [Measure.real_def]
    have hf_int : ∀ i : Fin n,
        Integrable (fun w ↦ (α.1 i : ℝ) ^ γ * (mu νS i * (Δ w : ℝ) - (smax : ℝ))) P :=
      fun i ↦ ((hΔ_int1.const_mul (mu νS i)).sub (integrable_const _)).const_mul _
    dsimp only [lowerFn]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hf_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul (μ := P) ((α.1 i : ℝ) ^ γ)
      (fun w ↦ mu νS i * (Δ w : ℝ) - (smax : ℝ)),
      integral_sub (hΔ_int1.const_mul (mu νS i)) (integrable_const (smax : ℝ)),
      integral_const_mul, integral_const, smul_eq_mul, hP1, one_mul]
  have hΦ_upper :
      ∫ w, (ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
          C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
          ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)) ∂P ≤
        ∫ w, (ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
          C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) - lowerFn w) ∂P := by
    rw [integral_sub hΦ_base_int h_other_sum_int, integral_sub hΦ_base_int hlower_int]
    linarith [h_sum_min_ge, h_lower_eq]
  have hae_case2 : ∀ᵐ w ∂P,
      ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
        C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) - lowerFn w ≤ 0 := by
    have h_erase_card : (Finset.univ.erase l₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, Fintype.card_fin]
    have hsmax_pos : (0 : ℝ) < (smax : ℝ) := Nat.cast_pos.mpr (by omega)
    filter_upwards [hae_pos] with w hw
    have hb := piExcDelta_bounds_of_pos hn α l₀ fun m j ↦ (hw m j).1
    have hΔ1 : 1 ≤ Δ w := hb.1
    have hmin_le : (minOtherQueue α.1 l₀ : ℝ) ≤ (smax : ℝ) * (Δ w : ℝ) := by
      have := minOtherQueue_le_smax_mul_piExcDelta hn α l₀ hw
      exact_mod_cast this
    have hu_div_lt : u / (smax : ℝ) < (Δ w : ℝ) := by
      have h1 : u / (smax : ℝ) < (minOtherQueue α.1 l₀ : ℝ) / (smax : ℝ) :=
        div_lt_div_of_pos_right hu_lt_min hsmax_pos
      have h2 : (minOtherQueue α.1 l₀ : ℝ) / (smax : ℝ) ≤ (Δ w : ℝ) :=
        (div_le_iff₀ hsmax_pos).mpr (by linarith)
      exact h1.trans_le h2
    have hsmax_lt_Δ : (smax : ℝ) < (Δ w : ℝ) := by
      have h1 : (smax : ℝ) < u / (smax : ℝ) := (lt_div_iff₀ hsmax_pos).mpr (by nlinarith)
      exact h1.trans hu_div_lt
    have hΔ_le_min : (Δ w : ℝ) ≤ (minOtherQueue α.1 l₀ : ℝ) := by
      have : Δ w ≤ minOtherQueue α.1 l₀ := by
        have := hb.2; simp only [max_eq_left hmin_ge1] at this; exact this
      exact_mod_cast this
    have hlower_ge :
        (∑ i ∈ Finset.univ.erase l₀, mu νS i) * (Δ w : ℝ) ^ (1 + γ) -
          ((n : ℝ) - 1) * (smax : ℝ) * (Δ w : ℝ) ^ γ ≤ lowerFn w := by
      have hΔ_pos : (0 : ℝ) < (Δ w : ℝ) := Nat.cast_pos.mpr hΔ1
      have hΔ_split : (Δ w : ℝ) ^ (1 + γ) = (Δ w : ℝ) ^ γ * (Δ w : ℝ) := by
        rw [add_comm, Real.rpow_add hΔ_pos, Real.rpow_one]
      have hterm_ge : ∀ i ∈ Finset.univ.erase l₀,
          (Δ w : ℝ) ^ γ * (mu νS i * (Δ w : ℝ) - (smax : ℝ)) ≤
            (α.1 i : ℝ) ^ γ * (mu νS i * (Δ w : ℝ) - (smax : ℝ)) := fun i hi ↦ by
        have hi_ne : i ≠ l₀ := (Finset.mem_erase.mp hi).1
        have h1mu : 1 ≤ mu νS i := one_le_mu νS hS_supp i
        have hpos_coeff : 0 ≤ mu νS i * (Δ w : ℝ) - (smax : ℝ) := by nlinarith
        have hΔ_le_i : (Δ w : ℝ) ≤ (α.1 i : ℝ) :=
          hΔ_le_min.trans (Nat.cast_le.mpr (minOtherQueue_le α.1 hi_ne))
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hΔ_le_i (le_of_lt hγ0)) hpos_coeff
      calc
        (∑ i ∈ Finset.univ.erase l₀, mu νS i) * (Δ w : ℝ) ^ (1 + γ) -
            ((n : ℝ) - 1) * (smax : ℝ) * (Δ w : ℝ) ^ γ
            = ∑ i ∈ Finset.univ.erase l₀,
                ((Δ w : ℝ) ^ γ * (mu νS i * (Δ w : ℝ)) - (Δ w : ℝ) ^ γ * (smax : ℝ)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                Finset.sum_const, h_erase_card, nsmul_eq_mul,
                show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 from by
                  have : 1 ≤ n := by omega
                  rw [Nat.cast_sub this, Nat.cast_one], hΔ_split]
              ring
        _ = ∑ i ∈ Finset.univ.erase l₀,
                (Δ w : ℝ) ^ γ * (mu νS i * (Δ w : ℝ) - (smax : ℝ)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ lowerFn w := Finset.sum_le_sum hterm_ge
    have hcoef_le : (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) -
        ∑ i ∈ Finset.univ.erase l₀, mu νS i ≤ -2 * ε := hγ_neg l₀
    have hpow_nn : 0 ≤ (Δ w : ℝ) ^ (1 + γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul_le := mul_le_mul_of_nonneg_right hcoef_le hpow_nn
    have hneg_u := hu_neg (Δ w : ℝ) hu_div_lt
    linarith
  exact hΦ_upper.trans (integral_nonpos_of_ae hae_case2)

/-- Single-excursion negative drift under `excLaw νA νS` for any state $\alpha$ outside
$B(\mathcal{C})$ and any initial Last-Idle choice $l_0$ with $\alpha_{l_0} = 0$. -/
theorem piExc_single_excursion_drift {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    {γ ε u C_rrw C_set : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hu_gt : (smax : ℝ) ^ 2 < u) (hC_rrw_nn : 0 ≤ C_rrw)
    (hC_rrw : ∀ i : Fin n,
      (16 * (sigmaASq νA + sigmaSSq νS i) +
        8 * Real.sqrt (sigmaASq νA + sigmaSSq νS i) * max 0 (lam νA - mu νS i)) ^
          ((1 + γ) / 2) ≤ C_rrw)
    (hγ_neg : ∀ j : Fin n,
      (max 0 (lam νA - mu νS j)) ^ (1 + γ) - ∑ i ∈ Finset.univ.erase j, mu νS i ≤ -2 * ε)
    (hu_neg : ∀ x : ℝ, u / (smax : ℝ) < x →
      ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
        ((n : ℝ) - 1) * (smax : ℝ) * x ^ γ < 0)
    (hC_set_pi : (n : ℝ) * ((smax : ℝ) * u +
      (ε * u +
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
        C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ)) < C_set)
    {α : FullState n} (hα : α ∉ lyapunovBall C_set) {l₀ : Fin n} (hl₀ : α.1 l₀ = 0) :
    ∫ w, (lyapunovFun γ (piExcState α l₀ (piExcDelta α l₀ w) w) - lyapunovFun γ α)
        ∂(excLaw νA νS) ≤
      -ε * ∫ w, (piExcDelta α l₀ w : ℝ) ∂(excLaw νA νS) := by
  let P := excLaw νA νS
  let Δ := piExcDelta α l₀
  let R : Fin n → ExcOmega n → ℝ := fun i w ↦ ∑ m ∈ Finset.range (Δ w), ((w m).2 i : ℝ)
  let Rnat : Fin n → ExcOmega n → ℕ := fun i w ↦ ∑ m ∈ Finset.range (Δ w), (w m).2 i
  have hR_eq : ∀ i w, R i w = (Rnat i w : ℝ) := fun i w ↦ by simp [R, Rnat]
  have hΔ_int1 : Integrable (fun w ↦ (Δ w : ℝ)) P := by
    simpa only [Real.rpow_one] using piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ zero_le_one
  have hΔ_int_pow : Integrable (fun w ↦ (Δ w : ℝ) ^ (1 + γ)) P :=
    piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ (by linarith)
  have hΔ_int_q : Integrable (fun w ↦ (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) P :=
    piExcDelta_rpow_integrable hn νA νS hS_supp α l₀ (by positivity)
  have hmin_meas : ∀ i : Fin n, Measurable (fun w ↦ min (α.1 i : ℝ) (R i w)) := fun i ↦
    measurable_const.min (measurable_piExcServiceSum α l₀ i)
  have hmin_int : ∀ i : Fin n, Integrable (fun w ↦ (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)) P :=
    fun i ↦ by
      refine (integrable_const ((α.1 i : ℝ) ^ γ * (α.1 i : ℝ))).mono'
        (measurable_const.mul (hmin_meas i)).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hL_self_int := piExc_self_rpow_integrable hn νA νS hS_supp hA_int α l₀ hγ0 hγ1
  have hL_other_int : ∀ i : Fin n, i ≠ l₀ →
      Integrable (fun w ↦
        ((piExcState α l₀ (Δ w) w).1 i : ℝ) ^ (1 + γ) - (α.1 i : ℝ) ^ (1 + γ)) P :=
    fun i hi ↦ by
      refine (integrable_const (2 * (α.1 i : ℝ) ^ (1 + γ))).mono'
        ((measurable_of_countable (fun β : FullState n ↦ (β.1 i : ℝ) ^ (1 + γ) -
          (α.1 i : ℝ) ^ (1 + γ))).comp
            (measurable_piExcState_piExcDelta α l₀)).aestronglyMeasurable ?_
      filter_upwards with w
      rw [fst_piExcState_of_ne α l₀ (Δ w) w hi]
      have hq_le : ((α.1 i - Rnat i w : ℕ) : ℝ) ^ (1 + γ) ≤ (α.1 i : ℝ) ^ (1 + γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by linarith)
      rw [Real.norm_eq_abs, abs_le]
      have h0 : 0 ≤ ((α.1 i - Rnat i w : ℕ) : ℝ) ^ (1 + γ) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hα0 : 0 ≤ (α.1 i : ℝ) ^ (1 + γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      constructor <;> linarith
  have hL_diff_eq : ∀ w : ExcOmega n,
      lyapunovFun γ (piExcState α l₀ (Δ w) w) - lyapunovFun γ α =
        ((piExcState α l₀ (Δ w) w).1 l₀ : ℝ) ^ (1 + γ) +
          ∑ i ∈ Finset.univ.erase l₀,
            (((piExcState α l₀ (Δ w) w).1 i : ℝ) ^ (1 + γ) - (α.1 i : ℝ) ^ (1 + γ)) := by
    intro w
    simp only [lyapunovFun_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀),
      hl₀, Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 + γ)),
      add_sub_add_comm, sub_zero, ← Finset.sum_sub_distrib]
  have h_other_pt : ∀ w (i : Fin n), i ≠ l₀ →
      ((piExcState α l₀ (Δ w) w).1 i : ℝ) ^ (1 + γ) - (α.1 i : ℝ) ^ (1 + γ) ≤
        -((α.1 i : ℝ) ^ γ) * min (α.1 i : ℝ) (R i w) := by
    intro w i hi
    rw [fst_piExcState_of_ne α l₀ (Δ w) w hi]
    simpa only [hR_eq i w] using sub_nat_rpow_le (α.1 i) (Rnat i w) hγ0 hγ1
  have h_other_sum_int : Integrable (fun w ↦
      ∑ i ∈ Finset.univ.erase l₀, ((α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w))) P :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦ hmin_int i
  have h_diff_int_eq :
      ∫ w, (lyapunovFun γ (piExcState α l₀ (Δ w) w) - lyapunovFun γ α) ∂P =
        ∫ w, ((piExcState α l₀ (Δ w) w).1 l₀ : ℝ) ^ (1 + γ) ∂P +
          ∑ i ∈ Finset.univ.erase l₀,
            ∫ w, (((piExcState α l₀ (Δ w) w).1 i : ℝ) ^ (1 + γ) - (α.1 i : ℝ) ^ (1 + γ)) ∂P := by
    simp_rw [hL_diff_eq]
    rw [integral_add hL_self_int (MeasureTheory.integrable_finsetSum _ fun i hi ↦
      hL_other_int i (Finset.mem_erase.mp hi).1),
      MeasureTheory.integral_finsetSum _ fun i hi ↦ hL_other_int i (Finset.mem_erase.mp hi).1]
  have hrrw_l₀ := piExc_rrw_bound hn νA νS hS_supp hA_int hl₀ hγ0 hγ1 (hC_rrw l₀)
  let Φ_fn : ExcOmega n → ℝ := fun w ↦
    ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
      C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
      ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)
  have hΦ_12 : Integrable (fun w ↦
      ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ)) P :=
    (hΔ_int1.const_mul ε).add (hΔ_int_pow.const_mul _)
  have hΦ_base_int : Integrable (fun w ↦
      ε * (Δ w : ℝ) + (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
        C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) P :=
    hΦ_12.add (hΔ_int_q.const_mul C_rrw)
  have hbefore_cases :
      ∫ w, (lyapunovFun γ (piExcState α l₀ (Δ w) w) - lyapunovFun γ α) ∂P ≤
        -ε * ∫ w, (Δ w : ℝ) ∂P + ∫ w, Φ_fn w ∂P := by
    have hother_le : ∑ i ∈ Finset.univ.erase l₀,
        ∫ w, (((piExcState α l₀ (Δ w) w).1 i : ℝ) ^ (1 + γ) - (α.1 i : ℝ) ^ (1 + γ)) ∂P ≤
        - ∫ w, ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) ∂P := by
      rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hmin_int i), ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← integral_neg]
      refine integral_mono (hL_other_int i (Finset.mem_erase.mp hi).1) (hmin_int i).neg fun w ↦ ?_
      simpa only [neg_mul] using h_other_pt w i (Finset.mem_erase.mp hi).1
    have hΦ_expand : ∫ w, Φ_fn w ∂P =
        ε * ∫ w, (Δ w : ℝ) ∂P +
          (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * ∫ w, (Δ w : ℝ) ^ (1 + γ) ∂P +
          C_rrw * ∫ w, (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P -
          ∫ w, ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) ∂P := by
      simp only [Φ_fn]
      have hstep1 : ∫ w, (ε * (Δ w : ℝ) +
          (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
          C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) -
          ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w)) ∂P =
          ∫ w, (ε * (Δ w : ℝ) +
            (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
            C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) ∂P -
          ∫ w, ∑ i ∈ Finset.univ.erase l₀, (α.1 i : ℝ) ^ γ * min (α.1 i : ℝ) (R i w) ∂P :=
        integral_sub hΦ_base_int h_other_sum_int
      have hstep2 : ∫ w, (ε * (Δ w : ℝ) +
            (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) +
            C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ))) ∂P =
          ∫ w, (ε * (Δ w : ℝ) +
            (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ)) ∂P +
          ∫ w, C_rrw * (Δ w : ℝ) ^ ((3 : ℝ) / 4 * (1 + γ)) ∂P :=
        integral_add hΦ_12 (hΔ_int_q.const_mul C_rrw)
      have hstep3 : ∫ w, (ε * (Δ w : ℝ) +
            (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ)) ∂P =
          ∫ w, ε * (Δ w : ℝ) ∂P +
          ∫ w, (max 0 (lam νA - mu νS l₀)) ^ (1 + γ) * (Δ w : ℝ) ^ (1 + γ) ∂P :=
        integral_add (hΔ_int1.const_mul ε) (hΔ_int_pow.const_mul _)
      rw [hstep1, hstep2, hstep3, integral_const_mul, integral_const_mul, integral_const_mul]
    linarith [h_diff_int_eq, hrrw_l₀, hother_le, hΦ_expand]
  have hΦ_le_zero : ∫ w, Φ_fn w ∂P ≤ 0 := by
    by_cases hQmin : (minOtherQueue α.1 l₀ : ℝ) ≤ u
    · exact piExc_single_excursion_case1 hn hsmax νA νS hS_supp hγ0 hε hu_gt hC_rrw_nn
        hC_set_pi hα hl₀ hQmin
    · exact piExc_single_excursion_case2 hn hsmax νA νS hS_supp hγ0 hu_gt hγ_neg hu_neg
        α l₀ (lt_of_not_ge hQmin)
  linarith [hbefore_cases, hΦ_le_zero]

end Papers.arxiv_2103_12140
