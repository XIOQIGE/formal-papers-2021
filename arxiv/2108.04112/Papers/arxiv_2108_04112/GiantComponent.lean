module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.GlobalComponent
public import Papers.arxiv_2108_04112.VertexComponentSize

/-!
# Proposition 4.9 and Theorem 2.2: Giant Component Emergence and Size (`GiantComponent`)

This module completes Section 4.3 (``, L1572–1621) and Section 4.4 /
Section 2.1 (``, L357–371 & L1751–1815) of Ivan Kryven and Rik
Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms:

1. `exists_giant_component_description` (**Proposition 4.9**,
   ``, L1578–1621): with high probability, the largest
   connected component `C` of `G_n` equals `{x | β * log m(n) ≤ #C_x}` (with `#C = L₁(G_n)` and
   `β * log m(n) < #C`), and every other connected component has size strictly below `β * log m(n)`.
2. `tendsto_giant_component_twoStageExtinctionProb` and `exists_giant_component` (**Theorem 2.2** &
   **Remark 2.3**, ``, ``, L357–371 &
   L1751–1815): `L₁(G_n) / n → 1 - ρ` in probability where `ρ = twoStageExtinctionProb D ∈ [0, 1)`,
   and with high probability no other cluster has size exceeding `β * log m(n)`.
3. `exists_giant_component_model_witness`: explicit joint non-vacuity witness instantiating every
   hypothesis of Theorem 2.2 simultaneously.

## Main declarations

- `Papers.arxiv_2108_04112.exists_giant_component_description`
- `Papers.arxiv_2108_04112.tendsto_giant_component_twoStageExtinctionProb`
- `Papers.arxiv_2108_04112.exists_giant_component`
- `Papers.arxiv_2108_04112.exists_giant_component_model_witness`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`):
- Theorem 2.2 (``, L357–367 & L1751–1815):
  `tendsto_giant_component_twoStageExtinctionProb`, `exists_giant_component`.
- Remark 2.3 (``, L369–371):
  `twoStageExtinctionProb_mem_Ico` (`Model`), `tendsto_giant_component_twoStageExtinctionProb`.
- Proposition 4.9 (``, L1578–1621):
  `exists_giant_component_description`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

private lemma hm_top_of_hkmn_poly_gt {d : ℕ} {k m : ℕ → ℕ}
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
  obtain ⟨κ, hκ⟩ := hm_poly
  have hrat : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) := by
    filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
  have hpol := hκ.eventually (gt_mem_nhds one_pos)
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨N, hN⟩ := (hrat.and (hpol.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    ((max M 1) ^ κ)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hgt, hdiv1, hbig⟩
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by
    by_contra hle; have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [h0] at hgt; linarith
  have hlt_pow : (max M 1) ^ κ < (m n : ℝ) ^ κ :=
    hbig.trans ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1)
  by_contra hltM
  exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((not_le.mp hltM).le.trans (le_max_left M 1)) κ) hlt_pow

/-- **Proposition 4.9 (``, L1578–1621)**: under the
assumptions of Theorem 2.2, there exists `β > 0` such that with probability tending to `1`, the
largest connected component `C` of `G_n` equals `{x | β * log m(n) ≤ #C_x}`, satisfies
`#C = largestComponentSize σ` and `β * log m(n) < #C`, and every other connected component of `G_n`
has size strictly below `β * log m(n)`. -/
theorem exists_giant_component_description {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    ∃ β > 0, Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
          (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
          #C = largestComponentSize σ ∧
          β * Real.log (m n : ℝ) < (#C : ℝ) ∧
          C = Finset.univ.filter (fun x : CompartmentVertex d (k n) (m n) ↦
            β * Real.log (m n : ℝ) ≤ (#(componentFinset σ x) : ℝ)) ∧
          ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
            (#(componentFinset σ x) : ℝ) < β * Real.log (m n : ℝ)})
      atTop (𝓝 1) := by
  have hm_top := hm_top_of_hkmn_poly_gt hkmn hm_poly
  obtain ⟨κ, hκ⟩ := hm_poly
  let K_exp : ℝ := (κ : ℝ) + 2
  obtain ⟨β₀, hβ₀, N_gap, hgap⟩ := exists_component_bound_hitting_time hd hconv hmgf hsuper
    hk_top hkmn ⟨κ, hκ⟩ K_exp (by positivity)
  let β : ℝ := β₀ + 1
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ, ?_⟩
  let τ₀ : ℝ := 1 / 12
  let α₀ : ℝ := (2 : ℝ) / 3 - τ₀ / 32
  have hα₀ : 0 < α₀ := by dsimp [α₀, τ₀]; norm_num
  have hmerge := tendsto_global_seed_and_merge hd hconv hmgf hsuper hk_top hkmn ⟨κ, hκ⟩
    (show (0 : ℝ) < τ₀ by dsimp [τ₀]; norm_num) (show τ₀ < 1 / 6 by dsimp [τ₀]; norm_num)
  let NoGap (n : ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | ∀ v : CompartmentVertex d (k n) (m n),
      ¬ (β₀ * Real.log (m n : ℝ) < (#(componentFinset σ v) : ℝ) ∧
        (#(componentFinset σ v) : ℝ) < (m n : ℝ) ^ ((2 : ℝ) / 3))}
  have hgap_c : Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real (NoGap n)ᶜ)
      atTop (𝓝 0) := by
    have hm_neg1 : Tendsto (fun n ↦ 4 * (m n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop one_pos).comp hm_top).const_mul 4
    have hrat : ∀ᶠ n in atTop, ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm_neg1
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (max 1 N_gap), hm_top.eventually_ge_atTop 2, hrat,
      hκ.eventually (gt_mem_nhds one_pos)] with n hn_max hm2 hrat2 hdiv1
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_max
    have hn_gap : N_gap ≤ n := (le_max_right _ _).trans hn_max
    have hsub : (NoGap n)ᶜ ⊆ ⋃ v ∈ (Finset.univ : Finset (CompartmentVertex d (k n) (m n))),
        {σ | β₀ * Real.log (m n : ℝ) < (#(componentFinset σ v) : ℝ) ∧
          (#(componentFinset σ v) : ℝ) < (m n : ℝ) ^ ((2 : ℝ) / 3)} := fun σ hnot ↦ by
      simp only [NoGap, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hnot
      obtain ⟨v, hv⟩ := hnot
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hv⟩
    have hu : (compartmentModelMeasure (deg n)).real (NoGap n)ᶜ ≤
        ∑ _v ∈ (Finset.univ : Finset (CompartmentVertex d (k n) (m n))),
          2 * (m n : ℝ) ^ (-K_exp) :=
      (measureReal_mono (μ := compartmentModelMeasure (deg n)) hsub (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun v _ ↦ hgap n hn_gap v))
    rw [Finset.sum_const, Finset.card_univ, card_compartmentVertex, nsmul_eq_mul] at hu
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith only [hm2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hkm_le : ((k n ^ d * m n : ℕ) : ℝ) ≤ 2 * (m n : ℝ) ^ κ := by
      have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hrat2).le
      have h2 : (n : ℝ) ≤ (m n : ℝ) ^ κ := ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1).le
      push_cast; linarith
    have hrp_eq : (m n : ℝ) ^ κ * (m n : ℝ) ^ (-K_exp) = (m n : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (m n : ℝ) κ, ← Real.rpow_add hm_pos]; congr 1; dsimp [K_exp]; ring
    have hrp_le : (m n : ℝ) ^ (-(2 : ℝ)) ≤ (m n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hm2]) (by norm_num)
    calc (compartmentModelMeasure (deg n)).real (NoGap n)ᶜ
        ≤ ((k n ^ d * m n : ℕ) : ℝ) * (2 * (m n : ℝ) ^ (-K_exp)) := hu
      _ ≤ (2 * (m n : ℝ) ^ κ) * (2 * (m n : ℝ) ^ (-K_exp)) :=
          mul_le_mul_of_nonneg_right hkm_le (by positivity)
      _ = 4 * ((m n : ℝ) ^ κ * (m n : ℝ) ^ (-K_exp)) := by ring
      _ = 4 * (m n : ℝ) ^ (-(2 : ℝ)) := by rw [hrp_eq]
      _ ≤ 4 * (m n : ℝ) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hrp_le (by norm_num)
  let MergeEv (n : ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
      (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
      (∀ i : CompartmentIdx d (k n),
        (1 / 2 : ℝ) * (m n : ℝ) ^ α₀ ≤
          (#(C ∩ compartmentFinset d (k n) (m n) i) : ℝ)) ∧
      (∀ x : CompartmentVertex d (k n) (m n),
        (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) →
          componentFinset σ x = C)}
  have hmerge_c : Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real (MergeEv n)ᶜ)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 - (compartmentModelMeasure (deg n)).real (MergeEv n))
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmerge
    exact h1.congr fun _ ↦ (probReal_compl_eq_one_sub MeasurableSet.of_discrete).symm
  let Desc (n : ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
      (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
      #C = largestComponentSize σ ∧
      β * Real.log (m n : ℝ) < (#C : ℝ) ∧
      C = Finset.univ.filter (fun x : CompartmentVertex d (k n) (m n) ↦
        β * Real.log (m n : ℝ) ≤ (#(componentFinset σ x) : ℝ)) ∧
      ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
        (#(componentFinset σ x) : ℝ) < β * Real.log (m n : ℝ)}
  have hev_log : ∀ᶠ n in atTop,
      (1 : ℝ) ≤ Real.log (m n : ℝ) ∧
      β * Real.log (m n : ℝ) < (1 / 2 : ℝ) * (m n : ℝ) ^ α₀ := by
    have hl := ((log_pow_div_rpow_tendsto_zero_gc 1 hα₀).comp hm_top).eventually
      (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hβ))
    filter_upwards [hm_top.eventually_ge_atTop (Real.exp 1), hl] with n hme1 hl_n
    dsimp only [Function.comp_def] at hl_n
    rw [pow_one] at hl_n
    have hm_pos : (0 : ℝ) < (m n : ℝ) := (Real.exp_pos 1).trans_le hme1
    have hlog1 : (1 : ℝ) ≤ Real.log (m n : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hme1
    have hlt := (lt_div_iff₀ hβ).mp
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos α₀)).mp hl_n |>.trans_eq
        (div_mul_eq_mul_div _ _ _))
    exact ⟨hlog1, by linarith only [hlt]⟩
  have hdesc_c : Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real (Desc n)ᶜ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hmerge_c.add hgap_c) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hev_log, hm_top.eventually_ge_atTop 1] with n ⟨hlog1, hlog_lt⟩ hm1
    have hsub : (Desc n)ᶜ ⊆ (MergeEv n)ᶜ ∪ (NoGap n)ᶜ := fun σ hnot ↦ by
      by_contra hboth
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, Classical.not_not] at hboth
      obtain ⟨⟨C, ⟨v₀, hv₀⟩, hC_i, hC_abs⟩, hng⟩ := hboth
      have hC_gt : β * Real.log (m n : ℝ) < (#C : ℝ) :=
        hlog_lt.trans_le ((hC_i 0).trans
          (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)))
      have hother : ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
          (#(componentFinset σ x) : ℝ) < β * Real.log (m n : ℝ) := fun x hne ↦ by
        by_contra hge
        have hgt0 : β₀ * Real.log (m n : ℝ) < (#(componentFinset σ x) : ℝ) := by
          dsimp [β] at hge; linarith [not_lt.mp hge, hlog1]
        have hge23 : (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (#(componentFinset σ x) : ℝ) := by
          by_contra hlt23; exact hng x ⟨hgt0, not_le.mp hlt23⟩
        have hge12 : (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans hge23
        exact hne (hC_abs x hge12)
      have hC_eq_f : C = Finset.univ.filter (fun x : CompartmentVertex d (k n) (m n) ↦
          β * Real.log (m n : ℝ) ≤ (#(componentFinset σ x) : ℝ)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hx ↦ ?_, fun hge ↦ ?_⟩
        · have hcx : componentFinset σ x = C :=
            hv₀ ▸ componentFinset_eq_of_mem (hv₀ ▸ hx)
          exact (hcx ▸ hC_gt).le
        · by_contra hx_not
          have hne : componentFinset σ x ≠ C := fun heq ↦
            hx_not (heq ▸ self_mem_componentFinset σ x)
          exact (not_le_of_gt (hother x hne)) hge
      have hC_max : #C = largestComponentSize σ := by
        refine le_antisymm (hv₀ ▸ card_componentFinset_le_largestComponentSize σ v₀) ?_
        rw [largestComponentSize_def]
        refine Finset.sup_le fun x _ ↦ ?_
        by_cases heq : componentFinset σ x = C
        · rw [heq]
        · exact_mod_cast ((hother x heq).trans hC_gt).le
      exact hnot ⟨C, ⟨v₀, hv₀⟩, hC_max, hC_gt, hC_eq_f, hother⟩
    exact (measureReal_mono (μ := compartmentModelMeasure (deg n)) hsub).trans
      (measureReal_union_le _ _)
  have h1_sub : Tendsto (fun n ↦ 1 - (compartmentModelMeasure (deg n)).real (Desc n)ᶜ)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hdesc_c
  refine h1_sub.congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  ring

/-- **Theorem 2.2 & Remark 2.3 (explicit `twoStageExtinctionProb D` form)**: under the assumptions
of Theorem 2.2 (with `hk_top : ∀ᶠ n in atTop, 3 ≤ k n`), `twoStageExtinctionProb D ∈ [0, 1)`,
`largestComponentSize σ / n → 1 - twoStageExtinctionProb D` in probability, and there exists
`β > 0` such that with high probability every other connected component has size at most
`β * log m(n)`. -/
theorem tendsto_giant_component_twoStageExtinctionProb {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    twoStageExtinctionProb D ∈ Set.Ico (0 : ℝ) 1 ∧
    (∀ ε > 0, Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ε < |(largestComponentSize σ : ℝ) / (n : ℝ) - (1 - twoStageExtinctionProb D)|})
      atTop (𝓝 0)) ∧
    ∃ β > 0, Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
          (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
          #C = largestComponentSize σ ∧
          ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
            (#(componentFinset σ x) : ℝ) ≤ β * Real.log (m n : ℝ)})
      atTop (𝓝 1) := by
  have hρ := twoStageExtinctionProb_mem_Ico hmgf hsuper
  obtain ⟨β, hβ, hdesc⟩ := exists_giant_component_description hd hconv hmgf hsuper
    hk_top hkmn hm_poly
  refine ⟨hρ, fun ε hε ↦ ?_, β, hβ, ?_⟩
  · let Desc (n : ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
      {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
        (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
        #C = largestComponentSize σ ∧
        β * Real.log (m n : ℝ) < (#C : ℝ) ∧
        C = Finset.univ.filter (fun x : CompartmentVertex d (k n) (m n) ↦
          β * Real.log (m n : ℝ) ≤ (#(componentFinset σ x) : ℝ)) ∧
        ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
          (#(componentFinset σ x) : ℝ) < β * Real.log (m n : ℝ)}
    have hdesc_c : Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real (Desc n)ᶜ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 1 - (compartmentModelMeasure (deg n)).real (Desc n))
          atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdesc
      exact h1.congr fun _ ↦ (probReal_compl_eq_one_sub MeasurableSet.of_discrete).symm
    have hsm := tendsto_prob_abs_smallComponent_fraction_sub_extProb hd hconv hmgf hsuper
      hk_top hkmn hm_poly β hβ (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdesc_c.add hsm) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with n hrat
    rw [Real.dist_eq] at hrat
    let Small (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
      Finset.univ.filter fun v : CompartmentVertex d (k n) (m n) ↦
        (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)
    have hsub : {σ | ε < |(largestComponentSize σ : ℝ) / (n : ℝ) -
          (1 - twoStageExtinctionProb D)|} ⊆
        (Desc n)ᶜ ∪ {σ | ε / 2 < |((Small σ).card : ℝ) / (n : ℝ) - twoStageExtinctionProb D|} := by
      intro σ hgt
      by_cases hσd : σ ∈ Desc n
      · right
        obtain ⟨C, ⟨v₀, hv₀⟩, hC_max, hC_gt, _, hother⟩ := hσd
        have hdisj : Disjoint C (Small σ) := Finset.disjoint_left.mpr fun x hxC hxs ↦ by
          have hcx : componentFinset σ x = C := hv₀ ▸ componentFinset_eq_of_mem (hv₀ ▸ hxC)
          exact (not_le_of_gt (hcx ▸ hC_gt)) (Finset.mem_filter.mp hxs).2
        have hunion : C ∪ Small σ = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hxC : x ∈ C
          · exact .inl hxC
          · have hne : componentFinset σ x ≠ C := fun heq ↦
              hxC (heq ▸ self_mem_componentFinset σ x)
            exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hother x hne).le⟩)
        have hcard_add : largestComponentSize σ + (Small σ).card = k n ^ d * m n := by
          rw [← hC_max, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
            card_compartmentVertex]
        have hcard_r : (largestComponentSize σ : ℝ) =
            (k n : ℝ) ^ d * (m n : ℝ) - ((Small σ).card : ℝ) := by
          have h1 : (largestComponentSize σ : ℝ) + ((Small σ).card : ℝ) =
              (k n : ℝ) ^ d * (m n : ℝ) := by exact_mod_cast hcard_add
          linarith
        have hdiff_eq : (largestComponentSize σ : ℝ) / (n : ℝ) - (1 - twoStageExtinctionProb D) =
            (((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) - 1) -
              (((Small σ).card : ℝ) / (n : ℝ) - twoStageExtinctionProb D) := by
          rw [hcard_r, sub_div]; ring
        rw [Set.mem_ofPred_eq, hdiff_eq] at hgt
        rw [Set.mem_ofPred_eq]
        have htri := abs_sub_le (((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) - 1) 0
          (((Small σ).card : ℝ) / (n : ℝ) - twoStageExtinctionProb D)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith
      · exact .inl hσd
    exact (measureReal_mono (μ := compartmentModelMeasure (deg n)) hsub).trans
      (measureReal_union_le _ _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdesc tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono (μ := compartmentModelMeasure (deg n))
        (fun σ ⟨C, hv₀, hmax, _, _, hother⟩ ↦ ⟨C, hv₀, hmax, fun x hx ↦ (hother x hx).le⟩))
      (Eventually.of_forall fun n ↦
        (measureReal_mono (μ := compartmentModelMeasure (deg n))
          (Set.subset_univ _)).trans_eq probReal_univ)

/-- **Theorem 2.2 (``, L357–367 & L1751–1815)**: for the compartment
model on the `d`-dimensional torus with `k(n) → ∞`, `k(n)^d * m(n) / n → 1`, `n / m(n)^κ → 0`, and
convergent degree sequence `d_n → D` satisfying `E[D(D - 2)] > 0` and `E[e^{t D}] < ∞`, there
exists `ρ ∈ [0, 1)` (`ρ = twoStageExtinctionProb D`) such that `L₁(G_n) / n → 1 - ρ` in
probability, and with high probability no other cluster has size exceeding `β * log m(n)` for some
`β > 0`. -/
theorem exists_giant_component {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_inf : Tendsto k atTop atTop)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ρ = twoStageExtinctionProb D ∧
      (∀ ε > 0, Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
          {σ | ε < |(largestComponentSize σ : ℝ) / (n : ℝ) - (1 - ρ)|})
        atTop (𝓝 0)) ∧
      ∃ β > 0, Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
          {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
            (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
            #C = largestComponentSize σ ∧
            ∀ x : CompartmentVertex d (k n) (m n), componentFinset σ x ≠ C →
              (#(componentFinset σ x) : ℝ) ≤ β * Real.log (m n : ℝ)})
        atTop (𝓝 1) := by
  obtain ⟨hρ, hlim, β, hβ, hcl⟩ := tendsto_giant_component_twoStageExtinctionProb hd hconv
    hmgf hsuper (hk_inf.eventually_ge_atTop 3) hkmn hm_poly
  exact ⟨twoStageExtinctionProb D, hρ, rfl, hlim, β, hβ, hcl⟩

/-- **Joint non-vacuity witness for Theorem 2.2**: on the `1`-dimensional circle (`d = 1`) with
`k(n) = m(n) = max 1 (Nat.sqrt n)`, `3`-regular degree sequence `deg n _ = 3`, and limiting law
`D = Measure.dirac 3`, every hypothesis of `exists_giant_component` holds simultaneously (with
`twoStageExtinctionProb (Measure.dirac 3) = 0`, so `L₁(G_n) / n → 1` in probability). -/
theorem exists_giant_component_model_witness :
    let k : ℕ → ℕ := fun n ↦ max 1 (Nat.sqrt n)
    let m : ℕ → ℕ := fun n ↦ max 1 (Nat.sqrt n)
    let deg : ∀ n, CompartmentVertex 1 (k n) (m n) → ℕ := fun _ _ ↦ 3
    let D : Measure ℕ := Measure.dirac 3
    (∀ n, 0 < k n) ∧
    ConvergentDegreeSeq k m deg D ∧
    (∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D) ∧
    (0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 1 * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1) ∧
    (∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) := by
  intro k m deg D
  have hk_pos : ∀ n, 0 < k n := fun _ ↦ Nat.pos_of_ne_zero (by dsimp [k]; omega)
  have hsqrt_top : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩)
  have hk_inf : Tendsto k atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨b * b, fun n hn ↦ (Nat.le_sqrt.mpr hn).trans (le_max_right 1 _)⟩
  refine ⟨hk_pos, convergentDegreeSeq_iff.mpr
    ⟨fun ε hε ↦ ⟨1, fun n _ i j ↦ ?_⟩, fun ε hε ↦ ⟨1, fun n _ i ↦ ?_⟩⟩,
    ⟨1, one_pos, integrable_dirac (by simp)⟩, ?_, hk_inf, ?_, ⟨3, ?_⟩⟩
  · have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (show 0 < m n by dsimp [m]; omega)
    by_cases hj : j = 3
    · subst hj
      have hdc : degCount (deg n) i 3 = m n := by
        simp [degCount_def, deg, card_compartmentFinset]
      have hdr : D.real {3} = 1 := by
        simp [D, Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      rw [hdc, div_self hm_pos.ne', hdr, sub_self, abs_zero]; exact hε
    · have hdc : degCount (deg n) i j = 0 := by simp [degCount_def, deg, Ne.symm hj]
      have hdr : D.real {j} = 0 := by
        simp [D, Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete, Ne.symm hj]
      rw [hdc, Nat.cast_zero, zero_div, hdr, sub_zero, abs_zero]; exact hε
  · have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (show 0 < m n by dsimp [m]; omega)
    have hht : halfTotalDeg (deg n) i = (3 / 2 : ℝ) * (m n : ℝ) := by
      simp [halfTotalDeg_def, deg, card_compartmentFinset]; ring
    have hint : ∫ r : ℕ, (r : ℝ) ∂D = 3 := by simp [D, integral_dirac]
    rw [hht, mul_div_cancel_right₀ _ hm_pos.ne', hint]; simpa using hε
  · rw [show D = Measure.dirac 3 from rfl, integral_dirac]; norm_num
  · have hlow : Tendsto (fun n : ℕ ↦ 1 - 3 / (Nat.sqrt n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hs1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn1
      have hk_eq : k n = Nat.sqrt n := max_eq_right hs1
      have hm_eq : m n = Nat.sqrt n := max_eq_right hs1
      have hn_lt := Nat.lt_succ_sqrt n
      have hsub_n : (n : ℝ) - 3 * (Nat.sqrt n : ℝ) ≤ ((Nat.sqrt n : ℝ) ^ 2) := by
        have hnat : n ≤ Nat.sqrt n * Nat.sqrt n + 3 * Nat.sqrt n := by
          simp only [Nat.succ_eq_add_one] at hn_lt; nlinarith [hn_lt, hs1]
        have hcast : (n : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + 3 * (Nat.sqrt n : ℝ) := by
          exact_mod_cast hnat
        nlinarith [hcast]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast hs1
      have hsn_le : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.sqrt_le n
      rw [pow_one, hk_eq, hm_eq, ← sq, le_div_iff₀ hn_pos]
      have h3div : (3 / (Nat.sqrt n : ℝ)) * (n : ℝ) ≥ 3 * (Nat.sqrt n : ℝ) - 0 := by
        rw [sub_zero, div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hs_pos]
        nlinarith [hsn_le]
      linarith [hsub_n, h3div]
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hs1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn1
      rw [pow_one, show k n = Nat.sqrt n from max_eq_right hs1,
        show m n = Nat.sqrt n from max_eq_right hs1, div_le_one (by exact_mod_cast hn1)]
      exact_mod_cast Nat.sqrt_le n
  · have hup : Tendsto (fun n : ℕ ↦ 4 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hs1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn1
    have hm_eq : m n = Nat.sqrt n := max_eq_right hs1
    have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast hs1
    have hn_le : (n : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) ^ 2 := by
      have h1 : n ≤ 4 * (Nat.sqrt n * Nat.sqrt n) := by nlinarith [Nat.lt_succ_sqrt n, hs1]
      have h2 : (n : ℝ) ≤ 4 * ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) := by exact_mod_cast h1
      nlinarith [h2]
    rw [hm_eq, div_le_div_iff₀ (pow_pos hs_pos 3) hs_pos]
    nlinarith [hn_le, hs_pos]

end Papers.arxiv_2108_04112
