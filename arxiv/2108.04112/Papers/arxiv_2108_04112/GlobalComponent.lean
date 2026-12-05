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

public import Papers.arxiv_2108_04112.PairMerge
public import Papers.arxiv_2108_04112.LocalExploration

/-!
# Proposition 4.8: Connecting Local Components into a Global Seed (`GlobalComponent`)

This module formalizes Section 4.2.2 (``, L1391–1484) and
Proposition 4.8 (``) of Ivan Kryven and Rik Versendaal,
*Giant component in the configuration model under geometric constraints* (`arXiv:2108.04112`),
under standard Lean axioms:

1. `tendsto_global_seed_and_merge`: with high probability, there exists a single connected
   component `C = componentFinset σ v₀` in `G_n` that simultaneously occupies at least
   `(1 / 2) m(n)^{2/3 - τ/32}` vertices in every compartment `i ∈ (ℤ / k(n)ℤ)^d` and absorbs every
   vertex `x` whose component has size `#(componentFinset σ x) ≥ m(n)^{1/2}`.
2. `tendsto_large_global_component` (**Proposition 4.8**, ``,
   L1444–1484): for every `τ ∈ (0, 1 / 6)` and every `ε > 0`, with high probability there exists a
   connected component `C` of `G_n` with `|C ∩ C_i^n| ≥ ε m(n)^{2/3 - τ}` for all `i ∈ [k(n)]^d`.

## Main declarations

- `Papers.arxiv_2108_04112.tendsto_global_seed_and_merge`
- `Papers.arxiv_2108_04112.tendsto_large_global_component`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.2.2, L1391–1484):
- Proposition 4.8 (``, L1444–1484):
  `tendsto_large_global_component`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

private lemma hm_top_of_hkmn_poly_gc {d : ℕ} {k m : ℕ → ℕ}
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

private lemma measureReal_iUnion_fintype_le {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (A : ι → Set α) :
    μ.real (⋃ i : ι, A i) ≤ ∑ i : ι, μ.real (A i) := by
  have heq : (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by simp
  rw [heq]
  exact measureReal_biUnion_finset_le Finset.univ A

/-- **Global seed-and-merge theorem**: for every `τ ∈ (0, 1 / 6)`, with probability tending to `1`,
there exists a single connected component `C = componentFinset σ v₀` in `G_n` containing at least
`(1 / 2) m(n)^{2/3 - τ/32}` vertices in every compartment `i` and absorbing every vertex `x` whose
component has size `#(componentFinset σ x) ≥ m(n)^{1/2}`. -/
theorem tendsto_global_seed_and_merge {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ6 : τ < 1 / 6) :
    Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
          (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
          (∀ i : CompartmentIdx d (k n),
            (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) ≤
              (#(C ∩ compartmentFinset d (k n) (m n) i) : ℝ)) ∧
          (∀ x : CompartmentVertex d (k n) (m n),
            (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) →
              componentFinset σ x = C)})
      atTop (𝓝 1) := by
  have hm_top := hm_top_of_hkmn_poly_gc hkmn hm_poly
  obtain ⟨κ, hκ⟩ := hm_poly
  let K_exp : ℝ := (κ : ℝ) + 2
  obtain ⟨θ, hθ, N_pm, hpm⟩ := exists_pair_merge_bound hd hconv hmgf hsuper hk_top hm_top
    τ K_exp hτ0 hτ6 (by positivity)
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  have hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D := (integral_nonneg fun _ ↦ Nat.cast_nonneg _).lt_of_ne'
    fun hz ↦ hsuper.ne' (integral_eq_zero_of_ae (by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) hInt1).mp hz]
        with r hr; simp [hr]))
  obtain ⟨C_b, hCb_pos, c_b, hcb_pos, hbal_ev⟩ :=
    exists_macroBalancedMatching_prob hd hconv hInt1 hμD_pos hk_top hθ
  have hbal_small : ∀ᶠ n in atTop,
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤
        (m n : ℝ) ^ (-K_exp) := by
    have hrat : ∀ᶠ n in atTop, ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    have hpol := hκ.eventually (gt_mem_nhds one_pos)
    have hpow_exp : Tendsto (fun x : ℝ ↦ (2 * C_b) * (x ^ (2 * κ + 2) * Real.exp (-c_b * x)))
        atTop (𝓝 0) := by
      have hb := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * κ + 2)).comp
        (Tendsto.const_mul_atTop hcb_pos tendsto_id)
      refine ((hb.const_mul ((2 * C_b) * c_b⁻¹ ^ (2 * κ + 2))).congr fun x ↦ ?_).trans (by simp)
      dsimp only [Function.comp_apply, id_eq]
      calc ((2 * C_b) * c_b⁻¹ ^ (2 * κ + 2)) * ((c_b * x) ^ (2 * κ + 2) * Real.exp (-(c_b * x)))
          = (2 * C_b) * ((c_b⁻¹ * c_b) ^ (2 * κ + 2) * (x ^ (2 * κ + 2) * Real.exp (-c_b * x))) :=
            by rw [mul_pow, neg_mul]; ring
        _ = _ := by rw [inv_mul_cancel₀ hcb_pos.ne', one_pow, one_mul]
    filter_upwards [hbal_ev, hrat, hpol, hm_top.eventually_ge_atTop 2, eventually_ge_atTop 1,
      (hpow_exp.comp hm_top).eventually (gt_mem_nhds one_pos)]
      with n hbal hrat2 hdiv1 hm2 hn1 hsmall
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith
    have hk_le : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hrat2).le
      nlinarith [show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
    have hn_le : (n : ℝ) ≤ (m n : ℝ) ^ κ := ((div_lt_one (by positivity)).mp hdiv1).le
    have hk_m_le : (k n : ℝ) ^ d ≤ 2 * (m n : ℝ) ^ κ :=
      hk_le.trans (mul_le_mul_of_nonneg_left hn_le (by norm_num))
    have hmk : (m n : ℝ) ^ K_exp ≤ (m n : ℝ) ^ (κ + 2 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; rfl)
    have hprod_le : (m n : ℝ) ^ K_exp *
        (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤ 1 := by
      calc (m n : ℝ) ^ K_exp *
              (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ}
          ≤ (m n : ℝ) ^ (κ + 2 : ℕ) * (C_b * (2 * (m n : ℝ) ^ κ) * Real.exp (-c_b * (m n : ℝ))) :=
            mul_le_mul hmk (hbal.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_m_le hCb_pos.le) (Real.exp_pos _).le))
              measureReal_nonneg (by positivity)
        _ = (2 * C_b) * ((m n : ℝ) ^ (2 * κ + 2) * Real.exp (-c_b * (m n : ℝ))) := by
            rw [show 2 * κ + 2 = (κ + 2) + κ by omega, pow_add]; ring
        _ ≤ 1 := hsmall.le
    rw [Real.rpow_neg (by positivity), ← one_div,
      le_div_iff₀' (Real.rpow_pos_of_pos (by positivity) _)]
    exact hprod_le
  let Good (n : ℕ) : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
      (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
      (∀ i : CompartmentIdx d (k n),
        (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) ≤
          (#(C ∩ compartmentFinset d (k n) (m n) i) : ℝ)) ∧
      (∀ x : CompartmentVertex d (k n) (m n),
        (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) →
          componentFinset σ x = C)}
  have hcompl_tend : Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real (Good n)ᶜ)
      atTop (𝓝 0) := by
    have hm_neg1 : Tendsto (fun n ↦ (4 * (d : ℝ) + 5) * (m n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop one_pos).comp hm_top).const_mul (4 * (d : ℝ) + 5)
    have hrat : ∀ᶠ n in atTop, ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
      filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm_neg1
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (max 1 N_pm), hbal_small, hrat,
      hκ.eventually (gt_mem_nhds one_pos)] with n hn_max hb_sm hrat2 hdiv1
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_max
    have hn_pm : N_pm ≤ n := (le_max_right _ _).trans hn_max
    obtain ⟨hk3, hx4, hhalf_seed, v_seed, GoodSeed, hseed_all, hmerge_all⟩ := hpm n hn_pm
    let μ := compartmentModelMeasure (deg n)
    let E₀ := {σ | IsMacroBalancedMatching (deg n) θ σ}
    let B₁ := ⋃ i : CompartmentIdx d (k n), E₀ \ GoodSeed i
    let B₂ := ⋃ x : CompartmentVertex d (k n) (m n),
      ⋃ i ∈ ProbabilityTheory.torusBall x.1 1,
        E₀ ∩ GoodSeed i ∩ {σ | (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) ∧
          componentFinset σ x ≠ componentFinset σ (v_seed i σ)}
    have hsub_c : (Good n)ᶜ ⊆ E₀ᶜ ∪ B₁ ∪ B₂ := fun σ hnot ↦ by
      by_contra hgood
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, Classical.not_not] at hgood
      obtain ⟨⟨hE, hnb1⟩, hnb2⟩ := hgood
      have hgs : ∀ i, σ ∈ GoodSeed i := fun i ↦ by
        by_contra hi; exact hnb1 (Set.mem_iUnion.mpr ⟨i, hE, hi⟩)
      have hmg : ∀ x, ∀ i ∈ ProbabilityTheory.torusBall x.1 1,
          (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) →
          componentFinset σ x = componentFinset σ (v_seed i σ) := fun x i hi hcx ↦ by
        by_contra hne
        exact hnb2 (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion₂.mpr ⟨i, hi, ⟨hE, hgs i⟩, hcx, hne⟩⟩)
      have hall_eq : ∀ i : CompartmentIdx d (k n),
          componentFinset σ (v_seed i σ) = componentFinset σ (v_seed 0 σ) :=
        torus_eq_of_forall_areAllowedCompartments fun i j hij ↦ by
          obtain ⟨hvj_mem, hvj_card⟩ := (hseed_all j).2 σ ⟨hE, hgs j⟩
          have hib : i ∈ ProbabilityTheory.torusBall (v_seed j σ).1 1 :=
            mem_torusBall_one_iff_areAllowedCompartments.mpr
              ((mem_compartmentFinset.mp hvj_mem).symm ▸ hij.symm)
          have hcj : (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ (v_seed j σ)) : ℝ) :=
            hhalf_seed.trans (hvj_card.trans
              (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)))
          exact (hmg (v_seed j σ) i hib hcj).symm
      refine hnot ⟨componentFinset σ (v_seed 0 σ), ⟨v_seed 0 σ, rfl⟩, fun i ↦ ?_, fun x hcx ↦ ?_⟩
      · rw [← hall_eq i]; exact ((hseed_all i).2 σ ⟨hE, hgs i⟩).2
      · have hxb : x.1 ∈ ProbabilityTheory.torusBall x.1 1 :=
          mem_torusBall_one_iff_areAllowedCompartments.mpr (areAllowedCompartments_refl x.1)
        exact (hmg x x.1 hxb hcx).trans (hall_eq x.1)
    have hE0_le1 : μ.real E₀ ≤ 1 :=
      (measureReal_mono (μ := μ) (Set.subset_univ E₀)).trans_eq probReal_univ
    have hb1_le : μ.real B₁ ≤ ((k n : ℝ) ^ d) * (m n : ℝ) ^ (-K_exp) := by
      refine (measureReal_iUnion_fintype_le μ _).trans ?_
      calc ∑ i : CompartmentIdx d (k n), μ.real (E₀ \ GoodSeed i)
          ≤ ∑ _i : CompartmentIdx d (k n), (m n : ℝ) ^ (-K_exp) * 1 :=
            Finset.sum_le_sum fun i _ ↦ ((hseed_all i).1).trans
              (mul_le_mul_of_nonneg_left hE0_le1 (by positivity))
        _ = ((k n : ℝ) ^ d) * (m n : ℝ) ^ (-K_exp) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
    have hb2_le : μ.real B₂ ≤
        ((k n : ℝ) ^ d * (m n : ℝ)) * (2 * (d : ℝ) + 1) * (m n : ℝ) ^ (-K_exp) := by
      refine (measureReal_iUnion_fintype_le μ _).trans ?_
      calc ∑ x : CompartmentVertex d (k n) (m n), μ.real (⋃ i ∈ ProbabilityTheory.torusBall x.1 1,
              E₀ ∩ GoodSeed i ∩ {σ | (m n : ℝ) ^ ((1 : ℝ) / 2) ≤ (#(componentFinset σ x) : ℝ) ∧
                componentFinset σ x ≠ componentFinset σ (v_seed i σ)})
          ≤ ∑ x : CompartmentVertex d (k n) (m n),
              ∑ i ∈ ProbabilityTheory.torusBall x.1 1, (m n : ℝ) ^ (-K_exp) * 1 :=
            Finset.sum_le_sum fun x _ ↦ (measureReal_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun i hi ↦ (hmerge_all i x
                (mem_torusBall_one_iff_areAllowedCompartments.mp hi).symm).trans
                  (mul_le_mul_of_nonneg_left hE0_le1 (by positivity)))
        _ = ((k n : ℝ) ^ d * (m n : ℝ)) * (2 * (d : ℝ) + 1) * (m n : ℝ) ^ (-K_exp) := by
            have hinner (x : CompartmentVertex d (k n) (m n)) :
                ∑ _i ∈ ProbabilityTheory.torusBall x.1 1, (m n : ℝ) ^ (-K_exp) * 1 =
                  (2 * (d : ℝ) + 1) * (m n : ℝ) ^ (-K_exp) := by
              rw [Finset.sum_const, torusBall_one_card_eq hk3 x.1, nsmul_eq_mul]; push_cast; ring
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_compartmentVertex,
              nsmul_eq_mul]; push_cast; ring
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith only [hx4]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hkm_le : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hrat2).le
    have hk_le : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
      nlinarith [hkm_le, hx4, show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
    have hn_le : (n : ℝ) ≤ (m n : ℝ) ^ κ := ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1).le
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have htot_cnt : 1 + (k n : ℝ) ^ d + ((k n : ℝ) ^ d * (m n : ℝ)) * (2 * (d : ℝ) + 1) ≤
        (4 * (d : ℝ) + 5) * (m n : ℝ) ^ κ := by
      have h1 : 1 + (k n : ℝ) ^ d + ((k n : ℝ) ^ d * (m n : ℝ)) * (2 * (d : ℝ) + 1) ≤
          (4 * (d : ℝ) + 5) * (n : ℝ) := by nlinarith [hk_le, hkm_le, h1_le_n]
      exact h1.trans (mul_le_mul_of_nonneg_left hn_le (by positivity))
    have hrp_eq : (m n : ℝ) ^ κ * (m n : ℝ) ^ (-K_exp) = (m n : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (m n : ℝ) κ, ← Real.rpow_add hm_pos]
      congr 1; dsimp [K_exp]; ring
    have hrp_le : (m n : ℝ) ^ (-(2 : ℝ)) ≤ (m n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by norm_num)
    have hun : μ.real (Good n)ᶜ ≤ μ.real E₀ᶜ + μ.real B₁ + μ.real B₂ :=
      (measureReal_mono (μ := μ) hsub_c).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    have hsum3 : μ.real E₀ᶜ + μ.real B₁ + μ.real B₂ ≤
        (1 + (k n : ℝ) ^ d + ((k n : ℝ) ^ d * (m n : ℝ)) * (2 * (d : ℝ) + 1)) *
          (m n : ℝ) ^ (-K_exp) := by
      have hb0 : μ.real E₀ᶜ ≤ (m n : ℝ) ^ (-K_exp) := hb_sm
      linarith [hb0, hb1_le, hb2_le]
    calc μ.real (Good n)ᶜ ≤ (1 + (k n : ℝ) ^ d + ((k n : ℝ) ^ d * (m n : ℝ)) *
            (2 * (d : ℝ) + 1)) * (m n : ℝ) ^ (-K_exp) := hun.trans hsum3
      _ ≤ ((4 * (d : ℝ) + 5) * (m n : ℝ) ^ κ) * (m n : ℝ) ^ (-K_exp) :=
          mul_le_mul_of_nonneg_right htot_cnt (Real.rpow_nonneg hm_pos.le _)
      _ = (4 * (d : ℝ) + 5) * (m n : ℝ) ^ (-(2 : ℝ)) := by rw [mul_assoc, hrp_eq]
      _ ≤ (4 * (d : ℝ) + 5) * (m n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp_le (by positivity)
  have h1_sub : Tendsto (fun n ↦ 1 - (compartmentModelMeasure (deg n)).real (Good n)ᶜ)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hcompl_tend
  refine h1_sub.congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  ring

/-- **Proposition 4.8 (``, L1444–1484)**: under the assumptions
of Theorem 2.2, for every `τ ∈ (0, 1 / 6)` and every `ε > 0`, with probability tending to `1`
there exists a connected component `C` in `G_n` containing at least `ε * m(n)^{2/3 - τ}` vertices
in every compartment `i ∈ (ℤ / k(n)ℤ)^d`. -/
theorem tendsto_large_global_component {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ6 : τ < 1 / 6) (hε : 0 < ε) :
    Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ∃ C : Finset (CompartmentVertex d (k n) (m n)),
          (∃ v₀ : CompartmentVertex d (k n) (m n), C = componentFinset σ v₀) ∧
          ∀ i : CompartmentIdx d (k n),
            ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) ≤
              (#(C ∩ compartmentFinset d (k n) (m n) i) : ℝ)})
      atTop (𝓝 1) := by
  have hm_top := hm_top_of_hkmn_poly_gc hkmn hm_poly
  have hmain := tendsto_global_seed_and_merge hd hconv hmgf hsuper hk_top hkmn hm_poly hτ0 hτ6
  have hev_eps : ∀ᶠ n in atTop,
      ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) ≤ (1 / 2 : ℝ) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) := by
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < 31 * τ / 32)).comp hm_top).eventually
      (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hε))
    filter_upwards [hm_top.eventually_gt_atTop 0, hr] with n hm_pos hr_n
    dsimp only [Function.comp_def] at hr_n
    have hsplit : (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) =
        (m n : ℝ) ^ (-(31 * τ / 32)) * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ / 32) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have hle : ε * (m n : ℝ) ^ (-(31 * τ / 32)) ≤ 1 / 2 := by
      have := (lt_div_iff₀ hε).mp hr_n; linarith only [this]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hm_pos.le _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦
      (measureReal_mono (μ := compartmentModelMeasure (deg n))
        (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [hev_eps] with n heps
  exact measureReal_mono (μ := compartmentModelMeasure (deg n))
    (fun σ ⟨C, hv₀, hC, _⟩ ↦ ⟨C, hv₀, fun i ↦ heps.trans (hC i)⟩)

end Papers.arxiv_2108_04112
