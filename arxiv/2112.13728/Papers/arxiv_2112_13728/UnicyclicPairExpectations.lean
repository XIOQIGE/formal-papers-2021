module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.TreePairExpectations

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Type 2 Unicyclic-Pair Expectation Asymptotics

This module establishes the uniform asymptotic expectation `𝔼[Z_{w₁} Z_{w₂}] → ψ_β(ρ_{i j}; r) / β`
across all Type 2 unicyclic walk pairs `(w₁, w₂)` sharing a common cycle of length `2r` (`r ≥ 2`)
in arXiv:2112.13728v1 (Section 2).

## Main declarations

- `Papers.arxiv_2112_13728.tendsto_unicyclicPair_centeredWalkMonomial_cov`: uniform Type 2
  unicyclic-pair covariance limit `ψ_β(ρ_{i j}; r) / β`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, evaluation of
  `𝔼[Z_{w₁} Z_{w₂}]` on Type 2 unicyclic pairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

section UnicyclicPairExpectations
private lemma walkMonomial_reverse {Ω 𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (A : ℕ → ℕ → Ω → 𝔽)
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) (ω : Ω) :
    walkMonomial A w.reverse ω = walkMonomial A w ω := by
  simpa [walkMonomial_def, walkStep_def, BipartiteClosedWalk.reverse_edgeAt] using
    dysonRe_alternating_reverse p fun k : Fin (2 * p) ↦ A ((w.edgeAt k).1) ((w.edgeAt k).2) ω

private lemma integral_walkMonomial_eq_zero_of_edgeMult_eq_one {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {A : ℕ → ℕ → Ω → 𝔽} (hA_ind : IsIndependentDysonArray A P)
    {B : ℝ} (_hB : 0 ≤ B) (hA_bd : ∀ a b ω, ‖A a b ω‖ ≤ B)
    (hA_zero : ∀ a b, ∫ ω, A a b ω ∂P = 0)
    {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p) {e₀ : ℕ × ℕ} (hm : w.edgeMult e₀ = 1) :
    ∫ ω, walkMonomial A w ω ∂P = 0 := by
  let _ := secondCountableTopology_dyson 𝔽
  rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hm
  obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hm
  have hk₀_edge : w.edgeAt k₀ = e₀ := by
    have : k₀ ∈ Finset.univ.filter fun k ↦ w.edgeAt k = e₀ := hk₀_eq ▸ Finset.mem_singleton_self k₀
    exact (Finset.mem_filter.mp this).2
  have hk₀_uniq : ∀ k : Fin (2 * p), w.edgeAt k = e₀ → k = k₀ := fun k hk ↦ by
    have : k ∈ Finset.univ.filter fun k' ↦ w.edgeAt k' = e₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rwa [hk₀_eq, Finset.mem_singleton] at this
  have hzero_k₀ : ∫ ω, A (w.edgeAt k₀).1 (w.edgeAt k₀).2 ω ∂P = 0 := by
    rw [hk₀_edge]; exact hA_zero e₀.1 e₀.2
  have h1 := integral_prod_dysonRe_eq_zero_of_unique_edge (q := 1) (N := 2 * p)
    (X := fun e ω ↦ A e.1 e.2 ω) hA_ind
    (fun ab ↦ Integrable.of_bound (hA_ind.2.1 ab.1 ab.2).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ hA_bd ab.1 ab.2 ω))
    (fun ab ↦ Integrable.of_bound
      ((continuous_norm.pow (1 * (2 * p))).measurable.comp
        (hA_ind.2.1 ab.1 ab.2)).aestronglyMeasurable
      (B ^ (1 * (2 * p))) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd ab.1 ab.2 ω) _))
    (fun _ k ↦ decide (k.1 % 2 = 0)) (fun _ k ↦ w.edgeAt k)
    (fun _ ↦ Finset.univ) (fun _ _ ↦ 0)
    ⟨0, k₀, Finset.mem_univ k₀,
      fun i k _ h ↦ ⟨Subsingleton.elim i 0, hk₀_uniq k (h.trans hk₀_edge)⟩,
      hzero_k₀⟩
  simpa [walkMonomial_def, walkStep_def] using h1

/-- **Uniform Type 2 (unicyclic pair) walk covariance limit**: for `2 ≤ r`, uniformly over all
`IsUnicyclicPairAt w₁ w₂ r`, the covariance `𝔼[Z_{w₁} Z_{w₂}]` under recentered truncation
converges to `ψ_β(ρ_{i j}; r) / β`. -/
theorem tendsto_unicyclicPair_centeredWalkMonomial_cov {k p₁ p₂ r : ℕ} (hr : 2 ≤ r)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ) (i j : Fin k) :
    ∀ δ > 0, ∀ᶠ L : ℕ in atTop,
      ∀ (w₁ : BipartiteClosedWalk ℕ ℕ p₁) (w₂ : BipartiteClosedWalk ℕ ℕ p₂),
        IsUnicyclicPairAt w₁ w₂ r →
          |∫ ω, centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w₁ ω *
              centeredWalkMonomial P (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w₂ ω ∂P -
            (1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r| < δ := by
  intro δ hδ
  have hε : 0 < ε := (hZ_mom i).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  let cycCoeff : (Fin (2 * r) → Fin (dysonDim 𝔽)) → ℝ := fun u ↦
    dysonRe (List.ofFn fun m : Fin (2 * r) ↦
      if m.1 % 2 = 0 then star (dysonBasis (u m)) else dysonBasis (u m)).prod
  let Cbasis : ℝ :=
    ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽), ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
      |cycCoeff u * cycCoeff v|
  let MF : ℕ := (p₁ - r) + (p₂ - r)
  let Cterm : ℝ :=
    (MF : ℝ) * 2 ^ MF * (1 + ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r)) + ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r)
  let Cscale : ℝ := Cbasis * Cterm + 1
  have hC_pos : 0 < Cscale := by positivity
  let η : ℝ := min 1 (δ / (2 * Cscale))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hlim_i := tendsto_recenteredTruncArray_norm_sq hZ_mom hZ_cov i
  have hlim_j := tendsto_recenteredTruncArray_norm_sq hZ_mom hZ_cov j
  have hlim_coord : ∀ u v : Fin (dysonDim 𝔽),
      Tendsto (fun L : ℕ ↦ ⨆ a : ℕ, ⨆ b : ℕ,
        |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) τ a b ω) u *
            dysonBasis.repr (recenteredTruncArray (Z j) P (L : ℝ) τ a b ω) v ∂P -
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0|) atTop (𝓝 0) :=
    fun u v ↦ tendsto_recenteredTruncArray_coord_cov hZ_mom hZ_cov i j u v
  have ev_i := (Metric.tendsto_nhds.mp hlim_i η hη_pos).and (eventually_ge_atTop 1)
  have ev_j := Metric.tendsto_nhds.mp hlim_j η hη_pos
  have ev_c : ∀ᶠ L : ℕ in atTop, ∀ u v : Fin (dysonDim 𝔽),
      dist (⨆ a : ℕ, ⨆ b : ℕ,
        |∫ ω, dysonBasis.repr (recenteredTruncArray (Z i) P (L : ℝ) τ a b ω) u *
            dysonBasis.repr (recenteredTruncArray (Z j) P (L : ℝ) τ a b ω) v ∂P -
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0|) 0 < η :=
    eventually_all.mpr fun u ↦ eventually_all.mpr fun v ↦
      Metric.tendsto_nhds.mp (hlim_coord u v) η hη_pos
  filter_upwards [ev_i, ev_j, ev_c] with L ⟨hi_η, hL1_nat⟩ hj_η hc_η
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1_nat
  let B : ℝ := 2 * (L : ℝ) ^ τ
  have hB : 0 ≤ B := by positivity
  let Ai : ℕ → ℕ → Ω → 𝔽 := recenteredTruncArray (Z i) P (L : ℝ) τ
  let Aj : ℕ → ℕ → Ω → 𝔽 := recenteredTruncArray (Z j) P (L : ℝ) τ
  have hAi_bd : ∀ a b ω, ‖Ai a b ω‖ ≤ B := (hZ_mom i).norm_recenteredTruncArray_le hL1 hτ_pos.le
  have hAj_bd : ∀ a b ω, ‖Aj a b ω‖ ≤ B := (hZ_mom j).norm_recenteredTruncArray_le hL1 hτ_pos.le
  have hAi_meas : ∀ a b, Measurable (Ai a b) :=
    fun a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ) τ a b
  have hAj_meas : ∀ a b, Measurable (Aj a b) :=
    fun a b ↦ measurable_recenteredTruncArray (hZ_mom j).2.2.1 P (L : ℝ) τ a b
  have hA_ind :
      IsJointDysonEntryArray (fun idx : Fin k ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ) P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hcoord_le (x : 𝔽) (w : Fin (dysonDim 𝔽)) : |dysonBasis.repr x w| ≤ ‖x‖ :=
    (PiLp.norm_apply_le (dysonBasis.repr x) w).trans_eq (dysonBasis.repr.norm_map x)
  have hint_bound_sq : ∀ {A' : ℕ → ℕ → Ω → 𝔽}, (∀ a b, Measurable (A' a b)) →
      (∀ a b ω, ‖A' a b ω‖ ≤ B) → ∀ a b, |∫ ω, ‖A' a b ω‖ ^ 2 ∂P - 1| ≤ B ^ 2 + 1 := by
    intro A' hmeas hbd a b
    have hm : Measurable fun ω ↦ |‖A' a b ω‖ ^ 2| :=
      continuous_abs.measurable.comp ((continuous_norm.pow 2).measurable.comp (hmeas a b))
    have hint_b : Integrable (fun ω ↦ |‖A' a b ω‖ ^ 2|) P :=
      (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd a b ω) 2)
    have h1 : |∫ ω, ‖A' a b ω‖ ^ 2 ∂P| ≤ B ^ 2 := by
      calc
        _ ≤ ∫ ω, |‖A' a b ω‖ ^ 2| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, B ^ 2 ∂P :=
          integral_mono hint_b (integrable_const _) fun ω ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hbd a b ω) 2
        _ = B ^ 2 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have htri := abs_sub_le (∫ ω, ‖A' a b ω‖ ^ 2 ∂P) 0 1
    rw [sub_zero, zero_sub, abs_neg, abs_one] at htri; linarith
  have hint_bound_coord : ∀ a b (u v : Fin (dysonDim 𝔽)),
      |∫ ω, dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v ∂P -
        if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0| ≤ B ^ 2 + 1 := by
    intro a b u v
    have hm : Measurable fun ω ↦ |dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v| :=
      continuous_abs.measurable.comp
        ((((PiLp.continuous_apply 2 _ u).comp dysonBasis.repr.continuous).measurable.comp
            (hAi_meas a b)).mul
          (((PiLp.continuous_apply 2 _ v).comp dysonBasis.repr.continuous).measurable.comp
            (hAj_meas a b)))
    have hint_b : Integrable
        (fun ω ↦ |dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v|) P :=
      (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          calc
            _ ≤ B * B := mul_le_mul ((hcoord_le _ _).trans (hAi_bd a b ω))
              ((hcoord_le _ _).trans (hAj_bd a b ω)) (abs_nonneg _) hB
            _ = B ^ 2 := by ring)
    have h1 :
        |∫ ω, dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v ∂P| ≤ B ^ 2 := by
      calc
        _ ≤ ∫ ω, |dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v| ∂P :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, B ^ 2 ∂P :=
          integral_mono hint_b (integrable_const _) fun ω ↦ by
            rw [abs_mul]
            calc
              _ ≤ B * B := mul_le_mul ((hcoord_le _ _).trans (hAi_bd a b ω))
                ((hcoord_le _ _).trans (hAj_bd a b ω)) (abs_nonneg _) hB
              _ = B ^ 2 := by ring
        _ = B ^ 2 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h2 : |if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0| ≤ 1 := by
      split_ifs
      · rw [abs_div, Nat.abs_cast]
        calc
          |ρ i j u| / (dysonDim 𝔽 : ℝ) ≤ 1 / (dysonDim 𝔽 : ℝ) :=
            div_le_div_of_nonneg_right (abs_crossCov_le_one hZ_mom hZ_cov i j u) (by positivity)
          _ ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (dysonDim_pos 𝔽))]
            exact_mod_cast dysonDim_pos 𝔽
      · simp
    have htri := abs_sub_le
      (∫ ω, dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v ∂P)
      0 (if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0)
    rw [sub_zero, zero_sub, abs_neg] at htri; linarith
  have h_each_i (a b : ℕ) : |∫ ω, ‖Ai a b ω‖ ^ 2 ∂P - 1| ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hi_η
    have hb1 : BddAbove (Set.range fun b' : ℕ ↦ |∫ ω, ‖Ai a b' ω‖ ^ 2 ∂P - 1|) :=
      ⟨B ^ 2 + 1, by rintro _ ⟨b', rfl⟩; exact hint_bound_sq hAi_meas hAi_bd a b'⟩
    have hb2 : BddAbove (Set.range fun a' : ℕ ↦ ⨆ b' : ℕ, |∫ ω, ‖Ai a' b' ω‖ ^ 2 ∂P - 1|) :=
      ⟨B ^ 2 + 1, by
        rintro _ ⟨a', rfl⟩; exact ciSup_le fun b' ↦ hint_bound_sq hAi_meas hAi_bd a' b'⟩
    exact ((le_ciSup hb1 b).trans (le_ciSup hb2 a)).trans hi_η.le
  have h_each_j (a b : ℕ) : |∫ ω, ‖Aj a b ω‖ ^ 2 ∂P - 1| ≤ η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hj_η
    have hb1 : BddAbove (Set.range fun b' : ℕ ↦ |∫ ω, ‖Aj a b' ω‖ ^ 2 ∂P - 1|) :=
      ⟨B ^ 2 + 1, by rintro _ ⟨b', rfl⟩; exact hint_bound_sq hAj_meas hAj_bd a b'⟩
    have hb2 : BddAbove (Set.range fun a' : ℕ ↦ ⨆ b' : ℕ, |∫ ω, ‖Aj a' b' ω‖ ^ 2 ∂P - 1|) :=
      ⟨B ^ 2 + 1, by
        rintro _ ⟨a', rfl⟩; exact ciSup_le fun b' ↦ hint_bound_sq hAj_meas hAj_bd a' b'⟩
    exact ((le_ciSup hb1 b).trans (le_ciSup hb2 a)).trans hj_η.le
  have h_each_c (a b : ℕ) (u v : Fin (dysonDim 𝔽)) :
      |∫ ω, dysonBasis.repr (Ai a b ω) u * dysonBasis.repr (Aj a b ω) v ∂P -
        if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0| ≤ η := by
    have hcu := hc_η u v
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hcu
    have hb1 : BddAbove (Set.range fun b' : ℕ ↦
        |∫ ω, dysonBasis.repr (Ai a b' ω) u * dysonBasis.repr (Aj a b' ω) v ∂P -
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0|) :=
      ⟨B ^ 2 + 1, by rintro _ ⟨b', rfl⟩; exact hint_bound_coord a b' u v⟩
    have hb2 : BddAbove (Set.range fun a' : ℕ ↦ ⨆ b' : ℕ,
        |∫ ω, dysonBasis.repr (Ai a' b' ω) u * dysonBasis.repr (Aj a' b' ω) v ∂P -
          if u = v then ρ i j u / (dysonDim 𝔽 : ℝ) else 0|) :=
      ⟨B ^ 2 + 1, by rintro _ ⟨a', rfl⟩; exact ciSup_le fun b' ↦ hint_bound_coord a' b' u v⟩
    exact ((le_ciSup hb1 b).trans (le_ciSup hb2 a)).trans hcu.le
  intro w₁ w₂ hunic
  rcases hunic with ⟨_, hrp₁, hrp₂, _, _, hV₁, hV₂, K, c, hc_row, hc_col, hcE, _, _,
    _, hmultK, hmultOut, _, _, _⟩
  have hr0 : 0 < r := by omega
  have hr_ne1 : r ≠ 1 := by omega
  have he₀_c : c.evenEdge ⟨0, hr0⟩ ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset ⟨0, hr0⟩
  have he₀_K : c.evenEdge ⟨0, hr0⟩ ∈ K := hcE ▸ he₀_c
  -- Obtain `w₁' ∈ {w₁, w₁.reverse}` and `w₂' ∈ {w₂, w₂.reverse}` which are leading on `c`
  have hex_lead : ∀ {p : ℕ} (w : BipartiteClosedWalk ℕ ℕ p), r ≤ p →
      (∀ e ∈ K, w.edgeMult e = 1) →
      (∀ e ∈ w.edgeFinset, e ∉ K → 2 ≤ w.edgeMult e) →
      w.vertexFinset.card = p + r →
      ∃ w' : BipartiteClosedWalk ℕ ℕ p, IsLeadingCycleWalk c w' ∧
        w'.edgeFinset = w.edgeFinset ∧
        ∀ (A₀ : ℕ → ℕ → Ω → 𝔽) (ω : Ω), walkMonomial A₀ w' ω = walkMonomial A₀ w ω := by
    intro p w hrp hmK hmOut hVw
    have hmem_w : c.evenEdge ⟨0, hr0⟩ ∈ w.edgeFinset :=
      (w.mem_edgeFinset _).mpr (by rw [hmK _ he₀_K]; omega)
    rw [w.edgeFinset_def, Finset.mem_union] at hmem_w
    rcases hmem_w with hev | hodd
    · rw [Finset.mem_image] at hev
      rcases hev with ⟨t, _, ht⟩
      refine ⟨w, (isLeadingCycleWalk_def c w).mpr ⟨by omega, hrp, ?_, ?_, ?_, hVw, fun _ ↦ ⟨t, ht⟩⟩,
        rfl, fun _ _ ↦ rfl⟩
      · intro e he; exact (w.mem_edgeFinset e).mpr (by rw [hmK e (hcE ▸ he)]; omega)
      · intro e he; simp [hr_ne1, hmK e (hcE ▸ he)]
      · intro e he hnot; exact hmOut e he (hcE ▸ hnot)
    · rw [Finset.mem_image] at hodd
      rcases hodd with ⟨t, _, ht⟩
      refine ⟨w.reverse, (isLeadingCycleWalk_def c w.reverse).mpr
        ⟨by omega, hrp, ?_, ?_, ?_, by simp [hVw], fun _ ↦ ⟨BipartiteClosedWalk.revIdx t, ?_⟩⟩,
        w.edgeFinset_reverse, fun A₀ ω ↦ walkMonomial_reverse A₀ w ω⟩
      · intro e he; simp only [BipartiteClosedWalk.edgeFinset_reverse]
        exact (w.mem_edgeFinset e).mpr (by rw [hmK e (hcE ▸ he)]; omega)
      · intro e he; simp [hr_ne1, hmK e (hcE ▸ he)]
      · intro e he hnot
        simp only [BipartiteClosedWalk.edgeFinset_reverse,
          BipartiteClosedWalk.edgeMult_reverse] at he ⊢
        exact hmOut e he (hcE ▸ hnot)
      · rw [w.reverse_evenEdge, BipartiteClosedWalk.revIdx_revIdx, ht]
  obtain ⟨w₁', hw₁'_lead, hw₁'_E, hw₁'_mon⟩ := hex_lead w₁ hrp₁
    (fun e he ↦ (hmultK e he).1)
    (fun e he hnot ↦ by
      rcases hmultOut e (Finset.mem_union_left _ he) hnot with ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · have := (w₁.mem_edgeFinset e).mp he; omega)
    hV₁
  obtain ⟨w₂', hw₂'_lead, hw₂'_E, hw₂'_mon⟩ := hex_lead w₂ hrp₂
    (fun e he ↦ (hmultK e he).2)
    (fun e he hnot ↦ by
      rcases hmultOut e (Finset.mem_union_right _ he) hnot with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := (w₂.mem_edgeFinset e).mp he; omega
      · omega)
    hV₂
  have hmean1 : ∫ ω, walkMonomial Ai w₁ ω ∂P = 0 :=
    integral_walkMonomial_eq_zero_of_edgeMult_eq_one (hA_ind.isIndependentDysonArray i) hB hAi_bd
      (fun a b ↦ integral_recenteredTruncArray_eq_zero (P := P) (hZ_mom i).2.2.1 (L : ℝ) τ a b)
      w₁ (hmultK _ he₀_K).1
  have hmean2 : ∫ ω, walkMonomial Aj w₂ ω ∂P = 0 :=
    integral_walkMonomial_eq_zero_of_edgeMult_eq_one (hA_ind.isIndependentDysonArray j) hB hAj_bd
      (fun a b ↦ integral_recenteredTruncArray_eq_zero (P := P) (hZ_mom j).2.2.1 (L : ℝ) τ a b)
      w₂ (hmultK _ he₀_K).2
  have hcent1 (ω : Ω) : centeredWalkMonomial P Ai w₁ ω = walkMonomial Ai w₁ ω := by
    simp [centeredWalkMonomial_def, hmean1]
  have hcent2 (ω : Ω) : centeredWalkMonomial P Aj w₂ ω = walkMonomial Aj w₂ ω := by
    simp [centeredWalkMonomial_def, hmean2]
  let F₁ : Finset (ℕ × ℕ) := w₁.edgeFinset \ c.edgeFinset
  let F₂ : Finset (ℕ × ℕ) := w₂.edgeFinset \ c.edgeFinset
  have hc_edge_inj : Function.Injective c.edgeAt :=
    c.edgeAt_injective_of_injective hr hc_row hc_col
  have hcE_card : c.edgeFinset.card = 2 * r := by
    rw [c.edgeFinset_eq_image_edgeAt, Finset.card_image_of_injective _ hc_edge_inj,
      Finset.card_univ, Fintype.card_fin]
  have hF1_card : F₁.card = p₁ - r := by
    have hcE1 : c.edgeFinset ⊆ w₁.edgeFinset :=
      fun e he ↦ (w₁.mem_edgeFinset e).mpr (by rw [(hmultK e (hcE ▸ he)).1]; omega)
    have hsum1 : ∑ e ∈ F₁, w₁.edgeMult e = 2 * (p₁ - r) := by
      have htot := w₁.sum_edgeMult_eq
      rw [← Finset.sum_sdiff hcE1] at htot
      have hsc : ∑ e ∈ c.edgeFinset, w₁.edgeMult e = 2 * r := by
        calc
          ∑ e ∈ c.edgeFinset, w₁.edgeMult e = ∑ _e ∈ c.edgeFinset, 1 :=
            Finset.sum_congr rfl fun e he ↦ (hmultK e (hcE ▸ he)).1
          _ = 2 * r := by simp [hcE_card]
      dsimp [F₁]; omega
    have hsc2 : ∑ e ∈ F₁, w₁.edgeMult e = 2 * F₁.card := by
      calc
        ∑ e ∈ F₁, w₁.edgeMult e = ∑ _e ∈ F₁, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rcases Finset.mem_sdiff.mp he with ⟨he1, hec⟩
          rcases hmultOut e (Finset.mem_union_left _ he1) (hcE ▸ hec) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · have := (w₁.mem_edgeFinset e).mp he1; omega
        _ = 2 * F₁.card := by simp [mul_comm]
    omega
  have hF2_card : F₂.card = p₂ - r := by
    have hcE2 : c.edgeFinset ⊆ w₂.edgeFinset :=
      fun e he ↦ (w₂.mem_edgeFinset e).mpr (by rw [(hmultK e (hcE ▸ he)).2]; omega)
    have hsum2 : ∑ e ∈ F₂, w₂.edgeMult e = 2 * (p₂ - r) := by
      have htot := w₂.sum_edgeMult_eq
      rw [← Finset.sum_sdiff hcE2] at htot
      have hsc : ∑ e ∈ c.edgeFinset, w₂.edgeMult e = 2 * r := by
        calc
          ∑ e ∈ c.edgeFinset, w₂.edgeMult e = ∑ _e ∈ c.edgeFinset, 1 :=
            Finset.sum_congr rfl fun e he ↦ (hmultK e (hcE ▸ he)).2
          _ = 2 * r := by simp [hcE_card]
      dsimp [F₂]; omega
    have hsc2 : ∑ e ∈ F₂, w₂.edgeMult e = 2 * F₂.card := by
      calc
        ∑ e ∈ F₂, w₂.edgeMult e = ∑ _e ∈ F₂, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rcases Finset.mem_sdiff.mp he with ⟨he2, hec⟩
          rcases hmultOut e (Finset.mem_union_right _ he2) (hcE ▸ hec) with ⟨_, h2⟩ | ⟨_, h2⟩
          · have := (w₂.mem_edgeFinset e).mp he2; omega
          · exact h2
        _ = 2 * F₂.card := by simp [mul_comm]
    omega
  have hdisj_F1_c : Disjoint F₁ c.edgeFinset :=
    Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2
  have hdisj_F2_c : Disjoint F₂ c.edgeFinset :=
    Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2
  have hdisj_F1_F2 : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_sdiff.mp he1 with ⟨hw1e, hec⟩
    rcases Finset.mem_sdiff.mp he2 with ⟨hw2e, _⟩
    rcases hmultOut e (Finset.mem_union_left _ hw1e) (hcE ▸ hec) with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := (w₂.mem_edgeFinset e).mp hw2e; omega
    · have := (w₁.mem_edgeFinset e).mp hw1e; omega
  have hwalk1 (ω : Ω) : walkMonomial Ai w₁ ω =
      (∏ e ∈ F₁, ‖Ai e.1 e.2 ω‖ ^ 2) *
        dysonRe (List.ofFn fun m : Fin (2 * r) ↦
          if m.1 % 2 = 0 then star (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
          else Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω).prod := by
    rw [← hw₁'_mon Ai ω]
    have hc := walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk
      (fun a b ↦ Ai a b ω) hc_row hc_col hw₁'_lead
    rw [hw₁'_E] at hc
    simpa [walkMonomial_def, walkStep_def, F₁] using hc
  have hwalk2 (ω : Ω) : walkMonomial Aj w₂ ω =
      (∏ e ∈ F₂, ‖Aj e.1 e.2 ω‖ ^ 2) *
        dysonRe (List.ofFn fun m : Fin (2 * r) ↦
          if m.1 % 2 = 0 then star (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
          else Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω).prod := by
    rw [← hw₂'_mon Aj ω]
    have hc := walkMonomial_eq_prod_norm_sq_mul_cycle_of_isLeadingCycleWalk
      (fun a b ↦ Aj a b ω) hc_row hc_col hw₂'_lead
    rw [hw₂'_E] at hc
    simpa [walkMonomial_def, walkStep_def, F₂] using hc
  -- Expand both cycle factors in `dysonBasis` and integrate across `F₁ ∪ F₂ ∪ c.edgeFinset`
  let Eall : Finset (ℕ × ℕ) := (F₁ ∪ F₂) ∪ c.edgeFinset
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  let invEdge : (ℕ × ℕ) → Fin (2 * r) := Function.invFun c.edgeAt
  have hinv_edge : ∀ m : Fin (2 * r), invEdge (c.edgeAt m) = m :=
    Function.leftInverse_invFun hc_edge_inj
  have hint_uv (u v : Fin (2 * r) → Fin (dysonDim 𝔽)) :
      ∫ ω, ((∏ e ∈ F₁, ‖Ai e.1 e.2 ω‖ ^ 2) * (∏ e ∈ F₂, ‖Aj e.1 e.2 ω‖ ^ 2) *
        ∏ m : Fin (2 * r),
          dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
          dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)) ∂P =
      (∏ e ∈ F₁, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
        (∏ e ∈ F₂, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P) *
        ∏ m : Fin (2 * r),
          ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P := by
    let fac : (ℕ × ℕ) → (Fin k → 𝔽) → ℝ := fun e y ↦
      if e ∈ F₁ then ‖y i‖ ^ 2
      else if e ∈ F₂ then ‖y j‖ ^ 2
      else dysonBasis.repr (y i) (u (invEdge e)) * dysonBasis.repr (y j) (v (invEdge e))
    have hfac_meas (e : ℕ × ℕ) : Measurable (fac e) := by
      dsimp [fac]; split_ifs
      · exact (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i)
      · exact (continuous_norm.pow 2).measurable.comp (measurable_pi_apply j)
      · exact (((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
            (measurable_pi_apply i)).mul
          (((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
            (measurable_pi_apply j))
    have hfac_int (e : ℕ × ℕ) :
        Integrable
          (fun ω ↦ fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω)) P := by
      dsimp [fac]; split_ifs
      · refine Integrable.of_bound
          (((continuous_norm.pow 2).measurable.comp (hAi_meas e.1 e.2)).aestronglyMeasurable)
          (B ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hAi_bd e.1 e.2 ω) 2)
      · refine Integrable.of_bound
          (((continuous_norm.pow 2).measurable.comp (hAj_meas e.1 e.2)).aestronglyMeasurable)
          (B ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hAj_bd e.1 e.2 ω) 2)
      · refine Integrable.of_bound
          ((((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
              (hAi_meas e.1 e.2)).mul
            (((PiLp.continuous_apply 2 _ _).comp dysonBasis.repr.continuous).measurable.comp
              (hAj_meas e.1 e.2))).aestronglyMeasurable
          (B ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            calc
              _ ≤ B * B := mul_le_mul ((hcoord_le _ _).trans (hAi_bd e.1 e.2 ω))
                ((hcoord_le _ _).trans (hAj_bd e.1 e.2 ω)) (abs_nonneg _) hB
              _ = B ^ 2 := by ring)
    have hdisj_12_c : Disjoint (F₁ ∪ F₂) c.edgeFinset :=
      Finset.disjoint_union_left.mpr ⟨hdisj_F1_c, hdisj_F2_c⟩
    have hprod_eq (ω : Ω) :
        (∏ e ∈ F₁, ‖Ai e.1 e.2 ω‖ ^ 2) * (∏ e ∈ F₂, ‖Aj e.1 e.2 ω‖ ^ 2) *
          (∏ m : Fin (2 * r),
            dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)) =
        ∏ e ∈ Eall, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) := by
      change _ = ∏ e ∈ (F₁ ∪ F₂) ∪ c.edgeFinset,
        fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω)
      rw [Finset.prod_union hdisj_12_c, Finset.prod_union hdisj_F1_F2]
      have h1 : ∏ e ∈ F₁, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) =
          ∏ e ∈ F₁, ‖Ai e.1 e.2 ω‖ ^ 2 :=
        Finset.prod_congr rfl fun e he ↦ by simp [fac, he, Ai]
      have h2 : ∏ e ∈ F₂, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) =
          ∏ e ∈ F₂, ‖Aj e.1 e.2 ω‖ ^ 2 :=
        Finset.prod_congr rfl fun e he ↦ by
          have hnot1 : e ∉ F₁ := Finset.disjoint_right.mp hdisj_F1_F2 he
          simp [fac, hnot1, he, Aj]
      have hc_p :
          ∏ e ∈ c.edgeFinset, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) =
          ∏ m : Fin (2 * r),
            dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) := by
        rw [c.edgeFinset_eq_image_edgeAt, Finset.prod_image (fun m₁ _ m₂ _ h ↦ hc_edge_inj h)]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hm_mem : c.edgeAt m ∈ c.edgeFinset :=
          c.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m)
        have hnot1 : c.edgeAt m ∉ F₁ := Finset.disjoint_right.mp hdisj_F1_c hm_mem
        have hnot2 : c.edgeAt m ∉ F₂ := Finset.disjoint_right.mp hdisj_F2_c hm_mem
        simp [fac, hnot1, hnot2, hinv_edge, Ai, Aj]
      rw [h1, h2, hc_p]
    simp_rw [hprod_eq]
    rw [integral_finset_prod_eq_prod_integral_of_iIndepFun hA_ind.2.2
      (fun e ↦ measurable_pi_iff.mpr fun idx ↦ hA_ind.2.1 idx e.1 e.2)
      Eall fac hfac_meas]
    change (∏ e ∈ (F₁ ∪ F₂) ∪ c.edgeFinset,
      ∫ ω, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P) = _
    rw [Finset.prod_union hdisj_12_c, Finset.prod_union hdisj_F1_F2]
    have h1 :
        ∏ e ∈ F₁, ∫ ω, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P =
        ∏ e ∈ F₁, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P :=
      Finset.prod_congr rfl fun e he ↦ by simp [fac, he, Ai]
    have h2 :
        ∏ e ∈ F₂, ∫ ω, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P =
        ∏ e ∈ F₂, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P :=
      Finset.prod_congr rfl fun e he ↦ by
        have hnot1 : e ∉ F₁ := Finset.disjoint_right.mp hdisj_F1_F2 he
        simp [fac, hnot1, he, Aj]
    have hc_p :
        ∏ e ∈ c.edgeFinset,
          ∫ ω, fac e (fun idx ↦ recenteredTruncArray (Z idx) P (L : ℝ) τ e.1 e.2 ω) ∂P =
        ∏ m : Fin (2 * r),
          ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P := by
      rw [c.edgeFinset_eq_image_edgeAt, Finset.prod_image (fun m₁ _ m₂ _ h ↦ hc_edge_inj h)]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hm_mem : c.edgeAt m ∈ c.edgeFinset :=
        c.edgeFinset_eq_image_edgeAt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m)
      have hnot1 : c.edgeAt m ∉ F₁ := Finset.disjoint_right.mp hdisj_F1_c hm_mem
      have hnot2 : c.edgeAt m ∉ F₂ := Finset.disjoint_right.mp hdisj_F2_c hm_mem
      simp [fac, hnot1, hnot2, hinv_edge, Ai, Aj]
    rw [h1, h2, hc_p]
  -- Expand total expectation as double sum over basis indices `(u, v)`
  have htot_exp :
      ∫ ω, centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω ∂P =
        ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽), ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
          (cycCoeff u * cycCoeff v) *
            ((∏ e ∈ F₁, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
              (∏ e ∈ F₂, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P) *
              ∏ m : Fin (2 * r),
                ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                  dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P) := by
    let term : (Fin (2 * r) → Fin (dysonDim 𝔽)) → (Fin (2 * r) → Fin (dysonDim 𝔽)) → Ω → ℝ :=
      fun u v ω ↦ (cycCoeff u * cycCoeff v) *
        ((∏ e ∈ F₁, ‖Ai e.1 e.2 ω‖ ^ 2) * (∏ e ∈ F₂, ‖Aj e.1 e.2 ω‖ ^ 2) *
          ∏ m : Fin (2 * r),
            dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m))
    have hterm_int (u v : Fin (2 * r) → Fin (dysonDim 𝔽)) : Integrable (term u v) P := by
      have hm_meas : Measurable (term u v) := by
        refine measurable_const.mul (((Finset.measurable_prod F₁ fun e _ ↦
            (continuous_norm.pow 2).measurable.comp (hAi_meas e.1 e.2)).mul
          (Finset.measurable_prod F₂ fun e _ ↦
            (continuous_norm.pow 2).measurable.comp (hAj_meas e.1 e.2))).mul
          (Finset.measurable_prod Finset.univ fun m _ ↦
            (((PiLp.continuous_apply 2 _ (u m)).comp dysonBasis.repr.continuous).measurable.comp
                (hAi_meas (c.edgeAt m).1 (c.edgeAt m).2)).mul
              (((PiLp.continuous_apply 2 _ (v m)).comp dysonBasis.repr.continuous).measurable.comp
                (hAj_meas (c.edgeAt m).1 (c.edgeAt m).2))))
      refine Integrable.of_bound hm_meas.aestronglyMeasurable
        (|cycCoeff u * cycCoeff v| * (B ^ (2 * F₁.card) * B ^ (2 * F₂.card) * B ^ (2 * (2 * r))))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          dsimp [term]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod,
            Finset.abs_prod]
          have hp1 : ∏ e ∈ F₁, |‖Ai e.1 e.2 ω‖ ^ 2| ≤ B ^ (2 * F₁.card) := by
            calc
              ∏ e ∈ F₁, |‖Ai e.1 e.2 ω‖ ^ 2| ≤ ∏ _e ∈ F₁, B ^ 2 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
                  rw [abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hAi_bd e.1 e.2 ω) 2
              _ = B ^ (2 * F₁.card) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
          have hp2 : ∏ e ∈ F₂, |‖Aj e.1 e.2 ω‖ ^ 2| ≤ B ^ (2 * F₂.card) := by
            calc
              ∏ e ∈ F₂, |‖Aj e.1 e.2 ω‖ ^ 2| ≤ ∏ _e ∈ F₂, B ^ 2 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
                  rw [abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hAj_bd e.1 e.2 ω) 2
              _ = B ^ (2 * F₂.card) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
          have hp3 :
              ∏ m : Fin (2 * r),
                  |dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                    dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)|
                ≤ B ^ (2 * (2 * r)) := by
            calc
              ∏ m : Fin (2 * r),
                  |dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                    dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)|
                  ≤ ∏ _m : Fin (2 * r), B ^ 2 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ by
                  rw [abs_mul]
                  calc
                    _ ≤ B * B := mul_le_mul
                      ((hcoord_le _ _).trans (hAi_bd (c.edgeAt m).1 (c.edgeAt m).2 ω))
                      ((hcoord_le _ _).trans (hAj_bd (c.edgeAt m).1 (c.edgeAt m).2 ω))
                      (abs_nonneg _) hB
                    _ = B ^ 2 := by ring
              _ = B ^ (2 * (2 * r)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
          have hnn2 : 0 ≤ ∏ e ∈ F₂, |‖Aj e.1 e.2 ω‖ ^ 2| :=
            Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
          have hnn3 : 0 ≤ ∏ m : Fin (2 * r),
              |dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)| :=
            Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
          have h12 : (∏ e ∈ F₁, |‖Ai e.1 e.2 ω‖ ^ 2|) * (∏ e ∈ F₂, |‖Aj e.1 e.2 ω‖ ^ 2|) ≤
              B ^ (2 * F₁.card) * B ^ (2 * F₂.card) :=
            mul_le_mul hp1 hp2 hnn2 (by positivity)
          have h123 := mul_le_mul h12 hp3 hnn3 (by positivity)
          exact mul_le_mul_of_nonneg_left h123 (by positivity))
    have hpt_sum : (fun ω ↦ centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω) =
        fun ω ↦ ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
          ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽), term u v ω := by
      ext ω
      have hre1 :
          dysonRe (List.ofFn fun m : Fin (2 * r) ↦
            if m.1 % 2 = 0 then star (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
            else Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω).prod =
          ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
            (∏ m : Fin (2 * r), dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m)) *
              cycCoeff u := by
        simpa [cycCoeff] using dysonRe_signed_ofFn_prod_eq_sum
          (fun m : Fin (2 * r) ↦ Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
          (fun m : Fin (2 * r) ↦ decide (m.1 % 2 = 0))
      have hre2 :
          dysonRe (List.ofFn fun m : Fin (2 * r) ↦
            if m.1 % 2 = 0 then star (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
            else Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω).prod =
          ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
            (∏ m : Fin (2 * r), dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m)) *
              cycCoeff v := by
        simpa [cycCoeff] using dysonRe_signed_ofFn_prod_eq_sum
          (fun m : Fin (2 * r) ↦ Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω)
          (fun m : Fin (2 * r) ↦ decide (m.1 % 2 = 0))
      rw [hcent1, hcent2, hwalk1, hwalk2, hre1, hre2, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [term]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hpt_sum, integral_finsetSum Finset.univ fun u _ ↦
      integrable_finsetSum Finset.univ fun v _ ↦ hterm_int u v]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun v _ ↦ hterm_int u v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [term]
    rw [integral_const_mul, hint_uv u v]
  -- Rewrite `(1 / dysonDim 𝔽) * psiDyson (ρ i j) r` as the matching `(u, v)` sum
  let Buv : (Fin (2 * r) → Fin (dysonDim 𝔽)) → (Fin (2 * r) → Fin (dysonDim 𝔽)) → ℝ := fun u v ↦
    ∏ m : Fin (2 * r), if u m = v m then ρ i j (u m) / (dysonDim 𝔽 : ℝ) else 0
  have hlim_sum :
      (1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r =
        ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽), ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
          (cycCoeff u * cycCoeff v) * Buv u v := by
    have hdiag (u : Fin (2 * r) → Fin (dysonDim 𝔽)) :
        (∑ v : Fin (2 * r) → Fin (dysonDim 𝔽), (cycCoeff u * cycCoeff v) * Buv u v) =
          (∏ m : Fin (2 * r), ρ i j (u m) / (dysonDim 𝔽 : ℝ)) * (cycCoeff u) ^ 2 := by
      rw [Finset.sum_eq_single u]
      · dsimp [Buv]; simp [sq]; ring
      · intro v _ hne
        have hm0 : ∃ m : Fin (2 * r), u m ≠ v m := by
          by_contra hall; push Not at hall; exact hne (funext hall).symm
        rcases hm0 with ⟨m₀, hm₀⟩
        have hB0 : Buv u v = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])
        simp [hB0]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    simp_rw [hdiag]
    exact (sum_dysonBasis_cycle_sq (ρ i j) r).symm
  -- Uniform bound on `(P₁ * P₂) * C_{u, v} - Buv u v` across all `(u, v)`
  let P₁₂ : ℝ := (∏ e ∈ F₁, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P) *
    (∏ e ∈ F₂, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P)
  have hP₁₂_diff : |P₁₂ - 1| ≤ (MF : ℝ) * η * 2 ^ MF := by
    let eq1 := F₁.equivFin
    let eq2 := F₂.equivFin
    have hrew1 : ∏ e ∈ F₁, ∫ ω, ‖Ai e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ x : Fin (p₁ - r), ∫ ω, ‖Ai ((eq1.symm (Fin.cast hF1_card.symm x)).1.1)
          ((eq1.symm (Fin.cast hF1_card.symm x)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort F₁]
      exact Fintype.prod_equiv (eq1.trans (finCongr hF1_card)) _ _ fun x ↦ by simp
    have hrew2 : ∏ e ∈ F₂, ∫ ω, ‖Aj e.1 e.2 ω‖ ^ 2 ∂P =
        ∏ y : Fin (p₂ - r), ∫ ω, ‖Aj ((eq2.symm (Fin.cast hF2_card.symm y)).1.1)
          ((eq2.symm (Fin.cast hF2_card.symm y)).1.2) ω‖ ^ 2 ∂P := by
      rw [← Finset.prod_coe_sort F₂]
      exact Fintype.prod_equiv (eq2.trans (finCongr hF2_card)) _ _ fun y ↦ by simp
    dsimp [P₁₂]
    rw [hrew1, hrew2]
    refine (prod_concat_sub_one_bound _ _ hη_pos.le (fun x ↦ h_each_i _ _)
      (fun y ↦ h_each_j _ _)).trans ?_
    dsimp [MF]
    gcongr
    linarith
  have hterm_diff (u v : Fin (2 * r) → Fin (dysonDim 𝔽)) :
      |P₁₂ * (∏ m : Fin (2 * r),
          ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
            dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P) -
        Buv u v| ≤ Cterm * η := by
    let Cuv : ℝ := ∏ m : Fin (2 * r),
      ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
        dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P
    have hCuv_diff : |Cuv - Buv u v| ≤ ((2 * r : ℕ) : ℝ) * η * 2 ^ (2 * r) := by
      refine (prod_sub_limit_bound _ _ (fun m ↦ ?_) hη_pos.le
        (fun m ↦ h_each_c _ _ (u m) (v m))).trans ?_
      · split_ifs
        · rw [abs_div, Nat.abs_cast]
          calc
            |ρ i j (u m)| / (dysonDim 𝔽 : ℝ) ≤ 1 / (dysonDim 𝔽 : ℝ) :=
              div_le_div_of_nonneg_right
                (abs_crossCov_le_one hZ_mom hZ_cov i j (u m)) (by positivity)
            _ ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (dysonDim_pos 𝔽))]
              exact_mod_cast dysonDim_pos 𝔽
        · simp
      · gcongr
        linarith
    have hBuv_le1 : |Buv u v| ≤ 1 := by
      dsimp [Buv]
      rw [Finset.abs_prod]
      calc
        (∏ m : Fin (2 * r), |if u m = v m then ρ i j (u m) / (dysonDim 𝔽 : ℝ) else 0|)
            ≤ ∏ _m : Fin (2 * r), (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ ?_
          split_ifs
          · rw [abs_div, Nat.abs_cast]
            calc
              |ρ i j (u m)| / (dysonDim 𝔽 : ℝ) ≤ 1 / (dysonDim 𝔽 : ℝ) :=
                div_le_div_of_nonneg_right
                  (abs_crossCov_le_one hZ_mom hZ_cov i j (u m)) (by positivity)
              _ ≤ 1 := by
                rw [div_le_one (Nat.cast_pos.mpr (dysonDim_pos 𝔽))]
                exact_mod_cast dysonDim_pos 𝔽
          · simp
        _ = 1 := by simp
    have hCuv_abs : |Cuv| ≤ 1 + ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r) := by
      have htri := abs_sub_le Cuv (Buv u v) 0
      simp only [sub_zero] at htri
      have hη_mul : ((2 * r : ℕ) : ℝ) * η * 2 ^ (2 * r) ≤ ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r) := by
        have hnn : 0 ≤ ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r) := by positivity
        nlinarith
      linarith
    have hsplit : P₁₂ * Cuv - Buv u v = (P₁₂ - 1) * Cuv + (Cuv - Buv u v) := by ring
    change |P₁₂ * Cuv - Buv u v| ≤ Cterm * η
    rw [hsplit]
    calc
      |(P₁₂ - 1) * Cuv + (Cuv - Buv u v)|
          ≤ |(P₁₂ - 1) * Cuv| + |Cuv - Buv u v| := abs_add_le _ _
      _ = |P₁₂ - 1| * |Cuv| + |Cuv - Buv u v| := by rw [abs_mul]
      _ ≤ ((MF : ℝ) * η * 2 ^ MF) * (1 + ((2 * r : ℕ) : ℝ) * 2 ^ (2 * r)) +
            ((2 * r : ℕ) : ℝ) * η * 2 ^ (2 * r) :=
          add_le_add (mul_le_mul hP₁₂_diff hCuv_abs (abs_nonneg _) (by positivity)) hCuv_diff
      _ = Cterm * η := by dsimp [Cterm]; ring
  change |∫ ω, centeredWalkMonomial P Ai w₁ ω * centeredWalkMonomial P Aj w₂ ω ∂P -
    (1 / (dysonDim 𝔽 : ℝ)) * psiDyson (ρ i j) r| < δ
  rw [htot_exp, hlim_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
        ((∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
            (cycCoeff u * cycCoeff v) *
              (P₁₂ * ∏ m : Fin (2 * r),
                ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                  dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P)) -
          ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽), (cycCoeff u * cycCoeff v) * Buv u v)|
        ≤ ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
            |(∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
                (cycCoeff u * cycCoeff v) *
                  (P₁₂ * ∏ m : Fin (2 * r),
                    ∫ ω, dysonBasis.repr (Ai ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (u m) *
                      dysonBasis.repr (Aj ((c.edgeAt m).1) ((c.edgeAt m).2) ω) (v m) ∂P)) -
              ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽), (cycCoeff u * cycCoeff v) * Buv u v| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽), ∑ v : Fin (2 * r) → Fin (dysonDim 𝔽),
          |cycCoeff u * cycCoeff v| * (Cterm * η) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm_diff u v) (abs_nonneg _)
    _ = Cbasis * (Cterm * η) := by
          dsimp [Cbasis]
          simp_rw [← Finset.sum_mul]
    _ ≤ Cscale * η := by
          dsimp [Cscale]
          nlinarith
    _ ≤ Cscale * (δ / (2 * Cscale)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = δ / 2 := by field_simp [hC_pos.ne']
    _ < δ := half_lt_self hδ

end UnicyclicPairExpectations

end Papers.arxiv_2112_13728
