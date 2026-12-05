module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.LawInvariance

/-!
# Portmanteau Theorem on $\mathbb{R}$ and Skorokhod Quantile Convergence

This module formalizes the weak*-to-CDF Portmanteau equivalence on $\mathbb{R}$ and the
almost-everywhere convergence of quantile functions $q_n \to q$ on $((0, 1), m)$ used in
Section 2 (`line 254`) of Freddy Delbaen's *Law of Large Numbers for Risk Measures*
(`arXiv:2109.10612`).

## Main declarations

* `Papers.«arxiv-2109.10612».tendsto_cdf_at_continuousAt_of_tendsto`
* `Papers.«arxiv-2109.10612».tendsto_of_forall_continuousAt_cdf_tendsto`
* `Papers.«arxiv-2109.10612».tendsto_quantile_ae_of_tendsto`

## Source correspondence

* `main.tex`, Section 2 (`line 254`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2109_10612
section PortmanteauAndSkorokhod

private def upperHatBCF (x δ : ℝ) : ℝ →ᵇ ℝ where
  toFun t := max 0 (min 1 ((x + δ - t) / δ))
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨1, fun a b ↦ ?_⟩
    rw [Real.dist_eq, abs_le]
    have ha0 : 0 ≤ max 0 (min 1 ((x + δ - a) / δ)) := le_max_left _ _
    have ha1 : max 0 (min 1 ((x + δ - a) / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hb0 : 0 ≤ max 0 (min 1 ((x + δ - b) / δ)) := le_max_left _ _
    have hb1 : max 0 (min 1 ((x + δ - b) / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor <;> linarith

private lemma upperHatBCF_nonneg (x δ : ℝ) (t : ℝ) :
    0 ≤ upperHatBCF x δ t :=
  le_max_left _ _

private lemma upperHatBCF_le_one (x δ : ℝ) (t : ℝ) :
    upperHatBCF x δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma upperHatBCF_eq_one_of_le (x δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : t ≤ x) :
    upperHatBCF x δ t = 1 := by
  change max 0 (min 1 ((x + δ - t) / δ)) = 1
  have h1 : 1 ≤ (x + δ - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma upperHatBCF_eq_zero_of_ge (x δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : x + δ ≤ t) :
    upperHatBCF x δ t = 0 := by
  change max 0 (min 1 ((x + δ - t) / δ)) = 0
  have h0 : (x + δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma cdf_le_integral_upperHatBCF (ν : ProbabilityMeasure ℝ) (x δ : ℝ) (hδ : 0 < δ) :
    cdf (ν : Measure ℝ) x ≤ ∫ t, upperHatBCF x δ t ∂(ν : Measure ℝ) := by
  have hint_g : Integrable (upperHatBCF x δ) (ν : Measure ℝ) :=
    (upperHatBCF x δ).integrable (ν : Measure ℝ)
  have hmono : ∫ t in Iic x, upperHatBCF x δ t ∂(ν : Measure ℝ) ≤
      ∫ t, upperHatBCF x δ t ∂(ν : Measure ℝ) :=
    setIntegral_le_integral hint_g (Eventually.of_forall fun t ↦ upperHatBCF_nonneg x δ t)
  have hset : ∫ t in Iic x, upperHatBCF x δ t ∂(ν : Measure ℝ) = cdf (ν : Measure ℝ) x := by
    have hcongr : EqOn (upperHatBCF x δ) (fun _ ↦ (1 : ℝ)) (Iic x) :=
      fun t ht ↦ upperHatBCF_eq_one_of_le x δ hδ ht
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, setIntegral_const,
      smul_eq_mul, mul_one, ← cdf_eq_real]
  linarith

private lemma integral_upperHatBCF_le_cdf (ν : ProbabilityMeasure ℝ) (x δ : ℝ) (hδ : 0 < δ) :
    ∫ t, upperHatBCF x δ t ∂(ν : Measure ℝ) ≤ cdf (ν : Measure ℝ) (x + δ) := by
  have hint_g : Integrable (upperHatBCF x δ) (ν : Measure ℝ) :=
    (upperHatBCF x δ).integrable (ν : Measure ℝ)
  have hint_ind : Integrable ((Iic (x + δ)).indicator (fun _ ↦ (1 : ℝ))) (ν : Measure ℝ) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Iic
  have hle : ∫ t, upperHatBCF x δ t ∂(ν : Measure ℝ) ≤
      ∫ t, (Iic (x + δ)).indicator (fun _ ↦ (1 : ℝ)) t ∂(ν : Measure ℝ) := by
    refine integral_mono hint_g hint_ind fun t ↦ ?_
    by_cases ht : t ∈ Iic (x + δ)
    · rw [indicator_of_mem ht]
      exact upperHatBCF_le_one x δ t
    · rw [indicator_of_notMem ht]
      have hgt : x + δ < t := not_le.mp ht
      exact (upperHatBCF_eq_zero_of_ge x δ hδ hgt.le).le
  have hind_eq : ∫ t, (Iic (x + δ)).indicator (fun _ ↦ (1 : ℝ)) t ∂(ν : Measure ℝ) =
      cdf (ν : Measure ℝ) (x + δ) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one, ← cdf_eq_real]
  linarith

/-- **Delbaen Section 2 (`line 254`)**: Weak* convergence $\mu_n \to \mu$ in `ProbabilityMeasure ℝ`
implies $F_n(x) \to F(x)$ at every continuity point $x$ of $F$. -/
theorem tendsto_cdf_at_continuousAt_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (htend : Tendsto μs atTop (𝓝 μ)) {x : ℝ}
    (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n ↦ cdf (μs n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.continuousAt_iff] at hx
  obtain ⟨δ, hδ, hδ_ball⟩ := hx (ε / 2) (half_pos hε)
  let δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hupper : cdf (μ : Measure ℝ) (x + δ') < cdf (μ : Measure ℝ) x + ε / 2 := by
    have hd : dist (x + δ') x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ']
      dsimp only [δ']; linarith
    have h := hδ_ball hd
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hlower : cdf (μ : Measure ℝ) x - ε / 2 < cdf (μ : Measure ℝ) (x - δ') := by
    have hd : dist (x - δ') x < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ']
      dsimp only [δ']; linarith
    have h := hδ_ball hd
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have ht_g1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (upperHatBCF x δ')
  have ht_g2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (upperHatBCF (x - δ') δ')
  have hev1 : ∀ᶠ n in atTop,
      ∫ t, upperHatBCF x δ' t ∂(μs n : Measure ℝ) <
        ∫ t, upperHatBCF x δ' t ∂(μ : Measure ℝ) + ε / 2 :=
    ht_g1.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have hev2 : ∀ᶠ n in atTop,
      ∫ t, upperHatBCF (x - δ') δ' t ∂(μ : Measure ℝ) - ε / 2 <
        ∫ t, upperHatBCF (x - δ') δ' t ∂(μs n : Measure ℝ) :=
    ht_g2.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  have hle_top : cdf (μs n : Measure ℝ) x < cdf (μ : Measure ℝ) x + ε := by
    have h1 := cdf_le_integral_upperHatBCF (μs n) x δ' hδ'
    have h2 := integral_upperHatBCF_le_cdf μ x δ' hδ'
    linarith
  have hge_bot : cdf (μ : Measure ℝ) x - ε < cdf (μs n : Measure ℝ) x := by
    have hsub : x - δ' + δ' = x := sub_add_cancel x δ'
    have h1 := cdf_le_integral_upperHatBCF μ (x - δ') δ' hδ'
    have h2 := integral_upperHatBCF_le_cdf (μs n) (x - δ') δ' hδ'
    rw [hsub] at h2
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ContinuousAt (cdf μ) x := by
  have hcnt : {x : ℝ | ¬ ContinuousAt (cdf μ) x}.Countable :=
    (cdf μ).mono.countable_not_continuousAt
  have hunc : ¬ (Ioo a b).Countable := by
    intro hcnt_ioo
    have h0 := hcnt_ioo.measure_zero volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hdiff : (Ioo a b \ {x : ℝ | ¬ ContinuousAt (cdf μ) x}).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hunc (hcnt.mono hemp)
  obtain ⟨x, hx_ioo, hx_cont⟩ := hdiff
  rw [Set.mem_ofPred_eq, not_not] at hx_cont
  exact ⟨x, hx_ioo, hx_cont⟩

private lemma exists_continuousAt_cdf_lt (μ : Measure ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ a : ℝ, ContinuousAt (cdf μ) a ∧ cdf μ a < η := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hη))
  obtain ⟨a, ha_ioo, ha_cont⟩ := exists_continuousAt_cdf_in_Ioo μ (a := a₀ - 1) (b := a₀)
    (by linarith)
  exact ⟨a, ha_cont, (monotone_cdf μ ha_ioo.2.le).trans_lt (ha₀ a₀ le_rfl)⟩

private lemma exists_continuousAt_cdf_gt (μ : Measure ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ b : ℝ, ContinuousAt (cdf μ) b ∧ 1 - η < cdf μ b := by
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds (sub_lt_self 1 hη)))
  obtain ⟨b, hb_ioo, hb_cont⟩ := exists_continuousAt_cdf_in_Ioo μ (a := b₀) (b := b₀ + 1)
    (by linarith)
  exact ⟨b, hb_cont, (hb₀ b₀ le_rfl).trans_le (monotone_cdf μ hb_ioo.1.le)⟩

private lemma abs_integral_sub_riemann_cdf_le (ν : ProbabilityMeasure ℝ) (g : ℝ →ᵇ ℝ)
    {M ε : ℝ} (hM : ∀ x, |g x| ≤ M) (hε : 0 ≤ ε)
    {N : ℕ} {x : ℕ → ℝ} (hx_mono : StrictMono x)
    (hx_osc : ∀ k ∈ Finset.range (N + 1), ∀ t ∈ Ioc (x k) (x (k + 1)), |g t - g (x k)| ≤ ε) :
    |∫ t, g t ∂(ν : Measure ℝ) -
      ∑ k ∈ Finset.range (N + 1),
        g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k))| ≤
      M * cdf (ν : Measure ℝ) (x 0) + M * (1 - cdf (ν : Measure ℝ) (x (N + 1))) + ε := by
  have hint_g : Integrable g (ν : Measure ℝ) := g.integrable (ν : Measure ℝ)
  have hsplit_all : ∫ t, g t ∂(ν : Measure ℝ) =
      (∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioc (x 0) (x (N + 1)), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)) := by
    have hx0N : x 0 ≤ x (N + 1) := (hx_mono (Nat.zero_lt_succ N)).le
    have h1 : (∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioc (x 0) (x (N + 1)), g t ∂(ν : Measure ℝ)) =
        ∫ t in Iic (x (N + 1)), g t ∂(ν : Measure ℝ) := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_g.integrableOn hint_g.integrableOn, Iic_union_Ioc_eq_Iic hx0N]
    rw [h1, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_g.integrableOn hint_g.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hIoc_sum : ∀ m : ℕ, ∫ t in Ioc (x 0) (x m), g t ∂(ν : Measure ℝ) =
      ∑ k ∈ Finset.range m, ∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ) := by
    intro m
    induction m with
    | zero => simp [Finset.range_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, ← setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_g.integrableOn hint_g.integrableOn,
        Ioc_union_Ioc_eq_Ioc (hx_mono.monotone (Nat.zero_le m))
          (hx_mono.monotone (Nat.le_succ m))]
  have hleft : |∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)| ≤ M * cdf (ν : Measure ℝ) (x 0) := by
    calc |∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)|
        ≤ ∫ t in Iic (x 0), |g t| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Iic (x 0), M ∂(ν : Measure ℝ) :=
          setIntegral_mono_on hint_g.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iic
            fun t _ ↦ hM t
      _ = M * cdf (ν : Measure ℝ) (x 0) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, ← cdf_eq_real]
  have hright : |∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)| ≤
      M * (1 - cdf (ν : Measure ℝ) (x (N + 1))) := by
    have hcompl : (ν : Measure ℝ).real (Ioi (x (N + 1))) = 1 - cdf (ν : Measure ℝ) (x (N + 1)) := by
      have h1 : (ν : Measure ℝ).real (Iic (x (N + 1))) + (ν : Measure ℝ).real (Ioi (x (N + 1))) =
          (ν : Measure ℝ).real univ := by
        rw [← measureReal_union (μ := (ν : Measure ℝ)) (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Iic_union_Ioi]
      rw [probReal_univ, ← cdf_eq_real] at h1
      linarith
    calc |∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)|
        ≤ ∫ t in Ioi (x (N + 1)), |g t| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioi (x (N + 1)), M ∂(ν : Measure ℝ) :=
          setIntegral_mono_on hint_g.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioi
            fun t _ ↦ hM t
      _ = M * (1 - cdf (ν : Measure ℝ) (x (N + 1))) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hcompl]
  have hmid_term : ∀ k ∈ Finset.range (N + 1),
      |(∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
        g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k))| ≤
        ε * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) := by
    intro k hk
    have hxk : x k ≤ x (k + 1) := (hx_mono (Nat.lt_succ_self k)).le
    have hconst_int : ∫ _ in Ioc (x k) (x (k + 1)), g (x k) ∂(ν : Measure ℝ) =
        g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm,
        Measure.measureReal_Ioc_eq_cdf_sub (ν : Measure ℝ) hxk]
    rw [← hconst_int, ← integral_sub hint_g.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _))]
    calc |∫ t in Ioc (x k) (x (k + 1)), (g t - g (x k)) ∂(ν : Measure ℝ)|
        ≤ ∫ t in Ioc (x k) (x (k + 1)), |g t - g (x k)| ∂(ν : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (x k) (x (k + 1)), ε ∂(ν : Measure ℝ) :=
          setIntegral_mono_on
            (hint_g.sub (integrable_const _)).norm.integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioc
            fun t ht ↦ hx_osc k hk t ht
      _ = ε * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm,
            Measure.measureReal_Ioc_eq_cdf_sub (ν : Measure ℝ) hxk]
  have hmid_sum : |∑ k ∈ Finset.range (N + 1),
      ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
        g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)))| ≤ ε := by
    calc |∑ k ∈ Finset.range (N + 1),
          ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
            g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)))|
        ≤ ∑ k ∈ Finset.range (N + 1),
            |(∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
              g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ε * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) :=
          Finset.sum_le_sum hmid_term
      _ = ε * ∑ k ∈ Finset.range (N + 1),
            (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) :=
          (Finset.mul_sum _ _ _).symm
      _ = ε * (cdf (ν : Measure ℝ) (x (N + 1)) - cdf (ν : Measure ℝ) (x 0)) := by
          rw [Finset.sum_range_sub (fun k ↦ cdf (ν : Measure ℝ) (x k)) (N + 1)]
      _ ≤ ε * 1 := by
          have h1 := cdf_le_one (ν : Measure ℝ) (x (N + 1))
          have h0 := cdf_nonneg (ν : Measure ℝ) (x 0)
          exact mul_le_mul_of_nonneg_left (by linarith) hε
      _ = ε := mul_one ε
  rw [hsplit_all, hIoc_sum (N + 1)]
  have hrearr :
      ((∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) +
        (∑ k ∈ Finset.range (N + 1), ∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ))) -
        ∑ k ∈ Finset.range (N + 1),
          g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)) =
      (∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)) +
        ∑ k ∈ Finset.range (N + 1),
          ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
            g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k))) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearr]
  have htri1 : |(∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) +
        (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)) +
        ∑ k ∈ Finset.range (N + 1),
          ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
            g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)))| ≤
      |∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)| +
        |∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)| +
        |∑ k ∈ Finset.range (N + 1),
          ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
            g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k)))| := by
    have ha := abs_add_le
      ((∫ t in Iic (x 0), g t ∂(ν : Measure ℝ)) + (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ)))
      (∑ k ∈ Finset.range (N + 1),
        ((∫ t in Ioc (x k) (x (k + 1)), g t ∂(ν : Measure ℝ)) -
          g (x k) * (cdf (ν : Measure ℝ) (x (k + 1)) - cdf (ν : Measure ℝ) (x k))))
    have hb := abs_add_le
      (∫ t in Iic (x 0), g t ∂(ν : Measure ℝ))
      (∫ t in Ioi (x (N + 1)), g t ∂(ν : Measure ℝ))
    linarith
  linarith

/-- **Delbaen Section 2 (`line 254`)**: Pointwise convergence $F_n(x) \to F(x)$ at all continuity
points $x$ of $F$ implies weak* convergence $\mu_n \to \mu$ in `ProbabilityMeasure ℝ`. -/
theorem tendsto_of_forall_continuousAt_cdf_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ}
    (hcdf : ∀ x : ℝ, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n ↦ cdf (μs n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x))) :
    Tendsto μs atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖g‖ + 1
  have hM0 : 0 < M := by positivity
  have hMg : ∀ t, |g t| ≤ M := fun t ↦ (g.norm_coe_le_norm t).trans (by linarith)
  let η : ℝ := ε / (8 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨a, ha_cont, ha_lt⟩ := exists_continuousAt_cdf_lt (μ : Measure ℝ) hη
  obtain ⟨b₀, hb₀_cont, hb₀_gt⟩ := exists_continuousAt_cdf_gt (μ : Measure ℝ) hη
  have hab_cases : ∃ b : ℝ, a < b ∧ ContinuousAt (cdf (μ : Measure ℝ)) b ∧
      1 - η < cdf (μ : Measure ℝ) b := by
    by_cases hab0 : a < b₀
    · exact ⟨b₀, hab0, hb₀_cont, hb₀_gt⟩
    · obtain ⟨b, hb_ioo, hb_cont⟩ := exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
        (a := a + 1) (b := a + 2) (by linarith)
      have hb_gt : 1 - η < cdf (μ : Measure ℝ) b :=
        hb₀_gt.trans_le (monotone_cdf (μ : Measure ℝ) (by linarith [hb_ioo.1]))
      exact ⟨b, by linarith [hb_ioo.1], hb_cont, hb_gt⟩
  obtain ⟨b, hab, hb_cont, hb_gt⟩ := hab_cases
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
    g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 8) (by positivity)
  obtain ⟨N, hN_step⟩ := exists_nat_gt (2 * (b - a) / δ)
  let h : ℝ := (b - a) / (N + 1 : ℕ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hh_lt : h < δ / 2 := by
    have h1 : 2 * (b - a) / δ < (N + 1 : ℕ) := by push_cast; linarith
    rw [div_lt_iff₀ hδ] at h1
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let pick : ℕ → ℝ := fun k ↦
    if k = 0 then a
    else if k = N + 1 then b
    else (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
      (a := a + (k : ℝ) * h - h / 4) (b := a + (k : ℝ) * h + h / 4) (by linarith)).choose
  have hpick_cont : ∀ k ≤ N + 1, ContinuousAt (cdf (μ : Measure ℝ)) (pick k) := by
    intro k hk
    dsimp only [pick]
    split_ifs with h0 hN1
    · exact ha_cont
    · exact hb_cont
    · exact (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
        (a := a + (k : ℝ) * h - h / 4) (b := a + (k : ℝ) * h + h / 4) (by linarith)).choose_spec.2
  have hpick_near : ∀ k ≤ N + 1, |pick k - (a + (k : ℝ) * h)| ≤ h / 4 := by
    intro k hk
    dsimp only [pick]
    split_ifs with h0 hN1
    · subst h0
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, sub_self, abs_zero]
      linarith [hh_pos]
    · subst hN1
      have hba : a + ((N + 1 : ℕ) : ℝ) * h = b := by
        dsimp only [h]; field_simp; ring
      rw [hba, sub_self, abs_zero]
      linarith [hh_pos]
    · have hmem := (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
        (a := a + (k : ℝ) * h - h / 4) (b := a + (k : ℝ) * h + h / 4) (by linarith)).choose_spec.1
      rw [abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hpick_mono : StrictMono pick := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hstep : a + ((k + 1 : ℕ) : ℝ) * h = (a + (k : ℝ) * h) + h := by
      push_cast; ring
    by_cases hk : k + 1 ≤ N + 1
    · have h1 := (abs_le.mp (hpick_near k (by omega))).2
      have h2 := (abs_le.mp (hpick_near (k + 1) hk)).1
      rw [hstep] at h2
      linarith [hh_pos]
    · by_cases hk_eq : k = N + 1
      · subst hk_eq
        have hba : a + ((N + 1 : ℕ) : ℝ) * h = b := by
          dsimp only [h]; field_simp; ring
        have hpk : pick (N + 1) = b := by dsimp only [pick]; simp
        have hpk1 : pick (N + 1 + 1) = (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
            (a := a + ((N + 1 + 1 : ℕ) : ℝ) * h - h / 4)
            (b := a + ((N + 1 + 1 : ℕ) : ℝ) * h + h / 4) (by linarith)).choose := by
          dsimp only [pick]
          simp
        have hmem := (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
          (a := a + ((N + 1 + 1 : ℕ) : ℝ) * h - h / 4)
          (b := a + ((N + 1 + 1 : ℕ) : ℝ) * h + h / 4) (by linarith)).choose_spec.1
        have hlow : b + h - h / 4 < (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
            (a := a + ((N + 1 + 1 : ℕ) : ℝ) * h - h / 4)
            (b := a + ((N + 1 + 1 : ℕ) : ℝ) * h + h / 4) (by linarith)).choose := by
          calc b + h - h / 4
              = a + ((N + 1 + 1 : ℕ) : ℝ) * h - h / 4 := by rw [← hba, hstep]
            _ < _ := hmem.1
        rw [hpk, hpk1]
        linarith [hh_pos]
      · dsimp only [pick]
        have hk0 : k ≠ 0 := by omega
        have hkp0 : k + 1 ≠ 0 := by omega
        have hkp1 : k + 1 ≠ N + 1 := by omega
        simp only [hk0, hk_eq, hkp0, hkp1, ↓reduceIte]
        have h1 := (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
          (a := a + (k : ℝ) * h - h / 4) (b := a + (k : ℝ) * h + h / 4) (by linarith)).choose_spec.1
        have h2 := (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
          (a := a + ((k + 1 : ℕ) : ℝ) * h - h / 4) (b := a + ((k + 1 : ℕ) : ℝ) * h + h / 4)
          (by linarith)).choose_spec.1
        have h2_low : a + (k : ℝ) * h + h - h / 4 < (exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
            (a := a + ((k + 1 : ℕ) : ℝ) * h - h / 4)
            (b := a + ((k + 1 : ℕ) : ℝ) * h + h / 4) (by linarith)).choose := by
          calc a + (k : ℝ) * h + h - h / 4
              = a + ((k + 1 : ℕ) : ℝ) * h - h / 4 := by rw [hstep]
            _ < _ := h2.1
        linarith [h1.2, h2_low, hh_pos]
  have hpick_Icc : ∀ k ≤ N + 1, pick k ∈ Icc a b := by
    intro k hk
    constructor
    · have h0 : pick 0 = a := by simp [pick]
      rw [← h0]
      exact hpick_mono.monotone (Nat.zero_le k)
    · have hN1 : pick (N + 1) = b := by
        dsimp only [pick]
        simp
      rw [← hN1]
      exact hpick_mono.monotone hk
  have hpick_osc : ∀ k ∈ Finset.range (N + 1), ∀ t ∈ Ioc (pick k) (pick (k + 1)),
      |g t - g (pick k)| ≤ ε / 8 := by
    intro k hk t ht
    rw [Finset.mem_range] at hk
    have htk : pick k ∈ Icc a b := hpick_Icc k (by omega)
    have ht_icc : t ∈ Icc a b := ⟨htk.1.trans ht.1.le, ht.2.trans (hpick_Icc (k + 1) (by omega)).2⟩
    have hstep : a + ((k + 1 : ℕ) : ℝ) * h = (a + (k : ℝ) * h) + h := by
      push_cast; ring
    have hdist : dist t (pick k) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have h1 := (abs_le.mp (hpick_near k (by omega))).1
      have h2 := (abs_le.mp (hpick_near (k + 1) (by omega))).2
      rw [hstep] at h2
      linarith [ht.2, hh_pos, hh_lt]
    have hosc := hδ_uc t ht_icc (pick k) htk hdist
    rw [Real.dist_eq] at hosc
    exact hosc.le
  let S : ProbabilityMeasure ℝ → ℝ := fun ν ↦
    ∑ k ∈ Finset.range (N + 1),
      g (pick k) * (cdf (ν : Measure ℝ) (pick (k + 1)) - cdf (ν : Measure ℝ) (pick k))
  have hS_tend : Tendsto (fun n ↦ S (μs n)) atTop (𝓝 (S μ)) := by
    suffices hpart : ∀ m ≤ N + 1,
        Tendsto (fun n ↦ ∑ k ∈ Finset.range m,
          g (pick k) * (cdf (μs n : Measure ℝ) (pick (k + 1)) - cdf (μs n : Measure ℝ) (pick k)))
        atTop (𝓝 (∑ k ∈ Finset.range m,
          g (pick k) * (cdf (μ : Measure ℝ) (pick (k + 1)) - cdf (μ : Measure ℝ) (pick k)))) from
      hpart (N + 1) le_rfl
    intro m
    induction m with
    | zero => intro _; simp [Finset.range_zero]
    | succ m ih =>
      intro hm
      simp_rw [Finset.sum_range_succ]
      refine (ih (by omega)).add ?_
      exact ((hcdf (pick (m + 1)) (hpick_cont (m + 1) hm)).sub
        (hcdf (pick m) (hpick_cont m (by omega)))).const_mul _
  have ha_tend := hcdf a ha_cont
  have hb_tend := hcdf b hb_cont
  have hev : ∀ᶠ n in atTop,
      |S (μs n) - S μ| < ε / 4 ∧ cdf (μs n : Measure ℝ) a < η ∧
        1 - η < cdf (μs n : Measure ℝ) b := by
    refine (hS_tend.eventually (Metric.ball_mem_nhds _ (by positivity))).and
      ((ha_tend.eventually (gt_mem_nhds ha_lt)).and
        (hb_tend.eventually (lt_mem_nhds hb_gt)))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨K, fun n hn ↦ ?_⟩
  obtain ⟨hSn, han, hbn⟩ := hK n hn
  rw [Real.dist_eq]
  have hp0 : pick 0 = a := by simp [pick]
  have hpN1 : pick (N + 1) = b := by
    dsimp only [pick]; simp
  have herr_μ := abs_integral_sub_riemann_cdf_le μ g hMg (by positivity) hpick_mono hpick_osc
  have herr_n := abs_integral_sub_riemann_cdf_le (μs n) g hMg (by positivity) hpick_mono
    hpick_osc
  rw [hp0, hpN1] at herr_μ herr_n
  have hMη : M * η = ε / 8 := by
    dsimp only [η]; field_simp
  have hμ_bound : |∫ t, g t ∂(μ : Measure ℝ) - S μ| < 3 * ε / 8 := by
    have h1 : M * cdf (μ : Measure ℝ) a < M * η := mul_lt_mul_of_pos_left ha_lt hM0
    have h2 : M * (1 - cdf (μ : Measure ℝ) b) < M * η :=
      mul_lt_mul_of_pos_left (by linarith) hM0
    linarith
  have hn_bound : |∫ t, g t ∂(μs n : Measure ℝ) - S (μs n)| < 3 * ε / 8 := by
    have h1 : M * cdf (μs n : Measure ℝ) a < M * η := mul_lt_mul_of_pos_left han hM0
    have h2 : M * (1 - cdf (μs n : Measure ℝ) b) < M * η :=
      mul_lt_mul_of_pos_left (by linarith) hM0
    linarith
  have htri : ∫ t, g t ∂(μs n : Measure ℝ) - ∫ t, g t ∂(μ : Measure ℝ) =
      (∫ t, g t ∂(μs n : Measure ℝ) - S (μs n)) + (S (μs n) - S μ) +
        (S μ - ∫ t, g t ∂(μ : Measure ℝ)) := by ring
  rw [htri]
  have htri_abs : |(∫ t, g t ∂(μs n : Measure ℝ) - S (μs n)) + (S (μs n) - S μ) +
        (S μ - ∫ t, g t ∂(μ : Measure ℝ))| ≤
      |∫ t, g t ∂(μs n : Measure ℝ) - S (μs n)| + |S (μs n) - S μ| +
        |∫ t, g t ∂(μ : Measure ℝ) - S μ| := by
    have ha := abs_add_le
      ((∫ t, g t ∂(μs n : Measure ℝ) - S (μs n)) + (S (μs n) - S μ))
      (S μ - ∫ t, g t ∂(μ : Measure ℝ))
    have hb := abs_add_le
      (∫ t, g t ∂(μs n : Measure ℝ) - S (μs n))
      (S (μs n) - S μ)
    rw [abs_sub_comm (S μ)] at ha
    linarith
  linarith

/-- **Delbaen Section 2 (`line 254`, Skorokhod representation on $(0, 1)$)**: Weak* convergence
$\mu_n \to \mu$ in `ProbabilityMeasure ℝ` implies $q_n(u) \to q(u)$ for Lebesgue-almost every
$u \in (0, 1)$. -/
theorem tendsto_quantile_ae_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (htend : Tendsto μs atTop (𝓝 μ)) :
    ∀ᵐ u ∂unitProbMeasure,
      Tendsto (fun n ↦ (μs n : Measure ℝ).quantile u) atTop
        (𝓝 ((μ : Measure ℝ).quantile u)) := by
  let J : Set ℝ := {u ∈ Ioo (0 : ℝ) 1 |
    (μ : Measure ℝ).quantile u ≠ (μ : Measure ℝ).upperQuantile u}
  have hJ_cnt : J.Countable := by
    have hex : ∀ u : J, ∃ r : ℚ,
        (μ : Measure ℝ).quantile u.1 < (r : ℝ) ∧ (r : ℝ) < (μ : Measure ℝ).upperQuantile u.1 := by
      rintro ⟨u, hu_ioo, hne⟩
      have hle := Measure.quantile_le_upperQuantile (μ : Measure ℝ) hu_ioo.1 hu_ioo.2
      exact exists_rat_btwn (lt_of_le_of_ne hle hne)
    choose r hr using hex
    refine (Function.Injective.countable (f := r) fun u v huv ↦ ?_)
    ext
    by_contra hne_uv
    rcases lt_or_gt_of_ne hne_uv with hlt | hgt
    · have h1 := (hr u).2
      have h2 := Measure.upperQuantile_le_quantile (μ : Measure ℝ) u.2.1.1 hlt v.2.1.2
      have h3 := (hr v).1
      rw [huv] at h1
      linarith
    · have h1 := (hr v).2
      have h2 := Measure.upperQuantile_le_quantile (μ : Measure ℝ) v.2.1.1 hgt u.2.1.2
      have h3 := (hr u).1
      rw [huv] at h3
      linarith
  have hJ_null : unitProbMeasure J = 0 := by
    rw [unitProbMeasure_def, Measure.restrict_apply hJ_cnt.measurableSet]
    exact (hJ_cnt.mono inter_subset_left).measure_zero volume
  have hIoo_ae : ∀ᵐ u ∂unitProbMeasure, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff, unitProbMeasure_def]
    change (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ = 0
    rw [Measure.restrict_apply (MeasurableSet.compl measurableSet_Ioo)]
    simp
  have hnotJ_ae : ∀ᵐ u ∂unitProbMeasure, u ∉ J := by
    rw [ae_iff]
    simpa using hJ_null
  filter_upwards [hIoo_ae, hnotJ_ae] with u hu_ioo hu_notJ
  have hq_eq : (μ : Measure ℝ).quantile u = (μ : Measure ℝ).upperQuantile u := by
    by_contra hne
    exact hu_notJ ⟨hu_ioo, hne⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q₀ := (μ : Measure ℝ).quantile u
  obtain ⟨x₁, hx₁_ioo, hx₁_cont⟩ := exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
    (a := q₀ - ε) (b := q₀) (by linarith)
  obtain ⟨x₂, hx₂_ioo, hx₂_cont⟩ := exists_continuousAt_cdf_in_Ioo (μ : Measure ℝ)
    (a := q₀) (b := q₀ + ε) (by linarith)
  have hcdf₁_lt : cdf (μ : Measure ℝ) x₁ < u :=
    (Measure.lt_quantile_iff (μ : Measure ℝ) hu_ioo.1 hu_ioo.2).mp hx₁_ioo.2
  have hcdf₂_gt : u < cdf (μ : Measure ℝ) x₂ := by
    have hupp : (μ : Measure ℝ).upperQuantile u < x₂ := by linarith [hq_eq, hx₂_ioo.1]
    exact Measure.lt_cdf_of_upperQuantile_lt (μ : Measure ℝ) hu_ioo.2 hupp
  have ht₁ := tendsto_cdf_at_continuousAt_of_tendsto htend hx₁_cont
  have ht₂ := tendsto_cdf_at_continuousAt_of_tendsto htend hx₂_cont
  have hev := (ht₁.eventually (gt_mem_nhds hcdf₁_lt)).and (ht₂.eventually (lt_mem_nhds hcdf₂_gt))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  have hqn_gt : x₁ < (μs n : Measure ℝ).quantile u :=
    (Measure.lt_quantile_iff (μs n : Measure ℝ) hu_ioo.1 hu_ioo.2).mpr hn1
  have hqn_le : (μs n : Measure ℝ).quantile u ≤ x₂ :=
    (Measure.quantile_le_iff (μs n : Measure ℝ) hu_ioo.1 hu_ioo.2).mpr hn2.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx₁_ioo.1], by linarith [hx₂_ioo.2]⟩

end PortmanteauAndSkorokhod

end Papers.arxiv_2109_10612
