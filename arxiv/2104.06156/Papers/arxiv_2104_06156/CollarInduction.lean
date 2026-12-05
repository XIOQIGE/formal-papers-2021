module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu,
"The nonexistence of expansive actions on Suslinian continua by groups of subexponential growth",
arXiv:2104.06156 (v1), https://arxiv.org/abs/2104.06156. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2104_06156.Defs

/-!
# Open-Collar Closure and Transfinite Induction Steps for `arXiv:2104.06156v1`

This module formalizes the subexponential word-growth bound, the pigeonhole subcontinuum-expansion
step (Claim A), permanence of Kato's open-collar closure condition (`IsCollarClosed`) on
`Set.univ` and under `Subcontinuum.katoDerived`, and the successor and countable limit ordinal
induction steps in Section 3 of Liang, Shi, Xie, and Xu (*"The nonexistence of expansive actions on
Suslinian continua by groups of subexponential growth"*, `arXiv:2104.06156v1`).
-/

public section

namespace Papers.arxiv_2104_06156

open Filter Function Set TopologicalSpace Topology

universe u

/-! ### 1. Subexponential Word-Growth Bound and Pigeonhole Expansion -/

/-- For any group `G` of subexponential word growth, finite generating set `S : Finset G`, and real
base `1 < α`, the word-growth function eventually satisfies
`(Group.wordGrowth S n : ℝ) ≤ (α ^ ((1 : ℝ) / 3)) ^ n`. -/
theorem eventually_wordGrowth_le_rpow_third_pow {G : Type*} [Group G]
    [Group.HasSubexponentialGrowth G] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α) :
    ∀ᶠ n : ℕ in atTop, (Group.wordGrowth S n : ℝ) ≤ (α ^ ((1 : ℝ) / 3)) ^ n := by
  have hlt : Group.growthRate S < α ^ ((1 : ℝ) / 3) := by
    rw [(Group.hasSubexponentialGrowth_iff.mp inferInstance).2 S hS]
    exact Real.one_lt_rpow hα (by norm_num)
  have hev := (Group.tendsto_wordGrowth_rpow_inv S).eventually (gt_mem_nhds hlt)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn1 hn_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow : ((Group.wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) ^ n ≤ (α ^ ((1 : ℝ) / 3)) ^ n :=
    pow_le_pow_left₀ (by positivity) hn_lt.le n
  have hlhs : ((Group.wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) ^ n = (Group.wordGrowth S n : ℝ) := by
    rw [← Real.rpow_natCast _ n,
      ← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) (Group.wordGrowth S n)),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  rwa [hlhs] at hpow

private lemma one_div_sqrt_mul_zpow_neg {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (n : ℕ) :
    1 / Real.sqrt (c * α ^ (-(n : ℤ))) = α ^ ((n : ℝ) / 2) / Real.sqrt c := by
  have hzpow : α ^ (-(n : ℤ)) = (α ^ (-(n : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_intCast α (-(n : ℤ)), Int.cast_neg, Int.cast_natCast,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]
    congr 1; ring
  have hhalf_pos : 0 < α ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos hα _
  rw [hzpow, Real.sqrt_mul hc.le, Real.sqrt_sq hhalf_pos.le, div_mul_eq_div_div, one_div,
    div_eq_mul_inv, ← Real.rpow_neg hα.le, neg_div, neg_neg, mul_comm, ← div_eq_mul_inv]

private lemma eventually_mul_zpow_neg_lt (c : ℝ) {α ε₀ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) :
    ∀ᶠ n : ℕ in atTop, c * α ^ (-(n : ℤ)) < ε₀ := by
  have htend : Tendsto (fun n : ℕ ↦ c * (α⁻¹) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hα)).const_mul c
  filter_upwards [htend.eventually (gt_mem_nhds hε₀)] with n hn
  simpa only [inv_pow, zpow_neg, zpow_natCast] using hn

private lemma exists_wordLength_le_subset_diam_ge_of_wordGrowth_le
    {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n)
    (hgrowth : (Group.wordGrowth S n : ℝ) ≤ (α ^ ((1 : ℝ) / 3)) ^ n)
    (hMT : ∀ ⦃m : ℕ⦄, 0 < m → ∀ ⦃x y : X⦄, α ^ (-(m : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ m ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {𝒜 : Finset (Subcontinuum X)} {B : ℝ} (hB : 0 < B)
    (hcard : α ^ ((n : ℝ) / 2) / B < (𝒜.card : ℝ))
    (hdiam : ∀ K ∈ 𝒜, α ^ (-(n : ℤ)) ≤ Metric.diam (K : Set X)) :
    ∃ (g : G) (ℬ : Finset (Subcontinuum X)),
      Group.wordLength (S : Set G) g ≤ n ∧ ℬ ⊆ 𝒜 ∧
      α ^ ((n : ℝ) / 6) / B ≤ (ℬ.card : ℝ) ∧
      ∀ K ∈ ℬ, 1 / (4 * α) ≤ Metric.diam ((g • K : Subcontinuum X) : Set X) := by
  classical
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hex_g : ∀ K : 𝒜, ∃ g ∈ Group.wordBall S n,
      1 / (4 * α) ≤ Metric.diam ((g • K.1 : Subcontinuum X) : Set X) := fun ⟨K, hK⟩ ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := K.exists_mem_dist_eq_diam
    obtain ⟨g, hlen, hdist⟩ := hMT hn ((hdiam K hK).trans_eq hxy.symm)
    exact ⟨g, Group.mem_wordBall_iff.mpr ⟨hS ▸ Subgroup.mem_top g, hlen⟩,
      hdist.trans (Metric.dist_le_diam_of_mem (g • K).isCompact.isBounded
        (Subcontinuum.coe_smul g K ▸ Set.smul_mem_smul_set hx)
        (Subcontinuum.coe_smul g K ▸ Set.smul_mem_smul_set hy))⟩
  choose f hf_ball hf_diam using hex_g
  let f₀ : Subcontinuum X → G := fun K ↦ if hK : K ∈ 𝒜 then f ⟨K, hK⟩ else 1
  have hf₀_maps : ∀ K ∈ 𝒜, f₀ K ∈ Group.wordBall S n := fun K hK ↦ by
    simpa only [f₀, dite_eq_left hK] using hf_ball ⟨K, hK⟩
  have hex_fiber : ∃ g ∈ Group.wordBall S n,
      α ^ ((n : ℝ) / 6) / B ≤ ((𝒜.filter (fun K ↦ f₀ K = g)).card : ℝ) := by
    by_contra! hlt_all
    have hsum_lt : (𝒜.card : ℝ) <
        ((Group.wordBall S n).card : ℝ) * (α ^ ((n : ℝ) / 6) / B) := by
      rw [show (𝒜.card : ℝ) = ∑ g ∈ Group.wordBall S n, ((𝒜.filter (fun K ↦ f₀ K = g)).card : ℝ)
        from by exact_mod_cast Finset.card_eq_sum_card_fiberwise hf₀_maps]
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty (Group.wordBall_nonempty S n) hlt_all
    have hball_le : ((Group.wordBall S n).card : ℝ) ≤ (α ^ ((1 : ℝ) / 3)) ^ n := by
      rwa [Group.card_wordBall]
    have hprod_eq : (α ^ ((1 : ℝ) / 3)) ^ n * (α ^ ((n : ℝ) / 6) / B) =
        α ^ ((n : ℝ) / 2) / B := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hα_pos.le, mul_div_assoc',
        ← Real.rpow_add hα_pos]
      congr 2; ring
    have hle := (mul_le_mul_of_nonneg_right hball_le
      (div_nonneg (Real.rpow_nonneg hα_pos.le _) hB.le)).trans_eq hprod_eq
    linarith
  obtain ⟨g, hg_ball, hg_card⟩ := hex_fiber
  refine ⟨g, 𝒜.filter (fun K ↦ f₀ K = g), (Group.mem_wordBall_iff.mp hg_ball).2,
    Finset.filter_subset _ _, hg_card, fun K hK ↦ ?_⟩
  obtain ⟨hK𝒜, rfl⟩ := Finset.mem_filter.mp hK
  simpa only [f₀, dite_eq_left hK𝒜] using hf_diam ⟨K, hK𝒜⟩

/-- For a group `G` of subexponential word growth acting continuously on a metric space `X`, if
elements of word length at most `n` over a finite generating set `S` expand every pair at distance
at least `α ^ (-n)` (`1 < α`) to distance at least `1 / (4 * α)`, then for every nontrivial
subcontinuum `A` of `X` and all sufficiently large `n : ℕ`, some `g : G` with
`Group.wordLength (S : Set G) g ≤ n` expands at least `α ^ ((n : ℝ) / 6) / √3` pairwise-disjoint
subcontinua of `A` to diameter at least `1 / (4 * α)`. -/
theorem exists_wordLength_le_card_diam_ge_of_hasSubexponentialGrowth
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {A : Subcontinuum X} (hA : (A : Set X).Nontrivial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (g : G) (ℬ : Finset (Subcontinuum X)),
        Group.wordLength (S : Set G) g ≤ n ∧
        (∀ K ∈ ℬ, (K : Set X) ⊆ (A : Set X)) ∧
        (ℬ : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        α ^ ((n : ℝ) / 6) / Real.sqrt 3 ≤ (ℬ.card : ℝ) ∧
        ∀ K ∈ ℬ, 1 / (4 * α) ≤ Metric.diam ((g • K : Subcontinuum X) : Set X) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨ε₀, hε₀, hdisj_fam⟩ := Subcontinuum.exists_pairwiseDisjoint_diam_ge_of_nontrivial hA
  filter_upwards [eventually_gt_atTop 0,
    eventually_mul_zpow_neg_lt 3 hα hε₀,
    eventually_wordGrowth_le_rpow_third_pow hS hα] with n hn_pos hε_lt hgrowth
  obtain ⟨𝒜, h𝒜_sub, h𝒜_card, h𝒜_disj, h𝒜_diam⟩ :=
    hdisj_fam (3 * α ^ (-(n : ℤ))) ⟨mul_pos zero_lt_three (zpow_pos hα_pos _), hε_lt⟩
  rw [one_div_sqrt_mul_zpow_neg zero_lt_three hα_pos n] at h𝒜_card
  obtain ⟨g, ℬ, hlen, hℬ_sub, hℬ_card, hℬ_diam⟩ :=
    exists_wordLength_le_subset_diam_ge_of_wordGrowth_le hS hα hn_pos hgrowth hMT
      (Real.sqrt_pos.mpr zero_lt_three) h𝒜_card fun K hK ↦ by
        simpa only [mul_div_cancel_left₀ _ (three_ne_zero : (3 : ℝ) ≠ 0)] using h𝒜_diam K hK
  exact ⟨g, ℬ, hlen, fun K hK ↦ h𝒜_sub K (hℬ_sub hK),
    h𝒜_disj.subset (Finset.coe_subset.mpr hℬ_sub), hℬ_card, hℬ_diam⟩

/-! ### 2. Kato's Open-Collar Closure Condition and Transfinite Step Lemmas -/

/-- In any Hausdorff topological space `X`, the full hyperspace `Set.univ : Set (Subcontinuum X)`
satisfies `IsCollarClosed`. -/
theorem isCollarClosed_univ {X : Type*} [TopologicalSpace X] [T2Space X] :
    IsCollarClosed (Set.univ : Set (Subcontinuum X)) := by
  intro C _ _ U V hU _ hVU hCV hCU
  obtain ⟨D, _, hsub, hDV, hDfr⟩ := exists_subcontinuum_inter_frontier hU hVU C hCV hCU
  exact ⟨D, Set.mem_univ D, hDV.mono (inter_subset_inter_right _ subset_closure), hsub, hDfr⟩

private lemma infDist_le_dist_of_mem {X : Type*} [MetricSpace X] {A B : Subcontinuum X} {x : X}
    (hx : x ∈ (A : Set X)) : Metric.infDist x (B : Set X) ≤ dist A B :=
  Subcontinuum.dist_eq A B ▸ Metric.infDist_le_hausdorffDist_of_mem hx
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded)

private lemma exists_mem_dist_lt_of_dist_lt {X : Type*} [MetricSpace X] {A B : Subcontinuum X}
    {x : X} (hx : x ∈ (A : Set X)) {δ : ℝ} (hδ : dist A B < δ) :
    ∃ y ∈ (B : Set X), dist x y < δ := by
  obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  exact ⟨y, hy, hxy ▸ (infDist_le_dist_of_mem hx).trans_lt hδ⟩

private lemma mem_of_infDist_le_zero {X : Type*} [MetricSpace X] {A : Subcontinuum X} {x : X}
    (hle : Metric.infDist x (A : Set X) ≤ 0) : x ∈ (A : Set X) := by
  obtain ⟨y, hy, hxy⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty x
  exact dist_eq_zero.mp (le_antisymm (hxy ▸ hle) dist_nonneg) ▸ hy

private lemma nonempty_inter_of_tendsto_of_isClosed {X : Type*} [MetricSpace X] [CompactSpace X]
    {H : ℕ → Subcontinuum X} {D : Subcontinuum X} (hH : Tendsto H atTop (𝓝 D))
    {K : Set X} (hK : IsClosed K) (hinter : ∀ r : ℕ, ((H r : Set X) ∩ K).Nonempty) :
    ((D : Set X) ∩ K).Nonempty := by
  choose x hxH hxK using hinter
  obtain ⟨x₀, hx₀K, τ, hτ_mono, hτ_lim⟩ := hK.isCompact.isSeqCompact hxK
  have hinf_zero : Tendsto (fun s : ℕ ↦ Metric.infDist (x (τ s)) (D : Set X)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun s ↦ infDist_le_dist_of_mem (hxH (τ s)))
      ((tendsto_iff_dist_tendsto_zero.mp hH).comp hτ_mono.tendsto_atTop)
  have hinf_cont : Tendsto (fun s : ℕ ↦ Metric.infDist (x (τ s)) (D : Set X)) atTop
      (𝓝 (Metric.infDist x₀ (D : Set X))) :=
    ((Metric.continuous_infDist_pt (D : Set X)).tendsto x₀).comp hτ_lim
  exact ⟨x₀, mem_of_infDist_le_zero (tendsto_nhds_unique hinf_cont hinf_zero).le, hx₀K⟩

private lemma exists_tendsto_point_of_mem_limit {X : Type*} [MetricSpace X]
    {H : ℕ → Subcontinuum X} {D : Subcontinuum X} (hH : Tendsto H atTop (𝓝 D))
    {z : X} (hz : z ∈ (D : Set X)) :
    ∃ y : ℕ → X, (∀ r : ℕ, y r ∈ (H r : Set X)) ∧ Tendsto y atTop (𝓝 z) := by
  have hex : ∀ r : ℕ, ∃ y ∈ (H r : Set X), dist z y ≤ dist D (H r) := fun r ↦ by
    obtain ⟨y, hy, hzy⟩ := (H r).isCompact.exists_infDist_eq_dist (H r).nonempty z
    exact ⟨y, hy, hzy ▸ infDist_le_dist_of_mem hz⟩
  choose y hy_mem hy_dist using hex
  refine ⟨y, hy_mem, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ dist_comm (y r) z ▸ hy_dist r) ?_⟩
  simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hH

private lemma subset_of_tendsto_of_isClosed {X : Type*} [MetricSpace X]
    {H : ℕ → Subcontinuum X} {D : Subcontinuum X} (hH : Tendsto H atTop (𝓝 D))
    {K : Set X} (hK : IsClosed K) (hsub : ∀ r : ℕ, (H r : Set X) ⊆ K) :
    (D : Set X) ⊆ K := fun z hz ↦ by
  obtain ⟨y, hy_mem, hy_lim⟩ := exists_tendsto_point_of_mem_limit hH hz
  exact hK.mem_of_tendsto hy_lim (Eventually.of_forall fun r ↦ hsub r (hy_mem r))

private lemma diam_ge_of_tendsto {X : Type*} [MetricSpace X]
    {H : ℕ → Subcontinuum X} {D : Subcontinuum X} (hH : Tendsto H atTop (𝓝 D))
    {c : ℝ} (hd : ∀ r : ℕ, c ≤ Metric.diam (H r : Set X)) :
    c ≤ Metric.diam (D : Set X) :=
  ge_of_tendsto' ((Subcontinuum.continuous_diam.tendsto D).comp hH) hd

private lemma exists_mem_katoDerived_and_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : Set (Subcontinuum X)} {Q : ℕ → Subcontinuum X → Prop}
    (hF : ∀ k m : ℕ, ∃ F : Fin m → Subcontinuum X,
      Pairwise (fun i j ↦ Disjoint (F i : Set X) (F j : Set X)) ∧
      ∀ i, (F i : Set X).Nontrivial ∧ F i ∈ M ∧ Q k (F i)) :
    ∃ (D : Subcontinuum X) (H : ℕ → Subcontinuum X) (ψ : ℕ → ℕ),
      D ∈ Subcontinuum.katoDerived M ∧ StrictMono ψ ∧ Tendsto H atTop (𝓝 D) ∧
        ∀ r : ℕ, Q (ψ r) (H r) := by
  choose nk _ hnk_cl using fun k : ℕ ↦
    exists_strictMono_ball_clustering (Y := Subcontinuum X)
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (Nat.succ_pos k)
  choose F hF_disj hF_spec using fun k ↦ hF k (nk k)
  choose E φ hφ_mono hφ_dist using fun k ↦ hnk_cl k (F k)
  obtain ⟨D, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (E k))
  have hED_zero : Tendsto (fun r : ℕ ↦ dist (E (ψ r)) D) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψ_lim
  have hD_mem : D ∈ Subcontinuum.katoDerived M := by
    rw [Subcontinuum.mem_katoDerived_iff]
    intro δ hδ m
    have hE_close : ∀ᶠ r : ℕ in atTop, dist D (E (ψ r)) < δ / 2 := by
      filter_upwards [hED_zero.eventually (gt_mem_nhds (half_pos hδ))] with r hr; rwa [dist_comm]
    have hε_close : ∀ᶠ r : ℕ in atTop, 1 / ((ψ r : ℝ) + 1) < δ / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (half_pos hδ))
    obtain ⟨r, hmr, hdE, hdε⟩ := ((eventually_ge_atTop m).and (hE_close.and hε_close)).exists
    have hm_le : m ≤ ψ r + 1 := (hmr.trans (hψ_mono.id_le r)).trans (Nat.le_succ _)
    let idx : Fin m → Fin (nk (ψ r)) := fun j ↦ φ (ψ r) (Fin.castLE hm_le j)
    have hidx_inj : Injective idx := (hφ_mono (ψ r)).injective.comp (Fin.castLE_injective hm_le)
    refine ⟨fun j ↦ F (ψ r) (idx j), fun i j hij ↦ hF_disj (ψ r) (hidx_inj.ne hij), fun j ↦ ?_⟩
    obtain ⟨hnt, hmem, -⟩ := hF_spec (ψ r) (idx j)
    have hdF := hφ_dist (ψ r) (Fin.castLE hm_le j)
    exact ⟨hnt, hmem, (dist_triangle D (E (ψ r)) _).trans_lt (by linarith)⟩
  let H : ℕ → Subcontinuum X := fun r ↦ F (ψ r) (φ (ψ r) 0)
  have hH_lim : Tendsto H atTop (𝓝 D) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun r : ℕ ↦ dist (E (ψ r)) D + 1 / ((ψ r : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using
        hED_zero.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_) h1
    have hdF := hφ_dist (ψ r) 0
    have htri := dist_triangle (H r) (E (ψ r)) D
    rw [dist_comm (H r) (E (ψ r))] at htri
    linarith
  exact ⟨D, H, ψ, hD_mem, hψ_mono, hH_lim, fun r ↦ (hF_spec (ψ r) (φ (ψ r) 0)).2.2⟩

/-- Over a compact metric space `X`, `Subcontinuum.katoDerived` preserves `IsCollarClosed`. -/
theorem isCollarClosed_katoDerived {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : Set (Subcontinuum X)} (hM : IsCollarClosed M) :
    IsCollarClosed (Subcontinuum.katoDerived M) := by
  rw [isCollarClosed_iff]
  intro C hC _ U V hU hV hVU hCV hCU
  obtain ⟨v₀, hv₀C, hv₀V⟩ := hCV
  obtain ⟨w₀, hw₀C, hw₀U⟩ := hCU
  obtain ⟨δ₁, hδ₁, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀V
  obtain ⟨δ₂, hδ₂, hballU⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w₀ hw₀U
  let Q : ℕ → Subcontinuum X → Prop := fun k G ↦
    ((G : Set X) ∩ closure V).Nonempty ∧ ((G : Set X) ∩ frontier U).Nonempty ∧
      (G : Set X) ⊆ closure U ∧ ∀ x ∈ (G : Set X), Metric.infDist x (C : Set X) ≤ 1 / ((k : ℝ) + 1)
  have hF : ∀ k m : ℕ, ∃ F : Fin m → Subcontinuum X,
      Pairwise (fun i j ↦ Disjoint (F i : Set X) (F j : Set X)) ∧
      ∀ i, (F i : Set X).Nontrivial ∧ F i ∈ M ∧ Q k (F i) := fun k m ↦ by
    obtain ⟨B, hB_disj, hB_spec⟩ := Subcontinuum.mem_katoDerived_iff.mp hC _
      (lt_min (lt_min hδ₁ hδ₂) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) m
    have hex_col : ∀ i : Fin m, ∃ E ∈ M, ((E : Set X) ∩ closure V).Nonempty ∧
        (E : Set X) ⊆ (B i : Set X) ∩ closure U ∧ ((E : Set X) ∩ frontier U).Nonempty := fun i ↦ by
      obtain ⟨y, hyB, hy_lt⟩ := exists_mem_dist_lt_of_dist_lt hv₀C
        ((hB_spec i).2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      obtain ⟨z, hzB, hz_lt⟩ := exists_mem_dist_lt_of_dist_lt hw₀C
        ((hB_spec i).2.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      exact hM (hB_spec i).2.1 (hB_spec i).1 hU hV hVU
        ⟨y, hyB, hballV (by simpa only [Metric.mem_ball, dist_comm] using hy_lt)⟩
        ⟨z, hzB, hballU (by simpa only [Metric.mem_ball, dist_comm] using hz_lt)⟩
    choose F hFM hFV hFsub hFfr using hex_col
    refine ⟨F, fun i j hij ↦ (hB_disj hij).mono ((hFsub i).trans inter_subset_left)
      ((hFsub j).trans inter_subset_left), fun i ↦ ?_⟩
    obtain ⟨p, hpF, hpV⟩ := hFV i
    obtain ⟨q, hqF, hqfr⟩ := hFfr i
    have hq_notU : q ∉ U := by rw [frontier, hU.interior_eq] at hqfr; exact hqfr.2
    refine ⟨⟨p, hpF, q, hqF, fun hpq ↦ hq_notU (hpq ▸ hVU hpV)⟩,
      hFM i, hFV i, hFfr i, (hFsub i).trans inter_subset_right, fun x hx ↦ ?_⟩
    exact (infDist_le_dist_of_mem (hFsub i hx).1).trans
      ((dist_comm (B i) C ▸ (hB_spec i).2.2).trans_le (min_le_right _ _)).le
  obtain ⟨D, H, ψ, hD_mem, hψ_mono, hH_lim, hHQ⟩ := exists_mem_katoDerived_and_tendsto hF
  refine ⟨D, hD_mem, nonempty_inter_of_tendsto_of_isClosed hH_lim isClosed_closure
    (fun r ↦ (hHQ r).1), ?_,
    nonempty_inter_of_tendsto_of_isClosed hH_lim isClosed_frontier (fun r ↦ (hHQ r).2.1)⟩
  refine subset_inter (fun z hz ↦ ?_)
    (subset_of_tendsto_of_isClosed hH_lim isClosed_closure fun r ↦ (hHQ r).2.2.1)
  obtain ⟨y, hy_mem, hy_lim⟩ := exists_tendsto_point_of_mem_limit hH_lim hz
  exact mem_of_infDist_le_zero <| le_of_tendsto_of_tendsto
    (((Metric.continuous_infDist_pt (C : Set X)).tendsto z).comp hy_lim)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
    (Eventually.of_forall fun r ↦ (hHQ r).2.2.2 (y r) (hy_mem r))

private lemma exists_pairwiseDisjoint_mem_diam_ge_of_isCollarClosed {X : Type*} [MetricSpace X]
    {M : Set (Subcontinuum X)} (hM : IsCollarClosed M) {A : Subcontinuum X}
    (hAM : A ∈ M) (hA : (A : Set X).Nontrivial) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ 𝒜 : Finset (Subcontinuum X),
        (∀ K ∈ 𝒜, K ∈ M ∧ (K : Set X) ⊆ (A : Set X)) ∧
        1 / Real.sqrt ε < (𝒜.card : ℝ) ∧
        (𝒜 : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        ∀ K ∈ 𝒜, ε / 6 ≤ Metric.diam (K : Set X) := by
  classical
  obtain ⟨p, hpA, q, hqA, hpq⟩ := id hA
  set Δ : ℝ := dist p q
  have hΔ : 0 < Δ := dist_pos.mpr hpq
  refine ⟨min (Δ ^ 2) Δ, lt_min (pow_pos hΔ 2) hΔ, fun ε ⟨hε, hε_lt⟩ ↦ ?_⟩
  let N : ℕ := ⌊Δ / ε⌋₊ + 1
  have hN_ge_two : 2 ≤ N := Nat.succ_le_succ <|
    Nat.le_floor (by exact_mod_cast ((one_lt_div hε).mpr (hε_lt.trans_le (min_le_right _ _))).le)
  have hN_card_gt : 1 / Real.sqrt ε < (N : ℝ) := by
    have hsqrt_lt : Real.sqrt ε < Δ :=
      (Real.sqrt_lt_sqrt hε.le (hε_lt.trans_le (min_le_left _ _))).trans_eq (Real.sqrt_sq hΔ.le)
    refine (?_ : 1 / Real.sqrt ε < Δ / ε).trans
      (by dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (Δ / ε))
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hε) hε, one_mul]
    exact (Real.mul_self_sqrt hε.le).symm.trans_lt
      (mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hε))
  have hIcc_sub : Icc 0 Δ ⊆ (dist p) '' (A : Set X) :=
    (A.isPreconnected.image (dist p)
      (continuous_const.dist continuous_id).continuousOn).ordConnected.out
      ⟨p, hpA, dist_self p⟩ ⟨q, hqA, rfl⟩
  choose x hxA hpx using fun i : Fin N ↦ hIcc_sub ⟨by positivity, (le_div_iff₀ hε).mp <|
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)).trans (Nat.floor_le (by positivity))⟩
  have hsep_lt : ∀ {i j : Fin N}, i < j → ε ≤ dist (x i) (x j) := fun {i j} hlt ↦ by
    have hij_le : ((i.1 : ℝ) + 1) * ε ≤ (j.1 : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hε.le
    have htri := dist_triangle p (x i) (x j)
    rw [hpx i, hpx j] at htri
    linarith
  have hsep : ∀ {i j : Fin N}, i ≠ j → ε ≤ dist (x i) (x j) := fun hij ↦
    (lt_or_gt_of_ne hij).elim hsep_lt (fun hgt ↦ dist_comm (x _) (x _) ▸ hsep_lt hgt)
  let V : Fin N → Set X := fun i ↦ Metric.ball (x i) (ε / 6)
  let U : Fin N → Set X := fun i ↦ Metric.ball (x i) (ε / 3)
  have hex_K : ∀ i : Fin N, ∃ K ∈ M, ((K : Set X) ∩ closure (V i)).Nonempty ∧
      (K : Set X) ⊆ (A : Set X) ∩ closure (U i) ∧ ((K : Set X) ∩ frontier (U i)).Nonempty :=
    fun i ↦ by
      have hVU : closure (V i) ⊆ U i := fun z hz ↦ Metric.mem_ball.mpr <|
        (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)).trans_lt (by linarith)
      obtain ⟨j, hij⟩ : ∃ j : Fin N, i ≠ j := if hi0 : i.1 = 0 then
        ⟨⟨1, hN_ge_two⟩, fun h ↦ absurd ((congrArg Fin.val h).symm.trans hi0) one_ne_zero⟩
      else ⟨⟨0, lt_of_lt_of_le zero_lt_two hN_ge_two⟩, fun h ↦ hi0 (congrArg Fin.val h)⟩
      have hxj_not : x j ∉ closure (U i) := fun hcl ↦ by
        have hcb := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hcl)
        rw [dist_comm] at hcb; linarith [hsep hij]
      exact hM hAM hA Metric.isOpen_ball Metric.isOpen_ball hVU
        ⟨x i, hxA i, Metric.mem_ball_self (by positivity)⟩ ⟨x j, hxA j, hxj_not⟩
  choose K hKM hKV hKsub hKfr using hex_K
  have hK_ball : ∀ (i : Fin N) {z : X}, z ∈ (K i : Set X) → dist z (x i) ≤ ε / 3 :=
    fun i z hz ↦ Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall (hKsub i hz).2)
  have hK_diam : ∀ i : Fin N, ε / 6 ≤ Metric.diam (K i : Set X) := fun i ↦ by
    obtain ⟨u, huK, huV⟩ := hKV i
    obtain ⟨w, hwK, hwfr⟩ := hKfr i
    have hu_le : dist u (x i) ≤ ε / 6 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall huV)
    have hw_notU : w ∉ U i := by rw [frontier, Metric.isOpen_ball.interior_eq] at hwfr; exact hwfr.2
    have hw_ge : ε / 3 ≤ dist w (x i) := not_lt.mp (Metric.mem_ball.not.mp hw_notU)
    exact (by linarith [dist_triangle w u (x i)] : ε / 6 ≤ dist w u).trans
      (Metric.dist_le_diam_of_mem (K i).isCompact.isBounded hwK huK)
  have hK_disj : Pairwise (fun i j ↦ Disjoint (K i : Set X) (K j : Set X)) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
      have htri := dist_triangle (x i) z (x j)
      rw [dist_comm (x i) z] at htri; linarith [hK_ball i hzi, hK_ball j hzj, hsep hij]
  have hK_inj : Injective K := fun i j hij ↦ by_contra fun hne ↦ by
    obtain ⟨w, hw⟩ := (K i).nonempty
    exact Set.disjoint_left.mp (hK_disj hne) hw (hij ▸ hw)
  refine ⟨Finset.univ.image K, ?_, ?_, ?_, ?_⟩
  · rintro L hL; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hKM i, (hKsub i).trans inter_subset_left⟩
  · rwa [Finset.card_image_of_injective _ hK_inj, Finset.card_fin]
  · rintro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL₁
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hL₂
    exact hK_disj fun hij ↦ hne (congrArg K hij)
  · rintro L hL; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL; exact hK_diam i

private lemma exists_eventually_smul_diam_ge_of_isCollarClosed
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {M : Set (Subcontinuum X)} (hM_col : IsCollarClosed M)
    (hM_nt : ∃ A ∈ M, (A : Set X).Nontrivial) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (g : G) (ℬ : Finset (Subcontinuum X)),
        (∀ K ∈ ℬ, K ∈ M) ∧
        (ℬ : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)) ∧
        α ^ ((n : ℝ) / 6) / Real.sqrt 6 ≤ (ℬ.card : ℝ) ∧
        ∀ K ∈ ℬ, 1 / (4 * α) ≤ Metric.diam ((g • K : Subcontinuum X) : Set X) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨A, hAM, hAnt⟩ := hM_nt
  obtain ⟨ε₀, hε₀, hdisj_fam⟩ :=
    exists_pairwiseDisjoint_mem_diam_ge_of_isCollarClosed hM_col hAM hAnt
  filter_upwards [eventually_gt_atTop 0,
    eventually_mul_zpow_neg_lt 6 hα hε₀,
    eventually_wordGrowth_le_rpow_third_pow hS hα] with n hn_pos hε_lt hgrowth
  obtain ⟨𝒜, h𝒜_mem, h𝒜_card, h𝒜_disj, h𝒜_diam⟩ :=
    hdisj_fam (6 * α ^ (-(n : ℤ))) ⟨mul_pos (by norm_num) (zpow_pos hα_pos _), hε_lt⟩
  rw [one_div_sqrt_mul_zpow_neg (by norm_num) hα_pos n] at h𝒜_card
  obtain ⟨g, ℬ, _, hℬ_sub, hℬ_card, hℬ_diam⟩ :=
    exists_wordLength_le_subset_diam_ge_of_wordGrowth_le hS hα hn_pos hgrowth hMT
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) h𝒜_card fun K hK ↦
        (mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0) :
          6 * α ^ (-(n : ℤ)) / 6 = α ^ (-(n : ℤ))) ▸ h𝒜_diam K hK
  exact ⟨g, ℬ, fun K hK ↦ (h𝒜_mem K (hℬ_sub hK)).1,
    h𝒜_disj.subset (Finset.coe_subset.mpr hℬ_sub), hℬ_card, hℬ_diam⟩

private lemma htend_rpow_sixth_div_sqrt_six {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ α ^ ((n : ℝ) / 6) / Real.sqrt 6) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (α ^ ((1 : ℝ) / 6)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hα (by norm_num))
  refine Tendsto.congr (fun n ↦ ?_)
    (hpow.atTop_div_const (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)))
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (zero_lt_one.trans hα).le, one_div_mul_eq_div]

private lemma exists_fin_smul_diam_ge_of_finset
    {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {α : ℝ} (hα : 1 < α) {M : Set (Subcontinuum X)}
    (hM_inv : ∀ (g : G), ∀ K ∈ M, g • K ∈ M)
    {g : G} {ℬ : Finset (Subcontinuum X)} (hℬ_M : ∀ K ∈ ℬ, K ∈ M)
    (hℬ_disj : (ℬ : Set (Subcontinuum X)).PairwiseDisjoint (fun K ↦ (K : Set X)))
    (hℬ_diam : ∀ K ∈ ℬ, 1 / (4 * α) ≤ Metric.diam ((g • K : Subcontinuum X) : Set X))
    {m : ℕ} (hm_le : m ≤ ℬ.card) :
    ∃ F : Fin m → Subcontinuum X,
      Pairwise (fun i j ↦ Disjoint (F i : Set X) (F j : Set X)) ∧
      ∀ i, (F i : Set X).Nontrivial ∧ F i ∈ M ∧ 1 / (4 * α) ≤ Metric.diam (F i : Set X) := by
  have h4α_pos : 0 < 1 / (4 * α) := one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans hα))
  obtain ⟨s, hs_sub, hs_card⟩ := ℬ.exists_subset_card_eq hm_le
  have hl_len : s.toList.length = m := s.length_toList.trans hs_card
  let K : Fin m → Subcontinuum X := fun j ↦ s.toList.get (j.cast hl_len.symm)
  have hK_mem : ∀ j : Fin m, K j ∈ ℬ :=
    fun j ↦ hs_sub (s.mem_toList.mp (s.toList.get_mem (j.cast hl_len.symm)))
  refine ⟨fun j ↦ g • K j, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [Subcontinuum.coe_smul, Subcontinuum.coe_smul, ← Set.image_smul, ← Set.image_smul]
    refine Set.disjoint_image_of_injective (MulAction.injective g)
      (hℬ_disj (hK_mem i) (hK_mem j) fun h ↦
        (Fin.cast_injective hl_len.symm).ne hij (s.nodup_toList.get_inj_iff.mp h))
  · have hd := hℬ_diam (K i) (hK_mem i)
    exact ⟨Subcontinuum.nontrivial_coe_iff_diam_pos.mpr (lt_of_lt_of_le h4α_pos hd),
      hM_inv g (K i) (hℬ_M (K i) (hK_mem i)), hd⟩

private lemma exists_fin_smul_diam_ge_of_isCollarClosed
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {M : Set (Subcontinuum X)} (hM_inv : ∀ (g : G), ∀ K ∈ M, g • K ∈ M)
    (hM_col : IsCollarClosed M) (hM_nt : ∃ A ∈ M, (A : Set X).Nontrivial) (m : ℕ) :
    ∃ F : Fin m → Subcontinuum X,
      Pairwise (fun i j ↦ Disjoint (F i : Set X) (F j : Set X)) ∧
      ∀ i, (F i : Set X).Nontrivial ∧ F i ∈ M ∧ 1 / (4 * α) ≤ Metric.diam (F i : Set X) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (exists_eventually_smul_diam_ge_of_isCollarClosed hS hα hMT hM_col hM_nt)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (htend_rpow_sixth_div_sqrt_six hα) (m : ℝ))
  let n : ℕ := max N₁ N₂
  obtain ⟨g, ℬ, hℬ_M, hℬ_disj, hℬ_card, hℬ_diam⟩ := hN₁ n (le_max_left N₁ N₂)
  have hm_le : m ≤ ℬ.card := Nat.cast_le.mp ((hN₂ n (le_max_right N₁ N₂)).trans hℬ_card)
  exact exists_fin_smul_diam_ge_of_finset (G := G) (X := X) (M := M)
    hα hM_inv hℬ_M hℬ_disj hℬ_diam hm_le

/-- **Collar-closed successor nondegeneracy step**: for a group `G` of subexponential word growth
acting continuously on a compact metric space `X` under the Meyerovitch–Tsukamoto finite-ball
expansion bound at base `1 < α`, every `G`-invariant collar-closed family `M : Set (Subcontinuum X)`
containing a nontrivial subcontinuum has an element `A' ∈ Subcontinuum.katoDerived M` with
`1 / (4 * α) ≤ Metric.diam (A' : Set X)`. -/
theorem exists_mem_katoDerived_diam_ge
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {M : Set (Subcontinuum X)} (hM_inv : ∀ (g : G), ∀ K ∈ M, g • K ∈ M)
    (hM_col : IsCollarClosed M) (hM_nt : ∃ A ∈ M, (A : Set X).Nontrivial) :
    ∃ A' ∈ Subcontinuum.katoDerived M, 1 / (4 * α) ≤ Metric.diam (A' : Set X) := by
  obtain ⟨A', H, _, hA'_mem, _, hH_lim, hH_diam⟩ :=
    exists_mem_katoDerived_and_tendsto (X := X) (M := M)
      (Q := fun _ C ↦ 1 / (4 * α) ≤ Metric.diam (C : Set X))
      (fun _ m ↦ exists_fin_smul_diam_ge_of_isCollarClosed hS hα hMT hM_inv hM_col hM_nt m)
  exact ⟨A', hA'_mem, diam_ge_of_tendsto hH_lim hH_diam⟩

private lemma exists_monotone_cofinal_of_lt_omega_one {o : Ordinal.{u}}
    (ho_lt : o < Ordinal.omega 1) (ho_lim : Order.IsSuccLimit o) :
    ∃ β : ℕ → Ordinal.{u}, Monotone β ∧ (∀ k : ℕ, β k < o) ∧ ∀ γ < o, ∃ k : ℕ, γ ≤ β k := by
  have : Countable (Iio o) := (Cardinal.countable_Iio_of_lt_omega_one ho_lt).to_subtype
  have : Nonempty (Iio o) := ⟨⟨0, ho_lim.bot_lt⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (Iio o)
  let β : ℕ → Ordinal.{u} := fun k ↦ (Finset.range (k + 1)).sup fun i ↦ (e i).1
  refine ⟨β, fun a b hab ↦ Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1)),
    fun k ↦ (Finset.sup_lt_iff ho_lim.bot_lt).mpr fun i _ ↦ (e i).2, fun γ hγ ↦ ?_⟩
  obtain ⟨k, hk⟩ := he_surj ⟨γ, hγ⟩
  exact ⟨k, (congrArg Subtype.val hk).symm.trans_le
    (Finset.le_sup (f := fun i ↦ (e i).1) (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩

private lemma katoSeq_eq_iInter_of_cofinal {X : Type u} [MetricSpace X] {o : Ordinal.{u}}
    (ho_lim : Order.IsSuccLimit o) {β : ℕ → Ordinal.{u}} (hβ_lt : ∀ k : ℕ, β k < o)
    (hβ_cof : ∀ γ < o, ∃ k : ℕ, γ ≤ β k) :
    Subcontinuum.katoSeq X o = ⋂ k : ℕ, Subcontinuum.katoSeq X (β k) := by
  rw [Subcontinuum.katoSeq_of_isSuccLimit ho_lim]
  refine Subset.antisymm (subset_iInter fun k ↦ iInter₂_subset (β k) (hβ_lt k)) ?_
  refine subset_iInter₂ fun γ hγ ↦ ?_
  obtain ⟨k, hk⟩ := hβ_cof γ hγ
  exact (iInter_subset _ k).trans (Subcontinuum.antitone_katoSeq hk)

private lemma mem_iInter_antitone_of_tendsto {X : Type*} [TopologicalSpace X]
    {M : ℕ → Set X} (hM_anti : Antitone M) (hM_cl : ∀ k : ℕ, IsClosed (M k))
    {A : ℕ → X} (hA_mem : ∀ k : ℕ, A k ∈ M k) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {L : X} (hL : Tendsto (A ∘ ψ) atTop (𝓝 L)) : L ∈ ⋂ k : ℕ, M k :=
  mem_iInter.mpr fun m ↦ (hM_cl m).mem_of_tendsto hL <| by
    filter_upwards [eventually_ge_atTop m] with r hr
    exact hM_anti (hr.trans (hψ.id_le r)) (hA_mem (ψ r))

private lemma isCollarClosed_iInter_antitone {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ → Set (Subcontinuum X)} (hM_anti : Antitone M) (hM_cl : ∀ k : ℕ, IsClosed (M k))
    (hM_col : ∀ k : ℕ, IsCollarClosed (M k)) : IsCollarClosed (⋂ k : ℕ, M k) := by
  rw [isCollarClosed_iff]
  intro C hC hC_nt U V hU hV hVU hCV hCU
  choose D hDM hDV hDsub hDfr using
    fun k ↦ hM_col k (mem_iInter.mp hC k) hC_nt hU hV hVU hCV hCU
  obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (D k))
  exact ⟨L, mem_iInter_antitone_of_tendsto hM_anti hM_cl hDM hψ_mono hψ_lim,
    nonempty_inter_of_tendsto_of_isClosed hψ_lim isClosed_closure (fun r ↦ hDV (ψ r)),
    subset_of_tendsto_of_isClosed hψ_lim (C.isClosed.inter isClosed_closure) (fun r ↦ hDsub (ψ r)),
    nonempty_inter_of_tendsto_of_isClosed hψ_lim isClosed_frontier (fun r ↦ hDfr (ψ r))⟩

/-- **Countable limit ordinal step**: if `o < Ordinal.omega 1` is a limit ordinal and for every
`β < o`, `Subcontinuum.katoSeq X β` contains a nontrivial subcontinuum and satisfies
`IsCollarClosed`, then under the subexponential-growth and Meyerovitch–Tsukamoto hypotheses,
`Subcontinuum.katoSeq X o` contains a subcontinuum of diameter at least `1 / (4 * α)` and satisfies
`IsCollarClosed`. -/
theorem exists_mem_katoSeq_diam_ge_and_isCollarClosed_of_isSuccLimit
    {G : Type*} {X : Type u} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y))
    {o : Ordinal.{u}} (ho_lt : o < Ordinal.omega 1) (ho_lim : Order.IsSuccLimit o)
    (hrec : ∀ β < o, (∃ A ∈ Subcontinuum.katoSeq X β, (A : Set X).Nontrivial) ∧
      IsCollarClosed (Subcontinuum.katoSeq X β)) :
    (∃ A ∈ Subcontinuum.katoSeq X o, 1 / (4 * α) ≤ Metric.diam (A : Set X)) ∧
      IsCollarClosed (Subcontinuum.katoSeq X o) := by
  obtain ⟨β, hβ_mono, hβ_lt, hβ_cof⟩ := exists_monotone_cofinal_of_lt_omega_one ho_lt ho_lim
  have heq_inter := katoSeq_eq_iInter_of_cofinal (X := X) ho_lim hβ_lt hβ_cof
  have hanti : Antitone (fun k : ℕ ↦ Subcontinuum.katoSeq X (β k)) :=
    fun _ _ hab ↦ Subcontinuum.antitone_katoSeq (hβ_mono hab)
  have hex_Ak : ∀ k : ℕ, ∃ A ∈ Subcontinuum.katoSeq X (β k),
      1 / (4 * α) ≤ Metric.diam (A : Set X) := fun k ↦ by
    obtain ⟨A', hA', hdiam⟩ := exists_mem_katoDerived_diam_ge hS hα hMT
      (fun g K hK ↦ (Subcontinuum.smul_mem_katoSeq_iff g (β k) K).mpr hK)
      (hrec (β k) (hβ_lt k)).2 (hrec (β k) (hβ_lt k)).1
    rw [← Subcontinuum.katoSeq_add_one] at hA'
    exact ⟨A', Subcontinuum.antitone_katoSeq (Order.le_succ (β k)) hA', hdiam⟩
  choose Ak hAk_mem hAk_diam using hex_Ak
  obtain ⟨A_lim, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (Ak k))
  have hA_lim_mem : A_lim ∈ Subcontinuum.katoSeq X o := heq_inter ▸
    mem_iInter_antitone_of_tendsto hanti (fun k ↦ Subcontinuum.isClosed_katoSeq (β k))
      hAk_mem hψ_mono hψ_lim
  exact ⟨⟨A_lim, hA_lim_mem, diam_ge_of_tendsto hψ_lim fun r ↦ hAk_diam (ψ r)⟩,
    heq_inter ▸ isCollarClosed_iInter_antitone hanti
      (fun k ↦ Subcontinuum.isClosed_katoSeq (β k)) fun k ↦ (hrec (β k) (hβ_lt k)).2⟩

end Papers.arxiv_2104_06156
