module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manoranjan Singha, Sima Roy, "Compactness
   with ideals", arXiv:2107.00050, https://arxiv.org/abs/2107.00050. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Papers.arxiv_2107_00050.BlockIdealsAndDensity
public import Papers.arxiv_2107_00050.CompactnessDefs

import Papers.arxiv_2107_00050.ProductsAndShrinking

/-!
# Unit Interval Compactness Separation Examples

This module formalizes Examples 1 and 2 on the unit interval $[0, 1]$ from Manoranjan Singha and
Sima Roy, *Compactness with ideals* (`arXiv:2107.00050`,
`main.tex`), under standard Lean axioms:

- $[0, 1]$ is $\mathcal{I}_1$-compact (via shrinking condition (B) for `infiniteBlockIdeal Δ` and
  `ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB`), yet not
  $\mathcal{I}_1^*$-compact (`unitIntervalBlockSeq`).
- $[0, 1]$ is compact, yet not $\mathcal{I}_d$-compact (`fareyGridSeq` and Fridy's thinness lemma
  for equidistributed sequences modulo $1$).

## Main declarations

- **Block ideal $\mathcal{I}_1$ separation on $[0, 1]$** (`Papers.arxiv_2107_00050`):
  `iCompactSpace_infiniteBlockIdeal_unitInterval`, `unitIntervalBlockSeq`,
  `unitIntervalBlockSeq_def`, `coe_unitIntervalBlockSeq_of_mem`,
  `not_iStarCompactSpace_infiniteBlockIdeal_unitInterval`.
- **Asymptotic density zero $\mathcal{I}_d$ separation on $[0, 1]$**
  (`Papers.arxiv_2107_00050`):
  `mem_asymptoticDensityZero_of_isEquidistributedModOne_tendsto`, `fareyGridSeq`,
  `fareyGridSeq_def`, `fareyGridSeq_zero`, `coe_fareyGridSeq_tri_add`,
  `isEquidributedModOne_fareyGridSeq`, `not_iCompactSpace_asymptoticDensityZero_unitInterval`.

## Source correspondence

- `main.tex`:
  - Section 2, `\label{examp1}` (lines 188–196, $[0, 1]$ is $\mathcal{I}_1$-compact but not
    $\mathcal{I}_1^*$-compact): `iCompactSpace_infiniteBlockIdeal_unitInterval`,
    `unitIntervalBlockSeq`, `unitIntervalBlockSeq_def`, `coe_unitIntervalBlockSeq_of_mem`,
    `not_iStarCompactSpace_infiniteBlockIdeal_unitInterval`.
  - Section 2, `\label{examp2}` (lines 209–214, $[0, 1]$ is compact but not
    $\mathcal{I}_d$-compact): `mem_asymptoticDensityZero_of_isEquidistributedModOne_tendsto`,
    `fareyGridSeq`, `fareyGridSeq_def`, `fareyGridSeq_zero`, `coe_fareyGridSeq_tri_add`,
    `isEquidributedModOne_fareyGridSeq`, `not_iCompactSpace_asymptoticDensityZero_unitInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00050

open Filter Set Topology

private lemma exists_gt_of_infinite {A : Set ℕ} (hA : A.Infinite) (N : ℕ) : ∃ n ∈ A, N < n := by
  obtain ⟨n, hn⟩ := (hA.sdiff (Set.finite_Iic N)).nonempty
  exact ⟨n, hn.1, not_le.mp hn.2⟩

private lemma not_infinite_inter_of_tendsto_atTop_subtype {X : Type*} [TopologicalSpace X]
    {P S : Set ℕ} {f : ℕ → X} {ξ : X} {U : Set X} (hU : U ∈ 𝓝 ξ)
    (hlim : Filter.Tendsto (fun k : P ↦ f k.1) Filter.atTop (𝓝 ξ))
    (hout : ∀ n ∈ P ∩ S, f n ∉ U) : ¬ (P ∩ S).Infinite := by
  intro hinf
  obtain ⟨m₀, hm₀P, _⟩ := hinf.nonempty
  have : Nonempty P := ⟨⟨m₀, hm₀P⟩⟩
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hlim hU)
  obtain ⟨n, hnPS, hlt⟩ := exists_gt_of_infinite hinf N.1
  exact hout n hnPS (hN ⟨n, hnPS.1⟩ hlt.le)

/-! ### Block ideal $\mathcal{I}_1$ separation on $[0, 1]$ -/

/-- For any infinite partition `Δ` of `ℕ`, `unitInterval` ($[0, 1]$) is
`infiniteBlockIdeal Δ`-compact. -/
theorem iCompactSpace_infiniteBlockIdeal_unitInterval {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) :
    ICompactSpace (infiniteBlockIdeal Δ) unitInterval :=
  ICompactSpace.of_compactSpace_metric_of_hasShrinkingCondB
    hΔ.hasShrinkingCondB_infiniteBlockIdeal

/-- Sequence in `unitInterval` assigning `1 / (i + 1)` to every index `n ∈ Δ i` of a partition `Δ`
of `ℕ` (and `0` outside `⋃ i, Δ i`). -/
noncomputable def unitIntervalBlockSeq (Δ : ℕ → Set ℕ) (n : ℕ) : unitInterval := by
  classical
  exact if h : ∃ i : ℕ, n ∈ Δ i then
    ⟨1 / (Nat.find h + 1 : ℝ), unitInterval.div_mem zero_le_one (by positivity) (by linarith)⟩
  else 0

/-- Definitional formula for `unitIntervalBlockSeq`. -/
theorem unitIntervalBlockSeq_def (Δ : ℕ → Set ℕ) (n : ℕ) :
    unitIntervalBlockSeq Δ n = (by
      classical
      exact if h : ∃ i : ℕ, n ∈ Δ i then
        ⟨1 / (Nat.find h + 1 : ℝ),
          unitInterval.div_mem zero_le_one (by positivity) (by linarith)⟩
      else 0) := by
  rfl

/-- On block `Δ i` of an infinite partition `Δ` of `ℕ`, `unitIntervalBlockSeq Δ n` has real value
`1 / (i + 1)`. -/
theorem coe_unitIntervalBlockSeq_of_mem {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) {n i : ℕ} (hn : n ∈ Δ i) :
    (unitIntervalBlockSeq Δ n : ℝ) = 1 / (i + 1 : ℝ) := by
  classical
  rw [unitIntervalBlockSeq_def]
  split_ifs with hex
  · have heq : Nat.find hex = i := hΔ.eq_of_mem (Nat.find_spec hex) hn
    simp [heq]
  · exact absurd ⟨i, hn⟩ hex

/-- For any infinite partition `Δ` of `ℕ`, `unitInterval` ($[0, 1]$) is not
`infiniteBlockIdeal Δ`-star compact. -/
theorem not_iStarCompactSpace_infiniteBlockIdeal_unitInterval {Δ : ℕ → Set ℕ}
    (hΔ : IsInfiniteNatPartition Δ) :
    ¬ IStarCompactSpace (infiniteBlockIdeal Δ) unitInterval := by
  have hAdm := hΔ.isAdmissible_infiniteBlockIdeal
  intro hstar
  obtain ⟨M, _, hM_notMem, ξ, hlim⟩ := iStarCompactSpace_iff_forall_seq.mp hstar Set.univ
    hAdm.isProper.top_notMem (unitIntervalBlockSeq Δ)
  obtain ⟨P, _, hdiff, hP_lim⟩ := (tendstoStar_trace_iff hM_notMem).mp hlim
  have hP_notMem : P ∉ infiniteBlockIdeal Δ := fun hPI ↦
    hM_notMem ((infiniteBlockIdeal Δ).lower (Set.subset_sdiff_union M P)
      ((infiniteBlockIdeal Δ).sup_mem hdiff hPI))
  have hinf_blocks : {i : ℕ | (P ∩ Δ i).Infinite}.Infinite := fun hfin ↦
    hP_notMem (mem_infiniteBlockIdeal_iff.mpr hfin)
  have hP_lim' : Filter.Tendsto (fun k : P ↦ (unitIntervalBlockSeq Δ k.1 : ℝ))
      Filter.atTop (𝓝 (ξ : ℝ)) :=
    (continuous_subtype_val.tendsto ξ).comp hP_lim
  have hval : ∀ i : ℕ, (P ∩ Δ i).Infinite → (ξ : ℝ) = 1 / (i + 1 : ℝ) := fun i hi ↦ by
    by_contra hne
    have hε : 0 < |(ξ : ℝ) - 1 / (i + 1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine not_infinite_inter_of_tendsto_atTop_subtype
      (f := fun n ↦ (unitIntervalBlockSeq Δ n : ℝ))
      (Metric.ball_mem_nhds (ξ : ℝ) hε) hP_lim' (fun n hn hball ↦ ?_) hi
    have hdist := Metric.mem_ball.mp hball
    rw [coe_unitIntervalBlockSeq_of_mem hΔ hn.2, Real.dist_eq, abs_sub_comm] at hdist
    exact lt_irrefl _ hdist
  obtain ⟨i₁, hi₁⟩ := hinf_blocks.nonempty
  obtain ⟨i₂, hi₂, hne12⟩ := (hinf_blocks.sdiff (Set.finite_singleton i₁)).nonempty
  rw [Set.mem_singleton_iff] at hne12
  have heq : 1 / (i₁ + 1 : ℝ) = 1 / (i₂ + 1 : ℝ) := (hval i₁ hi₁).symm.trans (hval i₂ hi₂)
  rw [div_eq_div_iff (by positivity) (by positivity)] at heq
  have hi_eq : i₁ = i₂ := by exact_mod_cast (by linarith : (i₁ : ℝ) = (i₂ : ℝ))
  exact hne12 hi_eq.symm

/-! ### Equidistributed sequences on $[0, 1]$ and failure of $\mathcal{I}_d$-compactness -/

private lemma tendsto_card_fract_eq_zero_aux {s : ℕ → ℝ} (hs : Real.IsEquidistributedModOne s) :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = 0).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hlim := (Real.isEquidistributedModOne_iff s).mp hs 0 η le_rfl hη_pos
    ((min_le_right _ _).trans (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h0 : 0 ≤ (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = 0).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = 0).card : ℝ) / (N : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ η).card : ℝ) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
      (Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2 ▸ le_rfl, hn.2 ▸ hη_pos.le⟩
  have hdist := hN₀ N hN
  rw [Real.dist_eq] at hdist ⊢
  rw [sub_zero, abs_of_nonneg h0]
  linarith [min_le_left (ε / 2) (1 / 2), (abs_lt.mp hdist).2]

private lemma tendsto_div_card_filter_unitInterval_Icc {x : ℕ → unitInterval}
    (hx : Real.IsEquidistributedModOne (fun n ↦ (x n : ℝ))) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (b - a)) := by
  have hfract := (Real.isEquidistributedModOne_iff _).mp hx a b ha hab hb
  have hzero := tendsto_card_fract_eq_zero_aux hx
  have hdiff_zero : Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
          a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (x n : ℝ) ∧ Int.fract (x n : ℝ) ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    rw [sub_zero, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    let S₁ := (Finset.Icc 1 N).filter fun n ↦ a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b
    let S₂ := (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n : ℝ) ∧ Int.fract (x n : ℝ) ≤ b
    let Z := (Finset.Icc 1 N).filter fun n ↦ Int.fract (x n : ℝ) = 0
    have h12 : S₁ ⊆ S₂ ∪ Z := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      rcases eq_or_lt_of_le (x n).2.2 with h1 | hlt1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, by simp [h1]⟩)
      · have hf : Int.fract (x n : ℝ) = (x n : ℝ) := Int.fract_eq_self.mpr ⟨(x n).2.1, hlt1⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, by rw [hf]; exact hn.2⟩)
    have h21 : S₂ ⊆ S₁ ∪ Z := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      rcases eq_or_lt_of_le (x n).2.2 with h1 | hlt1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, by simp [h1]⟩)
      · have hf : Int.fract (x n : ℝ) = (x n : ℝ) := Int.fract_eq_self.mpr ⟨(x n).2.1, hlt1⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, by rw [← hf]; exact hn.2⟩)
    have hc1 : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h12).trans (Finset.card_union_le S₂ Z)
    have hc2 : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h21).trans (Finset.card_union_le S₁ Z)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [add_zero, add_sub_cancel] using hfract.add hdiff_zero

/-- Fridy's thinness lemma: if `x : ℕ → unitInterval` is equidistributed modulo `1` and its
restriction to `K : Set ℕ` converges along `(asymptoticDensityZero.trace K).toFilter` to
`ξ : unitInterval`, then `K` has asymptotic density zero. -/
theorem mem_asymptoticDensityZero_of_isEquidistributedModOne_tendsto {x : ℕ → unitInterval}
    (hx : Real.IsEquidistributedModOne (fun n ↦ (x n : ℝ))) {K : Set ℕ} {ξ : unitInterval}
    (hlim : Filter.Tendsto (fun k : K ↦ x k.1)
      (asymptoticDensityZero.trace K).toFilter (𝓝 ξ)) :
    K ∈ asymptoticDensityZero := by
  classical
  rw [mem_asymptoticDensityZero_iff_tendsto_Icc, Metric.tendsto_atTop]
  intro δ hδ
  set r : ℝ := min (δ / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le : 2 * r ≤ δ / 2 := by linarith [min_le_left (δ / 4) (1 / 4)]
  set a : ℝ := max 0 ((ξ : ℝ) - r)
  set b : ℝ := min 1 ((ξ : ℝ) + r)
  have ha : 0 ≤ a := le_max_left 0 _
  have hb : b ≤ 1 := min_le_left 1 _
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ξ.2.1]))
    (lt_min (by linarith [ξ.2.2]) (by linarith))
  have hba : b - a ≤ 2 * r := by
    linarith [min_le_right 1 ((ξ : ℝ) + r), le_max_right 0 ((ξ : ℝ) - r)]
  have hlim' : Filter.Tendsto (fun k : K ↦ (x k.1 : ℝ))
      (asymptoticDensityZero.trace K).toFilter (𝓝 (ξ : ℝ)) :=
    (continuous_subtype_val.tendsto ξ).comp hlim
  have hE_trace := (Order.Ideal.tendsto_toFilter_iff_dist.mp hlim') r hr_pos
  let E : Set ℕ := Subtype.val '' {k : K | r ≤ dist (x k.1 : ℝ) (ξ : ℝ)}
  have hE_mem : E ∈ asymptoticDensityZero := Order.Ideal.mem_trace_iff.mp hE_trace
  have hE_lim := mem_asymptoticDensityZero_iff_tendsto_Icc.mp hE_mem
  have hsum_lim : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b).card : ℝ) / (N : ℝ) +
          (((Finset.Icc 1 N).filter (· ∈ E)).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (b - a)) := by
    simpa only [add_zero] using (tendsto_div_card_filter_unitInterval_Icc hx ha hab hb).add hE_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_lim (δ / 4) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hnonneg : 0 ≤ (((Finset.Icc 1 N).filter (· ∈ K)).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsub : (Finset.Icc 1 N).filter (· ∈ K) ⊆
      ((Finset.Icc 1 N).filter fun n ↦ a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b) ∪
        ((Finset.Icc 1 N).filter (· ∈ E)) := fun n hn ↦ by
    rw [Finset.mem_filter] at hn
    rcases lt_or_ge (dist (x n : ℝ) (ξ : ℝ)) r with hlt | hge
    · rw [Real.dist_eq, abs_lt] at hlt
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hn.1, max_le (x n).2.1 (by linarith), le_min (x n).2.2 (by linarith)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, ⟨⟨n, hn.2⟩, hge, rfl⟩⟩)
  have hcard_le : (((Finset.Icc 1 N).filter (· ∈ K)).card : ℝ) / (N : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦ a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b).card : ℝ) / (N : ℝ) +
        (((Finset.Icc 1 N).filter (· ∈ E)).card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      (Nat.cast_nonneg _)
  have hdist := hN₀ N hN
  rw [Real.dist_eq] at hdist ⊢
  rw [sub_zero, abs_of_nonneg hnonneg]
  linarith [(abs_lt.mp hdist).2]

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma two_mul_tri (m : ℕ) : 2 * tri m = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + m + 1 := by
  have h1 := two_mul_tri m
  have h2 := two_mul_tri (m + 1)
  nlinarith

private lemma strictMono_tri : StrictMono tri :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [tri_succ]; omega

private lemma fareyBlock_bounds (n : ℕ) :
    tri ((Nat.sqrt (8 * n + 1) - 1) / 2) ≤ n ∧
      n < tri ((Nat.sqrt (8 * n + 1) - 1) / 2 + 1) := by
  set s := Nat.sqrt (8 * n + 1)
  set m := (s - 1) / 2
  have hs_pos : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hs_lo : s * s ≤ 8 * n + 1 := Nat.sqrt_le (8 * n + 1)
  have hs_hi : 8 * n + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * n + 1)
  have hm1 : 2 * m + 1 ≤ s := by omega
  have hm2 : s + 1 ≤ 2 * m + 3 := by omega
  have h1 : (2 * m + 1) * (2 * m + 1) ≤ 8 * n + 1 := (Nat.mul_le_mul hm1 hm1).trans hs_lo
  have h2 : 8 * n + 1 < (2 * m + 3) * (2 * m + 3) := hs_hi.trans_le (Nat.mul_le_mul hm2 hm2)
  have ht1 := two_mul_tri m
  have ht2 := two_mul_tri (m + 1)
  have hlo8 : 8 * tri m + 1 ≤ 8 * n + 1 := by nlinarith
  have hhi8 : 8 * n + 1 < 8 * tri (m + 1) + 1 := by nlinarith
  omega

private lemma fareyBlock_sub_le (n : ℕ) :
    n - tri ((Nat.sqrt (8 * n + 1) - 1) / 2) ≤ (Nat.sqrt (8 * n + 1) - 1) / 2 := by
  have hb := fareyBlock_bounds n
  rw [tri_succ] at hb
  omega

/-- The block-grid sequence $\{0, 0, 1, 0, 1/2, 1, 0, 1/3, 2/3, 1, \dots\}$ in `unitInterval`,
equal to `0` at `n = 0` and enumerating $\{0/m, 1/m, \dots, m/m\}$ on `[m(m+1)/2, (m+1)(m+2)/2)`
for each `m ≥ 1`. -/
noncomputable def fareyGridSeq (n : ℕ) : unitInterval :=
  let m := (Nat.sqrt (8 * n + 1) - 1) / 2
  if m = 0 then 0
  else Set.projIcc 0 1 zero_le_one (((n - m * (m + 1) / 2 : ℕ) : ℝ) / (m : ℝ))

/-- Definitional formula for `fareyGridSeq`. -/
theorem fareyGridSeq_def (n : ℕ) :
    fareyGridSeq n =
      (let m := (Nat.sqrt (8 * n + 1) - 1) / 2
       if m = 0 then 0
       else Set.projIcc 0 1 zero_le_one (((n - m * (m + 1) / 2 : ℕ) : ℝ) / (m : ℝ))) := by
  rfl

/-- `fareyGridSeq 0 = 0`. -/
@[simp, grind =]
theorem fareyGridSeq_zero : fareyGridSeq 0 = 0 := by
  rw [fareyGridSeq_def]
  simp

private lemma fareyBlock_eq_of_mem {m n : ℕ} (hlo : tri m ≤ n) (hhi : n < tri (m + 1)) :
    (Nat.sqrt (8 * n + 1) - 1) / 2 = m := by
  have hb := fareyBlock_bounds n
  have h1 : m < (Nat.sqrt (8 * n + 1) - 1) / 2 + 1 :=
    strictMono_tri.lt_iff_lt.mp (hlo.trans_lt hb.2)
  have h2 : (Nat.sqrt (8 * n + 1) - 1) / 2 < m + 1 :=
    strictMono_tri.lt_iff_lt.mp (hb.1.trans_lt hhi)
  omega

/-- On the `m`-th grid block (`m ≥ 1`, `k ≤ m`), `fareyGridSeq (m * (m + 1) / 2 + k)` equals
`k / m`. -/
@[simp, grind =]
theorem coe_fareyGridSeq_tri_add {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (fareyGridSeq (m * (m + 1) / 2 + k) : ℝ) = (k : ℝ) / (m : ℝ) := by
  have hm_eq : (Nat.sqrt (8 * (tri m + k) + 1) - 1) / 2 = m :=
    fareyBlock_eq_of_mem (Nat.le_add_right _ k) (by rw [tri_succ]; omega)
  have hm0 : m ≠ 0 := by omega
  change (fareyGridSeq (tri m + k) : ℝ) = (k : ℝ) / (m : ℝ)
  rw [fareyGridSeq_def]
  dsimp only
  rw [hm_eq, ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim), Set.coe_projIcc]
  change max (0 : ℝ) (min 1 (((tri m + k - tri m : ℕ) : ℝ) / (m : ℝ))) = (k : ℝ) / (m : ℝ)
  rw [Nat.add_sub_cancel_left,
    min_eq_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg m)),
    max_eq_right (by positivity)]

private lemma fareyGridSeq_block_discrepancy {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) [DecidablePred fun n : ℕ ↦
      a ≤ Int.fract (fareyGridSeq n : ℝ) ∧ Int.fract (fareyGridSeq n : ℝ) ≤ b] :
    |(((Finset.Ico (tri m) (tri (m + 1))).filter fun n ↦
        a ≤ Int.fract (fareyGridSeq n : ℝ) ∧ Int.fract (fareyGridSeq n : ℝ) ≤ b).card : ℝ) -
      (b - a) * (m : ℝ)| ≤ 2 := by
  classical
  let P : ℕ → Prop := fun n ↦
    a ≤ Int.fract (fareyGridSeq n : ℝ) ∧ Int.fract (fareyGridSeq n : ℝ) ≤ b
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hIco_split : Finset.Ico (tri m) (tri (m + 1)) =
      insert (tri m + m) (Finset.Ico (tri m) (tri m + m)) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_insert, tri_succ]
    omega
  have hnot_mem : tri m + m ∉ Finset.Ico (tri m) (tri m + m) := by simp
  have hcard_diff : |(((Finset.Ico (tri m) (tri (m + 1))).filter P).card : ℝ) -
      (((Finset.Ico (tri m) (tri m + m)).filter P).card : ℝ)| ≤ 1 := by
    rw [hIco_split, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnot_mem (Finset.mem_of_mem_filter _ h))]
      push_cast
      norm_num
    · simp
  let L : ℕ := ⌈(m : ℝ) * a⌉₊
  let U : ℕ := min m (⌊(m : ℝ) * b⌋₊ + 1)
  have hbij : ((Finset.Ico (tri m) (tri m + m)).filter P).card = (Finset.Ico L U).card := by
    have himg : (Finset.Ico L U).image (tri m + ·) =
        (Finset.Ico (tri m) (tri m + m)).filter P := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, ⟨hkL, hkU⟩, rfl⟩
        have hkm : k < m := hkU.trans_le (min_le_left _ _)
        have hkfl : k ≤ ⌊(m : ℝ) * b⌋₊ := Nat.lt_succ_iff.mp (hkU.trans_le (min_le_right _ _))
        have hfr : Int.fract (fareyGridSeq (tri m + k) : ℝ) = (k : ℝ) / (m : ℝ) := by
          change Int.fract (fareyGridSeq (m * (m + 1) / 2 + k) : ℝ) = (k : ℝ) / (m : ℝ)
          rw [coe_fareyGridSeq_tri_add hm hkm.le]
          exact Int.fract_eq_self.mpr
            ⟨by positivity, (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hkm)⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [P]
        rw [hfr, le_div_iff₀ hm_pos, div_le_iff₀ hm_pos, mul_comm a, mul_comm _ (m : ℝ)]
        exact ⟨Nat.ceil_le.mp hkL,
          (Nat.le_floor_iff (mul_nonneg hm_pos.le (ha.trans hab.le))).mp hkfl⟩
      · rintro ⟨⟨htn, hntm⟩, hPn⟩
        have hkm : n - tri m < m := by omega
        have hne : m * (m + 1) / 2 + (n - tri m) = n := by
          change tri m + (n - tri m) = n
          omega
        have hval : (fareyGridSeq n : ℝ) = ((n - tri m : ℕ) : ℝ) / (m : ℝ) := by
          have hc := coe_fareyGridSeq_tri_add hm hkm.le
          rwa [hne] at hc
        have hfr : Int.fract (fareyGridSeq n : ℝ) = ((n - tri m : ℕ) : ℝ) / (m : ℝ) := by
          rw [hval]
          exact Int.fract_eq_self.mpr ⟨by positivity,
            (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hkm)⟩
        have ha' := hPn.1
        have hb' := hPn.2
        rw [hfr, le_div_iff₀ hm_pos, mul_comm a] at ha'
        rw [hfr, div_le_iff₀ hm_pos, mul_comm _ (m : ℝ)] at hb'
        exact ⟨n - tri m, ⟨Nat.ceil_le.mpr ha', lt_min hkm (Nat.lt_succ_of_le
          ((Nat.le_floor_iff (mul_nonneg hm_pos.le (ha.trans hab.le))).mpr hb'))⟩, by omega⟩
    rw [← himg, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_left_cancel h]
  have hL_lo : (m : ℝ) * a ≤ (L : ℝ) := Nat.le_ceil _
  have hL_hi : (L : ℝ) < (m : ℝ) * a + 1 := Nat.ceil_lt_add_one (mul_nonneg hm_pos.le ha)
  have hU_lo : (m : ℝ) * b ≤ (U : ℝ) := by
    rcases eq_or_lt_of_le hb with rfl | hblt1
    · simp [U]
    · have hfl_lt : ⌊(m : ℝ) * b⌋₊ < m :=
        (Nat.floor_lt (mul_nonneg hm_pos.le (ha.trans hab.le))).mpr (by nlinarith)
      rw [show U = ⌊(m : ℝ) * b⌋₊ + 1 from min_eq_right (Nat.succ_le_of_lt hfl_lt)]
      push_cast
      exact (Nat.lt_floor_add_one ((m : ℝ) * b)).le
  have hU_hi : (U : ℝ) ≤ (m : ℝ) * b + 1 := by
    have hcast : (U : ℝ) ≤ (⌊(m : ℝ) * b⌋₊ : ℝ) + 1 := by exact_mod_cast min_le_right m _
    linarith [Nat.floor_le (mul_nonneg hm_pos.le (ha.trans hab.le))]
  have hIco_bound : |((Finset.Ico L U).card : ℝ) - (b - a) * (m : ℝ)| ≤ 1 := by
    rw [Nat.card_Ico]
    rcases le_or_gt L U with hLU | hUL
    · rw [Nat.cast_sub hLU]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [Nat.sub_eq_zero_of_le hUL.le, Nat.cast_zero]
      have : (U : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hUL
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have htri := abs_sub_le
    (((Finset.Ico (tri m) (tri (m + 1))).filter P).card : ℝ)
    (((Finset.Ico (tri m) (tri m + m)).filter P).card : ℝ)
    ((b - a) * (m : ℝ))
  rw [hbij] at htri hcard_diff
  have hfilt_eq : (Finset.Ico (tri m) (tri (m + 1))).filter
      (fun n ↦ a ≤ Int.fract (fareyGridSeq n : ℝ) ∧ Int.fract (fareyGridSeq n : ℝ) ≤ b) =
      (Finset.Ico (tri m) (tri (m + 1))).filter P :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hfilt_eq]
  linarith

/-- The real sequence `fun n ↦ (fareyGridSeq n : ℝ)` is equidistributed modulo `1`. -/
theorem isEquidistributedModOne_fareyGridSeq :
    Real.IsEquidistributedModOne (fun n ↦ (fareyGridSeq n : ℝ)) := by
  classical
  rw [Real.isEquidistributedModOne_iff_range]
  intro a b ha hab hb
  let P : ℕ → Prop := fun n ↦
    a ≤ Int.fract (fareyGridSeq n : ℝ) ∧ Int.fract (fareyGridSeq n : ℝ) ≤ b
  have htri_bound : ∀ M : ℕ,
      |(((Finset.range (tri M)).filter P).card : ℝ) -
        (b - a) * (tri M : ℝ)| ≤ 3 * (M : ℝ) + 1 := by
    intro M
    induction M with
    | zero => simp [tri]
    | succ M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · have h01 : (((Finset.range 1).filter P).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have h00 : 0 ≤ (((Finset.range 1).filter P).card : ℝ) := Nat.cast_nonneg _
        change |(((Finset.range 1).filter P).card : ℝ) - (b - a) * (1 : ℕ)| ≤ 3 * (1 : ℕ) + 1
        push_cast
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hunion : Finset.range (tri (M + 1)) =
            Finset.range (tri M) ∪ Finset.Ico (tri M) (tri (M + 1)) := by
          ext n
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have := strictMono_tri.monotone (Nat.le_add_right M 1)
          omega
        have hdisj : Disjoint (Finset.range (tri M)) (Finset.Ico (tri M) (tri (M + 1))) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
          omega
        have hsum_card : ((Finset.range (tri (M + 1))).filter P).card =
            ((Finset.range (tri M)).filter P).card +
              ((Finset.Ico (tri M) (tri (M + 1))).filter P).card := by
          rw [hunion, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        have ht_cast : (tri (M + 1) : ℝ) = (tri M : ℝ) + (M : ℝ) + 1 := by
          rw [tri_succ]
          push_cast
          ring
        have hblk := fareyGridSeq_block_discrepancy ha hab hb hMpos
        rw [hsum_card, Nat.cast_add, ht_cast]
        have hdecomp : (((Finset.range (tri M)).filter P).card : ℝ) +
            (((Finset.Ico (tri M) (tri (M + 1))).filter P).card : ℝ) -
            (b - a) * ((tri M : ℝ) + (M : ℝ) + 1) =
            ((((Finset.range (tri M)).filter P).card : ℝ) - (b - a) * (tri M : ℝ)) +
              ((((Finset.Ico (tri M) (tri (M + 1))).filter P).card : ℝ) -
                (b - a) * (M : ℝ)) - (b - a) := by ring
        rw [hdecomp]
        have htri1 := abs_sub
          (((((Finset.range (tri M)).filter P).card : ℝ) - (b - a) * (tri M : ℝ)) +
            ((((Finset.Ico (tri M) (tri (M + 1))).filter P).card : ℝ) -
              (b - a) * (M : ℝ))) (b - a)
        have htri2 := abs_add_le
          ((((Finset.range (tri M)).filter P).card : ℝ) - (b - a) * (tri M : ℝ))
          ((((Finset.Ico (tri M) (tri (M + 1))).filter P).card : ℝ) - (b - a) * (M : ℝ))
        have hba_abs : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        push_cast
        linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℕ := ⌈10 / ε⌉₊ + 1
  refine ⟨max 1 (tri K), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNK : tri K ≤ N := (le_max_right _ _).trans hN
  have hbN := fareyBlock_bounds N
  set M := (Nat.sqrt (8 * N + 1) - 1) / 2
  have hKM : K ≤ M := Nat.lt_succ_iff.mp (strictMono_tri.lt_iff_lt.mp (hNK.trans_lt hbN.2))
  have hunion : Finset.range N = Finset.range (tri M) ∪ Finset.Ico (tri M) N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have := hbN.1
    omega
  have hdisj : Disjoint (Finset.range (tri M)) (Finset.Ico (tri M) N) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hcard_N : ((Finset.range N).filter P).card =
      ((Finset.range (tri M)).filter P).card + ((Finset.Ico (tri M) N).filter P).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hNt_le : N - tri M ≤ M := fareyBlock_sub_le N
  have htail_R : (((Finset.Ico (tri M) N).filter P).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Nat.card_Ico _ _)).trans hNt_le
  have hNt_R : (N : ℝ) - (tri M : ℝ) ≤ (M : ℝ) := by
    have hcast : (N : ℝ) ≤ (tri M : ℝ) + (M : ℝ) := by
      exact_mod_cast (by omega : N ≤ tri M + M)
    linarith
  have hNt_nonneg : 0 ≤ (N : ℝ) - (tri M : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hbN.1)
  have htail_diff :
      |(((Finset.Ico (tri M) N).filter P).card : ℝ) - (b - a) * ((N : ℝ) - (tri M : ℝ))| ≤
        (M : ℝ) := by
    have h0 : 0 ≤ (((Finset.Ico (tri M) N).filter P).card : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (b - a) * ((N : ℝ) - (tri M : ℝ)) := mul_nonneg (by linarith) hNt_nonneg
    have h2 : (b - a) * ((N : ℝ) - (tri M : ℝ)) ≤ (M : ℝ) := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htot_diff : |(((Finset.range N).filter P).card : ℝ) - (N : ℝ) * (b - a)| ≤
      4 * (M : ℝ) + 1 := by
    rw [hcard_N, Nat.cast_add]
    have hdecomp : (((Finset.range (tri M)).filter P).card : ℝ) +
        (((Finset.Ico (tri M) N).filter P).card : ℝ) - (N : ℝ) * (b - a) =
        ((((Finset.range (tri M)).filter P).card : ℝ) - (b - a) * (tri M : ℝ)) +
          ((((Finset.Ico (tri M) N).filter P).card : ℝ) -
            (b - a) * ((N : ℝ) - (tri M : ℝ))) := by ring
    rw [hdecomp]
    linarith [abs_add_le
      ((((Finset.range (tri M)).filter P).card : ℝ) - (b - a) * (tri M : ℝ))
      ((((Finset.Ico (tri M) N).filter P).card : ℝ) - (b - a) * ((N : ℝ) - (tri M : ℝ))),
      htri_bound M]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  change dist ((((Finset.range N).filter P).card : ℝ) / (N : ℝ)) (b - a) < ε
  rw [Real.dist_eq, div_sub' hNpos.ne', abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  have h2N : (M : ℝ) * ((M : ℝ) + 1) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (two_mul_tri M ▸ Nat.mul_le_mul_left 2 hbN.1 : M * (M + 1) ≤ 2 * N)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _).trans hKM
  have hKM_R : 10 / ε < (M : ℝ) := by
    have hlt : (⌈10 / ε⌉₊ : ℝ) < (K : ℝ) := by
      dsimp only [K]
      push_cast
      linarith
    linarith [Nat.le_ceil (10 / ε), (Nat.cast_le.mpr hKM : (K : ℝ) ≤ (M : ℝ))]
  have hMε : 10 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hKM_R
  nlinarith

/-- The compact metric space `unitInterval` ($[0, 1]$) is not
`asymptoticDensityZero`-compact. -/
theorem not_iCompactSpace_asymptoticDensityZero_unitInterval :
    ¬ ICompactSpace asymptoticDensityZero unitInterval := by
  intro hcpt
  obtain ⟨M, _, hM_notMem, ξ, hlim⟩ := iCompactSpace_iff_forall_seq.mp hcpt Set.univ
    instIsAdmissibleAsymptoticDensityZero.isProper.top_notMem fareyGridSeq
  exact hM_notMem
    (mem_asymptoticDensityZero_of_isEquidistributedModOne_tendsto
      isEquidistributedModOne_fareyGridSeq hlim)

end Papers.arxiv_2107_00050
