module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Polish
import Papers.arxiv_2103_14993.Transformations
import Papers.arxiv_2103_14993.Uniformity

/-!
# Support Sums, Packing Pairs, and Non-Existence of `(p, q)`-Frame Measures

This module formalizes the support-sum counterexample, packing-pair lemmas, and non-existence
theorem from Section 3 of `arXiv:2103.14993` under standard Lean axioms:

* A counterexample on `ℝ` refuting the unclosed support sum identity `K_{μ ∗ λ} = K_μ + K_λ`
  stated alongside Definition 3.07(i) (repaired by `support_conv_eq_closure` in `SupportAndLp`).
* A counterexample on `ℝ × ℝ` to the literal typo in `thm3.15`(i), its repaired disjointness
  statement, indicator factorization, Lusin–Souslin Borel measurability and convolution identities,
  and vanishing on translates of `K_μ` (`thm3.15`).
* Non-existence of `(p, q)`-frame measures for `μ ∗ λ + δ_g ∗ μ` when `μ, λ` are atomless
  probability measures forming a packing pair (`thm3.17`).

## Source correspondence

* `def3.07`(i) side claim (`main.tex:355`): `def3_07_i_counterexample`.
* `thm3.15` (`main.tex:513-523`): `thm3_15_i_counterexample`, `thm3_15_i_repaired`,
  `thm3_15_ii`, `thm3_15_ii_ennreal`, `thm3_15_iii`, `thm3_15_iv`.
* `thm3.17` (`main.tex:528-549`): `thm3_17`.

## Formalization notes

* In `def3.07`(i), the identity `K_{μ ∗ λ} = K_μ + K_λ` fails in general for non-compactly
  supported finite Borel measures on `ℝ`; `def3_07_i_counterexample` gives an explicit pair of
  atomic probability measures on `ℝ` with `0 ∈ (μ ∗ λ).support` and `0 ∉ μ.support + λ.support`.
* In `thm3.15`(i), `(K_μ + x) ∩ (K_λ + y) = ∅` is a typographical error for
  `(K_μ + x) ∩ (K_μ + y) = ∅`; `thm3_15_i_counterexample` refutes the printed intersection on
  `ℝ × ℝ`, and `thm3_15_i_repaired` proves the intended disjointness.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_14993

/-! ### Private helpers -/

section PrivateHelpers

private theorem isClosed_of_uniformly_discrete {X : Type*} [MetricSpace X] {S : Set X} {d : ℝ}
    (hd : 0 < d) (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → d ≤ dist y z) : IsClosed S := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hex : ∃ y ∈ S, dist x y < d / 2
  · obtain ⟨y, hyS, hxy⟩ := hex
    refine ⟨min (d / 2) (dist x y), lt_min (half_pos hd) (dist_pos.2 fun h ↦ hx (h ▸ hyS)),
      fun z hz hzS ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    have hzy : dist z y < d :=
      calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ < d / 2 + d / 2 := add_lt_add (hz.trans_le (min_le_left _ _)) hxy
        _ = d := add_halves d
    have hzeq : z = y := Classical.byContradiction fun hne ↦ not_lt_of_ge (hsep z hzS y hyS hne) hzy
    exact lt_irrefl _ (hzeq ▸ dist_comm z x ▸ (hz.trans_le (min_le_right _ _)))
  · push Not at hex
    exact ⟨d / 2, half_pos hd, fun z hz hzS ↦
      not_lt_of_ge (hex z hzS) (by simpa [Metric.mem_ball, dist_comm] using hz)⟩

private theorem tsum_half_pow_succ : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by rw [ENNReal.tsum_geometric]; norm_num
  have hpull : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 2⁻¹ * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ']
  rw [hpull, hgeom]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem lintegral_ind_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) : ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ = μ s := by
  rw [lintegral_indicator hs, setLIntegral_one]

private theorem eLpNorm_ind_one_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 < p) {s : Set α} (hs : MeasurableSet s) :
    eLpNorm (s.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal p) μ ^ p = μ s := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_ofReal_rpow_eq_lintegral hp
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable]
  have hpw : (fun x ↦ ‖s.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ ^ p) =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
  rw [hpw, lintegral_ind_one hs]

private theorem indicator_one_mul {α : Type*} (s : Set α) (f : α → ℂ) :
    (fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) x * f x) = s.indicator f := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

private theorem support_sum_half_dirac {f : ℕ → ℝ} (hclosed : IsClosed (Set.range f)) :
    (Measure.sum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac (f n))).support =
      Set.range f := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed hclosed ?_) ?_
  · change Measure.sum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac (f n))
      (Set.range f)ᶜ = 0
    rw [Measure.sum_apply _ hclosed.isOpen_compl.measurableSet, tsum_eq_zero_iff]
    intro n; simp
  · rintro _ ⟨n, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    calc (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (n + 1) := ENNReal.pow_pos (by norm_num) _
      _ = ((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac (f n)) U := by simp [mem_of_mem_nhds hU]
      _ ≤ _ := Measure.le_sum (fun m ↦ (2⁻¹ : ℝ≥0∞) ^ (m + 1) • Measure.dirac (f m)) n U

private theorem image_add_eq_preimage_sub {G : Type*} [AddCommGroup G] (S : Set G) (a : G) :
    (fun y ↦ y + a) '' S = (fun x ↦ x - a) ⁻¹' S := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy,
    fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩⟩

private theorem measurableSet_image_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] {S : Set G}
    (hS : MeasurableSet S) (a : G) : MeasurableSet ((fun y ↦ y + a) '' S) := by
  rw [image_add_eq_preimage_sub]; exact hS.preimage (continuous_sub_right a).measurable

private theorem support_prod_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ₁ : Measure X} {μ₂ : Measure Y}
    [SFinite μ₂] {K₁ : Set X} {K₂ : Set Y} (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) (h1 : μ₁ K₁ᶜ = 0) (h2 : μ₂ K₂ᶜ = 0)
    (hm₁ : ∀ x ∈ K₁, ∀ U ∈ 𝓝 x, 0 < μ₁ U) (hm₂ : ∀ y ∈ K₂, ∀ V ∈ 𝓝 y, 0 < μ₂ V) :
    (μ₁.prod μ₂).support = K₁ ×ˢ K₂ := by
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed (hK₁.prod hK₂) ?_
    change (μ₁.prod μ₂) (K₁ ×ˢ K₂)ᶜ = 0
    have hcov : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ) := by
      rintro ⟨a, b⟩ hab
      by_cases ha : a ∈ K₁
      · exact Or.inr ⟨mem_univ a, fun hb ↦ hab ⟨ha, hb⟩⟩
      · exact Or.inl ⟨ha, mem_univ b⟩
    refine measure_mono_null hcov (measure_union_null ?_ ?_) <;> simp [Measure.prod_prod, h1, h2]
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [Measure.mem_support_iff_forall]
    intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    calc (0 : ℝ≥0∞) < μ₁ U * μ₂ V := ENNReal.mul_pos (hm₁ a ha U hU).ne' (hm₂ b hb V hV).ne'
      _ = (μ₁.prod μ₂) (U ×ˢ V) := (Measure.prod_prod U V).symm
      _ ≤ (μ₁.prod μ₂) W := measure_mono hUV

end PrivateHelpers

/-! ### Counterexample to the unclosed support sum identity -/

/-- Counterexample on `ℝ` showing that `(μ ∗ λ).support` need not equal `μ.support + λ.support`
when supports are unbounded: here both `μ` and `λ` are atomic probability measures on `ℝ`, yet
`0 ∈ (μ ∗ λ).support` while `0 ∉ μ.support + λ.support`. -/
theorem def3_07_i_counterexample :
    let μ : Measure ℝ :=
      Measure.sum (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((n : ℝ) + 1))
    let lam : Measure ℝ :=
      Measure.sum (fun k : ℕ ↦
        (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (-((k : ℝ) + 1) + ((k : ℝ) + 2)⁻¹))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure lam ∧ (0 : ℝ) ∈ (μ ∗ lam).support ∧
      (0 : ℝ) ∉ μ.support + lam.support ∧ (μ ∗ lam).support ≠ μ.support + lam.support := by
  intro μ lam
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let b : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1) + ((k : ℝ) + 2)⁻¹
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.sum_apply, tsum_half_pow_succ]⟩
  have hlam_prob : IsProbabilityMeasure lam :=
    ⟨by simp [lam, Measure.sum_apply, tsum_half_pow_succ]⟩
  have hb_antitone : ∀ {k m : ℕ}, k < m → b m + 1 / 2 < b k := fun {k m} hkm ↦ by
    have hkm1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hkm
    have hm_inv : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    have hk_inv : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    dsimp only [b]; linarith
  have hS1_closed : IsClosed (Set.range a) := by
    refine isClosed_of_uniformly_discrete zero_lt_one ?_
    rintro y ⟨m, rfl⟩ z ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg a h)
    rw [Real.dist_eq]; dsimp only [a]
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · exact absurd heq hmn
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hS2_closed : IsClosed (Set.range b) := by
    refine isClosed_of_uniformly_discrete (by norm_num : (0 : ℝ) < 1 / 2) ?_
    rintro y ⟨m, rfl⟩ z ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg b h)
    rw [Real.dist_eq]
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hlt' := hb_antitone hlt
      rw [abs_of_pos (by linarith)]; linarith
    · exact absurd heq hmn
    · have hgt' := hb_antitone hgt
      rw [abs_of_neg (by linarith)]; linarith
  have hμ_supp : μ.support = Set.range a := support_sum_half_dirac hS1_closed
  have hlam_supp : lam.support = Set.range b := support_sum_half_dirac hS2_closed
  have h0_notMem : (0 : ℝ) ∉ μ.support + lam.support := by
    rintro ⟨x, hx, y, hy, hxy⟩
    rw [hμ_supp] at hx; rw [hlam_supp] at hy
    obtain ⟨n, rfl⟩ := hx; obtain ⟨k, rfl⟩ := hy
    have heq : ((k : ℝ) + 2)⁻¹ = (((k : ℤ) - (n : ℤ) : ℤ) : ℝ) := by
      dsimp only [a, b] at hxy; push_cast; linarith
    have hpos : (0 : ℝ) < (((k : ℤ) - (n : ℤ) : ℤ) : ℝ) := by rw [← heq]; positivity
    have hlt1 : (((k : ℤ) - (n : ℤ) : ℤ) : ℝ) < (1 : ℤ) := by
      rw [← heq, Int.cast_one, inv_lt_one_iff₀]; right; linarith
    have hint1 : (0 : ℤ) < (k : ℤ) - (n : ℤ) := Int.cast_pos.1 hpos
    have hint2 : (k : ℤ) - (n : ℤ) < 1 := (Int.cast_lt (R := ℝ)).1 hlt1
    omega
  have h0_mem : (0 : ℝ) ∈ (μ ∗ lam).support := by
    rw [support_conv_eq_closure]
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hsum : a n + b n = ((n : ℝ) + 2)⁻¹ := by dsimp only [a, b]; ring
    exact hsum ▸ Set.add_mem_add (hμ_supp ▸ ⟨n, rfl⟩) (hlam_supp ▸ ⟨n, rfl⟩)
  exact ⟨hμ_prob, hlam_prob, h0_mem, h0_notMem, fun heq ↦ h0_notMem (heq ▸ h0_mem)⟩

/-! ### Packing pairs (`thm3.15`) and non-existence (`thm3.17`) -/

section PackingPairs

private theorem injOn_add_of_isPackingPair {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] {μ lam : Measure G} (hpack : IsPackingPair μ lam) :
    InjOn (fun p : G × G ↦ p.1 + p.2) (μ.support ×ˢ lam.support) := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ heq
  dsimp only at heq
  have hdiff : x₁ - x₂ = y₂ - y₁ := sub_eq_sub_iff_add_eq_add.2 (by rw [heq, add_comm])
  have hmem : y₂ - y₁ ∈ (μ.support - μ.support) ∩ (lam.support - lam.support) :=
    ⟨hdiff ▸ Set.sub_mem_sub hx₁ hx₂, Set.sub_mem_sub hy₂ hy₁⟩
  rw [isPackingPair_iff.1 hpack, mem_singleton_iff] at hmem
  have hy : y₁ = y₂ := (sub_eq_zero.1 hmem).symm
  exact Prod.ext (add_right_cancel (hy ▸ heq)) hy

private theorem mem_add_iff_of_isPackingPair {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] {μ lam : Measure G} (hpack : IsPackingPair μ lam) {E F : Set G}
    (hE : E ⊆ μ.support) (hF : F ⊆ lam.support) {x y : G}
    (hx : x ∈ μ.support) (hy : y ∈ lam.support) :
    x + y ∈ E + F ↔ x ∈ E ∧ y ∈ F := by
  refine ⟨?_, fun ⟨hxE, hyF⟩ ↦ Set.add_mem_add hxE hyF⟩
  rintro ⟨x', hx', y', hy', hxy⟩
  have heq := injOn_add_of_isPackingPair hpack
    (Set.mk_mem_prod (hE hx') (hF hy')) (Set.mk_mem_prod hx hy) hxy
  have hx_eq : x' = x := congrArg Prod.fst heq
  have hy_eq : y' = y := congrArg Prod.snd heq
  exact ⟨hx_eq ▸ hx', hy_eq ▸ hy'⟩

private theorem volume_restrict_Icc_pos {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {V : Set ℝ} (hV : V ∈ 𝓝 b) :
    0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) V := by
  obtain ⟨r, _, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hsub : Set.Ioo (max 0 (b - r)) (min 1 (b + r)) ⊆ V ∩ Set.Icc (0 : ℝ) 1 := fun t ⟨ht1, ht2⟩ ↦
    ⟨hrV (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (b - r)).trans_lt ht1],
        by linarith [ht2.trans_le (min_le_right 1 (b + r))]⟩),
      ⟨(le_max_left _ _).trans ht1.le, ht2.le.trans (min_le_left _ _)⟩⟩
  have hlt : max 0 (b - r) < min 1 (b + r) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hb.2]⟩, ⟨by linarith [hb.1], by linarith⟩⟩
  rw [Measure.restrict_apply' measurableSet_Icc]
  calc (0 : ℝ≥0∞) < volume (Set.Ioo (max 0 (b - r)) (min 1 (b + r))) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)
    _ ≤ volume (V ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub

/-- Counterexample on `ℝ × ℝ` refuting the literal intersection `(K_μ + x) ∩ (K_λ + y) = ∅`
printed in the first part of the packing-pair properties. -/
theorem thm3_15_i_counterexample :
    let μ : Measure (ℝ × ℝ) :=
      (Measure.dirac (0 : ℝ)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
    let lam : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.dirac (0 : ℝ))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure lam ∧
      NullSingletonClass μ ∧ NullSingletonClass lam ∧ IsPackingPair μ lam ∧
      ∃ x ∈ lam.support, ∃ y ∈ lam.support, x ≠ y ∧
        ((fun z ↦ z + x) '' μ.support ∩ (fun z ↦ z + y) '' lam.support).Nonempty := by
  intro μ lam
  have hIcc_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hlam_prob : IsProbabilityMeasure lam := by dsimp [lam]; infer_instance
  have hμ_noAtoms : NullSingletonClass μ := ⟨fun p ↦ by
    rw [← singleton_prod_singleton, show μ = _ from rfl, Measure.prod_prod]; simp⟩
  have hlam_noAtoms : NullSingletonClass lam := ⟨fun p ↦ by
    rw [← singleton_prod_singleton, show lam = _ from rfl, Measure.prod_prod]; simp⟩
  have hdirac_null : (Measure.dirac (0 : ℝ)) ({(0 : ℝ)}ᶜ) = 0 := by simp
  have hIcc_null : (volume.restrict (Set.Icc (0 : ℝ) 1)) ((Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by simp
  have hdirac_pos : ∀ x ∈ ({(0 : ℝ)} : Set ℝ), ∀ U ∈ 𝓝 x, 0 < Measure.dirac (0 : ℝ) U :=
    fun x hx U hU ↦ by
      rw [mem_singleton_iff.1 hx] at hU
      rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      simp
  have hμ_supp : μ.support = {(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1 :=
    support_prod_eq isClosed_singleton isClosed_Icc hdirac_null hIcc_null hdirac_pos
      fun b hb _ hV ↦ volume_restrict_Icc_pos hb hV
  have hlam_supp : lam.support = Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} :=
    support_prod_eq isClosed_Icc isClosed_singleton hIcc_null hdirac_null
      (fun b hb _ hV ↦ volume_restrict_Icc_pos hb hV) hdirac_pos
  have hpack : IsPackingPair μ lam := by
    rw [isPackingPair_iff]; ext ⟨u, v⟩
    simp only [mem_inter_iff, Set.mem_sub, mem_singleton_iff]
    constructor
    · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hp⟩, ⟨q₁, hq₁, q₂, hq₂, hq⟩⟩
      rw [hμ_supp] at hp₁ hp₂; rw [hlam_supp] at hq₁ hq₂
      have hu0 : u = 0 := by
        have h := congrArg Prod.fst hp
        rw [Prod.fst_sub, mem_singleton_iff.1 hp₁.1, mem_singleton_iff.1 hp₂.1, sub_self] at h
        exact h.symm
      have hv0 : v = 0 := by
        have h := congrArg Prod.snd hq
        rw [Prod.snd_sub, mem_singleton_iff.1 hq₁.2, mem_singleton_iff.1 hq₂.2, sub_self] at h
        exact h.symm
      exact Prod.ext hu0 hv0
    · intro h; rw [h]
      have h0μ : ((0 : ℝ), (0 : ℝ)) ∈ μ.support := hμ_supp ▸ ⟨rfl, left_mem_Icc.2 zero_le_one⟩
      have h0lam : ((0 : ℝ), (0 : ℝ)) ∈ lam.support :=
        hlam_supp ▸ ⟨left_mem_Icc.2 zero_le_one, rfl⟩
      exact ⟨⟨_, h0μ, _, h0μ, sub_self _⟩, ⟨_, h0lam, _, h0lam, sub_self _⟩⟩
  refine ⟨hμ_prob, hlam_prob, hμ_noAtoms, hlam_noAtoms, hpack,
    ((1 / 2 : ℝ), (0 : ℝ)), ?_, ((0 : ℝ), (0 : ℝ)), ?_, ?_, ?_⟩
  · rw [hlam_supp]; exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  · rw [hlam_supp]; exact ⟨left_mem_Icc.2 zero_le_one, rfl⟩
  · intro h; have := congrArg Prod.fst h; norm_num at this
  · refine ⟨((1 / 2 : ℝ), (0 : ℝ)), ?_, ?_⟩
    · exact ⟨((0 : ℝ), (0 : ℝ)), hμ_supp ▸ ⟨rfl, left_mem_Icc.2 zero_le_one⟩, by ext <;> simp⟩
    · exact ⟨((1 / 2 : ℝ), (0 : ℝ)), hlam_supp ▸ ⟨⟨by norm_num, by norm_num⟩, rfl⟩, by ext <;> simp⟩

/-- Repaired disjointness of translates for a packing pair: for distinct `x, y ∈ lam.support`,
`μ.support + x` and `μ.support + y` are disjoint. -/
theorem thm3_15_i_repaired {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {μ lam : Measure G} (hpack : IsPackingPair μ lam) {x y : G}
    (hx : x ∈ lam.support) (hy : y ∈ lam.support) (hne : x ≠ y) :
    Disjoint ((fun z ↦ z + x) '' μ.support) ((fun z ↦ z + y) '' μ.support) := by
  rw [Set.disjoint_iff_inter_eq_empty]; ext w
  simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, h⟩
  have hdiff : z₁ - z₂ = y - x := sub_eq_sub_iff_add_eq_add.2 (by rw [← h, add_comm])
  have hmem : y - x ∈ (μ.support - μ.support) ∩ (lam.support - lam.support) :=
    ⟨hdiff ▸ Set.sub_mem_sub hz₁ hz₂, Set.sub_mem_sub hy hx⟩
  rw [isPackingPair_iff.1 hpack, mem_singleton_iff] at hmem
  exact hne (sub_eq_zero.1 hmem).symm

/-- `ℝ≥0∞`-valued indicator factorization on a packing pair. -/
theorem thm3_15_ii_ennreal {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {μ lam : Measure G} (hpack : IsPackingPair μ lam) {E F : Set G}
    (hE : E ⊆ μ.support) (hF : F ⊆ lam.support) {x y : G}
    (hx : x ∈ μ.support) (hy : y ∈ lam.support) :
    (E + F).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  have hiff := mem_add_iff_of_isPackingPair hpack hE hF hx hy
  by_cases hxE : x ∈ E <;> by_cases hyF : y ∈ F <;> simp [hiff, hxE, hyF]

/-- Complex-valued indicator factorization on a packing pair. -/
theorem thm3_15_ii {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {μ lam : Measure G} (hpack : IsPackingPair μ lam) {E F : Set G}
    (hE : E ⊆ μ.support) (hF : F ⊆ lam.support) {x y : G}
    (hx : x ∈ μ.support) (hy : y ∈ lam.support) :
    (E + F).indicator (fun _ ↦ (1 : ℂ)) (x + y) =
      E.indicator (fun _ ↦ (1 : ℂ)) x * F.indicator (fun _ ↦ (1 : ℂ)) y := by
  have hiff := mem_add_iff_of_isPackingPair hpack hE hF hx hy
  by_cases hxE : x ∈ E <;> by_cases hyF : y ∈ F <;> simp [hiff, hxE, hyF]

/-- Borel measurability, convolution restriction, product mass, and Fourier transform identities
for subsets of the supports of a packing pair. -/
theorem thm3_15_iii {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ lam : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure lam]
    (hpack : IsPackingPair μ lam) {E F : Set G}
    (hE : MeasurableSet E) (hEsub : E ⊆ μ.support)
    (hF : MeasurableSet F) (hFsub : F ⊆ lam.support) :
    MeasurableSet (E + F) ∧
      (μ.restrict E) ∗ (lam.restrict F) = (μ ∗ lam).restrict (E + F) ∧
      (μ ∗ lam) (E + F) = μ E * lam F ∧
      ∀ γ : PontryaginDual (Multiplicative G),
        fourierTransform (μ ∗ lam) ((E + F).indicator (fun _ ↦ (1 : ℂ))) γ =
          fourierStieltjes ((μ.restrict E) ∗ (lam.restrict F)) γ ∧
        fourierStieltjes ((μ.restrict E) ∗ (lam.restrict F)) γ =
          fourierTransform μ (E.indicator (fun _ ↦ (1 : ℂ))) γ *
            fourierTransform lam (F.indicator (fun _ ↦ (1 : ℂ))) γ := by
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  have _ : PolishSpace G := polishSpace_of_sigmaCompact_metrizable G
  have _ : BorelSpace (G × G) := inferInstance
  have hEF_meas : MeasurableSet (E + F) := by
    have himg : E + F = (fun p : G × G ↦ p.1 + p.2) '' (E ×ˢ F) := by ext z; simp [Set.mem_add]
    rw [himg]
    exact (hE.prod hF).image_of_continuousOn_injOn continuous_add.continuousOn
      ((injOn_add_of_isPackingPair hpack).mono (Set.prod_mono hEsub hFsub))
  have hconv_eq : (μ.restrict E) ∗ (lam.restrict F) = (μ ∗ lam).restrict (E + F) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, ← setLIntegral_one S, ← lintegral_indicator hS (fun _ ↦ 1),
      Measure.lintegral_conv (measurable_const.indicator hS),
      ← setLIntegral_one (S ∩ (E + F)),
      ← lintegral_indicator (hS.inter hEF_meas) (fun _ ↦ 1),
      Measure.lintegral_conv (measurable_const.indicator (hS.inter hEF_meas))]
    have hlhs :
        ∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam.restrict F ∂μ.restrict E =
        ∫⁻ x, ∫⁻ y, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam ∂μ := by
      rw [← lintegral_indicator hE]
      have hinner : ∀ x : G, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam.restrict F =
          ∫⁻ y, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam := fun x ↦ by
        rw [← lintegral_indicator hF]
        exact lintegral_congr fun y ↦ by by_cases hy : y ∈ F <;> simp [hy]
      simp_rw [hinner]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]
    have hrhs : ∫⁻ x, ∫⁻ y, (S ∩ (E + F)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam ∂μ =
        ∫⁻ x, ∫⁻ y, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.support_mem_ae (μ := lam)] with y hy
      have hinter : (S ∩ (E + F)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) =
          (E + F).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) := by
        by_cases h1 : x + y ∈ S <;> by_cases h2 : x + y ∈ E + F <;> simp [h1, h2]
      rw [hinter, thm3_15_ii_ennreal hpack hEsub hFsub hx hy]
    rw [hlhs, hrhs]
  have hmass : (μ ∗ lam) (E + F) = μ E * lam F := by
    have h1 := congrArg (fun m : Measure G ↦ m Set.univ) hconv_eq
    rw [Measure.restrict_apply_univ] at h1
    rw [← h1, ← lintegral_ind_one MeasurableSet.univ,
      Measure.lintegral_conv (measurable_const.indicator MeasurableSet.univ)]
    simp [mul_comm]
  refine ⟨hEF_meas, hconv_eq, hmass, fun γ ↦ ?_⟩
  have hft_fs : fourierTransform (μ ∗ lam) ((E + F).indicator (fun _ ↦ (1 : ℂ))) γ =
      fourierStieltjes ((μ.restrict E) ∗ (lam.restrict F)) γ := by
    rw [fourierTransform_def, fourierStieltjes_def, hconv_eq, indicator_one_mul,
      integral_indicator hEF_meas]
  have hfs_prod : fourierStieltjes ((μ.restrict E) ∗ (lam.restrict F)) γ =
      fourierTransform μ (E.indicator (fun _ ↦ (1 : ℂ))) γ *
        fourierTransform lam (F.indicator (fun _ ↦ (1 : ℂ))) γ := by
    have hint : Integrable (fun z : G ↦ star (charPairing z γ))
        ((μ.restrict E) ∗ (lam.restrict F)) :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_charPairing_left γ).star).aestronglyMeasurable (.of_forall fun _ ↦ by simp)
    rw [fourierStieltjes_def, integral_conv hint]
    have hinner : ∀ x : G, ∫ y, star (charPairing (x + y) γ) ∂lam.restrict F =
        star (charPairing x γ) *
          fourierTransform lam (F.indicator (fun _ ↦ (1 : ℂ))) γ := fun x ↦ by
      have heq : (fun y ↦ star (charPairing (x + y) γ)) =
          fun y ↦ star (charPairing x γ) * star (charPairing y γ) := funext fun y ↦ by
        rw [charPairing_add, star_mul']
      rw [heq, integral_const_mul]; congr 1
      rw [fourierTransform_def, indicator_one_mul, integral_indicator hF]
    simp_rw [hinner, integral_mul_const]
    congr 1; rw [fourierTransform_def, indicator_one_mul, integral_indicator hE]
  exact ⟨hft_fs, hfs_prod⟩

/-- For an atomless finite measure `λ` forming a packing pair with `μ`, every translate of
`μ.support` has `(μ ∗ λ)`-measure zero. -/
theorem thm3_15_iv {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ lam : Measure G} [IsFiniteMeasure lam] [NullSingletonClass lam]
    (hpack : IsPackingPair μ lam) (g : G) :
    (μ ∗ lam) ((fun z ↦ z + g) '' μ.support) = 0 := by
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  let S : Set G := (fun z ↦ z + g) '' μ.support
  have hS_meas : MeasurableSet S := measurableSet_image_add Measure.isClosed_support.measurableSet g
  rw [← lintegral_ind_one hS_meas, Measure.lintegral_conv (measurable_const.indicator hS_meas)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)
  dsimp only
  change ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂lam = 0
  have hS_x_meas : MeasurableSet ((fun y ↦ x + y) ⁻¹' S) :=
    hS_meas.preimage (continuous_const_add x).measurable
  have hind_eq : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y)) =
      ((fun y ↦ x + y) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext y; by_cases h : x + y ∈ S <;> simp [h]
  rw [hind_eq, lintegral_ind_one hS_x_meas]
  have hsub_single : (lam.support ∩ (fun y ↦ x + y) ⁻¹' S).Subsingleton := by
    rintro y₁ ⟨hy₁, z₁, hz₁, hz₁_eq⟩ y₂ ⟨hy₂, z₂, hz₂, hz₂_eq⟩
    have hdiff : z₁ - z₂ = y₁ - y₂ := sub_eq_sub_iff_add_eq_add.2 (by
      calc z₁ + y₂ = x + y₁ - g + y₂ := by rw [← eq_sub_iff_add_eq.2 hz₁_eq]
        _ = y₁ + (x + y₂ - g) := by abel
        _ = y₁ + z₂ := by rw [← eq_sub_iff_add_eq.2 hz₂_eq])
    have hmem : y₁ - y₂ ∈ (μ.support - μ.support) ∩ (lam.support - lam.support) :=
      ⟨hdiff ▸ Set.sub_mem_sub hz₁ hz₂, Set.sub_mem_sub hy₁ hy₂⟩
    rw [isPackingPair_iff.1 hpack, mem_singleton_iff] at hmem
    exact sub_eq_zero.1 hmem
  have hzero_inter : lam (lam.support ∩ (fun y ↦ x + y) ⁻¹' S) = 0 := by
    rcases hsub_single.eq_empty_or_singleton with h0 | ⟨y₀, h0⟩
    · rw [h0, measure_empty]
    · rw [h0, measure_singleton]
  have hcov : (fun y ↦ x + y) ⁻¹' S ⊆ (lam.support ∩ (fun y ↦ x + y) ⁻¹' S) ∪ lam.supportᶜ :=
    fun y hy ↦ by by_cases hyl : y ∈ lam.support; exacts [Or.inl ⟨hyl, hy⟩, Or.inr hyl]
  exact measure_mono_null hcov
    (measure_union_null hzero_inter (Measure.measure_compl_support (μ := lam)))

/-- Non-existence of `(p, q)`-frame measures for `μ ∗ λ + δ_g ∗ μ` when `μ` and `λ` are
probability measures forming a packing pair and `λ` is atomless (atomlessness of `μ` is not
required, slightly generalizing `thm3.17`). -/
theorem thm3_17 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q : ℝ} {μ lam : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure lam]
    [NullSingletonClass lam] (hpack : IsPackingPair μ lam) (g : G) :
    ¬ ∃ ν : Measure (PontryaginDual (Multiplicative G)),
        IsPQFrameMeasure p q (μ ∗ lam + Measure.dirac g ∗ μ) ν := by
  rintro ⟨ν, hν⟩
  obtain ⟨A, B, hframe⟩ := isPQFrameMeasure_iff.1 hν
  rcases isPQFrameMeasureWith_iff.1 hframe with ⟨hp, hq, hA, hAB, _⟩
  have hB : 0 < B := hA.trans_le hAB
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hα : 0 < q * (1 - 1 / p) := mul_pos hq0 (sub_pos.2 ((div_lt_one hp0).2 hp))
  have _ : SecondCountableTopology G := secondCountable_of_sigmaCompact_metrizable G
  let σ : Measure G := μ ∗ lam
  have hδμ_sub : (Measure.dirac g ∗ μ).support ⊆ (fun z ↦ z + g) '' μ.support := by
    have hclosed : IsClosed ((fun z ↦ z + g) '' μ.support) := by
      rw [image_add_eq_preimage_sub]
      exact Measure.isClosed_support.preimage (continuous_sub_right g)
    refine Measure.support_subset_of_isClosed hclosed ?_
    change (Measure.dirac g ∗ μ) ((fun z ↦ z + g) '' μ.support)ᶜ = 0
    rw [Measure.dirac_conv g μ,
      Measure.map_apply (continuous_const_add g).measurable hclosed.isOpen_compl.measurableSet]
    refine measure_mono_null (fun y hy ↦ ?_) Measure.measure_compl_support
    intro hy_supp
    exact hy ⟨y, hy_supp, add_comm y g⟩
  have hσ_null : σ (Measure.dirac g ∗ μ).support = 0 :=
    measure_mono_null hδμ_sub (thm3_15_iv hpack g)
  obtain ⟨hσ_frame, hδμ_frame⟩ :=
    isPQFrameMeasureWith_of_add_of_measure_support_eq_zero hσ_null hframe
  have hμ_frame : IsPQFrameMeasureWith p q A B μ ν :=
    (isPQFrameMeasureWith_dirac_conv_iff g).2 hδμ_frame
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero lam)
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let U : ℕ → Set G := fun n ↦ Metric.ball y₀ (1 / ((n : ℝ) + 1))
  let F : ℕ → Set G := fun n ↦ U n ∩ lam.support
  let V : ℕ → Set G := fun n ↦ μ.support + F n
  have hF_meas : ∀ n : ℕ, MeasurableSet (F n) := fun n ↦
    Metric.isOpen_ball.measurableSet.inter Measure.isClosed_support.measurableSet
  have hF_sub : ∀ n : ℕ, F n ⊆ lam.support := fun _ ↦ inter_subset_right
  have hF_pos : ∀ n : ℕ, 0 < lam (F n) := fun n ↦ by
    have hU_pos : 0 < lam (U n) :=
      (Measure.mem_support_iff_forall y₀).1 hy₀ (U n) (Metric.ball_mem_nhds y₀ (by positivity))
    have hsub : U n ⊆ F n ∪ lam.supportᶜ := fun y hy ↦ by
      by_cases hyl : y ∈ lam.support; exacts [Or.inl ⟨hy, hyl⟩, Or.inr hyl]
    by_contra h0
    exact hU_pos.ne' (measure_mono_null hsub
      (measure_union_null (le_antisymm (not_lt.1 h0) zero_le) Measure.measure_compl_support))
  have hF_anti : Antitone F := fun m n hmn y ⟨hyU, hyl⟩ ↦ by
    refine ⟨?_, hyl⟩
    rw [Metric.mem_ball] at hyU ⊢
    exact hyU.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hF_iInter : (⋂ n : ℕ, F n) ⊆ {y₀} := fun y hy ↦ by
    rw [mem_singleton_iff]; by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    have hmem := (mem_iInter.1 hy n).1
    rw [Metric.mem_ball] at hmem
    exact not_lt_of_ge hn.le hmem
  have htend_lam : Tendsto (fun n : ℕ ↦ lam (F n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top lam _⟩
    have hi_zero : lam (⋂ n : ℕ, F n) = 0 :=
      measure_mono_null hF_iInter (measure_singleton y₀)
    rwa [hi_zero] at ht
  have hμ_supp_val : μ μ.support = 1 := by
    have hsum := measure_add_measure_compl (s := μ.support) (μ := μ)
      Measure.isClosed_support.measurableSet
    rwa [Measure.measure_compl_support, add_zero, measure_univ] at hsum
  have hμ_ind_eLp : eLpNorm (μ.support.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal p) μ = 1 := by
    apply ENNReal.rpow_left_injective hp0.ne'; dsimp only
    rw [eLpNorm_ind_one_rpow hp Measure.isClosed_support.measurableSet, hμ_supp_val,
      ENNReal.one_rpow]
  have hμ_ind_mem : MemLp (μ.support.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal p) μ :=
    memLp_iff.2 (by rw [hμ_ind_eLp]; simp)
  have hμ_upper := (isPQFrameMeasureWith_iff.1 hμ_frame).2.2.2.2 _ hμ_ind_mem
  have hμ_hat_bound : eLpNorm (fourierTransform μ (μ.support.indicator (fun _ ↦ (1 : ℂ))))
      (ENNReal.ofReal q) ν ^ q ≤ ENNReal.ofReal B := by
    have := hμ_upper.2.2; rwa [hμ_ind_eLp, ENNReal.one_rpow, mul_one] at this
  have h_ineq : ∀ n : ℕ, A / B ≤ (lam (F n)).toReal ^ (q * (1 - 1 / p)) := fun n ↦ by
    obtain ⟨hVn_meas, _, hσVn, hft_eq⟩ :=
      thm3_15_iii hpack Measure.isClosed_support.measurableSet Subset.rfl (hF_meas n) (hF_sub n)
    have hσVn_val : σ (V n) = lam (F n) := by rw [hσVn, hμ_supp_val, one_mul]
    let f_V : G → ℂ := (V n).indicator (fun _ ↦ (1 : ℂ))
    have hfV_eLp : eLpNorm f_V (ENNReal.ofReal p) σ ^ p = lam (F n) := by
      rw [eLpNorm_ind_one_rpow hp hVn_meas, hσVn_val]
    have hfV_eLp_q : eLpNorm f_V (ENNReal.ofReal p) σ ^ q = lam (F n) ^ (q / p) := by
      rw [← hfV_eLp, ← ENNReal.rpow_mul, mul_div_cancel₀ q hp0.ne']
    have hfV_mem : MemLp f_V (ENNReal.ofReal p) σ := by
      rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos hp0, hfV_eLp]
      exact measure_lt_top lam (F n)
    have hσ_lower := (isPQFrameMeasureWith_iff.1 hσ_frame).2.2.2.2 f_V hfV_mem
    have hlow : ENNReal.ofReal A * lam (F n) ^ (q / p) ≤
        eLpNorm (fourierTransform σ f_V) (ENNReal.ofReal q) ν ^ q := by
      rw [← hfV_eLp_q]; exact hσ_lower.2.1
    have hlam_ft_le : ∀ γ : PontryaginDual (Multiplicative G),
        ‖fourierTransform lam ((F n).indicator (fun _ ↦ (1 : ℂ))) γ‖ₑ ≤ lam (F n) := fun γ ↦ by
      have h1 := norm_fourierTransform_le lam ((F n).indicator (fun _ ↦ (1 : ℂ))) γ
      have h2 : ∫ x, ‖(F n).indicator (fun _ ↦ (1 : ℂ)) x‖ ∂lam = (lam (F n)).toReal := by
        have hpw : (fun x ↦ ‖(F n).indicator (fun _ ↦ (1 : ℂ)) x‖) =
            (F n).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ F n <;> simp [hx]
        rw [hpw, integral_indicator (hF_meas n), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      rw [h2] at h1
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal (measure_ne_top lam _))
    have hup : eLpNorm (fourierTransform σ f_V) (ENNReal.ofReal q) ν ^ q ≤
        lam (F n) ^ q * ENNReal.ofReal B := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral hq hσ_lower.1.aestronglyMeasurable]
      calc ∫⁻ γ, ‖fourierTransform σ f_V γ‖ₑ ^ q ∂ν
        _ ≤ ∫⁻ γ, lam (F n) ^ q *
              ‖fourierTransform μ (μ.support.indicator (fun _ ↦ (1 : ℂ))) γ‖ₑ ^ q ∂ν := by
            refine lintegral_mono fun γ ↦ ?_
            rw [(hft_eq γ).1, (hft_eq γ).2, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              mul_comm]
            gcongr; exact hlam_ft_le γ
        _ = lam (F n) ^ q *
              ∫⁻ γ, ‖fourierTransform μ (μ.support.indicator (fun _ ↦ (1 : ℂ))) γ‖ₑ ^ q ∂ν :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_lt_top_of_nonneg hq0.le (measure_ne_top lam _)).ne
        _ = lam (F n) ^ q *
              eLpNorm (fourierTransform μ (μ.support.indicator (fun _ ↦ (1 : ℂ))))
                (ENNReal.ofReal q) ν ^ q := by
            rw [eLpNorm_ofReal_rpow_eq_lintegral hq hμ_upper.1.aestronglyMeasurable]
        _ ≤ lam (F n) ^ q * ENNReal.ofReal B := by gcongr
    have hcomb := hlow.trans hup
    have hlam_pos : 0 < (lam (F n)).toReal :=
      ENNReal.toReal_pos (hF_pos n).ne' (measure_ne_top lam _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top lam _),
      ENNReal.ofReal_rpow_of_pos hlam_pos, ENNReal.ofReal_rpow_of_pos hlam_pos,
      ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hlam_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
    have hsplit : (lam (F n)).toReal ^ q =
        (lam (F n)).toReal ^ (q / p) * (lam (F n)).toReal ^ (q * (1 - 1 / p)) := by
      rw [← Real.rpow_add hlam_pos, show q / p + q * (1 - 1 / p) = q by ring]
    rw [hsplit] at hcomb
    have hdiv1 : A ≤ B * (lam (F n)).toReal ^ (q * (1 - 1 / p)) :=
      le_of_mul_le_mul_right (hcomb.trans_eq (by ring)) (Real.rpow_pos_of_pos hlam_pos _)
    exact (div_le_iff₀' hB).2 hdiv1
  have htend_real : Tendsto (fun n : ℕ ↦ (lam (F n)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (lam (F n)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_lam
    rwa [ENNReal.toReal_zero] at h1
  have htend_pow : Tendsto (fun n : ℕ ↦ (lam (F n)).toReal ^ (q * (1 - 1 / p))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (lam (F n)).toReal ^ (q * (1 - 1 / p))) atTop
        (𝓝 ((0 : ℝ) ^ (q * (1 - 1 / p)))) :=
      (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp htend_real
    rwa [Real.zero_rpow hα.ne'] at h2
  exact not_le_of_gt (div_pos hA hB) (ge_of_tendsto htend_pow (Eventually.of_forall h_ineq))

end PackingPairs

end Papers.arxiv_2103_14993
