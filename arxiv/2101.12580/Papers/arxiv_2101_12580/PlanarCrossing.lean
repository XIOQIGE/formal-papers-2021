module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_12580.ArcGeometry

import PaperLib.Topology.JordanCurve.ArcCrossing
import Mathlib.Topology.GDelta.Basic

/-!
# Planar Crossing, First-Hit Order Preservation, Arch Blocking, and Real-Line Helpers

Planar topological crossing theorems and countable real-line separation lemmas for Connor Paul
Wilson, *On the Baire class of $n$-Dimensional Boundary Functions* (`arXiv:2101.12580v1`):
strict horizontal order preservation `re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip`, planar arch
blocking `inter_upperHalfPlaneLine_eq_empty_of_arcsMeetInStrip`, and countable/Gδ boundary helpers.
-/

public section

namespace Papers.arxiv_2101_12580

open Filter Function Metric Set Topology
open scoped unitInterval

/-! ### 1. Rectangle-crossing helpers, order preservation, and arch blocking -/

private noncomputable def horizontalSegmentPath (a b y : ℝ) :
    Path ((a : ℂ) + (y : ℂ) * Complex.I) ((b : ℂ) + (y : ℂ) * Complex.I) where
  toFun t := (((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ) + (y : ℂ) * Complex.I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma im_horizontalSegmentPath_apply (a b y : ℝ) (t : I) :
    ((horizontalSegmentPath a b y) t).im = y := by simp [horizontalSegmentPath]

private lemma re_horizontalSegmentPath_mem_Icc {a b : ℝ} (hab : a ≤ b) (y : ℝ) (t : I) :
    ((horizontalSegmentPath a b y) t).re ∈ Icc a b := by
  have hre : ((horizontalSegmentPath a b y) t).re = (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    simp [horizontalSegmentPath]
  rw [hre, mem_Icc]
  exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩

private lemma mem_Icc_of_mem_arc_of_eq_horizontalSegmentPath_zero {x₀ a b : ℝ} {γ' : Set ℂ}
    (hγ' : IsUpperHalfPlaneArcAt (x₀ : ℂ) γ') (hab : a ≤ b) {z : ℂ} (hz : z ∈ γ') {u : I}
    (hu : (horizontalSegmentPath a b 0) u = z) : x₀ ∈ Icc a b := by
  have him0 : z.im = 0 := by rw [← hu]; exact im_horizontalSegmentPath_apply a b 0 u
  have hmem : z ∈ γ' ∩ frontier UpperHalfPlane.upperHalfPlaneSet :=
    ⟨hz, by simpa [frontier_upperHalfPlaneSet] using him0⟩
  rw [hγ'.inter_frontier_eq_singleton, mem_singleton_iff] at hmem
  have hre : z.re ∈ Icc a b := hu ▸ re_horizontalSegmentPath_mem_Icc hab 0 u
  simpa [hmem] using hre

private lemma exists_re_mem_Icc_of_isCompact {K : Set ℂ} (hK : IsCompact K) (a₀ b₀ : ℝ) :
    ∃ A B : ℝ, A ≤ a₀ ∧ b₀ ≤ B ∧ ∀ z ∈ K, z.re ∈ Icc A B := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hK.isBounded
  refine ⟨min a₀ (-|R|), max b₀ |R|, min_le_left _ _, le_max_left _ _, fun z hz ↦ ?_⟩
  have hnorm : ‖z‖ ≤ R := by simpa using hR hz
  have hre : |z.re| ≤ |R| := (Complex.abs_re_le_norm z).trans (hnorm.trans (le_abs_self R))
  rw [abs_le] at hre
  exact ⟨(min_le_right _ _).trans hre.1, hre.2.trans (le_max_right _ _)⟩

private lemma exists_crossing_with_extended_path {A x₁ v_re B y_right h_n : ℝ}
    {v z₀ z₁ : ℂ} (hAx₁ : A ≤ x₁) (hx₁B : x₁ ≤ B) (hAv : A ≤ v_re) (hvB : v_re ≤ B)
    (hy_right : y_right ∈ Icc 0 h_n) (hh_n : 0 ≤ h_n)
    (hv : v = (v_re : ℂ) + (y_right : ℂ) * Complex.I)
    (β : Path (x₁ : ℂ) v) (hβ : ∀ s, β s ∈ Icc A B ×ℂ Icc 0 h_n)
    (δ : Path z₀ z₁) (hδ : ∀ t, δ t ∈ Icc A B ×ℂ Icc 0 h_n)
    (hz₀ : z₀.im = 0) (hz₁ : z₁.im = h_n) :
    ∃ t : I, (∃ u : I, (horizontalSegmentPath A x₁ 0) u = δ t) ∨ δ t ∈ range β ∨
      (∃ u : I, (horizontalSegmentPath v_re B y_right) u = δ t) := by
  let L_left : Path (A : ℂ) (x₁ : ℂ) := (horizontalSegmentPath A x₁ 0).cast (by simp) (by simp)
  let L_right : Path v ((B : ℂ) + (y_right : ℂ) * Complex.I) :=
    (horizontalSegmentPath v_re B y_right).cast hv rfl
  let Γ : Path (A : ℂ) ((B : ℂ) + (y_right : ℂ) * Complex.I) := (L_left.trans β).trans L_right
  have hΓ_box : ∀ s, Γ s ∈ Icc A B ×ℂ Icc 0 h_n := fun s ↦ by
    have hmem : Γ s ∈ range L_left ∪ range β ∪ range L_right := by
      rw [← Path.trans_range, ← Path.trans_range]; exact mem_range_self s
    rcases hmem with (⟨u, hsu⟩ | ⟨u, hsu⟩) | ⟨u, hsu⟩
    · rw [← hsu]
      have him : (L_left u).im = 0 := im_horizontalSegmentPath_apply A x₁ 0 u
      exact ⟨⟨(re_horizontalSegmentPath_mem_Icc hAx₁ 0 u).1,
          (re_horizontalSegmentPath_mem_Icc hAx₁ 0 u).2.trans hx₁B⟩,
        ⟨him.symm.le, him.le.trans hh_n⟩⟩
    · exact hsu ▸ hβ u
    · rw [← hsu]
      have him : (L_right u).im = y_right := im_horizontalSegmentPath_apply v_re B y_right u
      exact ⟨⟨hAv.trans (re_horizontalSegmentPath_mem_Icc hvB y_right u).1,
          (re_horizontalSegmentPath_mem_Icc hvB y_right u).2⟩,
        show (L_right u).im ∈ Icc 0 h_n by rw [him]; exact hy_right⟩
  obtain ⟨s, t, hst⟩ := TauCeti.exists_eq_of_mem_Icc_reProdIm Γ.continuous δ.continuous
    hΓ_box hδ (by simp [Γ]) (by simp [Γ]) (by simp [hz₀]) (by simp [hz₁])
  have hmem_Γ : δ t ∈ range L_left ∪ range β ∪ range L_right := by
    rw [← hst, ← Path.trans_range, ← Path.trans_range]; exact mem_range_self s
  rcases hmem_Γ with (⟨u, hu⟩ | hmem_β) | ⟨u, hu⟩
  · exact ⟨t, Or.inl ⟨u, hu⟩⟩
  · exact ⟨t, Or.inr (Or.inl hmem_β)⟩
  · exact ⟨t, Or.inr (Or.inr ⟨u, hu⟩)⟩

/-- **Planar Order Preservation**: if `1 ≤ n`, `x₁ < x₂`, and upper-half-plane arcs `γ₁` at `x₁`
and `γ₂` at `x₂` reach `upperHalfPlaneLine n` without meeting in `closure (upperHalfPlaneStrip n)`,
then `(arcFirstHitPoint hγ₁ hn hne₁).re < (arcFirstHitPoint hγ₂ hn hne₂).re`. -/
theorem re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip {x₁ x₂ : ℝ} {γ₁ γ₂ : Set ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hx : x₁ < x₂)
    (hγ₁ : IsUpperHalfPlaneArcAt (x₁ : ℂ) γ₁) (hγ₂ : IsUpperHalfPlaneArcAt (x₂ : ℂ) γ₂)
    (hne₁ : (γ₁ ∩ upperHalfPlaneLine n).Nonempty)
    (hne₂ : (γ₂ ∩ upperHalfPlaneLine n).Nonempty)
    (hnot_meet : ¬ ArcsMeetInStrip γ₁ (x₁ : ℂ) γ₂ (x₂ : ℂ) n) :
    (arcFirstHitPoint hγ₁ hn hne₁).re < (arcFirstHitPoint hγ₂ hn hne₂).re := by
  have hγ₁' := isUpperHalfPlaneArcAt_arcInitialSubarc hγ₁ hn hne₁
  have hγ₂' := isUpperHalfPlaneArcAt_arcInitialSubarc hγ₂ hn hne₂
  have hstrip₁ : arcInitialSubarc hγ₁ hn hne₁ ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹} :=
    closure_upperHalfPlaneStrip hn ▸ arcInitialSubarc_subset_closure_upperHalfPlaneStrip hγ₁ hn hne₁
  have hstrip₂ : arcInitialSubarc hγ₂ hn hne₂ ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹} :=
    closure_upperHalfPlaneStrip hn ▸ arcInitialSubarc_subset_closure_upperHalfPlaneStrip hγ₂ hn hne₂
  have hdisj : Disjoint (arcInitialSubarc hγ₁ hn hne₁) (arcInitialSubarc hγ₂ hn hne₂) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra! hne
    exact hnot_meet (arcsMeetInStrip_iff.mpr ⟨_, _, hγ₁', arcInitialSubarc_subset hγ₁ hn hne₁,
      arcInitialSubarc_subset_closure_upperHalfPlaneStrip hγ₁ hn hne₁,
      hγ₂', arcInitialSubarc_subset hγ₂ hn hne₂,
      arcInitialSubarc_subset_closure_upperHalfPlaneStrip hγ₂ hn hne₂, hne⟩)
  by_contra! hle
  let p₁ := arcFirstHitPoint hγ₁ hn hne₁
  let p₂ := arcFirstHitPoint hγ₂ hn hne₂
  have hp_lt : p₂.re < p₁.re := lt_of_le_of_ne hle fun heq ↦ by
    have hp_eq : p₂ = p₁ := Complex.ext heq ((im_arcFirstHitPoint hγ₂ hn hne₂).trans
      (im_arcFirstHitPoint hγ₁ hn hne₁).symm)
    have hp₂_in_₁ : p₂ ∈ arcInitialSubarc hγ₁ hn hne₁ := by
      rw [hp_eq]; exact arcFirstHitPoint_mem_arcInitialSubarc hγ₁ hn hne₁
    exact hdisj.le_bot ⟨hp₂_in_₁, arcFirstHitPoint_mem_arcInitialSubarc hγ₂ hn hne₂⟩
  obtain ⟨α₁, _, hrange₁⟩ := exists_path_arcInitialSubarc hγ₁ hn hne₁
  obtain ⟨α₂, _, hrange₂⟩ := exists_path_arcInitialSubarc hγ₂ hn hne₂
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_re_mem_Icc_of_isCompact (hγ₁'.isCompact.union hγ₂'.isCompact)
    (min x₁ p₂.re) (max x₂ p₁.re)
  have hAx₁ : A ≤ x₁ := hA.trans (min_le_left _ _)
  have hp₁B : p₁.re ≤ B := (le_max_right _ _).trans hB
  have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  obtain ⟨t, ⟨u, hu⟩ | hmem₁ | ⟨u, hu⟩⟩ := exists_crossing_with_extended_path hAx₁
    (hx.le.trans ((le_max_left _ _).trans hB)) (hA.trans ((min_le_right _ _).trans hp_lt.le)) hp₁B
    ⟨hinv_nonneg, le_rfl⟩ hinv_nonneg (Complex.ext (by simp [p₁]) (by simp [p₁])) α₁
    (fun s ↦ by
      have hm : α₁ s ∈ arcInitialSubarc hγ₁ hn hne₁ := hrange₁ ▸ mem_range_self s
      exact ⟨hAB _ (Or.inl hm), hstrip₁ hm⟩) α₂
    (fun t ↦ by
      have hm : α₂ t ∈ arcInitialSubarc hγ₂ hn hne₂ := hrange₂ ▸ mem_range_self t
      exact ⟨hAB _ (Or.inr hm), hstrip₂ hm⟩)
    (by simp) (im_arcFirstHitPoint hγ₂ hn hne₂)
  · exact hx.not_ge (mem_Icc_of_mem_arc_of_eq_horizontalSegmentPath_zero hγ₂' hAx₁
      (hrange₂ ▸ mem_range_self t) hu).2
  · rw [hrange₁] at hmem₁
    exact hdisj.le_bot ⟨hmem₁, hrange₂ ▸ mem_range_self t⟩
  · have him_line : α₂ t ∈ upperHalfPlaneLine n := by
      rw [mem_upperHalfPlaneLine_iff, ← hu]
      exact im_horizontalSegmentPath_apply p₁.re B (n : ℝ)⁻¹ u
    have hmem_inter : α₂ t ∈ arcInitialSubarc hγ₂ hn hne₂ ∩ upperHalfPlaneLine n :=
      ⟨hrange₂ ▸ mem_range_self t, him_line⟩
    rw [arcInitialSubarc_inter_upperHalfPlaneLine hγ₂ hn hne₂, mem_singleton_iff] at hmem_inter
    have hre_ge : p₁.re ≤ (α₂ t).re := by
      rw [← hu]; exact (re_horizontalSegmentPath_mem_Icc hp₁B (n : ℝ)⁻¹ u).1
    linarith [congrArg Complex.re hmem_inter]

/-- **Planar Arch Blocking**: if `1 ≤ n`, `x₁ < b < x₂`, `γ₁, γ₂` meet in
`closure (upperHalfPlaneStrip n)` via arcs at `(x₁ : ℂ)` and `(x₂ : ℂ)`, and `γb` is an arc at
`(b : ℂ)` disjoint from `γ₁ ∪ γ₂`, then `γb ∩ upperHalfPlaneLine n = ∅`. -/
theorem inter_upperHalfPlaneLine_eq_empty_of_arcsMeetInStrip {x₁ b x₂ : ℝ}
    {γ₁ γ₂ γb : Set ℂ} {n : ℕ} (hn : 1 ≤ n) (hx₁b : x₁ < b) (hbx₂ : b < x₂)
    (hmeet : ArcsMeetInStrip γ₁ (x₁ : ℂ) γ₂ (x₂ : ℂ) n)
    (hγb : IsUpperHalfPlaneArcAt (b : ℂ) γb) (hdj : Disjoint γb (γ₁ ∪ γ₂)) :
    γb ∩ upperHalfPlaneLine n = ∅ := by
  by_contra! hneb
  have hγb' := isUpperHalfPlaneArcAt_arcInitialSubarc hγb hn hneb
  have hstrip_b : arcInitialSubarc hγb hn hneb ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹} :=
    closure_upperHalfPlaneStrip hn ▸ arcInitialSubarc_subset_closure_upperHalfPlaneStrip hγb hn hneb
  obtain ⟨αb, _, hrange_b⟩ := exists_path_arcInitialSubarc hγb hn hneb
  obtain ⟨γ₁', γ₂', hγ₁', hs₁, hc₁, hγ₂', hs₂, hc₂, w, hw₁, hw₂⟩ := arcsMeetInStrip_iff.mp hmeet
  obtain ⟨_, y₁, α₁, _, rfl, _⟩ := isUpperHalfPlaneArcAt_iff.mp hγ₁'
  obtain ⟨_, y₂, α₂, _, rfl, _⟩ := isUpperHalfPlaneArcAt_iff.mp hγ₂'
  obtain ⟨s₁, rfl⟩ := hw₁
  obtain ⟨s₂, hs₂w⟩ := hw₂
  let β₁ : Path (x₁ : ℂ) (α₁ s₁) := (α₁.subpath 0 s₁).cast α₁.source.symm rfl
  let β₂ : Path (α₁ s₁) (x₂ : ℂ) := ((α₂.subpath 0 s₂).cast α₂.source.symm hs₂w.symm).symm
  let β_arch : Path (x₁ : ℂ) (x₂ : ℂ) := β₁.trans β₂
  have harch_sub : range β_arch ⊆ (γ₁ ∪ γ₂) ∩ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹} := by
    rw [Path.trans_range, ← closure_upperHalfPlaneStrip hn]
    rintro z (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · have hm : β₁ u ∈ range α₁ := mem_range_self (Icc.convexComb 0 s₁ u)
      exact ⟨Or.inl (hs₁ hm), hc₁ hm⟩
    · have hm : β₂ u ∈ range α₂ := mem_range_self (Icc.convexComb 0 s₂ (unitInterval.symm u))
      exact ⟨Or.inr (hs₂ hm), hc₂ hm⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_re_mem_Icc_of_isCompact
    ((isCompact_range β_arch.continuous).union hγb'.isCompact) x₁ x₂
  have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  obtain ⟨t, ⟨u, hu⟩ | harch | ⟨u, hu⟩⟩ := exists_crossing_with_extended_path hA
    ((hx₁b.trans hbx₂).le.trans hB) (hA.trans (hx₁b.trans hbx₂).le) hB
    ⟨le_rfl, hinv_nonneg⟩ hinv_nonneg (by simp) β_arch
    (fun s ↦ ⟨hAB _ (Or.inl (mem_range_self s)), (harch_sub (mem_range_self s)).2⟩) αb
    (fun t ↦ by
      have hm : αb t ∈ arcInitialSubarc hγb hn hneb := hrange_b ▸ mem_range_self t
      exact ⟨hAB _ (Or.inr hm), hstrip_b hm⟩)
    (by simp) (im_arcFirstHitPoint hγb hn hneb)
  · exact hx₁b.not_ge (mem_Icc_of_mem_arc_of_eq_horizontalSegmentPath_zero hγb' hA
      (hrange_b ▸ mem_range_self t) hu).2
  · exact hdj.le_bot ⟨arcInitialSubarc_subset hγb hn hneb (hrange_b ▸ mem_range_self t),
      (harch_sub harch).1⟩
  · exact hbx₂.not_ge (mem_Icc_of_mem_arc_of_eq_horizontalSegmentPath_zero hγb' hB
      (hrange_b ▸ mem_range_self t) hu).1

/-! ### 2. Real-line countable boundary and bilateral accumulation helpers -/

private lemma countable_of_lt_disjoint_Ioo {E : Set ℝ} (l r : ℝ → ℝ)
    (hlr : ∀ z ∈ E, l z < r z)
    (hdj : ∀ z₁ ∈ E, ∀ z₂ ∈ E, z₁ < z₂ → Disjoint (Ioo (l z₁) (r z₁)) (Ioo (l z₂) (r z₂))) :
    E.Countable := by
  have hpd : PairwiseDisjoint E (fun z ↦ Ioo (l z) (r z)) := fun z₁ hz₁ z₂ hz₂ hne ↦
    hne.lt_or_gt.elim (hdj z₁ hz₁ z₂ hz₂) fun hgt ↦ (hdj z₂ hz₂ z₁ hz₁ hgt).symm
  exact hpd.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo) fun z hz ↦ nonempty_Ioo.mpr (hlr z hz)

/-- For any family of nondegenerate closed intervals `Icc (a i) (b i)` (`a i < b i` for
`i ∈ s`) in `ℝ`, `(⋃ i ∈ s, Icc (a i) (b i)) \ interior (⋃ i ∈ s, Icc (a i) (b i))` is countable. -/
theorem countable_sdiff_interior_biUnion_Icc {ι : Type*} {s : Set ι} {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i < b i) :
    ((⋃ i ∈ s, Icc (a i) (b i)) \ interior (⋃ i ∈ s, Icc (a i) (b i))).Countable := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, _⟩
  · simp
  have : Nonempty ι := ⟨i₀⟩
  set W : Set ℝ := ⋃ i ∈ s, Icc (a i) (b i)
  have hIoo_sub_int {i : ι} (hi : i ∈ s) : Ioo (a i) (b i) ⊆ interior W :=
    isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans (subset_biUnion_of_mem (u := fun j ↦ Icc (a j) (b j)) hi))
  set S_left : Set ℝ := {z ∈ W \ interior W | ∃ i ∈ s, z = a i}
  set S_right : Set ℝ := {z ∈ W \ interior W | ∃ i ∈ s, z = b i}
  have hcov : W \ interior W ⊆ S_left ∪ S_right := by
    rintro z ⟨hzW, hz_not_int⟩
    obtain ⟨i, hi, haz, hzb⟩ := mem_iUnion₂.mp hzW
    rcases eq_or_lt_of_le haz with rfl | hlt_a
    · exact Or.inl ⟨⟨hzW, hz_not_int⟩, i, hi, rfl⟩
    · rcases eq_or_lt_of_le hzb with rfl | hlt_b
      · exact Or.inr ⟨⟨hzW, hz_not_int⟩, i, hi, rfl⟩
      · exact (hz_not_int (hIoo_sub_int hi ⟨hlt_a, hlt_b⟩)).elim
  have hleft_cnt : S_left.Countable := by
    choose! idx hidx_s hidx_eq using fun z (hz : z ∈ S_left) ↦ hz.2
    refine countable_of_lt_disjoint_Ioo id (fun z ↦ b (idx z))
      (fun z hz ↦ (hidx_eq z hz).trans_lt (hab (idx z) (hidx_s z hz)))
      fun z₁ hz₁ z₂ hz₂ hlt ↦ disjoint_left.mpr fun u hu₁ hu₂ ↦ hz₂.1.2 ?_
    exact hIoo_sub_int (hidx_s z₁ hz₁) ⟨(hidx_eq z₁ hz₁).symm.trans_lt hlt, hu₂.1.trans hu₁.2⟩
  have hright_cnt : S_right.Countable := by
    choose! idx hidx_s hidx_eq using fun z (hz : z ∈ S_right) ↦ hz.2
    refine countable_of_lt_disjoint_Ioo (fun z ↦ a (idx z)) id
      (fun z hz ↦ (hab (idx z) (hidx_s z hz)).trans_eq (hidx_eq z hz).symm)
      fun z₁ hz₁ z₂ hz₂ hlt ↦ disjoint_left.mpr fun u hu₁ hu₂ ↦ hz₁.1.2 ?_
    exact hIoo_sub_int (hidx_s z₂ hz₂) ⟨hu₂.1.trans hu₁.2, hlt.trans_eq (hidx_eq z₂ hz₂)⟩
  exact (hleft_cnt.union hright_cnt).mono hcov

/-- For every subset `S ⊆ ℝ`, `bilateralAcc S` is a `Gδ` set. -/
theorem isGδ_bilateralAcc (S : Set ℝ) : IsGδ (bilateralAcc S) := by
  have heq : bilateralAcc S =
      (⋂ n : ℕ, ⋃ s ∈ S, Ioo s (s + (n + 1 : ℝ)⁻¹)) ∩
        (⋂ n : ℕ, ⋃ s ∈ S, Ioo (s - (n + 1 : ℝ)⁻¹) s) := by
    ext z
    simp only [mem_bilateralAcc_iff, mem_inter_iff, mem_iInter, mem_iUnion, mem_Ioo, exists_prop]
    refine and_congr ⟨fun h n ↦ ?_, fun h δ hδ ↦ ?_⟩ ⟨fun h n ↦ ?_, fun h δ hδ ↦ ?_⟩
    · obtain ⟨s, ⟨h₁, h₂⟩, hsS⟩ := h (n + 1 : ℝ)⁻¹ (by positivity)
      exact ⟨s, hsS, h₂, by linarith⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have hn' : (n + 1 : ℝ)⁻¹ < δ := by simpa [one_div] using hn
      obtain ⟨s, hsS, h₁, h₂⟩ := h n
      exact ⟨s, ⟨by linarith, h₁⟩, hsS⟩
    · obtain ⟨s, ⟨h₁, h₂⟩, hsS⟩ := h (n + 1 : ℝ)⁻¹ (by positivity)
      exact ⟨s, hsS, by linarith, h₁⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have hn' : (n + 1 : ℝ)⁻¹ < δ := by simpa [one_div] using hn
      obtain ⟨s, hsS, h₁, h₂⟩ := h n
      exact ⟨s, ⟨h₂, by linarith⟩, hsS⟩
  rw [heq]
  exact (IsGδ.iInter_of_isOpen fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_Ioo).inter
    (IsGδ.iInter_of_isOpen fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_Ioo)

/-- For every subset `S ⊆ ℝ`, `closure S \ bilateralAcc S` is countable. -/
theorem countable_closure_sdiff_bilateralAcc (S : Set ℝ) :
    (closure S \ bilateralAcc S).Countable := by
  set E_left : Set ℝ := {z ∈ closure S | ∃ δ > 0, Ioo (z - δ) z ∩ S = ∅}
  set E_right : Set ℝ := {z ∈ closure S | ∃ δ > 0, Ioo z (z + δ) ∩ S = ∅}
  have hcov : closure S \ bilateralAcc S ⊆ E_left ∪ E_right := by
    rintro z ⟨hz_cl, hz_not⟩
    rw [mem_bilateralAcc_iff, not_and_or] at hz_not
    rcases hz_not with hnot_l | hnot_r
    · push Not at hnot_l
      obtain ⟨δ, hδ, hempty⟩ := hnot_l
      exact Or.inl ⟨hz_cl, δ, hδ, hempty⟩
    · push Not at hnot_r
      obtain ⟨δ, hδ, hempty⟩ := hnot_r
      exact Or.inr ⟨hz_cl, δ, hδ, hempty⟩
  have hleft_cnt : E_left.Countable := by
    choose! δ hδ_pos hδ_emp using fun z (hz : z ∈ E_left) ↦ hz.2
    refine countable_of_lt_disjoint_Ioo (fun z ↦ z - δ z) (fun z ↦ z)
      (fun z hz ↦ by linarith [hδ_pos z hz])
      fun z₁ hz₁ z₂ hz₂ hlt ↦ disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have hne_inter := mem_closure_iff.mp hz₁.1 _ isOpen_Ioo ⟨hu₂.1.trans hu₁.2, hlt⟩
    exact (hδ_emp z₂ hz₂ ▸ hne_inter).ne_empty rfl
  have hright_cnt : E_right.Countable := by
    choose! δ hδ_pos hδ_emp using fun z (hz : z ∈ E_right) ↦ hz.2
    refine countable_of_lt_disjoint_Ioo (fun z ↦ z) (fun z ↦ z + δ z)
      (fun z hz ↦ by linarith [hδ_pos z hz])
      fun z₁ hz₁ z₂ hz₂ hlt ↦ disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have hne_inter := mem_closure_iff.mp hz₂.1 _ isOpen_Ioo ⟨hlt, hu₂.1.trans hu₁.2⟩
    exact (hδ_emp z₁ hz₁ ▸ hne_inter).ne_empty rfl
  exact (hleft_cnt.union hright_cnt).mono hcov

end Papers.arxiv_2101_12580

end
