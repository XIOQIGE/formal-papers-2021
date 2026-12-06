module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.CompleteGraphs
public import Papers.arxiv_2107_09025.Cycles
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-Diameter Under Binary Graph Operations

Section 10 (`\label{section: sd binary operations}`, `main.tex:1036-1392`) of Rupert Li,
*"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`):
`two_le_sumDiameter_of_no_isolated`, `max_le_two_mul_sumDiameter_sub_one` (Lemma 10.1),
`sumDiameter_sum_le_mul` (Theorem 10.2), `spum_sum_le_mul_of_sumNumber_eq` (Remark 10.3),
`translation_labeling` (Lemma 10.4), `exists_separated_sumLabeling_le` (Lemma 10.5),
`sumDiameter_sum_le_linear` (Theorem 10.6), `sumDiameter_cycleGraph_sum_tight` (Remark 10.7),
`theorem10_8_paper_construction_not_isolated` and `sumDiameter_addIsolated_le` (Theorem 10.8),
`addIsolated_upper_bound_le_five_mul` (Remark 10.9), `addVertex` and
`sumDiameter_addVertex_le` (Theorem 10.10), `sumDiameter_cone_le` (Remark 10.11),
`sumDiameter_completeJoin_le` (Theorem 10.12), and `sumDiameter_completeJoin_top` /
`completeJoin_upper_bound_le_nineteen_halves` (Remark 10.13).

Source discrepancies: In the proof of Theorem 10.8 (`main.tex:1240-1248`), appending
`[4 * sd(G) - 2, 4 * sd(G) + k - 4]` to an unshifted optimal `L` fails when `1 ∈ L` and `k ≥ 3`
(`theorem10_8_paper_construction_not_isolated`); translating `L` first proves the bound.
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Lower Bounds Under Non-Isolation and Labeling Iso Builders -/

private lemma exists_adj_of_not_isIsolated {V : Type*} {G : SimpleGraph V} {v : V}
    (h : ¬ G.IsIsolated v) : ∃ w : V, G.Adj v w := by
  change ¬ ∀ w : V, ¬ G.Adj v w at h; push Not at h; exact h
/-- Every finite nonempty simple graph without isolated vertices has at least `2` vertices. -/
lemma two_le_card_of_no_isolated {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) : 2 ≤ Fintype.card V :=
  let ⟨v⟩ := ‹Nonempty V›; let ⟨w, hadj⟩ := exists_adj_of_not_isIsolated (hno v)
  Fintype.one_lt_card_iff.mpr ⟨v, w, G.ne_of_adj hadj⟩
/-- Every finite nonempty simple graph without isolated vertices has `2 ≤ sumDiameter G`. -/
lemma two_le_sumDiameter_of_no_isolated {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) : 2 ≤ sumDiameter G := by
  classical
  cases nonempty_fintype V; obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have := two_le_card_of_no_isolated hno; have := minDegree_pos_of_no_isolated G hno
  have : G.maxDegree < Fintype.card V := hv ▸ G.degree_lt_card_verts v
  have := sumDiameter_ge_degree_bound G hno; omega

/-- Constructs `addIsolated G (L \ univ.image f).card ≃g inducedSumGraph L` from an injective
vertex map `f : V → ℤ` in `L` whose complement `L \ univ.image f` consists of isolated labels. -/
noncomputable def isoOfVertexMap {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Finset ℤ)
    (f : V → ℤ) (hf_inj : Function.Injective f) (hf_mem : ∀ v : V, f v ∈ L)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ f u + f v ∈ L))
    (hiso : ∀ z ∈ L \ univ.image f, ∀ y ∈ L, z ≠ y → z + y ∉ L) :
    addIsolated G (L \ univ.image f).card ≃g inducedSumGraph L where
  toEquiv := by
    let eqI := (L \ univ.image f).equivFin
    let g : V ⊕ Fin (L \ univ.image f).card → L := Sum.elim (fun v ↦ ⟨f v, hf_mem v⟩)
      (fun j ↦ ⟨(eqI.symm j).1, sdiff_subset (eqI.symm j).2⟩)
    refine Equiv.ofBijective g ⟨?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rintro (u | j₁) (v | j₂) hEq
      · exact congrArg Sum.inl (hf_inj (congrArg (Subtype.val : L → ℤ) hEq))
      · exact absurd (congrArg (Subtype.val : L → ℤ) hEq ▸ mem_image_of_mem f (mem_univ u))
          (mem_sdiff.mp (eqI.symm j₂).2).2
      · exact absurd ((congrArg (Subtype.val : L → ℤ) hEq).symm ▸ mem_image_of_mem f (mem_univ v))
          (mem_sdiff.mp (eqI.symm j₁).2).2
      · exact congrArg Sum.inr (eqI.symm.injective
          (Subtype.ext (congrArg (Subtype.val : L → ℤ) hEq)))
    · by_cases hyV : y ∈ univ.image f
      · obtain ⟨v, _, rfl⟩ := mem_image.mp hyV; exact ⟨Sum.inl v, rfl⟩
      · exact ⟨Sum.inr (eqI ⟨y, mem_sdiff.mpr ⟨hy, hyV⟩⟩), Subtype.ext (by simp [g])⟩
  map_rel_iff' := by
    let eqI := (L \ univ.image f).equivFin; rintro (u | j₁) (v | j₂) <;> rw [inducedSumGraph_adj]
    · rw [addIsolated_adj_inl_inl]; change (f u ≠ f v ∧ f u + f v ∈ L) ↔ G.Adj u v
      by_cases huv : u = v; · subst huv; simp
      exact ⟨fun ⟨_, hm⟩ ↦ (hadj u v huv).mpr hm, fun ha ↦ ⟨hf_inj.ne huv, (hadj u v huv).mp ha⟩⟩
    · exact iff_of_false (fun ⟨hne, hm⟩ ↦ hiso (eqI.symm j₂).1 (eqI.symm j₂).2 (f u) (hf_mem u)
        (Ne.symm hne) (add_comm (f u) (eqI.symm j₂).1 ▸ hm)) addIsolated_adj_inl_inr
    · exact iff_of_false (fun ⟨hne, hm⟩ ↦ hiso (eqI.symm j₁).1 (eqI.symm j₁).2 (f v) (hf_mem v)
        hne hm) addIsolated_adj_inr_inl
    · exact iff_of_false (fun ⟨hne, hm⟩ ↦ hiso (eqI.symm j₁).1 (eqI.symm j₁).2 (eqI.symm j₂).1
        (sdiff_subset (eqI.symm j₂).2) hne hm) addIsolated_adj_inr_inr
private lemma sumDiameter_le_of_vertexUnion {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (f : V → ℤ) (R : Finset ℤ) {a b : ℤ} (ha : 1 ≤ a) (hf_inj : Function.Injective f)
    (hbd : ∀ z ∈ univ.image f ∪ R, a ≤ z ∧ z ≤ b)
    (hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ f u + f v ∈ univ.image f ∪ R))
    (hiso : ∀ z ∈ R, ∀ y ∈ univ.image f ∪ R, z ≠ y → z + y ∉ univ.image f ∪ R) :
    (sumDiameter G : ℤ) ≤ b - a := by
  let L := univ.image f ∪ R
  have hf_mem : ∀ v : V, f v ∈ L := fun v ↦ mem_union_left _ (mem_image_of_mem f (mem_univ v))
  let e := isoOfVertexMap G L f hf_inj hf_mem hadj fun z hz ↦
    hiso z ((mem_union.mp (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2)
  obtain ⟨v₀⟩ := ‹Nonempty V›; have hrng := labelRange_le_of_subset_Icc ⟨f v₀, hf_mem v₀⟩ hbd
  have hle := sumDiameter_le_of_labeling ⟨fun z hz ↦ by have := (hbd z hz).1; omega, _, ⟨e⟩⟩; omega
private def addIsolatedAssocIso {V : Type*} (G : SimpleGraph V) (k m : ℕ) :
    addIsolated (addIsolated G k) m ≃g addIsolated G (k + m) where
  toEquiv := (Equiv.sumAssoc V (Fin k) (Fin m)).trans (Equiv.sumCongr (.refl V) finSumFinEquiv)
  map_rel_iff' := by rintro ((u | i₁) | j₁) ((v | i₂) | j₂) <;> simp [addIsolated_def]

/-! ### 2. Lemma 10.1: Upper Bound on Maximum and Minimum Labels -/

private lemma min_and_max_le_of_min_mem_vertexLabels {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) (hL : L.Nonempty)
    (hmin : L.min' hL ∈ vertexLabels e) :
    L.min' hL ≤ (labelRange L : ℤ) - 1 ∧ L.max' hL ≤ 2 * (labelRange L : ℤ) - 1 := by
  obtain ⟨v₁, hv₁⟩ := (mem_vertexLabels_iff e (L.min' hL)).mp hmin
  obtain ⟨v₂, hadj⟩ := exists_adj_of_not_isIsolated (hno v₁)
  have hadjL := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj)
  rw [inducedSumGraph_adj, hv₁] at hadjL; have := L.min'_le _ (e (Sum.inl v₂)).2
  have := L.le_max' _ hadjL.2; have := hadjL.1; have := intCast_labelRange hL; constructor <;> omega
/-- Optimal sum-diameter labelings satisfy `min L ≤ sumDiameter G - 1`. -/
lemma min_le_sumDiameter_sub_one {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G)
    (hL : L.Nonempty) : L.min' hL ≤ (sumDiameter G : ℤ) - 1 := by
  classical
  cases nonempty_fintype V; obtain ⟨v⟩ := ‹Nonempty V›
  have hmin_eq := min_label_eq_min_vertexLabel hp e fun _ hL' ↦ hr ▸ sumDiameter_le_of_labeling hL'
  have hS : (vertexLabels e).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ v)⟩
  have := (min_and_max_le_of_min_mem_vertexLabels hno e hL (hmin_eq ▸ min'_mem _ hS)).1; omega
/-- Optimal sum-diameter labelings satisfy `max L ≤ 2 * sumDiameter G - 1`. -/
theorem max_le_two_mul_sumDiameter_sub_one {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G)
    (hL : L.Nonempty) : L.max' hL ≤ 2 * (sumDiameter G : ℤ) - 1 := by
  have := min_le_sumDiameter_sub_one hno hp e hr hL; have := intCast_labelRange hL; omega

/-! ### 3. Disjoint Union via Scaling (Theorem 10.2 and Remark 10.3) -/

private def sumAddIsolatedCongrIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {k₁ k₂ : ℕ}
    (e₁ : addIsolated G₁ k₁ ≃g H₁) (e₂ : addIsolated G₂ k₂ ≃g H₂) :
    addIsolated (G₁ ⊕g G₂) (k₁ + k₂) ≃g H₁ ⊕g H₂ where
  toEquiv := ((Equiv.sumCongr (.refl _) finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm V₁ V₂ (Fin k₁) (Fin k₂))).trans (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)
  map_rel_iff' {x y} := by
    rcases x with (u₁ | u₂) | j₁ <;> rcases y with (v₁ | v₂) | j₂
    · simp [addIsolated_def, e₁.map_adj_iff]
    · simp [addIsolated_def]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₂ <;> simp [addIsolated_def, e₁.map_adj_iff]
    · simp [addIsolated_def]
    · simp [addIsolated_def, e₂.map_adj_iff]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₂ <;> simp [addIsolated_def, e₂.map_adj_iff]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₁ <;> simp [addIsolated_def, e₁.map_adj_iff]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₁ <;> simp [addIsolated_def, e₂.map_adj_iff]
    · (obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₁ <;>
        obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j₂) <;>
        [simp [addIsolated_def, e₁.map_adj_iff]; simp [addIsolated_def];
          simp [addIsolated_def]; simp [addIsolated_def, e₂.map_adj_iff]]
private lemma isSumLabelingWith_sum_of_scale {V₁ V₂ : Type*} [G₁_ne : Nonempty V₁]
    [G₂_ne : Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    {L₁ L₂ : Finset ℤ} {M₁ M₂ : ℤ} (hp₁ : IsPositiveLabels L₁) (hp₂ : IsPositiveLabels L₂)
    (e₁ : addIsolated G₁ k₁ ≃g inducedSumGraph L₁) (e₂ : addIsolated G₂ k₂ ≃g inducedSumGraph L₂)
    (hM₁ : ∀ x ∈ L₁, x ≤ M₁) (hM₂ : ∀ y ∈ L₂, y ≤ M₂) :
    IsSumLabelingWith (G₁ ⊕g G₂) (k₁ + k₂) (L₁ ∪ L₂.image ((2 * M₁) * ·)) ∧
      (labelRange (L₁ ∪ L₂.image ((2 * M₁) * ·)) : ℤ) ≤ 2 * M₁ * M₂ - 1 := by
  have hL₁ : L₁.Nonempty := let ⟨v⟩ := G₁_ne; ⟨_, (e₁ (.inl v)).2⟩
  have hL₂ : L₂.Nonempty := let ⟨v⟩ := G₂_ne; ⟨_, (e₂ (.inl v)).2⟩
  let c := 2 * M₁; let L₂' := L₂.image (c * ·); let L := L₁ ∪ L₂'
  have hc_pos : 0 < c := by
    have := hp₁ _ hL₁.choose_spec; have := hM₁ _ hL₁.choose_spec; dsimp [c]; omega
  have hL₁_bd : ∀ x ∈ L₁, 1 ≤ x ∧ x ≤ M₁ := fun x hx ↦ ⟨hp₁ x hx, hM₁ x hx⟩
  have hL₂'_bd : ∀ y ∈ L₂', c ≤ y ∧ y ≤ c * M₂ := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact ⟨by have := hp₂ z hz; nlinarith, mul_le_mul_of_nonneg_left (hM₂ z hz) hc_pos.le⟩
  have hdisj : ∀ x ∈ L₁, ∀ y ∈ L₂', x ≠ y := fun x hx y hy ↦ by
    have := (hL₁_bd x hx).2; have := (hL₂'_bd y hy).1; dsimp [c] at *; omega
  let gFun : L₁ ⊕ L₂' → L :=
    Sum.elim (fun x ↦ ⟨x.1, mem_union_left _ x.2⟩) (fun y ↦ ⟨y.1, mem_union_right _ y.2⟩)
  have hg_bij : Function.Bijective gFun := ⟨by
    rintro (x₁ | y₁) (x₂ | y₂) hEq <;>
      [exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : L → ℤ) hEq));
        exact absurd (congrArg (Subtype.val : L → ℤ) hEq) (hdisj x₁.1 x₁.2 y₂.1 y₂.2);
        exact absurd (congrArg (Subtype.val : L → ℤ) hEq).symm (hdisj x₂.1 x₂.2 y₁.1 y₁.2);
        exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : L → ℤ) hEq))],
    fun ⟨w, hw⟩ ↦ (mem_union.mp hw).elim (fun h ↦ ⟨.inl ⟨w, h⟩, rfl⟩) fun h ↦ ⟨.inr ⟨w, h⟩, rfl⟩⟩
  have hno_cross : ∀ (x : L₁) (y : L₂'), x.1 + y.1 ∉ L := fun x y hm ↦ by
    obtain ⟨w, _, hwEq⟩ := mem_image.mp y.2; rcases mem_union.mp hm with h | h
    · have := (hL₁_bd _ h).2; have := hp₁ _ x.2; have := (hL₂'_bd _ y.2).1; dsimp [c] at *; omega
    · obtain ⟨z, _, hzEq⟩ := mem_image.mp h; have := hL₁_bd _ x.2
      have : 1 ≤ z - w := by nlinarith
      have : c ≤ c * (z - w) := by nlinarith
      dsimp [c] at *; linarith
  let sumIso : inducedSumGraph L₁ ⊕g inducedSumGraph L₂' ≃g inducedSumGraph L :=
    { toEquiv := Equiv.ofBijective gFun hg_bij
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂) <;> rw [inducedSumGraph_adj]
        · rw [SimpleGraph.sum_adj_inl, inducedSumGraph_adj]; refine and_congr_right fun _ ↦
            ⟨fun hm ↦ (mem_union.mp hm).elim id fun h ↦ ?_, mem_union_left _⟩
          have := (hL₁_bd _ x₁.2).2; have := (hL₁_bd _ x₂.2).2; have := (hL₂'_bd _ h).1
          dsimp [gFun, c] at *; omega
        · exact iff_of_false (fun ⟨_, hm⟩ ↦ hno_cross _ _ hm) (SimpleGraph.not_adj_sum_inl_inr _ _)
        · exact iff_of_false (fun ⟨_, hm⟩ ↦ hno_cross x₂ y₁ (add_comm x₂.1 y₁.1 ▸ hm))
            (by simp [SimpleGraph.sum_adj])
        · rw [SimpleGraph.sum_adj_inr, inducedSumGraph_adj]; refine and_congr_right fun _ ↦
            ⟨fun hm ↦ (mem_union.mp hm).elim (fun h ↦ ?_) id, mem_union_right _⟩
          have := (hL₁_bd _ h).2; have := (hL₂'_bd _ y₁.2).1; have := (hL₂'_bd _ y₂.2).1
          dsimp [gFun, c] at *; omega }
  obtain ⟨e₂'⟩ := inducedSumGraph_image_mul_iso (L := L₂) hc_pos.ne'
  have hpL : IsPositiveLabels L := fun x hx ↦
    (mem_union.mp hx).elim (hp₁ x) fun h ↦ by have := (hL₂'_bd x h).1; omega
  have hb := labelRange_le_of_subset_Icc (hL₁.mono subset_union_left) (a := 1) (b := c * M₂)
    fun x hx ↦ (mem_union.mp hx).elim (fun h ↦ ⟨(hL₁_bd x h).1, (hL₁_bd x h).2.trans
      (by have := hp₂ _ hL₂.choose_spec; have := hM₂ _ hL₂.choose_spec; dsimp [c]; nlinarith)⟩)
      fun h ↦ ⟨by have := (hL₂'_bd x h).1; omega, (hL₂'_bd x h).2⟩
  exact ⟨⟨hpL, ⟨(sumAddIsolatedCongrIso e₁ (e₂.trans e₂')).trans sumIso⟩⟩,
    by dsimp [c] at hb; linarith⟩
private lemma nat_le_mul_bound {d r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (h : (d : ℤ) ≤ 2 * (2 * (r₁ : ℤ) - 1) * (2 * (r₂ : ℤ) - 1) - 1) :
    d ≤ 2 * (2 * r₁ - 1) * (2 * r₂ - 1) - 1 := by
  have h12 : 1 ≤ 2 * r₁ - 1 ∧ 1 ≤ 2 * r₂ - 1 := by omega
  have h3 : 1 ≤ 2 * (2 * r₁ - 1) * (2 * r₂ - 1) := by nlinarith [h12.1, h12.2]
  zify [show 1 ≤ 2 * r₁ by omega, show 1 ≤ 2 * r₂ by omega, h3]; linarith
/-- Multiplicative scaling upper bound on `sumDiameter (G₁ ⊕g G₂)`. -/
theorem sumDiameter_sum_le_mul {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hno₁ : ∀ v, ¬ G₁.IsIsolated v)
    (hno₂ : ∀ v, ¬ G₂.IsIsolated v) :
    sumDiameter (G₁ ⊕g G₂) ≤ 2 * (2 * sumDiameter G₁ - 1) * (2 * sumDiameter G₂ - 1) - 1 := by
  obtain ⟨L₁, ⟨hp₁, k₁, ⟨e₁⟩⟩, hr₁⟩ := exists_sumDiameter_labeling G₁
  obtain ⟨L₂, ⟨hp₂, k₂, ⟨e₂⟩⟩, hr₂⟩ := exists_sumDiameter_labeling G₂
  obtain ⟨⟨hp, ⟨e⟩⟩, hrng⟩ := isSumLabelingWith_sum_of_scale hp₁ hp₂ e₁ e₂
    (fun x hx ↦ (L₁.le_max' x hx).trans
      (max_le_two_mul_sumDiameter_sub_one hno₁ hp₁ e₁ hr₁ ⟨x, hx⟩))
    (fun y hy ↦ (L₂.le_max' y hy).trans
      (max_le_two_mul_sumDiameter_sub_one hno₂ hp₂ e₂ hr₂ ⟨y, hy⟩))
  exact nat_le_mul_bound (two_le_sumDiameter_of_no_isolated hno₁)
    (two_le_sumDiameter_of_no_isolated hno₂)
    ((Nat.cast_le.mpr (sumDiameter_le_of_labeling ⟨hp, k₁ + k₂, ⟨e⟩⟩)).trans hrng)
/-- Subadditivity `sumNumber (G₁ ⊕g G₂) ≤ sumNumber G₁ + sumNumber G₂` on finite nonempty graphs. -/
lemma sumNumber_sum_le_add {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    sumNumber (G₁ ⊕g G₂) ≤ sumNumber G₁ + sumNumber G₂ := by
  obtain ⟨L₁, ⟨hp₁, ⟨e₁⟩⟩, _⟩ := exists_spum_labeling G₁
  obtain ⟨L₂, ⟨hp₂, ⟨e₂⟩⟩, _⟩ := exists_spum_labeling G₂
  have hL₁ : L₁.Nonempty := let ⟨v⟩ := ‹Nonempty V₁›; ⟨_, (e₁ (.inl v)).2⟩
  have hL₂ : L₂.Nonempty := let ⟨v⟩ := ‹Nonempty V₂›; ⟨_, (e₂ (.inl v)).2⟩
  exact sumNumber_le_of_isSumLabelingWith (isSumLabelingWith_sum_of_scale
    (M₁ := L₁.max' hL₁) (M₂ := L₂.max' hL₂) hp₁ hp₂ e₁ e₂ (L₁.le_max' ·) (L₂.le_max' ·)).1
private lemma max_le_two_mul_spum_sub_one {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W}
    (hnoH : ∀ w : W, ¬ H.IsIsolated w) {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated H (sumNumber H) ≃g inducedSumGraph L) (hr : labelRange L = spum H)
    (hL : L.Nonempty) : L.max' hL ≤ 2 * (spum H : ℤ) - 1 := by
  classical
  cases nonempty_fintype W; obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨hp', k', hk', e', _⟩ := filter_ge_min_vertexLabel hp e
  have hS : (vertexLabels e).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ w)⟩
  let L' := L.filter ((vertexLabels e).min' hS ≤ ·)
  have hk_eq : k' = sumNumber H := le_antisymm hk' (sumNumber_le_of_isSumLabelingWith ⟨hp', ⟨e'⟩⟩)
  have hL' : L'.Nonempty := ⟨_, mem_filter.mpr ⟨vertexLabels_subset e (min'_mem _ hS), le_rfl⟩⟩
  have hrng_eq : labelRange L = labelRange L' := le_antisymm
    (hr ▸ spum_le_of_labeling ⟨hp', hk_eq ▸ ⟨e'⟩⟩) (labelRange_mono hL' (filter_subset _ _))
  have hmin_eq : L.min' hL = (vertexLabels e).min' hS := by
    by_contra hne; have := lt_of_le_of_ne (L.min'_le _ (vertexLabels_subset e (min'_mem _ hS))) hne
    have := L'.max'_le hL' (L.max' hL) fun x hx ↦ L.le_max' x (filter_subset _ _ hx)
    have := le_min' L' hL' _ fun x hx ↦ (mem_filter.mp hx).2
    zify at hrng_eq; rw [intCast_labelRange hL, intCast_labelRange hL'] at hrng_eq; linarith
  have := (min_and_max_le_of_min_mem_vertexLabels hnoH e hL (hmin_eq ▸ min'_mem _ hS)).2; omega
/-- Conditional `spum` upper bound when `sumNumber (G₁ ⊕g G₂) = sumNumber G₁ + sumNumber G₂`. -/
theorem spum_sum_le_mul_of_sumNumber_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hno₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (hno₂ : ∀ v : V₂, ¬ G₂.IsIsolated v)
    (hσ : sumNumber (G₁ ⊕g G₂) = sumNumber G₁ + sumNumber G₂) :
    spum (G₁ ⊕g G₂) ≤ 2 * (2 * spum G₁ - 1) * (2 * spum G₂ - 1) - 1 := by
  obtain ⟨L₁, ⟨hp₁, ⟨e₁⟩⟩, hr₁⟩ := exists_spum_labeling G₁
  obtain ⟨L₂, ⟨hp₂, ⟨e₂⟩⟩, hr₂⟩ := exists_spum_labeling G₂
  obtain ⟨hLab, hrng⟩ := isSumLabelingWith_sum_of_scale hp₁ hp₂ e₁ e₂
    (fun x hx ↦ (L₁.le_max' x hx).trans (max_le_two_mul_spum_sub_one hno₁ hp₁ e₁ hr₁ ⟨x, hx⟩))
    (fun y hy ↦ (L₂.le_max' y hy).trans (max_le_two_mul_spum_sub_one hno₂ hp₂ e₂ hr₂ ⟨y, hy⟩))
  rw [← hσ] at hLab
  exact nat_le_mul_bound ((two_le_sumDiameter_of_no_isolated hno₁).trans (sumDiameter_le_spum G₁))
    ((two_le_sumDiameter_of_no_isolated hno₂).trans (sumDiameter_le_spum G₂))
    ((Nat.cast_le.mpr (spum_le_of_labeling hLab)).trans hrng)
/-! ### 4. Translation Lemma, Separated Labelings, and Two-Block Constructions -/
private lemma optimal_shift_core {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G)
    (hL : L.Nonempty) :
    let T := L.filter (fun c ↦ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ a + b = c)
    (∀ s ∈ vertexLabels e, L.min' hL ≤ s ∧ s ≤ L.min' hL + sumDiameter G - 1) ∧
      (∀ t ∈ T, 2 * L.min' hL + 1 ≤ t ∧ t ≤ L.min' hL + sumDiameter G) ∧
      (∀ (x : ℤ) (u v : V), G.Adj u v ↔ u ≠ v ∧
        ((e (.inl u)).1 + x) + ((e (.inl v)).1 + x) ∈ T.image (· + 2 * x)) := by
  intro T; have hmaxL : L.max' hL = L.min' hL + sumDiameter G := by
    have := intCast_labelRange hL; omega
  refine ⟨fun s hs ↦ ⟨L.min'_le s (vertexLabels_subset e hs), ?_⟩, fun t ht ↦ ?_, fun x u v ↦ ?_⟩
  · have := L.le_max' s (vertexLabels_subset e hs); have hne : s ≠ L.max' hL := fun hEq ↦ by
      obtain ⟨v, hv⟩ := (mem_vertexLabels_iff e (L.max' hL)).mp (hEq ▸ hs)
      obtain ⟨w, hadj⟩ := exists_adj_of_not_isIsolated (hno v)
      exact isIsolated_max_inducedSumGraph hL hp (e (.inl w))
        ((Subtype.ext hv : e (.inl v) = ⟨L.max' hL, L.max'_mem hL⟩) ▸
          e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj))
    omega
  · obtain ⟨htL, a, haL, b, hbL, _, rfl⟩ := mem_filter.mp ht
    have := L.min'_le a haL; have := L.min'_le b hbL; have := L.le_max' (a + b) htL; omega
  · rw [← addIsolated_adj_inl_inl (k := k), ← e.map_adj_iff, inducedSumGraph_adj]
    refine ⟨fun ⟨hne, hs⟩ ↦ ⟨fun h ↦ hne (congrArg (fun w ↦ (e (.inl w)).1) h),
      (by ring : ((e (.inl u)).1 + x) + ((e (.inl v)).1 + x) =
        ((e (.inl u)).1 + (e (.inl v)).1) + 2 * x) ▸ mem_image_of_mem (· + 2 * x)
          (mem_filter.mpr ⟨hs, _, (e (.inl u)).2, _, (e (.inl v)).2, hne, rfl⟩)⟩,
      fun ⟨huv, hm⟩ ↦ ⟨fun h ↦ huv (Sum.inl.inj (e.injective (Subtype.ext h))), ?_⟩⟩
    obtain ⟨t, ht, htEq⟩ := mem_image.mp hm
    exact (by omega : (e (.inl u)).1 + (e (.inl v)).1 = t) ▸ (mem_filter.mp ht).1
/-- Translation construction separating `S + x` from `T + 2 * x` when `sd G - 1 - min L ≤ x`. -/
theorem translation_labeling {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G)
    (hL : L.Nonempty) {x : ℤ} (hx : (sumDiameter G : ℤ) - 1 - L.min' hL ≤ x) :
    let S := vertexLabels e; let T := L.filter (fun c ↦ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ a + b = c)
    let L' := S.image (· + x) ∪ T.image (· + 2 * x)
    IsPositiveLabels L' ∧ Disjoint (S.image (· + x)) (T.image (· + 2 * x)) ∧
      (∃ e' : addIsolated G (T.image (· + 2 * x)).card ≃g inducedSumGraph L',
        vertexLabels e' = S.image (· + x)) ∧
      (∀ a ∈ L', ∀ b ∈ L', a ≠ b → ∀ hsum : a + b ∈ L',
        (inducedSumGraph L').IsIsolated ⟨a + b, hsum⟩) := by
  intro S T L'; have hr2 := two_le_sumDiameter_of_no_isolated hno
  have ha₁_pos : 1 ≤ L.min' hL := hp _ (min'_mem L hL)
  have hmin_le := min_le_sumDiameter_sub_one hno hp e hr hL
  obtain ⟨hS_bd, hT_bd, hadj_core⟩ := optimal_shift_core hno hp e hr hL
  let S' := S.image (· + x); let T' := T.image (· + 2 * x)
  have hS'_bd : ∀ y ∈ S', L.min' hL + x ≤ y ∧ y ≤ L.min' hL + sumDiameter G + x - 1 := fun y hy ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy; have := hS_bd s hs; omega
  have hT'_bd : ∀ y ∈ T', 2 * L.min' hL + 1 + 2 * x ≤ y ∧ y ≤ L.min' hL + sumDiameter G + 2 * x :=
    fun y hy ↦ by obtain ⟨t, ht, rfl⟩ := mem_image.mp hy; have := hT_bd t ht; omega
  have hL'_bd : ∀ y ∈ L', L.min' hL + x ≤ y ∧ y ≤ L.min' hL + sumDiameter G + 2 * x := fun y hy ↦
    (mem_union.mp hy).elim (fun h ↦ ⟨(hS'_bd y h).1, by have := (hS'_bd y h).2; omega⟩)
      fun h ↦ ⟨by have := (hT'_bd y h).1; omega, (hT'_bd y h).2⟩
  have hdisj : Disjoint S' T' := disjoint_left.mpr fun y hyS hyT ↦ by
    have := (hS'_bd y hyS).2; have := (hT'_bd y hyT).1; omega
  let f : V → ℤ := fun v ↦ (e (Sum.inl v)).1 + x
  have hf_inj : Function.Injective f := fun u v h ↦
    Sum.inl.inj (e.injective (Subtype.ext (by dsimp [f] at h; omega)))
  have hf_img : univ.image f = S' := by ext y; simp [f, S', S, vertexLabels_def]
  have hf_mem : ∀ v : V, f v ∈ L' := fun v ↦
    mem_union_left _ (mem_image_of_mem (· + x) (mem_image_of_mem _ (mem_univ v)))
  have hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ f u + f v ∈ L') := fun u v huv ↦ by
    rw [hadj_core x u v]
    refine ⟨fun ⟨_, hm⟩ ↦ mem_union_right _ hm, fun hm ↦ ⟨huv, (mem_union.mp hm).elim ?_ id⟩⟩
    intro hs; have := (hL'_bd _ (hf_mem u)).1; have := (hL'_bd _ (hf_mem v)).1
    have := hf_inj.ne huv; have := (hS'_bd _ hs).2; omega
  have hisoT' : ∀ z ∈ T', ∀ y ∈ L', z ≠ y → z + y ∉ L' := fun z hz y hy _ hsum ↦ by
    have := (hT'_bd z hz).1; have := (hL'_bd y hy).1; have := (hL'_bd (z + y) hsum).2; omega
  have hsdiff : L' \ univ.image f = T' := hf_img ▸ union_sdiff_cancel_left hdisj
  let e' : addIsolated G T'.card ≃g inducedSumGraph L' :=
    ({ toEquiv := Equiv.sumCongr (.refl V) (finCongr (congrArg card hsdiff).symm)
       map_rel_iff' := by rintro (u | i) (v | j) <;> simp [addIsolated_def] } :
      addIsolated G T'.card ≃g addIsolated G (L' \ univ.image f).card).trans
      (isoOfVertexMap G L' f hf_inj hf_mem hadj fun z hz ↦ hisoT' z (hsdiff ▸ hz))
  refine ⟨fun y hy ↦ by have := (hL'_bd y hy).1; omega, hdisj, ⟨e', hf_img⟩,
    fun a ha b hb _ hsum ⟨y, hy⟩ hadj_s ↦ ?_⟩
  rw [inducedSumGraph_adj] at hadj_s; rcases mem_union.mp hsum with hs | ht
  · have := (hL'_bd a ha).1; have := (hL'_bd b hb).1; have := (hS'_bd (a + b) hs).2; omega
  · exact hisoT' (a + b) ht y hy hadj_s.1 hadj_s.2
/-- Shifted vertex/edge decomposition at base `m`: `f` in `[m, m + r - 1]` and `E` in
`[2m + 1, 2m + r - 1]`. -/
lemma exists_shifted_labeling {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (m : ℤ) :
    ∃ (f : V → ℤ) (E : Finset ℤ), Function.Injective f ∧ (∃ v₀ : V, f v₀ = m) ∧ E.Nonempty ∧
      (∀ v : V, m ≤ f v ∧ f v ≤ m + (sumDiameter G : ℤ) - 1) ∧
      (∀ z ∈ E, 2 * m + 1 ≤ z ∧ z ≤ 2 * m + (sumDiameter G : ℤ) - 1) ∧
      (∀ u v : V, G.Adj u v ↔ (u ≠ v ∧ f u + f v ∈ E)) := by
  classical
  cases nonempty_fintype V; obtain ⟨v_ne⟩ := ‹Nonempty V›
  obtain ⟨L, ⟨hp, k, ⟨e⟩⟩, hr⟩ := exists_sumDiameter_labeling G
  have hL : L.Nonempty := ⟨_, (e (Sum.inl v_ne)).2⟩
  have ha₁_pos : 1 ≤ L.min' hL := hp _ (min'_mem L hL)
  have hS_ne : (vertexLabels e).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ v_ne)⟩
  have hmin_eq := min_label_eq_min_vertexLabel hp e fun _ hL' ↦ hr ▸ sumDiameter_le_of_labeling hL'
  obtain ⟨v₀, hv₀⟩ := (mem_vertexLabels_iff e (L.min' hL)).mp (hmin_eq ▸ min'_mem _ hS_ne)
  obtain ⟨hS_bd, hT_bd, hadj_core⟩ := optimal_shift_core hno hp e hr hL
  let x := m - L.min' hL; obtain ⟨w₀, hadj₀⟩ := exists_adj_of_not_isIsolated (hno v₀)
  exact ⟨fun v ↦ (e (.inl v)).1 + x, _, fun u v h ↦ Sum.inl.inj (e.injective
      (Subtype.ext (by dsimp at h; omega))), ⟨v₀, by dsimp [x]; omega⟩,
    ⟨_, ((hadj_core x v₀ w₀).mp hadj₀).2⟩,
    fun v ↦ by have := hS_bd _ (mem_image_of_mem _ (mem_univ v)); dsimp [x]; omega,
    fun z hz ↦ by obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; have := hT_bd t ht; dsimp [x]; omega,
    hadj_core x⟩
/-- Separated positive sum labeling `L'` of range at most `2 * sumDiameter G - 2`. -/
theorem exists_separated_sumLabeling_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ (k' : ℕ) (L' : Finset ℤ), IsPositiveLabels L' ∧
      Nonempty (addIsolated G k' ≃g inducedSumGraph L') ∧
      (∀ a ∈ L', ∀ b ∈ L', a ≠ b → ∀ hsum : a + b ∈ L',
        (inducedSumGraph L').IsIsolated ⟨a + b, hsum⟩) ∧
      labelRange L' ≤ 2 * sumDiameter G - 2 := by
  classical
  cases nonempty_fintype V; obtain ⟨L, ⟨hp, k, ⟨e⟩⟩, hr⟩ := exists_sumDiameter_labeling G
  have hL : L.Nonempty := let ⟨v⟩ := ‹Nonempty V›; ⟨_, (e (Sum.inl v)).2⟩
  have := hp _ (L.min'_mem hL); have := two_le_sumDiameter_of_no_isolated hno
  obtain ⟨hS_bd, hT_bd, _⟩ := optimal_shift_core hno hp e hr hL
  let x : ℤ := (sumDiameter G : ℤ) - 1 - L.min' hL
  obtain ⟨hp', _, ⟨e', _⟩, hiso⟩ := translation_labeling hno hp e hr hL (le_rfl : x ≤ x)
  have hrng := labelRange_le_of_subset_Icc (let ⟨v⟩ := ‹Nonempty V›; ⟨_, (e' (.inl v)).2⟩)
    (a := (sumDiameter G : ℤ) - 1) (b := 3 * (sumDiameter G : ℤ) - 3) fun y hy ↦
      (mem_union.mp hy).elim
        (fun hs ↦ by obtain ⟨s, hsS, rfl⟩ := mem_image.mp hs; have := hS_bd s hsS; dsimp [x]; omega)
        fun ht ↦ by obtain ⟨t, htT, rfl⟩ := mem_image.mp ht; have := hT_bd t htT; dsimp [x]; omega
  exact ⟨_, _, hp', ⟨e'⟩, hiso, by omega⟩

private lemma sumDiameter_two_block_le {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hno₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (hno₂ : ∀ v : V₂, ¬ G₂.IsIsolated v)
    (H : SimpleGraph (V₁ ⊕ V₂)) (cross : Bool)
    (hH_inl : ∀ u₁ v₁, H.Adj (.inl u₁) (.inl v₁) ↔ G₁.Adj u₁ v₁)
    (hH_inr : ∀ u₂ v₂, H.Adj (.inr u₂) (.inr v₂) ↔ G₂.Adj u₂ v₂)
    (hH_cross : ∀ u₁ v₂, H.Adj (.inl u₁) (.inr v₂) ↔ cross = true) (m₁ : ℤ)
    (hm₁_r₁ : (sumDiameter G₁ : ℤ) ≤ m₁) (hm₁_r₂ : (sumDiameter G₂ : ℤ) ≤ m₁)
    (hcross : cross = true → (sumDiameter G₁ : ℤ) + sumDiameter G₂ ≤ m₁) :
    (sumDiameter H : ℤ) ≤ 8 * m₁ + 4 * sumDiameter G₁ + sumDiameter G₂ - 5 - m₁ := by
  classical
  cases nonempty_fintype V₁; cases nonempty_fintype V₂
  let r₁ := sumDiameter G₁; let r₂ := sumDiameter G₂; let m₂ : ℤ := 4 * m₁ + 2 * r₁ - 2
  have := two_le_sumDiameter_of_no_isolated hno₁; have := two_le_sumDiameter_of_no_isolated hno₂
  obtain ⟨f₁, E₁, hf₁_inj, _, _, hf₁_bd, hE₁_bd, hadj₁⟩ := exists_shifted_labeling hno₁ m₁
  obtain ⟨f₂, E₂, hf₂_inj, _, _, hf₂_bd, hE₂_bd, hadj₂⟩ := exists_shifted_labeling hno₂ m₂
  let f : V₁ ⊕ V₂ → ℤ := Sum.elim f₁ f₂
  let E₁₂ : Finset ℤ := if cross then Icc (m₁ + m₂) (m₁ + m₂ + r₁ + r₂ - 2) else ∅
  let R := E₁ ∪ E₁₂ ∪ E₂; let L := univ.image f ∪ R
  have hR_in : ∀ z ∈ R, (z ∈ E₁ ∧ 2 * m₁ + 1 ≤ z ∧ z ≤ 2 * m₁ + r₁ - 1) ∨
      (cross = true ∧ m₁ + m₂ ≤ z ∧ z ≤ m₁ + m₂ + r₁ + r₂ - 2 ∧ (r₁ : ℤ) + r₂ ≤ m₁) ∨
      (z ∈ E₂ ∧ 2 * m₂ + 1 ≤ z ∧ z ≤ 2 * m₂ + r₂ - 1) := fun z hz ↦
    (mem_union.mp hz).elim
      (fun h12 ↦ (mem_union.mp h12).elim (fun hE₁ ↦ Or.inl ⟨hE₁, hE₁_bd z hE₁⟩) fun hE₁₂ ↦ by
        cases hc : cross; · simp [E₁₂, hc] at hE₁₂
        simp only [E₁₂, hc, ↓reduceIte, mem_Icc] at hE₁₂
        exact Or.inr (Or.inl ⟨rfl, hE₁₂.1, hE₁₂.2, hcross hc⟩))
      fun hE₂ ↦ Or.inr (Or.inr ⟨hE₂, hE₂_bd z hE₂⟩)
  have hL_in : ∀ z ∈ L, (m₁ ≤ z ∧ z ≤ m₁ + r₁ - 1) ∨
      (z ∈ E₁ ∧ 2 * m₁ + 1 ≤ z ∧ z ≤ 2 * m₁ + r₁ - 1) ∨ (m₂ ≤ z ∧ z ≤ m₂ + r₂ - 1) ∨
      (cross = true ∧ m₁ + m₂ ≤ z ∧ z ≤ m₁ + m₂ + r₁ + r₂ - 2 ∧ (r₁ : ℤ) + r₂ ≤ m₁) ∨
      (z ∈ E₂ ∧ 2 * m₂ + 1 ≤ z ∧ z ≤ 2 * m₂ + r₂ - 1) := fun z hz ↦
    (mem_union.mp hz).elim
      (fun hf_z ↦ by
        obtain ⟨u | u, _, rfl⟩ := mem_image.mp hf_z <;>
          [exact Or.inl (hf₁_bd u); exact Or.inr (Or.inr (Or.inl (hf₂_bd u)))])
      fun hR ↦ (hR_in z hR).elim (Or.inr ∘ Or.inl) fun h ↦
        h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)
  have hf_inj : Function.Injective f := by
    rintro (u₁ | u₂) (v₁ | v₂) hEq <;> [exact congrArg Sum.inl (hf₁_inj hEq);
      (have := hf₁_bd u₁; have := hf₂_bd v₂; dsimp [f, m₂] at *; omega);
      (have := hf₂_bd u₂; have := hf₁_bd v₁; dsimp [f, m₂] at *; omega);
      exact congrArg Sum.inr (hf₂_inj hEq)]
  have hcross_mem : ∀ u₁ v₂, cross = true ↔ f₁ u₁ + f₂ v₂ ∈ L := fun u₁ v₂ ↦ by
    refine ⟨fun hc ↦ mem_union_right _ (mem_union_left _ (mem_union_right _ ?_)), fun hm ↦ ?_⟩
    · have := hf₁_bd u₁; have := hf₂_bd v₂; simp only [E₁₂, hc, ↓reduceIte, mem_Icc]; omega
    · cases hc : cross; swap; · rfl
      have hi := hL_in _ hm; simp only [hc, Bool.false_eq_true, false_and, false_or] at hi
      have := hf₁_bd u₁; have := hf₂_bd v₂; dsimp [m₂] at *; omega
  have hb := sumDiameter_le_of_vertexUnion H f R (a := m₁) (b := 2 * m₂ + r₂ - 1) (by omega) hf_inj
    (fun z hz ↦ by
      have hi := hL_in z hz; cases hc : cross <;>
        simp only [hc, Bool.false_eq_true, false_and, false_or, true_and] at hi <;>
        (dsimp [m₂] at *; omega))
    (by rintro (u₁ | u₂) (v₁ | v₂) hpq
        · rw [hH_inl, hadj₁ u₁ v₁]; have := hf₁_bd u₁; have := hf₁_bd v₁
          refine ⟨fun ⟨_, hm⟩ ↦ mem_union_right _ (mem_union_left _ (mem_union_left _ hm)),
            fun hm ↦ ⟨fun h ↦ hpq (congrArg Sum.inl h), ?_⟩⟩
          rcases hL_in _ hm with h | ⟨hE, _⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
            first | exact hE | (dsimp [f, m₂] at *; omega)
        · exact (hH_cross u₁ v₂).trans (hcross_mem u₁ v₂)
        · rw [H.adj_comm, hH_cross v₁ u₂]; dsimp [f]; rw [add_comm]; exact hcross_mem v₁ u₂
        · rw [hH_inr, hadj₂ u₂ v₂]; have hne : u₂ ≠ v₂ := fun h ↦ hpq (congrArg Sum.inr h)
          have := hf₂_inj.ne hne; have := hf₂_bd u₂; have := hf₂_bd v₂
          refine ⟨fun ⟨_, hm⟩ ↦ mem_union_right _ (mem_union_right _ hm), fun hm ↦ ⟨hne, ?_⟩⟩
          rcases hL_in _ hm with h | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨hE, _⟩ <;>
            first | exact hE | (dsimp [f, m₂] at *; omega))
    (fun z hzr y hy _ hsum ↦ by
      have hbd_or : ∀ w ∈ L, (m₁ ≤ w ∧ w ≤ m₁ + r₁ - 1) ∨ (2 * m₁ + 1 ≤ w ∧ w ≤ 2 * m₁ + r₁ - 1) ∨
          (m₂ ≤ w ∧ w ≤ m₂ + r₂ - 1) ∨
          (m₁ + m₂ ≤ w ∧ w ≤ m₁ + m₂ + r₁ + r₂ - 2 ∧ (r₁ : ℤ) + r₂ ≤ m₁) ∨
          (2 * m₂ + 1 ≤ w ∧ w ≤ 2 * m₂ + r₂ - 1) := fun w hw ↦ by
        rcases hL_in w hw with h | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))]
      have := hbd_or y hy; have := hbd_or (z + y) hsum
      rcases hR_in z hzr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [r₁, r₂, m₂] at *; omega))
  dsimp [m₂] at hb; omega
private lemma sumDiameter_sum_le_linear_of_ge {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hno₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (hno₂ : ∀ v : V₂, ¬ G₂.IsIsolated v)
    (hle : sumDiameter G₂ ≤ sumDiameter G₁) :
    sumDiameter (G₁ ⊕g G₂) ≤ 11 * sumDiameter G₁ + sumDiameter G₂ + 2 := by
  have hb := sumDiameter_two_block_le hno₁ hno₂ (G₁ ⊕g G₂) false
    (fun _ _ ↦ SimpleGraph.sum_adj_inl) (fun _ _ ↦ SimpleGraph.sum_adj_inr)
    (fun u v ↦ iff_of_false (SimpleGraph.not_adj_sum_inl_inr u v) Bool.false_ne_true)
    ((sumDiameter G₁ : ℤ) + 1) (by omega) (by omega) (by simp)
  omega
/-- Translation-improved linear upper bound on `sumDiameter (G₁ ⊕g G₂)`. -/
theorem sumDiameter_sum_le_linear {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hno₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (hno₂ : ∀ v : V₂, ¬ G₂.IsIsolated v) :
    sumDiameter (G₁ ⊕g G₂) ≤
      10 * max (sumDiameter G₁) (sumDiameter G₂) + sumDiameter G₁ + sumDiameter G₂ + 2 := by
  rcases le_total (sumDiameter G₂) (sumDiameter G₁) with hle | hle
  · have h := sumDiameter_sum_le_linear_of_ge hno₁ hno₂ hle; rw [max_eq_left hle]; omega
  · let comm : G₁ ⊕g G₂ ≃g G₂ ⊕g G₁ :=
      { toEquiv := Equiv.sumComm V₁ V₂, map_rel_iff' := by rintro (u | u) (v | v) <;> simp }
    have h := sumDiameter_sum_le_linear_of_ge hno₂ hno₁ hle
    rw [sumDiameter_eq_of_iso comm, max_eq_right hle]; omega

/-- **Remark 10.7**:
for all `4 ≤ n` and `4 ≤ m`, the infinite family `C_n ⊕g C_m` satisfies
`2 * (n + m) - 2 ≤ sd (C_n ⊕g C_m)`, `sd C_n + sd C_m ≤ sd (C_n ⊕g C_m)`, and the
Theorem 10.6 linear upper bound is within a factor of `11` of `sd (C_n ⊕g C_m)`. -/
theorem sumDiameter_cycleGraph_sum_tight {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    2 * (n + m) - 2 ≤ sumDiameter (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph m) ∧
      sumDiameter (SimpleGraph.cycleGraph n) + sumDiameter (SimpleGraph.cycleGraph m) ≤
        sumDiameter (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph m) ∧
      10 * max (sumDiameter (SimpleGraph.cycleGraph n)) (sumDiameter (SimpleGraph.cycleGraph m)) +
          sumDiameter (SimpleGraph.cycleGraph n) + sumDiameter (SimpleGraph.cycleGraph m) + 2 ≤
        11 * sumDiameter (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph m) := by
  classical
  let G := SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph m
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hdeg : ∀ w : Fin n ⊕ Fin m, G.degree w = 2 := by
    rintro (u | v)
    · have hmap : ((SimpleGraph.cycleGraph n).neighborFinset u).map
          ⟨Sum.inl, Sum.inl_injective⟩ = G.neighborFinset (Sum.inl u) := by
        ext (x | y) <;> simp [G]
      rw [← G.card_neighborFinset_eq_degree, ← hmap, card_map,
        (SimpleGraph.cycleGraph n).card_neighborFinset_eq_degree, cycleGraph_degree hn3]
    · have hmap : ((SimpleGraph.cycleGraph m).neighborFinset v).map
          ⟨Sum.inr, Sum.inr_injective⟩ = G.neighborFinset (Sum.inr v) := by
        ext (x | y) <;> simp [G]
      rw [← G.card_neighborFinset_eq_degree, ← hmap, card_map,
        (SimpleGraph.cycleGraph m).card_neighborFinset_eq_degree, cycleGraph_degree hm3]
  have hno : ∀ w : Fin n ⊕ Fin m, ¬ G.IsIsolated w := by
    rintro (u | v) hw
    · exact cycleGraph_not_isIsolated hn3 u fun x hx ↦ hw (.inl x) (by simp [G, hx])
    · exact cycleGraph_not_isIsolated hm3 v fun x hx ↦ hw (.inr x) (by simp [G, hx])
  have hmax : G.maxDegree = 2 := by
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    exact hw.trans (by convert hdeg w)
  have hmin : G.minDegree = 2 := by
    obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    exact hw.trans (by convert hdeg w)
  have hlb_raw := sumDiameter_ge_degree_bound G hno
  have hcard : Fintype.card (Fin n ⊕ Fin m) = n + m := by simp
  rw [hcard, hmax, hmin] at hlb_raw
  have hlb : 2 * (n + m) - 2 ≤ sumDiameter (SimpleGraph.cycleGraph n ⊕g SimpleGraph.cycleGraph m) :=
    by dsimp [G] at hlb_raw; omega
  have hCn := (sumDiameter_cycleGraph_bounds hn).2
  have hCm := (sumDiameter_cycleGraph_bounds hm).2
  refine ⟨hlb, by omega, by omega⟩

/-! ### 5. Adding Isolated Vertices (Theorem 10.8, Erratum Witness & Remark 10.9) -/

/-- Counterexample showing that appending `[4 * sumDiameter G - 2, 4 * sumDiameter G + k - 4]`
to an unshifted optimal `L` fails on `K_2` (`L = {1, 2, 3}`, `k = 3`, `L' = {1, 2, 3, 6, 7}`). -/
theorem theorem10_8_paper_construction_not_isolated :
    let G := (⊤ : SimpleGraph (Fin 2))
    let L : Finset ℤ := {1, 2, 3}; let L' : Finset ℤ := {1, 2, 3, 6, 7}
    (IsSumLabelingWith G 1 L ∧ labelRange L = sumDiameter G) ∧
      L' = L ∪ Icc (4 * (sumDiameter G : ℤ) - 2) (4 * (sumDiameter G : ℤ) + 3 - 4) ∧
      ¬ (inducedSumGraph L').IsIsolated ⟨6, by decide⟩ ∧ ¬ IsSumLabeling (addIsolated G 3) L' := by
  intro G L L'; let f : Fin 2 → ℤ := fun i ↦ (i.1 : ℤ) + 1
  have hsd : sumDiameter G = 2 := (sumDiameter_completeGraph_eq_spum (n := 2) (by decide)).1
  let eL : addIsolated G 1 ≃g inducedSumGraph L :=
    ({ toEquiv := Equiv.sumCongr (.refl _) (finCongr (by decide : 1 = (L \ univ.image f).card))
       map_rel_iff' := by rintro (u | i) (v | j) <;> simp [addIsolated_def] } :
      addIsolated G 1 ≃g addIsolated G (L \ univ.image f).card).trans
      (isoOfVertexMap G L f (by decide) (by decide) (by decide) (by decide))
  have hrL : labelRange L = 2 := by rw [labelRange_of_nonempty (L := L) ⟨1, by decide⟩]; decide
  refine ⟨⟨⟨(isPositiveLabels_def L).mpr (by decide), ⟨eL⟩⟩, hrL.trans hsd.symm⟩,
    by rw [hsd]; decide, fun h ↦ h (⟨1, by decide⟩ : L') (inducedSumGraph_adj.mpr (by decide)),
    fun ⟨_, m, ⟨e⟩⟩ ↦ ?_⟩
  let isoSet := L'.filter (fun z ↦ ∀ y ∈ L', z = y ∨ z + y ∉ L')
  let isoVals : Finset ℤ := univ.image (fun j : Fin 3 ↦ (e (.inl (.inr j))).1)
  have : isoVals.card = 3 := card_image_of_injective _ fun i j h ↦
    Sum.inr.inj (Sum.inl.inj (e.injective (Subtype.ext h)))
  have hsub : isoVals ⊆ isoSet := fun z hz ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨(e (.inl (.inr j))).2, fun y hyL' ↦ ?_⟩
    by_contra hbad; push Not at hbad; obtain ⟨w, hw⟩ := e.surjective ⟨y, hyL'⟩
    have hadjL' : (inducedSumGraph L').Adj (e (.inl (.inr j))) ⟨y, hyL'⟩ :=
      inducedSumGraph_adj.mpr hbad
    have hadj_w := e.map_adj_iff.mp (hw ▸ hadjL')
    rcases w with (_ | _) | _ <;> simp [addIsolated_def] at hadj_w
  have : isoSet.card = 2 := by decide
  have := card_le_card hsub; omega
/-- Monotonicity `sumDiameter G ≤ sumDiameter (addIsolated G k)` on finite graphs. -/
lemma sumDiameter_le_sumDiameter_addIsolated {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    sumDiameter G ≤ sumDiameter (addIsolated G k) := by
  classical
  cases nonempty_fintype V; have : Finite (V ⊕ Fin k) := Finite.of_fintype (V ⊕ Fin k)
  exact le_sumDiameter_of_forall (G := addIsolated G k) fun _ ⟨hp', m', ⟨e'⟩⟩ ↦
    sumDiameter_le_of_labeling ⟨hp', k + m', ⟨(addIsolatedAssocIso G k m').symm.trans e'⟩⟩
/-- Adding one isolated vertex preserves `sumDiameter`: `sumDiameter (addIsolated G 1) = sd G`. -/
theorem sumDiameter_addIsolated_one {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) : sumDiameter (addIsolated G 1) = sumDiameter G := by
  refine le_antisymm ?_ (sumDiameter_le_sumDiameter_addIsolated G 1)
  obtain ⟨L, ⟨hp, k, ⟨e⟩⟩, hr⟩ := exists_sumDiameter_labeling G
  have hL : L.Nonempty := let ⟨v⟩ := ‹Nonempty V›; ⟨_, (e (Sum.inl v)).2⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0; obtain rfl : k = 0 := by omega
    obtain ⟨v | i, hw⟩ := e.toEquiv.surjective ⟨L.max' hL, L.max'_mem hL⟩; swap; · exact i.elim0
    obtain ⟨u, hadj⟩ := exists_adj_of_not_isIsolated (hno v)
    exact isIsolated_max_inducedSumGraph hL hp (e (Sum.inl u))
      (hw ▸ e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj))
  exact hr ▸ sumDiameter_le_of_labeling ⟨hp, k - 1, ⟨(addIsolatedAssocIso G 1 (k - 1)).trans <|
    ({ toEquiv := Equiv.sumCongr (.refl V) (finCongr (by omega : 1 + (k - 1) = k))
       map_rel_iff' := by rintro (u | i) (v | j) <;> simp [addIsolated_def] } :
      addIsolated G (1 + (k - 1)) ≃g addIsolated G k).trans e⟩⟩
/-- Tight upper bound `sumDiameter (addIsolated G k) ≤ 2 * sumDiameter G + k - 2` (`1 ≤ k`). -/
theorem sumDiameter_addIsolated_le_tight {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} (hk : 1 ≤ k) :
    sumDiameter (addIsolated G k) ≤ 2 * sumDiameter G + k - 2 := by
  classical
  cases nonempty_fintype V; let r := sumDiameter G
  have hr2 := two_le_sumDiameter_of_no_isolated hno
  rcases eq_or_lt_of_le hk with rfl | hk2; · rw [sumDiameter_addIsolated_one hno]; omega
  obtain ⟨f, E, hf_inj, _, hE_ne, hf_bd, hE_bd, hadj₀⟩ :=
    exists_shifted_labeling hno ((r : ℤ) + k - 1)
  let e₀ := hE_ne.choose; have he₀ : e₀ ∈ E := hE_ne.choose_spec
  let b : Fin k → ℤ := fun j ↦ if (j : ℕ) + 1 < k then 2 * (r : ℤ) + k - 1 + j.1 else e₀
  let g : V ⊕ Fin k → ℤ := Sum.elim f b
  have hb_bd : ∀ j : Fin k, 2 * (r : ℤ) + k - 1 ≤ b j ∧ b j ≤ 3 * r + 2 * k - 3 := fun j ↦ by
    dsimp [b]; split_ifs with hj <;> [omega; (have := hE_bd e₀ he₀; omega)]
  have hg_inj : Function.Injective g := by
    rintro (u | i) (v | j) hEq <;> [exact congrArg Sum.inl (hf_inj hEq);
      (have := hf_bd u; have := hb_bd j; dsimp [g] at hEq; omega);
      (have := hb_bd i; have := hf_bd v; dsimp [g] at hEq; omega);
      (dsimp [g, b] at hEq; have := hE_bd e₀ he₀; have := i.2; have := j.2
       split_ifs at hEq <;> exact congrArg Sum.inr (Fin.ext (by omega)))]
  have hbd : ∀ z ∈ univ.image g ∪ E, (r : ℤ) + k - 1 ≤ z ∧ z ≤ 3 * r + 2 * k - 3 := fun z hz ↦
    (mem_union.mp hz).elim
      (fun hg ↦ by obtain ⟨u | j, _, rfl⟩ := mem_image.mp hg <;>
        [(have := hf_bd u; dsimp [g]; omega); (have := hb_bd j; dsimp [g]; omega)])
      fun hE ↦ by have := hE_bd z hE; omega
  have hgt : ∀ z, 2 * (r : ℤ) + k - 1 ≤ z → ∀ y ∈ univ.image g ∪ E, z + y ∉ univ.image g ∪ E :=
    fun z hz y hy hsum ↦ by have := (hbd y hy).1; have := (hbd (z + y) hsum).2; omega
  have hb := sumDiameter_le_of_vertexUnion (addIsolated G k) g E (by omega) hg_inj hbd
    (by rintro (u | i) q hpq
        · rcases q with v | j
          · rw [addIsolated_adj_inl_inl, hadj₀ u v]
            have huv : u ≠ v := fun h ↦ hpq (congrArg Sum.inl h)
            refine ⟨fun ⟨_, hm⟩ ↦ mem_union_right _ hm, fun hm ↦ ⟨huv, ?_⟩⟩
            have := hf_bd u; have := hf_bd v; have := hf_inj.ne huv
            rcases mem_union.mp hm with hg | hE; swap; · exact hE
            obtain ⟨w | j, _, hw⟩ := mem_image.mp hg
            · have := hf_bd w; dsimp [g] at hw; omega
            · dsimp [g, b] at hw; split_ifs at hw <;> [omega; exact hw ▸ he₀]
          · exact iff_of_false addIsolated_adj_inl_inr fun hm ↦ hgt (b j) (hb_bd j).1 (g (.inl u))
              (mem_union_left _ (mem_image_of_mem g (mem_univ (Sum.inl u))))
              (add_comm (f u) (b j) ▸ hm)
        · exact iff_of_false (by rcases q with _ | _ <;> simp [addIsolated_def]) fun hm ↦
            hgt (b i) (hb_bd i).1 (g q) (mem_union_left _ (mem_image_of_mem g (mem_univ q))) hm)
    (fun z hz y hy _ ↦ hgt z (by have := (hE_bd z hz).1; omega) y hy)
  omega
/-- Upper bound `sumDiameter (addIsolated G k) ≤ max k (4 * sumDiameter G) + k - 5`. -/
theorem sumDiameter_addIsolated_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (k : ℕ) :
    sumDiameter (addIsolated G k) ≤ max k (4 * sumDiameter G) + k - 5 := by
  have hr2 := two_le_sumDiameter_of_no_isolated hno
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · let iso0 : addIsolated G 0 ≃g G :=
      { toEquiv := Equiv.sumEmpty V (Fin 0)
        map_rel_iff' := fun {x y} ↦ match x, y with
          | .inl _, .inl _ => addIsolated_adj_inl_inl (k := 0) |>.symm
          | .inl _, .inr j => j.elim0 | .inr i, _ => i.elim0 }
    rw [sumDiameter_eq_of_iso iso0]; omega
  · have := sumDiameter_addIsolated_le_tight hno hk1; omega
/-- Lower bound `max (sumDiameter G) (k + 1) ≤ sumDiameter (addIsolated G k)`. -/
lemma max_le_sumDiameter_addIsolated {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (k : ℕ) :
    max (sumDiameter G) (k + 1) ≤ sumDiameter (addIsolated G k) := by
  classical
  cases nonempty_fintype V; refine max_le (sumDiameter_le_sumDiameter_addIsolated G k)
    (le_sumDiameter_of_forall fun L ⟨_, m, ⟨e⟩⟩ ↦ ?_)
  have hL : L.Nonempty := let ⟨v⟩ := ‹Nonempty V›; ⟨_, (e (.inl (.inl v))).2⟩
  have hcard := card_eq_add_isolated e; simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have := two_le_card_of_no_isolated hno; have := card_le_labelRange_add_one L hL; omega
/-- Constant-factor tightness of `max k (4 * sumDiameter G) + k - 5` against `5 * sumDiameter`. -/
lemma addIsolated_upper_bound_le_five_mul {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (k : ℕ) :
    max k (4 * sumDiameter G) + k - 5 ≤ 5 * sumDiameter (addIsolated G k) := by
  have := max_le_sumDiameter_addIsolated hno k; omega

/-! ### 6. Adding a Vertex and Graph Join (Theorems 10.10 & 10.12, Remarks 10.11 & 10.13) -/

/-- The graph on `Option V` adjoining a fresh vertex `none` with neighborhood `N : Set V`. -/
def addVertex {V : Type*} (G : SimpleGraph V) (N : Set V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v | none, some u => u ∈ N
    | some u, none => u ∈ N | none, none => False
  symm := ⟨fun
    | some _, some _, h => G.adj_symm h | none, some _, h => h
    | some _, none, h => h | none, none, h => h⟩
  loopless := ⟨fun | some v => G.loopless.irrefl v | none => id⟩
/-- Definitional unfolding of `addVertex`. -/
lemma addVertex_def {V : Type*} (G : SimpleGraph V) (N : Set V) (x y : Option V) :
    (addVertex G N).Adj x y ↔ match x, y with
      | some u, some v => G.Adj u v | none, some u => u ∈ N
      | some u, none => u ∈ N | none, none => False := Iff.rfl
@[simp] lemma addVertex_adj_some_some {V : Type*} (G : SimpleGraph V) (N : Set V) (u v : V) :
    (addVertex G N).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl
@[simp] lemma addVertex_adj_none_some {V : Type*} (G : SimpleGraph V) (N : Set V) (u : V) :
    (addVertex G N).Adj none (some u) ↔ u ∈ N := Iff.rfl
@[simp] lemma addVertex_adj_some_none {V : Type*} (G : SimpleGraph V) (N : Set V) (u : V) :
    (addVertex G N).Adj (some u) none ↔ u ∈ N := Iff.rfl
/-- The adjoined vertex `none` in `addVertex G N` is not adjacent to itself. -/
lemma addVertex_not_adj_none_none {V : Type*} (G : SimpleGraph V) (N : Set V) :
    ¬ (addVertex G N).Adj none none := id
/-- Doubled even separated labeling `f : V → ℤ` in `[2r, 4r - 2]` and `E ⊆ [4r + 2, 6r - 2]`. -/
lemma exists_doubled_even_labeling {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ (f : V → ℤ) (E : Finset ℤ), Function.Injective f ∧ E.Nonempty ∧
      (∀ v : V, 2 * (sumDiameter G : ℤ) ≤ f v ∧ f v ≤ 4 * sumDiameter G - 2 ∧ f v % 2 = 0) ∧
      (∀ z ∈ E, 4 * (sumDiameter G : ℤ) + 2 ≤ z ∧ z ≤ 6 * sumDiameter G - 2 ∧ z % 2 = 0) ∧
      (∀ u v : V, G.Adj u v ↔ (u ≠ v ∧ f u + f v ∈ E)) := by
  have hr2 := two_le_sumDiameter_of_no_isolated hno
  obtain ⟨f₀, E₀, hf₀_inj, _, hE₀_ne, hf₀_bd, hE₀_bd, hadj₀⟩ :=
    exists_shifted_labeling hno (sumDiameter G : ℤ)
  refine ⟨fun v ↦ 2 * f₀ v, E₀.image (2 * ·), fun u v h ↦ hf₀_inj (by dsimp at h; omega),
    hE₀_ne.image _, fun v ↦ by dsimp; have := hf₀_bd v; omega,
    fun z hz ↦ by obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; have := hE₀_bd t ht; omega, fun u v ↦ ?_⟩
  rw [hadj₀ u v]; refine ⟨fun ⟨hne, hm⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hm⟩ ↦ ⟨hne, ?_⟩⟩
  · exact (by ring : 2 * f₀ u + 2 * f₀ v = 2 * (f₀ u + f₀ v)) ▸ mem_image_of_mem (2 * ·) hm
  · obtain ⟨t, ht, htEq⟩ := mem_image.mp hm; change 2 * t = 2 * f₀ u + 2 * f₀ v at htEq
    exact (by omega : f₀ u + f₀ v = t) ▸ ht
/-- Upper bound `sumDiameter (addVertex G N) ≤ 4 * sumDiameter G - 1`. -/
theorem sumDiameter_addVertex_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (N : Set V) :
    sumDiameter (addVertex G N) ≤ 4 * sumDiameter G - 1 := by
  classical
  cases nonempty_fintype V; let r := sumDiameter G; have := two_le_sumDiameter_of_no_isolated hno
  obtain ⟨f₂, E₂, hf₂_inj, _, hf₂_bd, hE₂_bd, hadj₂⟩ := exists_doubled_even_labeling hno
  let b : ℤ := 2 * (r : ℤ) + 1; let g : Option V → ℤ := fun | some v => f₂ v | none => b
  let R : Finset ℤ := E₂ ∪ (univ.filter (· ∈ N)).image (fun u ↦ b + f₂ u); let L := univ.image g ∪ R
  have hmem : ∀ z ∈ L, z = b ∨ (∃ v, z = f₂ v) ∨ z ∈ E₂ ∨ ∃ v ∈ N, z = b + f₂ v := fun z hz ↦ by
    rcases mem_union.mp hz with hg | hr
    · obtain ⟨_ | v, _, rfl⟩ := mem_image.mp hg; exacts [Or.inl rfl, Or.inr (Or.inl ⟨v, rfl⟩)]
    · rcases mem_union.mp hr with hE | hM; · exact Or.inr (Or.inr (Or.inl hE))
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hM
      exact Or.inr (Or.inr (Or.inr ⟨v, (mem_filter.mp hv).2, rfl⟩))
  have hbd : ∀ z ∈ L, 2 * (r : ℤ) ≤ z ∧ z ≤ 6 * r - 1 := fun z hz ↦ by
    rcases hmem z hz with rfl | ⟨v, rfl⟩ | hE | ⟨v, _, rfl⟩ <;>
      [(dsimp [b]; omega); (have := hf₂_bd v; omega); (have := hE₂_bd z hE; omega);
        (have := hf₂_bd v; dsimp [b]; omega)]
  have hg_inj : Function.Injective g := by
    rintro (_ | u) (_ | v) hEq <;> [rfl; (have := hf₂_bd v; dsimp [g, b] at hEq; omega);
      (have := hf₂_bd u; dsimp [g, b] at hEq; omega); exact congrArg some (hf₂_inj hEq)]
  have hKb : ∀ u : V, b + f₂ u ∈ L ↔ u ∈ N := fun u ↦ ⟨fun hm ↦ by
    have := hf₂_bd u; rcases hmem _ hm with hb | ⟨v, hv⟩ | hE | ⟨v, hv, heq⟩ <;>
      [(dsimp [b] at hb; omega); (have := hf₂_bd v; dsimp [b] at hv; omega);
        (have := hE₂_bd _ hE; dsimp [b] at this; omega);
        exact hf₂_inj (by omega : f₂ u = f₂ v) ▸ hv],
    fun hu ↦ mem_union_right _ (mem_union_right _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ u, hu⟩)))⟩
  have hb := sumDiameter_le_of_vertexUnion (addVertex G N) g R (by omega) hg_inj hbd
    (by rintro (_ | u) (_ | v) hne
        · exact absurd rfl hne
        · rw [addVertex_adj_none_some]; dsimp [g]; exact (hKb v).symm
        · rw [addVertex_adj_some_none]; dsimp [g]; rw [add_comm]; exact (hKb u).symm
        · rw [addVertex_adj_some_some, hadj₂ u v]; have hne' : u ≠ v := fun h ↦ hne (congrArg _ h)
          have := hf₂_bd u; have := hf₂_bd v; have := hf₂_inj.ne hne'
          refine ⟨fun ⟨_, hm⟩ ↦ mem_union_right _ (mem_union_left _ hm), fun hm ↦ ⟨hne', ?_⟩⟩
          rcases hmem _ hm with hb | ⟨w, hw⟩ | hE | ⟨w, _, hw⟩ <;>
            [(dsimp [g, b] at hb; omega); (have := hf₂_bd w; dsimp [g] at hw; omega); exact hE;
              (have := hf₂_bd w; dsimp [g, b] at hw; omega)])
    (fun z hzr y hy _ hsum ↦ by
      have := (hbd y hy).1; have := (hbd (z + y) hsum).2
      rcases mem_union.mp hzr with hE | hM <;> [(have := hE₂_bd z hE; omega);
        (obtain ⟨u, _, rfl⟩ := mem_image.mp hM; have := hf₂_bd u; dsimp [b] at *; omega)])
  omega
private def optionEquivSumFinOne (V : Type*) : Option V ≃ V ⊕ Fin 1 where
  toFun := fun | some v => .inl v | none => .inr 0
  invFun := Sum.elim some (fun _ ↦ none)
  left_inv := fun | some _ => rfl | none => rfl
  right_inv := fun | .inl _ => rfl | .inr i => congrArg Sum.inr (Subsingleton.elim 0 i)
/-- Cone upper bound for `G.completeJoin (⊤ : SimpleGraph (Fin 1))` over `G`. -/
theorem sumDiameter_cone_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    sumDiameter (G.completeJoin (⊤ : SimpleGraph (Fin 1))) ≤ 4 * sumDiameter G - 1 := by
  let iso : G.completeJoin (⊤ : SimpleGraph (Fin 1)) ≃g addVertex G Set.univ :=
    { toEquiv := (optionEquivSumFinOne V).symm
      map_rel_iff' := fun {x y} ↦ match x, y with
        | .inl _, .inl _ => Iff.rfl | .inl _, .inr _ => by simp [optionEquivSumFinOne]
        | .inr _, .inl _ => by simp [optionEquivSumFinOne]
        | .inr i, .inr j => iff_of_false id fun h ↦ h (Subsingleton.elim i j) }
  rw [sumDiameter_eq_of_iso iso]; exact sumDiameter_addVertex_le hno Set.univ
/-- Sharper edgeless-vertex bound `sumDiameter (addVertex G ∅) ≤ 4 * sumDiameter G - 4`. -/
lemma sumDiameter_addVertex_empty_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    sumDiameter (addVertex G ∅) ≤ 4 * sumDiameter G - 4 := by
  let iso : addVertex G ∅ ≃g addIsolated G 1 :=
    { toEquiv := optionEquivSumFinOne V
      map_rel_iff' := by rintro (_ | u) (_ | v) <;> simp [optionEquivSumFinOne, addIsolated_def] }
  rw [sumDiameter_eq_of_iso iso, sumDiameter_addIsolated_one hno]
  have := two_le_sumDiameter_of_no_isolated hno; omega
/-- Upper bound on `sumDiameter (G₁.completeJoin G₂)` when `sumDiameter G₁ ≤ sumDiameter G₂`. -/
theorem sumDiameter_completeJoin_le {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nonempty V₁]
    [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hno₁ : ∀ v, ¬ G₁.IsIsolated v)
    (hno₂ : ∀ v, ¬ G₂.IsIsolated v) (hle : sumDiameter G₁ ≤ sumDiameter G₂) :
    sumDiameter (G₁.completeJoin G₂) ≤ 8 * sumDiameter G₂ + 11 * sumDiameter G₁ - 5 := by
  have hb := sumDiameter_two_block_le hno₁ hno₂ (G₁.completeJoin G₂) true
    (SimpleGraph.completeJoin_adj_inl G₁ G₂) (SimpleGraph.completeJoin_adj_inr G₁ G₂)
    (fun _ _ ↦ by simp) ((sumDiameter G₁ : ℤ) + sumDiameter G₂) (by omega) (by omega) fun _ ↦ le_rfl
  omega
/-- Symmetric upper bound on `sumDiameter (G₁.completeJoin G₂)` without ordering assumption. -/
theorem sumDiameter_completeJoin_le_max_min {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hno₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (hno₂ : ∀ v : V₂, ¬ G₂.IsIsolated v) :
    sumDiameter (G₁.completeJoin G₂) ≤ 8 * max (sumDiameter G₁) (sumDiameter G₂) +
      11 * min (sumDiameter G₁) (sumDiameter G₂) - 5 := by
  rcases le_total (sumDiameter G₁) (sumDiameter G₂) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]; exact sumDiameter_completeJoin_le hno₁ hno₂ hle
  · let comm : G₁.completeJoin G₂ ≃g G₂.completeJoin G₁ :=
      { toEquiv := Equiv.sumComm V₁ V₂, map_rel_iff' := by rintro (u | u) (v | v) <;> simp }
    rw [sumDiameter_eq_of_iso comm, max_eq_left hle, min_eq_right hle]
    exact sumDiameter_completeJoin_le hno₂ hno₁ hle
/-- Graph isomorphism between the complete join of `K_n` and `K_m` and `K_{n + m}`. -/
def completeJoinTopIso (n m : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).completeJoin (⊤ : SimpleGraph (Fin m))) ≃g
      (⊤ : SimpleGraph (Fin (n + m))) where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp [Fin.ext_iff] <;> omega
/-- Exact identity for `sumDiameter` of `K_n` joined with `K_m` when `2 ≤ n` and `2 ≤ m`. -/
theorem sumDiameter_completeJoin_top {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    sumDiameter ((⊤ : SimpleGraph (Fin n)).completeJoin (⊤ : SimpleGraph (Fin m))) =
      sumDiameter (⊤ : SimpleGraph (Fin n)) + sumDiameter (⊤ : SimpleGraph (Fin m)) + 6 := by
  rw [sumDiameter_eq_of_iso (completeJoinTopIso n m), (sumDiameter_completeGraph_eq_spum
    (n := n + m) (by omega)).1, (sumDiameter_completeGraph_eq_spum hn).1,
    (sumDiameter_completeGraph_eq_spum hm).1]; omega

/-- **Remark 10.13 (factor `19/2` tightness, `main.tex:1390`)**: for all `2 ≤ n` and `2 ≤ m`,
the Theorem 10.12 upper bound on `K_n.completeJoin K_m` is within a factor of `19 / 2` of
`sumDiameter (K_n.completeJoin K_m)`. -/
lemma completeJoin_upper_bound_le_nineteen_halves {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 * (8 * max (sumDiameter (⊤ : SimpleGraph (Fin n)))
          (sumDiameter (⊤ : SimpleGraph (Fin m))) +
        11 * min (sumDiameter (⊤ : SimpleGraph (Fin n)))
          (sumDiameter (⊤ : SimpleGraph (Fin m))) - 5) ≤
      19 * sumDiameter ((⊤ : SimpleGraph (Fin n)).completeJoin (⊤ : SimpleGraph (Fin m))) := by
  rw [sumDiameter_completeJoin_top hn hm, (sumDiameter_completeGraph_eq_spum hn).1,
    (sumDiameter_completeGraph_eq_spum hm).1]
  omega

end Papers.arxiv_2107_09025
